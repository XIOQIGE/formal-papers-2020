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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2003_01528.EquivariantMaps
public import Papers.arxiv_2003_01528.OcticResolvent
public import Papers.arxiv_2003_01528.SpecialOrbits
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parametrized $\mathcal{S}_8$ Actions and Bordered Hessian Scaling

Formalizes Section 4.4 and the bordered Hessian transformation and scaling formulas of Section 4.5
(`solve.tex:200-324`, Proposition 4.1) of Scott Crass, *Solving the octic by iteration in six
dimensions* (`arXiv:2003.01528v1`), under standard Lean axioms.

## Main declarations

- `borderedBlockMatrix`, `det_borderedBlockMatrix`: block-bordered matrices
  $\mathrm{diag}(A, 1)$ and their determinants.
- `permMatrixU`, `det_permMatrixU`, `phiInv_permMatrixU`, `phiMap_permMatrixU`, `phiMap_smul`,
  `g4MapU_permMatrixU`, `g4MapU_smul`: the $7 \times 7$ matrix representation
  $U_\sigma = H P_\sigma \overline{H^T}$ of $\mathcal{S}_8$ on $\mathcal{H}_u$, equivariance of
  $\phi_k$ and $g_4$, and $\det U_\sigma = \mathrm{sgn}(\sigma)$.
- `tauMatrix`, `tauMap`, `tauMatrix_permMatrixU`, `det_tauMatrix_permMatrixU`,
  `det_tauMatrix_eq`: the $v$-parametrized coordinate change $\tau_v$, its
  $\mathcal{S}_8$-equivariance, and determinant factorization.
- `conjPermMatrixU`, `conjPermMatrixU_one`, `conjPermMatrixU_mul`, `tauMap_conjPermMatrixU`,
  `det_conjPermMatrixU`: the $v$-parametrized conjugate representation
  $\mathcal{G}_w^v = \tau_v^{-1} \mathcal{G}_u \tau_v$.
- `psi28`, `det_tauMatrix_eq_psi28`, `psi28_permMatrixU`, `psi28_eq_zero_of_mem_hyperplane28`:
  the alternating reflection form $\Psi_{28}(v) = \det[\phi_1(v)\ \cdots\ \phi_7(v)]$ and its
  vanishing on the $28$ reflection hyperplanes $\mathcal{L}^5_{28_{ij}}$.
- `borderedHessian_comp_mulVec`, `det_borderedHessian_comp_mulVec`, `det_borderedHessian_smul`,
  `differentiable_phiInv`, `differentiable_partialDeriv_phiInv`: general bordered Hessian
  coordinate-change and multilinear scaling formulas, plus differentiability of $\Phi_k$ and
  $\partial \Phi_k / \partial u_i$.

## Source correspondence

- `solve.tex:200-275`: `permMatrixU`–`psi28_eq_zero_of_mem_hyperplane28`.
- `solve.tex:309-324`: `borderedHessian_comp_mulVec`–`det_borderedHessian_smul`.
-/

namespace Papers.arxiv_2003_01528

open Matrix
open scoped Matrix

public section

noncomputable section

/-! ### Section 4.4: Parametrized $\mathcal{S}_8$ action $\tau_v$ (`solve.tex:200-275`) -/

/-- Block-bordered matrix $\begin{pmatrix} A & 0 \\ 0 & 1 \end{pmatrix}$ of size
$(n+1) \times (n+1)$ associated to an $n \times n$ matrix $A$. -/
def borderedBlockMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a b ↦
    Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ ↦ (0 : ℂ)) b)
      (fun i ↦ Fin.lastCases (0 : ℂ) (fun j ↦ A i j) b) a

@[simp]
theorem borderedBlockMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin (n + 1)) :
    borderedBlockMatrix A a b =
      Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ ↦ (0 : ℂ)) b)
        (fun i ↦ Fin.lastCases (0 : ℂ) (fun j ↦ A i j) b) a := by
  simp [borderedBlockMatrix]

theorem det_borderedBlockMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (borderedBlockMatrix A).det = A.det := by
  rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hsub : (borderedBlockMatrix A).submatrix Fin.castSucc Fin.castSucc = A := by
      ext i j; simp
    simp [hsub]
  · intro b _ hb
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
    simp
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- The $7 \times 7$ matrix representation $U_\sigma = H P_\sigma \overline{H^T}$ of
$\sigma \in \mathcal{S}_8$ on hyperplane coordinates $\mathcal{H}_u \cong \mathbf{C}^7$. -/
def permMatrixU (σ : Equiv.Perm (Fin 8)) : Matrix (Fin 7) (Fin 7) ℂ :=
  matrixH * permMatrix8 σ * matrixH.conjTranspose

theorem permMatrixU_def (σ : Equiv.Perm (Fin 8)) :
    permMatrixU σ = matrixH * permMatrix8 σ * matrixH.conjTranspose := by
  simp [permMatrixU]

@[simp]
theorem permMatrixU_one : permMatrixU 1 = 1 := by
  have h1 : permMatrix8 1 = 1 := by
    ext i j; simp [permMatrix8_apply, Matrix.one_apply]
  rw [permMatrixU_def, h1, Matrix.mul_one, matrixH_mul_conjTranspose]

private theorem conjTranspose_mul_matrixH_mulVec_of_mem {x : Fin 8 → ℂ}
    (hx : x ∈ traceZeroHyperplane8) :
    (matrixH.conjTranspose * matrixH).mulVec x = x := by
  have h := congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord ⟨x, hx⟩)
  simpa [fromHyperplaneCoord_coe_apply, toHyperplaneCoord_apply, Matrix.mulVec_mulVec] using h

private theorem permMatrix8_mul (σ τ : Equiv.Perm (Fin 8)) :
    permMatrix8 (σ * τ) = permMatrix8 σ * permMatrix8 τ := by
  ext i j
  simp only [permMatrix8_apply, Matrix.mul_apply, _root_.mul_inv_rev, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp only [↓reduceIte, one_mul]
  · intro k _ hk
    simp only [hk.symm, ↓reduceIte, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

theorem permMatrix8_inv (σ : Equiv.Perm (Fin 8)) :
    permMatrix8 σ⁻¹ = star (permMatrix8 σ) := by
  ext i j
  simp only [permMatrix8_apply, Matrix.star_apply, inv_inv]
  by_cases h : σ i = j
  · subst h; simp
  · have h' : σ⁻¹ j ≠ i := fun hij ↦ h (by rw [← hij]; exact Equiv.apply_symm_apply σ j)
    simp only [h, h', ↓reduceIte, star_zero]

theorem permMatrixU_mul (σ τ : Equiv.Perm (Fin 8)) :
    permMatrixU (σ * τ) = permMatrixU σ * permMatrixU τ := by
  rw [permMatrixU_def, permMatrix8_mul, permMatrixU_def, permMatrixU_def]
  have hmid : (matrixH.conjTranspose * matrixH) * (permMatrix8 τ * matrixH.conjTranspose) =
      permMatrix8 τ * matrixH.conjTranspose := by
    ext i r
    have hcol_mem : (fun m ↦ (permMatrix8 τ * matrixH.conjTranspose) m r) ∈
        traceZeroHyperplane8 := by
      have hcol_eq : (fun m ↦ (permMatrix8 τ * matrixH.conjTranspose) m r) =
          permAct8 τ (fromHyperplaneCoord (Pi.single r 1)).1 := by
        ext m; rw [← permMatrix8_mulVec]
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, fromHyperplaneCoord_coe_apply,
          Pi.single_apply]
      rw [hcol_eq]
      exact permAct8_mem_traceZeroHyperplane8 τ (fromHyperplaneCoord (Pi.single r 1)).2
    have hvec := congr_fun (conjTranspose_mul_matrixH_mulVec_of_mem hcol_mem) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hvec
  calc matrixH * (permMatrix8 σ * permMatrix8 τ) * matrixH.conjTranspose
      = matrixH * permMatrix8 σ * ((matrixH.conjTranspose * matrixH) *
          (permMatrix8 τ * matrixH.conjTranspose)) := by
          rw [hmid]; simp only [Matrix.mul_assoc]
    _ = matrixH * permMatrix8 σ * matrixH.conjTranspose *
          (matrixH * permMatrix8 τ * matrixH.conjTranspose) := by
          simp only [Matrix.mul_assoc]

theorem permMatrixU_mul_inv (σ : Equiv.Perm (Fin 8)) :
    permMatrixU σ * permMatrixU σ⁻¹ = 1 := by
  rw [← permMatrixU_mul, mul_inv_cancel, permMatrixU_one]

theorem permMatrixU_inv_mul (σ : Equiv.Perm (Fin 8)) :
    permMatrixU σ⁻¹ * permMatrixU σ = 1 := by
  rw [← permMatrixU_mul, inv_mul_cancel, permMatrixU_one]

theorem permMatrixU_toHyperplaneCoord (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) :
    (permMatrixU σ).mulVec (toHyperplaneCoord x) =
      toHyperplaneCoord (permHyperplaneAct8 σ x) := by
  rw [permMatrixU_def, toHyperplaneCoord_apply, toHyperplaneCoord_apply]
  calc (matrixH * permMatrix8 σ * matrixH.conjTranspose).mulVec (matrixH.mulVec x.1)
      = matrixH.mulVec ((permMatrix8 σ).mulVec
          ((matrixH.conjTranspose * matrixH).mulVec x.1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = matrixH.mulVec (permAct8 σ x.1) := by
          rw [conjTranspose_mul_matrixH_mulVec_of_mem x.2, permMatrix8_mulVec]
    _ = matrixH.mulVec (permHyperplaneAct8 σ x).1 := rfl

theorem conjTranspose_mulVec_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    matrixH.conjTranspose.mulVec ((permMatrixU σ).mulVec v) =
      permAct8 σ (matrixH.conjTranspose.mulVec v) := by
  let x := fromHyperplaneCoord v
  have hv : toHyperplaneCoord x = v := toHyperplaneCoord_fromHyperplaneCoord v
  have h1 := congr_arg fromHyperplaneCoord (permMatrixU_toHyperplaneCoord σ x)
  rw [hv, fromHyperplaneCoord_toHyperplaneCoord] at h1
  exact congr_arg Subtype.val h1

theorem sum_matrixH_row (r : Fin 7) : ∑ c : Fin 8, matrixH r c = 0 := by
  have hmem : ∑ c : Fin 8, (fromHyperplaneCoord (Pi.single r 1)).1 c = 0 :=
    (mem_traceZeroHyperplane8_iff _).mp (fromHyperplaneCoord (Pi.single r 1)).2
  have hstar : ∑ c : Fin 8, star (matrixH r c) = 0 := by
    simpa [fromHyperplaneCoord_coe_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.single_apply] using hmem
  simpa [star_sum] using congr_arg star hstar

/-- The unitary $8 \times 8$ matrix obtained by bordering $H$ with the constant trace row
$\frac{1}{2\sqrt{2}}(1, \dots, 1)$. -/
@[expose] noncomputable def augMatrixH : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a c ↦
    Fin.lastCases (1 / (2 * Real.sqrt 2 : ℂ)) (fun r ↦ matrixH r c) a

theorem augMatrixH_def :
    augMatrixH =
      Matrix.of fun a c ↦ Fin.lastCases (1 / (2 * Real.sqrt 2 : ℂ)) (fun r ↦ matrixH r c) a :=
  rfl

@[simp]
theorem augMatrixH_apply (a c : Fin 8) :
    augMatrixH a c = Fin.lastCases (1 / (2 * Real.sqrt 2 : ℂ)) (fun r ↦ matrixH r c) a := rfl

private theorem star_inv_two_sqrt_two' :
    star (1 / (2 * Real.sqrt 2 : ℂ)) = 1 / (2 * Real.sqrt 2 : ℂ) := by
  have hreal : (1 / (2 * Real.sqrt 2 : ℂ)) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.star_def, Complex.conj_ofReal]

theorem complex_sqrt_two_sq' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem complex_sqrt_two_ne_zero'' : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have h2 := congr_arg (· ^ 2) h; rw [complex_sqrt_two_sq'] at h2; norm_num at h2

theorem augMatrixH_mul_conjTranspose : augMatrixH * augMatrixH.conjTranspose = 1 := by
  ext a b
  simp only [augMatrixH, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  revert a b
  refine Fin.lastCases ?_ (fun r₁ ↦ ?_) <;> intro b <;> refine Fin.lastCases ?_ (fun r₂ ↦ ?_) b
  · simp only [Fin.lastCases_last, star_inv_two_sqrt_two', ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
      linear_combination 4 * complex_sqrt_two_sq'
    calc (8 : ℂ) * ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ)))
        = 8 / ((2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ)) := by ring
      _ = 1 := by rw [hden]; norm_num
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, ← Finset.mul_sum,
      (Fin.castSucc_ne_last _).symm, ↓reduceIte]
    have hcol : ∑ c : Fin 8, star (matrixH r₂ c) = 0 := by
      simpa [star_sum] using congr_arg star (sum_matrixH_row r₂)
    rw [hcol, mul_zero]
  · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, star_inv_two_sqrt_two',
      ← Finset.sum_mul, sum_matrixH_row, zero_mul, Fin.castSucc_ne_last, ↓reduceIte]
  · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
    have hmul := congr_fun (congr_fun matrixH_mul_conjTranspose r₁) r₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hmul

private theorem augMatrixH_conj_permMatrix8 (σ : Equiv.Perm (Fin 8)) :
    augMatrixH * permMatrix8 σ * augMatrixH.conjTranspose =
      borderedBlockMatrix (permMatrixU σ) := by
  have hden : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
    linear_combination 4 * complex_sqrt_two_sq'
  have h8 : (8 : ℂ) * ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ))) = 1 := by
    calc (8 : ℂ) * ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ)))
        = 8 / ((2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ)) := by ring
      _ = 1 := by rw [hden]; norm_num
  have hcol_ones : ∀ a : Fin 8,
      ∑ k : Fin 8, (augMatrixH * permMatrix8 σ) a k * (1 / (2 * Real.sqrt 2 : ℂ)) =
        Fin.lastCases 1 (fun _ ↦ 0) a := by
    intro a
    rw [← Finset.sum_mul]
    have hsum : ∑ k : Fin 8, (augMatrixH * permMatrix8 σ) a k =
        ∑ j : Fin 8, augMatrixH a j := by
      simp only [Matrix.mul_apply, permMatrix8_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (σ⁻¹ j)]
      · simp only [↓reduceIte, mul_one]
      · intro k _ hk
        simp only [hk.symm, ↓reduceIte, mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    rw [hsum]
    clear hsum
    revert a
    refine Fin.lastCases ?_ (fun r ↦ ?_)
    · simp only [augMatrixH, Matrix.of_apply, Fin.lastCases_last, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, h8]
    · simp only [augMatrixH, Matrix.of_apply, Fin.lastCases_castSucc, sum_matrixH_row, zero_mul]
  have hrow_ones : ∀ b : Fin 8,
      ∑ k : Fin 8,
          (1 / (2 * Real.sqrt 2 : ℂ)) * (permMatrix8 σ * augMatrixH.conjTranspose) k b =
        Fin.lastCases 1 (fun _ ↦ 0) b := by
    intro b
    rw [← Finset.mul_sum]
    have hsum : ∑ k : Fin 8, (permMatrix8 σ * augMatrixH.conjTranspose) k b =
        ∑ j : Fin 8, augMatrixH.conjTranspose j b := by
      simp only [Matrix.mul_apply, permMatrix8_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (σ j)]
      · have hinv : σ⁻¹ (σ j) = j := Equiv.symm_apply_apply σ j
        simp only [hinv, ↓reduceIte, one_mul]
      · intro k _ hk
        have hkj : σ⁻¹ k ≠ j := fun h ↦ hk (by rw [← h]; exact (Equiv.apply_symm_apply σ k).symm)
        simp only [hkj, ↓reduceIte, zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    rw [hsum]
    clear hsum
    revert b
    refine Fin.lastCases ?_ (fun r ↦ ?_)
    · simp only [augMatrixH, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.lastCases_last,
        star_inv_two_sqrt_two', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (1 / (2 * Real.sqrt 2 : ℂ)) * ((8 : ℂ) * (1 / (2 * Real.sqrt 2 : ℂ))) =
          (8 : ℂ) * ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ))) by ring, h8]
    · simp only [augMatrixH, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.lastCases_castSucc]
      have hcol : ∑ j : Fin 8, star (matrixH r j) = 0 := by
        simpa [star_sum] using congr_arg star (sum_matrixH_row r)
      rw [hcol, mul_zero]
  ext a b
  simp only [borderedBlockMatrix_apply]
  revert a b
  refine Fin.lastCases ?_ (fun r₁ ↦ ?_) <;> intro b <;> refine Fin.lastCases ?_ (fun r₂ ↦ ?_) b
  · rw [Matrix.mul_apply]
    have h0 := hcol_ones (Fin.last 7)
    simp only [augMatrixH, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.lastCases_last,
      star_inv_two_sqrt_two'] at h0 ⊢
    exact h0
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    have h0 := hrow_ones (Fin.castSucc r₂)
    simp only [augMatrixH, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] at h0 ⊢
    exact h0
  · rw [Matrix.mul_apply]
    have h0 := hcol_ones (Fin.castSucc r₁)
    simp only [augMatrixH, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, star_inv_two_sqrt_two'] at h0 ⊢
    exact h0
  · simp only [Fin.lastCases_castSucc, Matrix.mul_apply, augMatrixH, Matrix.conjTranspose_apply,
      Matrix.of_apply, permMatrixU_def]

private theorem det_permMatrix8 (σ : Equiv.Perm (Fin 8)) :
    (permMatrix8 σ).det = (Equiv.Perm.sign σ : ℂ) := by
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · have hprod : (∏ i : Fin 8, permMatrix8 σ (σ i) i) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [permMatrix8_apply]
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_one]
  · intro τ _ hτ
    have hex : ∃ i : Fin 8, σ i ≠ τ i := by
      by_contra hall; push Not at hall; apply hτ; ext i; exact congr_arg Fin.val (hall i).symm
    rcases hex with ⟨i, hi⟩
    have hzero : permMatrix8 σ (τ i) i = 0 := by
      simp only [permMatrix8_apply]
      have hne : σ⁻¹ (τ i) ≠ i :=
        fun h ↦ hi ((congr_arg σ h.symm).trans (Equiv.apply_symm_apply σ (τ i)))
      simp only [hne, ↓reduceIte]
    have hprod0 : (∏ x : Fin 8, permMatrix8 σ (τ x) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0, smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- Determinant of the $7 \times 7$ permutation representation:
$\det(U_\sigma) = \mathrm{sgn}(\sigma)$ (`solve.tex:254-258`). -/
theorem det_permMatrixU (σ : Equiv.Perm (Fin 8)) :
    (permMatrixU σ).det = (Equiv.Perm.sign σ : ℂ) := by
  have hdet := congr_arg Matrix.det (augMatrixH_conj_permMatrix8 σ)
  rw [det_borderedBlockMatrix, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm augMatrixH.det (permMatrix8 σ).det augMatrixH.conjTranspose.det,
    ← Matrix.det_mul, augMatrixH_mul_conjTranspose, Matrix.det_one, one_mul,
    det_permMatrix8] at hdet
  exact hdet.symm

/-- Every $\Phi_k(u)$ is invariant under `permMatrixU σ`. -/
theorem phiInv_permMatrixU (k : ℕ) (σ : Equiv.Perm (Fin 8)) (u : Fin 7 → ℂ) :
    phiInv k ((permMatrixU σ).mulVec u) = phiInv k u := by
  rw [phiInv_apply, conjTranspose_mulVec_permMatrixU, powerSum8_permAct8, ← phiInv_apply]

/-- Each generating map $\phi_k(u)$ is equivariant under `permMatrixU σ`. -/
theorem phiMap_permMatrixU (k : ℕ) (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    phiMap k ((permMatrixU σ).mulVec v) = (permMatrixU σ).mulVec (phiMap k v) := by
  rw [phiMap_def]
  dsimp only
  rw [conjTranspose_mulVec_permMatrixU, basicMap8_permAct8]
  let y : traceZeroHyperplane8 :=
    ⟨basicMap8 k (matrixH.conjTranspose.mulVec v), basicMap8_mem_traceZeroHyperplane8 k _⟩
  exact (permMatrixU_toHyperplaneCoord σ y).symm

/-- Each generating map $\phi_k(u)$ is homogeneous of degree $k$. -/
theorem phiMap_smul (k : ℕ) (c : ℂ) (v : Fin 7 → ℂ) :
    phiMap k (c • v) = c ^ k • phiMap k v := by
  rw [phiMap_def]
  dsimp only
  rw [Matrix.mulVec_smul, basicMap8_smul, Matrix.mulVec_smul]

/-- The special degree-$4$ map $g_4(u)$ is equivariant under `permMatrixU σ`. -/
theorem g4MapU_permMatrixU (σ : Equiv.Perm (Fin 8)) (u : Fin 7 → ℂ) :
    g4MapU ((permMatrixU σ).mulVec u) = (permMatrixU σ).mulVec (g4MapU u) := by
  rw [g4MapU_def]
  dsimp only
  rw [phiInv_permMatrixU, phiInv_permMatrixU, phiMap_permMatrixU, phiMap_permMatrixU,
    phiMap_permMatrixU, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- The special degree-$4$ map $g_4(u)$ is homogeneous of degree $4$. -/
theorem g4MapU_smul (c : ℂ) (u : Fin 7 → ℂ) :
    g4MapU (c • u) = c ^ 4 • g4MapU u := by
  rw [g4MapU_def]
  dsimp only
  rw [phiInv_smul, phiInv_smul, phiMap_smul, phiMap_smul, phiMap_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The $7 \times 7$ matrix $\tau_v$ whose $c$-th column ($0 \le c \le 6$, corresponding to
$1$-indexed $m = c + 1$) is $\Phi_{8-c}(v)\,\phi_{c+1}(v)$ (`solve.tex:205-221`). -/
def tauMatrix (v : Fin 7 → ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun r c ↦ phiInv (8 - c.1) v * phiMap (c.1 + 1) v r

@[simp]
theorem tauMatrix_apply (v : Fin 7 → ℂ) (r c : Fin 7) :
    tauMatrix v r c = phiInv (8 - c.1) v * phiMap (c.1 + 1) v r := by
  simp [tauMatrix]

/-- The $v$-parametrized coordinate change $\tau_v w = \sum_{c=0}^6 (\Phi_{8-c}(v)\,\phi_{c+1}(v))
w_c$ (`solve.tex:205-221`). -/
def tauMap (v w : Fin 7 → ℂ) : Fin 7 → ℂ :=
  (tauMatrix v).mulVec w

theorem tauMap_def (v w : Fin 7 → ℂ) : tauMap v w = (tauMatrix v).mulVec w := by
  simp [tauMap]

@[simp]
theorem tauMap_apply (v w : Fin 7 → ℂ) (r : Fin 7) :
    tauMap v w r = ∑ c : Fin 7, (phiInv (8 - c.1) v * phiMap (c.1 + 1) v r) * w c := by
  simp [tauMap, Matrix.mulVec, dotProduct]

theorem tauMap_eq_sum (v w : Fin 7 → ℂ) :
    tauMap v w = ∑ c : Fin 7, (phiInv (8 - c.1) v * w c) • phiMap (c.1 + 1) v := by
  ext r
  simp only [tauMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

theorem tauMatrix_smul (c : ℂ) (v : Fin 7 → ℂ) :
    tauMatrix (c • v) = c ^ 9 • tauMatrix v := by
  ext r j
  simp only [tauMatrix_apply, Matrix.smul_apply, smul_eq_mul, phiInv_smul, phiMap_smul,
    Pi.smul_apply]
  have hexp : 8 - j.1 + (j.1 + 1) = 9 := by omega
  calc (c ^ (8 - j.1) * phiInv (8 - j.1) v) * (c ^ (j.1 + 1) * phiMap (j.1 + 1) v r)
      = c ^ (8 - j.1 + (j.1 + 1)) * (phiInv (8 - j.1) v * phiMap (j.1 + 1) v r) := by
          rw [pow_add]; ring
    _ = c ^ 9 * (phiInv (8 - j.1) v * phiMap (j.1 + 1) v r) := by rw [hexp]

theorem tauMap_smul_left (c : ℂ) (v w : Fin 7 → ℂ) :
    tauMap (c • v) w = c ^ 9 • tauMap v w := by
  rw [tauMap_def, tauMatrix_smul, Matrix.smul_mulVec, tauMap_def]

theorem tauMap_smul_right (v : Fin 7 → ℂ) (c : ℂ) (w : Fin 7 → ℂ) :
    tauMap v (c • w) = c • tauMap v w := by
  rw [tauMap_def, Matrix.mulVec_smul, tauMap_def]

theorem det_tauMatrix_smul (c : ℂ) (v : Fin 7 → ℂ) :
    (tauMatrix (c • v)).det = c ^ 63 * (tauMatrix v).det := by
  rw [tauMatrix_smul, Matrix.det_smul, Fintype.card_fin]
  ring

/-- $\mathcal{S}_8$-equivariance of $\tau_v$ in the parameter $v$: $\tau_{U_\sigma v} = U_\sigma
\tau_v$ (`solve.tex:250`). -/
theorem tauMatrix_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    tauMatrix ((permMatrixU σ).mulVec v) = permMatrixU σ * tauMatrix v := by
  ext r j
  simp only [tauMatrix_apply, phiInv_permMatrixU, phiMap_permMatrixU, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem tauMap_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    tauMap ((permMatrixU σ).mulVec v) w = (permMatrixU σ).mulVec (tauMap v w) := by
  rw [tauMap_def, tauMatrix_permMatrixU, ← Matrix.mulVec_mulVec, tauMap_def]

/-- Relative $\mathcal{S}_8$-invariance of $\det \tau_v$: $\det(\tau_{U_\sigma v}) =
\mathrm{sgn}(\sigma) \det(\tau_v)$ (`solve.tex:254-258`). -/
theorem det_tauMatrix_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    (tauMatrix ((permMatrixU σ).mulVec v)).det =
      (Equiv.Perm.sign σ : ℂ) * (tauMatrix v).det := by
  rw [tauMatrix_permMatrixU, Matrix.det_mul, det_permMatrixU]

/-- Determinant factorization $\det \tau_v = \bigl(\prod_{k=2}^8 \Phi_k(v)\bigr)
\det[\phi_1(v)\ \cdots\ \phi_7(v)]$ (`solve.tex:260-263`). -/
theorem det_tauMatrix_eq (v : Fin 7 → ℂ) :
    (tauMatrix v).det =
      (∏ k : Fin 7, phiInv (k.1 + 2) v) *
        (Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) v r).det := by
  let P : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) v r
  let d : Fin 7 → ℂ := fun c ↦ phiInv (8 - c.1) v
  have hfac : tauMatrix v = P * Matrix.diagonal d := by
    ext r c; simp [tauMatrix_apply, P, d, Matrix.mul_diagonal, mul_comm]
  have hprod : (∏ c : Fin 7, d c) = ∏ k : Fin 7, phiInv (k.1 + 2) v := by
    refine Fintype.prod_bijective Fin.rev Fin.rev_bijective _ _ fun c ↦ ?_
    have hexp : 8 - c.1 = c.rev.1 + 2 := by simp only [Fin.val_rev]; omega
    simp [d, hexp]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hprod, mul_comm]

/-- The $v$-parametrized conjugate representation
$\mathcal{G}_w^v = \tau_v^{-1} \mathcal{G}_u \tau_v$ (`solve.tex:211`). -/
def conjPermMatrixU (v : Fin 7 → ℂ) (σ : Equiv.Perm (Fin 8)) : Matrix (Fin 7) (Fin 7) ℂ :=
  (tauMatrix v)⁻¹ * permMatrixU σ * tauMatrix v

theorem conjPermMatrixU_def (v : Fin 7 → ℂ) (σ : Equiv.Perm (Fin 8)) :
    conjPermMatrixU v σ = (tauMatrix v)⁻¹ * permMatrixU σ * tauMatrix v := by
  simp [conjPermMatrixU]

theorem conjPermMatrixU_one {v : Fin 7 → ℂ} (htau : (tauMatrix v).det ≠ 0) :
    conjPermMatrixU v 1 = 1 := by
  rw [conjPermMatrixU_def, permMatrixU_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ htau.isUnit]

theorem conjPermMatrixU_mul {v : Fin 7 → ℂ} (htau : (tauMatrix v).det ≠ 0)
    (σ τ : Equiv.Perm (Fin 8)) :
    conjPermMatrixU v (σ * τ) = conjPermMatrixU v σ * conjPermMatrixU v τ := by
  rw [conjPermMatrixU_def, permMatrixU_mul, conjPermMatrixU_def, conjPermMatrixU_def]
  calc (tauMatrix v)⁻¹ * (permMatrixU σ * permMatrixU τ) * tauMatrix v
      = (tauMatrix v)⁻¹ * permMatrixU σ * (tauMatrix v * (tauMatrix v)⁻¹) *
          permMatrixU τ * tauMatrix v := by
          rw [Matrix.mul_nonsing_inv _ htau.isUnit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (tauMatrix v)⁻¹ * permMatrixU σ * tauMatrix v *
          ((tauMatrix v)⁻¹ * permMatrixU τ * tauMatrix v) := by
          simp only [Matrix.mul_assoc]

theorem tauMap_conjPermMatrixU {v : Fin 7 → ℂ} (htau : (tauMatrix v).det ≠ 0)
    (σ : Equiv.Perm (Fin 8)) (w : Fin 7 → ℂ) :
    tauMap v ((conjPermMatrixU v σ).mulVec w) = (permMatrixU σ).mulVec (tauMap v w) := by
  rw [tauMap_def, conjPermMatrixU_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ htau.isUnit, Matrix.one_mulVec, tauMap_def]

theorem det_conjPermMatrixU {v : Fin 7 → ℂ} (htau : (tauMatrix v).det ≠ 0)
    (σ : Equiv.Perm (Fin 8)) :
    (conjPermMatrixU v σ).det = (Equiv.Perm.sign σ : ℂ) := by
  rw [conjPermMatrixU_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, det_permMatrixU,
    Ring.inverse_eq_inv, mul_right_comm, inv_mul_cancel₀ htau, one_mul]

/-- The alternating degree-$28$ reflection determinant
$\Psi_{28}(v) = \det[\phi_1(v)\ \cdots\ \phi_7(v)]$ (`solve.tex:260-271`). -/
def psi28 (v : Fin 7 → ℂ) : ℂ :=
  (Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) v r).det

theorem psi28_def (v : Fin 7 → ℂ) :
    psi28 v = (Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) v r).det := by
  simp [psi28]

theorem det_tauMatrix_eq_psi28 (v : Fin 7 → ℂ) :
    (tauMatrix v).det = (∏ k : Fin 7, phiInv (k.1 + 2) v) * psi28 v := by
  rw [det_tauMatrix_eq, psi28_def]

/-- Relative $\mathcal{S}_8$-invariance of $\Psi_{28}(v)$:
$\Psi_{28}(U_\sigma v) = \mathrm{sgn}(\sigma) \Psi_{28}(v)$ (`solve.tex:268-271`). -/
theorem psi28_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    psi28 ((permMatrixU σ).mulVec v) = (Equiv.Perm.sign σ : ℂ) * psi28 v := by
  have hmat :
      (Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) ((permMatrixU σ).mulVec v) r) =
        permMatrixU σ * Matrix.of fun r c : Fin 7 ↦ phiMap (c.1 + 1) v r := by
    ext r c
    rw [Matrix.of_apply, phiMap_permMatrixU]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [psi28_def, hmat, Matrix.det_mul, det_permMatrixU, psi28_def]

/-- Vanishing of $\Psi_{28}$ and $\det \tau_v$ on every reflection hyperplane
$\mathcal{L}^5_{28_{ij}}$ (`solve.tex:264-268`). -/
theorem psi28_eq_zero_of_mem_hyperplane28 {i j : Fin 8} (hij : i ≠ j)
    {x : traceZeroHyperplane8} (hx : x ∈ hyperplane28 i j) :
    psi28 (toHyperplaneCoord x) = 0 ∧ (tauMatrix (toHyperplaneCoord x)).det = 0 := by
  let σ : Equiv.Perm (Fin 8) := Equiv.swap i j
  have hfix : permHyperplaneAct8 σ x = x := swap_fixes_hyperplane28 i j hx
  have hU : (permMatrixU σ).mulVec (toHyperplaneCoord x) = toHyperplaneCoord x := by
    rw [permMatrixU_toHyperplaneCoord, hfix]
  have hpsi : psi28 (toHyperplaneCoord x) =
      (Equiv.Perm.sign σ : ℂ) * psi28 (toHyperplaneCoord x) := by
    conv_lhs => rw [← hU]
    exact psi28_permMatrixU σ (toHyperplaneCoord x)
  have hsign : (Equiv.Perm.sign σ : ℂ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap hij]
  rw [hsign] at hpsi
  have hzero : psi28 (toHyperplaneCoord x) = 0 := by linear_combination (1 / 2 : ℂ) * hpsi
  exact ⟨hzero, by rw [det_tauMatrix_eq_psi28, hzero, mul_zero]⟩

/-! ### Section 4.5 (Part 1): Bordered Hessian transformation and scaling (`solve.tex:305-324`) -/

theorem partialDeriv_comp_mulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) (i : Fin n) (y : Fin n → ℂ) :
    partialDeriv (fun z ↦ f (A.mulVec z)) i y =
      ∑ k : Fin n, A k i * partialDeriv f k (A.mulVec y) := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have hcomp : fderiv ℂ (fun z ↦ f (L z)) y = (fderiv ℂ f (L y)).comp L :=
    ((hf (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hL : L (Pi.single i 1) = ∑ k : Fin n, A k i • Pi.single k 1 := by
    ext m; simp [L, Pi.single_apply]
  change fderiv ℂ (fun z ↦ f (L z)) y (Pi.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hL, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]; rfl

/-- General bordered Hessian coordinate-change formula (`solve.tex:309-316`): for $y = A x$,
$BH_x(F(A x), G(A x), J(A x)) = \begin{pmatrix} A^T & 0 \\ 0 & 1 \end{pmatrix}
BH_y(F, G, J)(A x) \begin{pmatrix} A & 0 \\ 0 & 1 \end{pmatrix}$. -/
theorem borderedHessian_comp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {F G J : (Fin n → ℂ) → ℂ}
    (hFd : Differentiable ℂ F) (hF2 : ∀ i, Differentiable ℂ (partialDeriv F i))
    (hGd : Differentiable ℂ G) (hJd : Differentiable ℂ J)
    (y : Fin n → ℂ) :
    borderedHessian (fun z ↦ F (A.mulVec z)) (fun z ↦ G (A.mulVec z))
        (fun z ↦ J (A.mulVec z)) y =
      borderedBlockMatrix A.transpose * borderedHessian F G J (A.mulVec y) *
        borderedBlockMatrix A := by
  have hF2_part : ∀ i j,
      secondPartialDeriv (fun z ↦ F (A.mulVec z)) i j y =
        ∑ k : Fin n, ∑ l : Fin n, A k i * secondPartialDeriv F k l (A.mulVec y) * A l j := by
    intro i j
    have hfun : partialDeriv (fun z ↦ F (A.mulVec z)) i =
        ∑ k : Fin n, fun z ↦ A k i * partialDeriv F k (A.mulVec z) := by
      ext z; simp [partialDeriv_comp_mulVec' A hFd i z]
    have hcomp_diff : ∀ k : Fin n, Differentiable ℂ (fun z ↦ partialDeriv F k (A.mulVec z)) :=
      fun k ↦ (hF2 k).comp (Matrix.mulVecLin A).toContinuousLinearMap.differentiable
    have hdiff : ∀ k ∈ Finset.univ,
        DifferentiableAt ℂ (fun z ↦ A k i * partialDeriv F k (A.mulVec z)) y :=
      fun k _ ↦ (hcomp_diff k y).const_mul _
    rw [secondPartialDeriv_apply, hfun, partialDeriv_apply, fderiv_sum hdiff, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (hcomp_diff k y) (A k i), smul_apply, smul_eq_mul]
    have hk := partialDeriv_comp_mulVec' A (hF2 k) j y
    change A k i * partialDeriv (fun z ↦ partialDeriv F k (A.mulVec z)) j y = _
    rw [hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [secondPartialDeriv_apply]; ring
  ext a b
  simp only [borderedHessian_apply, borderedBlockMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  revert a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) <;> intro b <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp [Fin.sum_univ_castSucc]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.sum_univ_castSucc,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, Finset.sum_const_zero]
    rw [partialDeriv_comp_mulVec' A hJd j y]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.sum_univ_castSucc,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, Finset.sum_const_zero]
    exact partialDeriv_comp_mulVec' A hGd i y
  · simp only [Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last,
      mul_zero, zero_mul, add_zero]
    rw [hF2_part i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]

/-- Determinant transformation for the bordered Hessian (`solve.tex:319-322`):
$\det BH_x(F(A x), G(A x), J(A x)) = (\det A)^2 \det BH_y(F, G, J)(A x)$. -/
theorem det_borderedHessian_comp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {F G J : (Fin n → ℂ) → ℂ}
    (hFd : Differentiable ℂ F) (hF2 : ∀ i, Differentiable ℂ (partialDeriv F i))
    (hGd : Differentiable ℂ G) (hJd : Differentiable ℂ J)
    (y : Fin n → ℂ) :
    (borderedHessian (fun z ↦ F (A.mulVec z)) (fun z ↦ G (A.mulVec z))
        (fun z ↦ J (A.mulVec z)) y).det =
      A.det ^ 2 * (borderedHessian F G J (A.mulVec y)).det := by
  rw [borderedHessian_comp_mulVec A hFd hF2 hGd hJd y, Matrix.det_mul, Matrix.det_mul,
    det_borderedBlockMatrix, det_borderedBlockMatrix, Matrix.det_transpose]
  ring

theorem partialDeriv_const_mul' {n : ℕ} (a : ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (i : Fin n) (x : Fin n → ℂ) :
    partialDeriv (fun z ↦ a * f z) i x = a * partialDeriv f i x := by
  change fderiv ℂ (fun z ↦ a * f z) x (Pi.single i 1) = a * fderiv ℂ f x (Pi.single i 1)
  rw [fderiv_const_mul (hf x) a, smul_apply, smul_eq_mul]

private theorem secondPartialDeriv_const_mul' {n : ℕ} (a : ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf2 : ∀ i, Differentiable ℂ (partialDeriv f i))
    (i j : Fin n) (x : Fin n → ℂ) :
    secondPartialDeriv (fun z ↦ a * f z) i j x = a * secondPartialDeriv f i j x := by
  have hfun : partialDeriv (fun z ↦ a * f z) i = fun z ↦ a * partialDeriv f i z := by
    ext z; exact partialDeriv_const_mul' a hf i z
  rw [secondPartialDeriv_apply, hfun, partialDeriv_const_mul' a (hf2 i) j x,
    ← secondPartialDeriv_apply]

/-- Multilinear scaling of the bordered Hessian determinant:
$\det BH(a_1 F, a_2 G, a_3 J)(x) = a_1^{n-1} a_2 a_3 \det BH(F, G, J)(x)$. -/
theorem det_borderedHessian_smul {n : ℕ} (a₁ a₂ a₃ : ℂ) {F G J : (Fin n → ℂ) → ℂ}
    (hFd : Differentiable ℂ F) (hF2 : ∀ i, Differentiable ℂ (partialDeriv F i))
    (hGd : Differentiable ℂ G) (hJd : Differentiable ℂ J)
    (x : Fin n → ℂ) :
    (borderedHessian (fun z ↦ a₁ * F z) (fun z ↦ a₂ * G z) (fun z ↦ a₃ * J z) x).det =
      a₁ ^ (n - 1) * a₂ * a₃ * (borderedHessian F G J x).det := by
  let B₁ := borderedHessian (fun z ↦ a₁ * F z) (fun z ↦ a₂ * G z) (fun z ↦ a₃ * J z) x
  let B₀ := borderedHessian F G J x
  have hB₁_last : B₁ (Fin.last n) (Fin.last n) = 0 := by simp [B₁, borderedHessian_apply]
  have hB₀_last : B₀ (Fin.last n) (Fin.last n) = 0 := by simp [B₀, borderedHessian_apply]
  change B₁.det = a₁ ^ (n - 1) * a₂ * a₃ * B₀.det
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hfix : σ (Fin.last n) = Fin.last n
  · have hz1 : (∏ r : Fin (n + 1), B₁ (σ r) r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) (by rw [hfix, hB₁_last])
    have hz0 : (∏ r : Fin (n + 1), B₀ (σ r) r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) (by rw [hfix, hB₀_last])
    rw [hz1, hz0, smul_zero, mul_zero]
  · have hfix_inv : σ⁻¹ (Fin.last n) ≠ Fin.last n :=
      fun h ↦ hfix ((congr_arg σ h.symm).trans (Equiv.apply_symm_apply σ (Fin.last n)))
    obtain ⟨i₀, hi₀⟩ := Fin.exists_castSucc_eq.mpr hfix_inv
    obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hfix
    have hσ_i₀ : σ (Fin.castSucc i₀) = Fin.last n := by
      rw [hi₀]; exact Equiv.apply_symm_apply σ (Fin.last n)
    have hσ_ne : ∀ i : Fin n, i ≠ i₀ → σ (Fin.castSucc i) ≠ Fin.last n := by
      intro i hii h
      exact hii (Fin.castSucc_inj.mp (σ.injective (h.trans hσ_i₀.symm)))
    have hprod : (∏ r : Fin (n + 1), B₁ (σ r) r) =
        a₁ ^ (n - 1) * a₂ * a₃ * (∏ r : Fin (n + 1), B₀ (σ r) r) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hlast : B₁ (σ (Fin.last n)) (Fin.last n) =
          a₂ * B₀ (σ (Fin.last n)) (Fin.last n) := by
        rw [← hj₀]
        simp [B₁, B₀, borderedHessian_apply, partialDeriv_const_mul' a₂ hGd]
      have hi₀_term : B₁ (σ (Fin.castSucc i₀)) (Fin.castSucc i₀) =
          a₃ * B₀ (σ (Fin.castSucc i₀)) (Fin.castSucc i₀) := by
        rw [hσ_i₀]
        simp [B₁, B₀, borderedHessian_apply, partialDeriv_const_mul' a₃ hJd]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, B₁ (σ (Fin.castSucc i)) (Fin.castSucc i)) =
          a₁ ^ (n - 1) *
            (∏ i ∈ Finset.univ.erase i₀, B₀ (σ (Fin.castSucc i)) (Fin.castSucc i)) := by
        have hterm : ∀ i ∈ Finset.univ.erase i₀,
            B₁ (σ (Fin.castSucc i)) (Fin.castSucc i) =
              a₁ * B₀ (σ (Fin.castSucc i)) (Fin.castSucc i) := by
          intro i hi
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (hσ_ne i (Finset.ne_of_mem_erase hi))
          rw [← hj]
          simp [B₁, B₀, borderedHessian_apply, secondPartialDeriv_const_mul' a₁ hFd hF2]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      rw [hlast, hi₀_term, hrest]; ring
    rw [hprod, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring

theorem differentiable_phiInv (k : ℕ) : Differentiable ℂ (phiInv k) :=
  (differentiable_powerSum8 k).comp
    (Matrix.mulVecLin matrixH.conjTranspose).toContinuousLinearMap.differentiable

theorem differentiable_partialDeriv_phiInv (k : ℕ) (i : Fin 7) :
    Differentiable ℂ (partialDeriv (phiInv k) i) := by
  have hfun : partialDeriv (phiInv k) i =
      fun u : Fin 7 → ℂ ↦ ∑ m : Fin 8,
        (k : ℂ) * (matrixH.conjTranspose.mulVec u m) ^ (k - 1) * matrixH.conjTranspose m i := by
    ext u; simp [partialDeriv_phiInv]
  rw [hfun]
  intro u
  refine DifferentiableAt.fun_sum fun m _ ↦ ?_
  have hlin : DifferentiableAt ℂ (fun v : Fin 7 → ℂ ↦ matrixH.conjTranspose.mulVec v m) u :=
    (differentiableAt_pi.mp
      ((Matrix.mulVecLin matrixH.conjTranspose).toContinuousLinearMap.differentiable u)) m
  exact ((hlin.pow (k - 1)).const_mul (k : ℂ)).mul_const (matrixH.conjTranspose m i)

end

end

end Papers.arxiv_2003_01528
