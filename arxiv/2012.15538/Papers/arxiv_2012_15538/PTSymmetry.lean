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
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Papers.arxiv_2012_15538.LaxDarbouxRW

/-!
# $\mathcal{PT}$-Symmetry and $(n, \ell)$-Family Classification

Formalizes the $\mathcal{PT}$-symmetry of vector rational rogue waves under $\mathbf{c} =
\widehat{\mathcal{P}}\mathbf{c}^*$, the necessary and sufficient characterization in the
generalized eigenvector basis $\{\mathbf{s}_0, \ldots, \mathbf{s}_n\}$, the explicit polynomial
action of $\mathbf{A}(x,t)$ on $\mathbf{s}_\ell$ and CW reduction at $\ell = 0$, and the
spatial translation elimination of $\alpha_{\ell-1}$ yielding the free-parameter dimension
$n(n-1)/2$.

## Main declarations

- `ampParam_rev`, `waveNumParam_rev`, `bgBackground_pt`, `bgBackground_space_parity`:
  CW background symmetries.
- `extParityOp_involutive`, `extParityOp_vecNormSq`, `extParityOp_matrixB_mulVec`,
  `extParityOp_matrixB_pow_mulVec`, `extParityOp_matrixA_mulVec`,
  `vectorRationalRW_isPTSymmetric_of_extParity`: extended parity algebra and
  $\mathcal{PT}$-symmetry theorem.
- `extParityOp_conj_genEigenvector`, `ptCoeff_extParity`, `ptCoeff_isPTSymmetric`,
  `extParity_iff_exists_ptCoeff`: basis characterization of the $(n,\ell)$-family.
- `matrixA_mulVec_genEigenvector`, `vectorRationalRW_smul`, `vectorRationalRW_ptCoeff_zero`,
  `isNLSSolution_translate_x`, `vectorRationalRW_translate_x`, `ptSpatialShift`,
  `matrixA_x_mulVec_ptCoeff`, `ptShapeSubmodule`, `ptNormalizedParam`,
  `ptCoeff_spatial_shift_normalization`, `ptFamily_free_param_count`: propagator action, CW
  limit, spatial-shift parameter elimination, and free-parameter dimension count.

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`), lines 177–194,
  and 234.

## Formalization Notes

None in the results formalized below.
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### Private Helpers -/

private lemma extParityOp_neg (n : ℕ) (v : Fin (n + 1) → ℂ) :
    extParityOp n (-v) = -extParityOp n v := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
    simp [extParityOp_zero, extParityOp_succ]

private lemma extParityOp_add (n : ℕ) (u v : Fin (n + 1) → ℂ) :
    extParityOp n (u + v) = extParityOp n u + extParityOp n v := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [extParityOp_zero]
  · simp [extParityOp_succ]; ring

private lemma extParityOp_smul (n : ℕ) (a : ℂ) (v : Fin (n + 1) → ℂ) :
    extParityOp n (a • v) = a • extParityOp n v := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
    simp [extParityOp_zero, extParityOp_succ]

private lemma extParityOp_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Fin (n + 1) → ℂ) :
    extParityOp n (∑ i ∈ s, f i) = ∑ i ∈ s, extParityOp n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;>
      simp [extParityOp_zero, extParityOp_succ]
  | @insert a s ha ih => rw [Finset.sum_insert ha, extParityOp_add, ih, Finset.sum_insert ha]

private lemma matrixB_pow_mulVec_genEigenvector_of_le (n : ℕ) :
    ∀ (r : ℕ) (ell : Fin (n + 1)), r ≤ ell.val →
      ((matrixB n) ^ r).mulVec (genEigenvector n ell) =
        (-1 : ℂ) ^ r • genEigenvector n ⟨ell.val - r, by omega⟩ := by
  intro r; induction r with
  | zero => intro ell _; rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]; congr 1
  | succ r ih =>
    intro ell hr
    let ell' : Fin n := ⟨ell.val - 1, by omega⟩
    have hell_eq : ell = ell'.succ := Fin.ext (by simp [ell']; omega)
    rw [pow_succ, ← Matrix.mulVec_mulVec, hell_eq, matrixB_mulVec_genEigenvector_succ,
      Matrix.mulVec_neg, ih ell'.castSucc (by simp [ell']; omega)]
    have hsub : (⟨ell'.castSucc.val - r, by omega⟩ : Fin (n + 1)) =
        ⟨ell'.succ.val - (r + 1), by omega⟩ := by ext; simp [ell']
    rw [hsub, pow_succ', neg_one_mul, ← neg_smul]

private lemma matrixB_pow_mulVec_genEigenvector_of_lt (n : ℕ) (ell : Fin (n + 1))
    {r : ℕ} (hr : ell.val < r) : ((matrixB n) ^ r).mulVec (genEigenvector n ell) = 0 := by
  rw [show r = (r - (ell.val + 1)) + (ell.val + 1) by omega, pow_add, ← Matrix.mulVec_mulVec,
    matrixB_pow_succ_mulVec_genEigenvector, Matrix.mulVec_zero]

private lemma shiftPhaseCoeff_mul_ptPhaseFactor (m k : ℕ) (x₀ : ℝ) :
    (((if Even k then (-1 : ℝ) ^ (k / 2) else (-1 : ℝ) ^ (m + k / 2)) *
        x₀ ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * ptPhaseFactor m =
      ptPhaseFactor (m + k) * (-Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) := by
  have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rcases Nat.even_or_odd k with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have hek : Even (p + p) := ⟨p, rfl⟩
    have hdiv : (p + p) / 2 = p := by omega
    have hpowI : (-Complex.I) ^ (p + p) = (-1 : ℂ) ^ p := by
      rw [← two_mul, pow_mul, neg_sq, Complex.I_sq]
    simp only [hek, ↓reduceIte, hdiv, mul_pow, hpowI]
    push_cast
    rcases Nat.even_or_odd m with hm | hm
    · have hmm : Even (m + (p + p)) := hm.add hek
      rw [ptPhaseFactor_even hm, ptPhaseFactor_even hmm]; ring
    · have hmm : Odd (m + (p + p)) := hm.add_even hek
      rw [ptPhaseFactor_odd hm, ptPhaseFactor_odd hmm]; ring
  · have hnk : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.mpr ⟨p, rfl⟩
    have hdiv : (2 * p + 1) / 2 = p := by omega
    have hpowI : (-Complex.I) ^ (2 * p + 1) = (-1 : ℂ) ^ p * (-Complex.I) := by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]
    simp only [hnk, ↓reduceIte, hdiv, mul_pow, hpowI]
    push_cast
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hm : Even (q + q) := ⟨q, rfl⟩
      have hmm : Odd (q + q + (2 * p + 1)) := ⟨q + p, by omega⟩
      rw [ptPhaseFactor_even hm, ptPhaseFactor_odd hmm, pow_add,
        show (-1 : ℂ) ^ (q + q) = 1 from Even.neg_one_pow ⟨q, rfl⟩]
      ring_nf; rw [Complex.I_sq]; ring
    · have hm : Odd (2 * q + 1) := ⟨q, rfl⟩
      have hmm : Even (2 * q + 1 + (2 * p + 1)) := ⟨q + p + 1, by omega⟩
      rw [ptPhaseFactor_odd hm, ptPhaseFactor_even hmm, pow_add,
        show (-1 : ℂ) ^ (2 * q + 1) = -1 from Odd.neg_one_pow ⟨q, rfl⟩]
      ring_nf

private lemma sum_Icc_sub_one (n : ℕ) :
    ∑ ell ∈ Finset.Icc 1 n, (ell - 1) = n * (n - 1) / 2 := by
  have h2 : ∀ m : ℕ, 2 * ∑ ell ∈ Finset.Icc 1 m, (ell - 1) = m * (m - 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      rcases m with _ | k <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  rw [← h2 n, Nat.mul_div_cancel_left _ (by norm_num)]

public section

/-! ### 1. $\mathcal{PT}$-Symmetry of CW Background and Extended Parity Algebra -/

/-- Reflection symmetry $a_{n - 1 - j} = a_j$ of the maximal-multiplicity background
amplitudes. -/
theorem ampParam_rev (n : ℕ) (j : Fin n) : ampParam n j.rev = ampParam n j := by
  rw [ampParam_def, ampParam_def, thetaParam_rev, Real.sin_pi_sub]

/-- Antisymmetry $k_{n - 1 - j} = -k_j$ of the maximal-multiplicity background wavenumbers. -/
theorem waveNumParam_rev (n : ℕ) (j : Fin n) : waveNumParam n j.rev = -waveNumParam n j := by
  rw [waveNumParam_def, waveNumParam_def, thetaParam_rev, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div]

/-- $\mathcal{PT}$-symmetry of the maximal-multiplicity continuous-wave background:
$q_{0, n-1-j}(x, -t)^* = q_{0, j}(x, t)$. -/
theorem bgBackground_pt (n : ℕ) (j : Fin n) (x t : ℝ) :
    star (bgBackground n j.rev x (-t)) = bgBackground n j x t := by
  have hfreq : cwFrequency (ampParam n) (waveNumParam n) j.rev =
      cwFrequency (ampParam n) (waveNumParam n) j := by
    rw [cwFrequency_def, cwFrequency_def, waveNumParam_rev, neg_sq]
  have hphase : cwPhase (waveNumParam n j.rev)
      (cwFrequency (ampParam n) (waveNumParam n) j.rev) x (-t) =
      -cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t := by
    rw [cwPhase_def, cwPhase_def, hfreq, waveNumParam_rev]; ring
  rw [bgBackground_def, cwBackground_def, cwBackground_def, ampParam_rev, hphase]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- Simultaneous space-inversion and component-swap symmetry of the maximal-multiplicity
continuous-wave background: $q_{0, n-1-j}(-x, t) = q_{0, j}(x, t)$ (`v48.tex`, line 177). -/
theorem bgBackground_space_parity (n : ℕ) (j : Fin n) (x t : ℝ) :
    bgBackground n j.rev (-x) t = bgBackground n j x t := by
  have hfreq : cwFrequency (ampParam n) (waveNumParam n) j.rev =
      cwFrequency (ampParam n) (waveNumParam n) j := by
    rw [cwFrequency_def, cwFrequency_def, waveNumParam_rev, neg_sq]
  have hphase : cwPhase (waveNumParam n j.rev)
      (cwFrequency (ampParam n) (waveNumParam n) j.rev) (-x) t =
      cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t := by
    rw [cwPhase_def, cwPhase_def, hfreq, waveNumParam_rev]; ring
  rw [bgBackground_def, cwBackground_def, cwBackground_def, ampParam_rev, hphase]

/-- The extended parity operator $\widehat{\mathcal{P}}$ is an involution on $\mathbb{C}^{n+1}$. -/
@[simp]
theorem extParityOp_involutive (n : ℕ) (c : Fin (n + 1) → ℂ) :
    extParityOp n (extParityOp n c) = c := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
    simp [extParityOp_zero, extParityOp_succ]

/-- Equivalence between the two orientations of the parameter symmetry condition
$\widehat{\mathcal{P}}\mathbf{c}^* = \mathbf{c}$ and $\mathbf{c}^* = \widehat{\mathcal{P}}
\mathbf{c}$. -/
theorem extParityOp_conj_iff (n : ℕ) (c : Fin (n + 1) → ℂ) :
    extParityOp n (fun i ↦ star (c i)) = c ↔ (fun i ↦ star (c i)) = extParityOp n c := by
  constructor
  · intro h; calc (fun i ↦ star (c i)) = extParityOp n (extParityOp n (fun i ↦ star (c i))) :=
      (extParityOp_involutive n _).symm
      _ = extParityOp n c := by rw [h]
  · intro h; rw [h, extParityOp_involutive]

/-- The extended parity operator $\widehat{\mathcal{P}}$ preserves the squared Euclidean norm on
$\mathbb{C}^{n+1}$. -/
theorem extParityOp_vecNormSq (n : ℕ) (c : Fin (n + 1) → ℂ) :
    vecNormSq (extParityOp n c) = vecNormSq c := by
  rw [vecNormSq_def, vecNormSq_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [extParityOp_zero, extParityOp_succ, Complex.normSq_neg]
  congr 1; exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- Intertwining relation $\mathbf{B}^* (\widehat{\mathcal{P}}\mathbf{v}) =
-\widehat{\mathcal{P}}(\mathbf{B}\mathbf{v})$ for the nilpotent spectral matrix $\mathbf{B}$. -/
theorem extParityOp_matrixB_mulVec (n : ℕ) (v : Fin (n + 1) → ℂ) :
    ((matrixB n).map star).mulVec (extParityOp n v) =
      -extParityOp n ((matrixB n).mulVec v) := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply, matrixB_zero_zero,
      matrixB_zero_succ, extParityOp_zero, extParityOp_succ, Pi.neg_apply, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    have hsum : ∑ j : Fin n, (ampParam n j : ℂ) * (-v j.rev.succ) =
        -∑ j : Fin n, (ampParam n j : ℂ) * v j.succ := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
      simp only [Fin.revPerm_apply, ampParam_rev]; ring
    rw [hsum]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply, matrixB_succ_zero,
      matrixB_succ_succ, extParityOp_zero, extParityOp_succ, Pi.neg_apply, Complex.star_def,
      Complex.conj_ofReal]
    have hL : ∑ j : Fin n,
        starRingEnd ℂ (if i' = j then -Complex.I - (waveNumParam n i' : ℂ) else 0) *
          (-v j.rev.succ) = (-Complex.I + (waveNumParam n i' : ℂ)) * v i'.rev.succ := by
      rw [Finset.sum_eq_single i']
      · simp only [↓reduceIte, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact (hm (Finset.mem_univ i')).elim
    have hR : ∑ j : Fin n,
        (if i'.rev = j then -Complex.I - (waveNumParam n i'.rev : ℂ) else 0) * v j.succ =
        (-Complex.I + (waveNumParam n i' : ℂ)) * v i'.rev.succ := by
      rw [Finset.sum_eq_single i'.rev]
      · simp only [↓reduceIte, waveNumParam_rev, Complex.ofReal_neg]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact (hm (Finset.mem_univ i'.rev)).elim
    rw [hL, hR, ampParam_rev, neg_neg]

/-- Intertwining relation $(\mathbf{B}^k)^* (\widehat{\mathcal{P}}\mathbf{v}) =
(-1)^k \widehat{\mathcal{P}}(\mathbf{B}^k \mathbf{v})$ for all $k \in \mathbb{N}$. -/
theorem extParityOp_matrixB_pow_mulVec (n k : ℕ) (v : Fin (n + 1) → ℂ) :
    (((matrixB n) ^ k).map star).mulVec (extParityOp n v) =
      (-1 : ℂ) ^ k • extParityOp n (((matrixB n) ^ k).mulVec v) := by
  rw [show ((matrixB n) ^ k).map star = ((matrixB n).map star) ^ k from
    Matrix.map_pow (matrixB n) (starRingEnd ℂ) k]
  induction k with
  | zero => simp
  | succ k ih =>
    have hrhs : ((matrixB n) ^ (k + 1)).mulVec v =
        (matrixB n).mulVec (((matrixB n) ^ k).mulVec v) := by rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, extParityOp_matrixB_mulVec,
      hrhs, smul_neg, ← neg_smul, ← neg_one_mul, ← pow_succ']

/-- Time-reversal intertwining relation for the polynomial propagator $\mathbf{A}(x,t)$:
$(\mathbf{A}(x,-t)\mathbf{v})^* = \widehat{\mathcal{P}}(\mathbf{A}(x,t)
(\widehat{\mathcal{P}}\mathbf{v}^*))$. -/
theorem extParityOp_matrixA_mulVec (n : ℕ) (x t : ℝ) (v : Fin (n + 1) → ℂ) :
    (fun i ↦ star ((matrixA n x (-t)).mulVec v i)) =
      extParityOp n ((matrixA n x t).mulVec (extParityOp n (fun i ↦ star (v i)))) := by
  let coeff (ξ τ : ℝ) (s m : ℕ) : ℂ :=
    ((Complex.I * (ξ : ℂ) - (τ : ℂ)) ^ s * (Complex.I * (τ : ℂ)) ^ m) /
      ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ))
  have hstar_coeff : ∀ s m : ℕ,
      star (coeff x (-t) s m) = (-1 : ℂ) ^ (s + 2 * m) * coeff x t s m := fun s m ↦ by
    have h1 : starRingEnd ℂ (Complex.I * (x : ℂ) - ((-t : ℝ) : ℂ)) =
        -(Complex.I * (x : ℂ) - (t : ℂ)) := by simp [Complex.conj_I, Complex.conj_ofReal]; ring
    have h2 : starRingEnd ℂ (Complex.I * ((-t : ℝ) : ℂ)) = Complex.I * (t : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hpow2m : (-1 : ℂ) ^ (s + 2 * m) = (-1 : ℂ) ^ s := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    dsimp only [coeff]
    rw [Complex.star_def, map_div₀, map_mul, map_pow, map_pow, h1, h2, map_mul, map_mul,
      map_pow, map_ofNat, Complex.conj_natCast, Complex.conj_natCast, hpow2m,
      neg_eq_neg_one_mul, mul_pow]; ring
  have hLHS : (fun i ↦ star ((matrixA n x (-t)).mulVec v i)) =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1), star (coeff x (-t) s m) •
        (((matrixB n) ^ (s + 2 * m)).map star).mulVec (fun j ↦ star (v j)) := by
    rw [matrixA_def]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]; ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [coeff]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  have hRHS : extParityOp n ((matrixA n x t).mulVec (extParityOp n (fun i ↦ star (v i)))) =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1), coeff x t s m • extParityOp n
        (((matrixB n) ^ (s + 2 * m)).mulVec (extParityOp n (fun i ↦ star (v i)))) := by
    rw [matrixA_def]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, extParityOp_sum,
      extParityOp_smul]; rfl
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow := extParityOp_matrixB_pow_mulVec n (s + 2 * m) (extParityOp n (fun j ↦ star (v j)))
  rw [extParityOp_involutive] at hpow; rw [hstar_coeff, hpow, smul_smul]; congr 1
  calc (-1 : ℂ) ^ (s + 2 * m) * coeff x t s m * (-1 : ℂ) ^ (s + 2 * m)
      = ((-1 : ℂ) ^ (s + 2 * m) * (-1 : ℂ) ^ (s + 2 * m)) * coeff x t s m := by ring
    _ = coeff x t s m := by rw [← mul_pow]; norm_num

/-- Main $\mathcal{PT}$-symmetry theorem: if $\mathbf{c}^* = \widehat{\mathcal{P}}\mathbf{c}$,
then the vector rational rogue wave generated by $\mathbf{c}$ is $\mathcal{PT}$-symmetric. -/
theorem vectorRationalRW_isPTSymmetric_of_extParity (n : ℕ) {c : Fin (n + 1) → ℂ}
    (hc : (fun i ↦ star (c i)) = extParityOp n c) :
    IsPTSymmetric n (vectorRationalRW n c) := by
  rw [isPTSymmetric_def]; intro j x t
  let acNeg := (matrixA n x (-t)).mulVec c; let ac := (matrixA n x t).mulVec c
  have hac : (fun i ↦ star (acNeg i)) = extParityOp n ac := by
    dsimp only [acNeg, ac]; rw [extParityOp_matrixA_mulVec, (extParityOp_conj_iff n c).mpr hc]
  have hnorm : vecNormSq acNeg = vecNormSq ac := by
    rw [← show vecNormSq (fun i ↦ star (acNeg i)) = vecNormSq acNeg by simp [vecNormSq_def],
      hac, extParityOp_vecNormSq]
  have hac0 : acNeg 0 = star (ac 0) := by
    have h0 := congr_fun hac 0; rw [extParityOp_zero] at h0; simpa using congrArg star h0
  have hac_succ : star (acNeg j.rev.succ) = -ac j.succ := by
    have hs := congr_fun hac j.rev.succ; rw [extParityOp_succ, Fin.rev_rev] at hs; exact hs
  rw [ptOp_apply, vectorRationalRW_def, vectorRationalRW_def]; dsimp only
  simp only [Complex.star_def, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, map_add, Complex.conj_natCast]
  rw [show starRingEnd ℂ (bgBackground n j.rev x (-t)) = bgBackground n j x t from
      bgBackground_pt n j x t, ampParam_rev, hnorm,
    show starRingEnd ℂ (acNeg j.rev.succ) = -ac j.succ from hac_succ,
    show starRingEnd ℂ (starRingEnd ℂ (acNeg 0)) = starRingEnd ℂ (ac 0) by
      simpa [Complex.star_def] using hac0]
  ring

/-- Equivalent $\mathcal{PT}$-symmetry theorem stated with the hypothesis
$\widehat{\mathcal{P}}\mathbf{c}^* = \mathbf{c}$. -/
theorem vectorRationalRW_isPTSymmetric_of_extParity_conj (n : ℕ) {c : Fin (n + 1) → ℂ}
    (hc : extParityOp n (fun i ↦ star (c i)) = c) :
    IsPTSymmetric n (vectorRationalRW n c) :=
  vectorRationalRW_isPTSymmetric_of_extParity n ((extParityOp_conj_iff n c).mp hc)

/-! ### 2. Generalized Eigenvector Characterization and $(n, \ell)$-Family -/

/-- Under conjugate extended parity, each generalized eigenvector satisfies
$\widehat{\mathcal{P}}\mathbf{s}_\ell^* = (-1)^\ell \mathbf{s}_\ell$. -/
theorem extParityOp_conj_genEigenvector (n : ℕ) (ell : Fin (n + 1)) :
    extParityOp n (fun i ↦ star (genEigenvector n ell i)) =
      (-1 : ℂ) ^ ell.val • genEigenvector n ell := by
  ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [extParityOp_zero, genEigenvector_zero, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : ell.val = 0 <;> simp [h0]
  · simp only [extParityOp_succ, genEigenvector_succ, Pi.smul_apply, smul_eq_mul,
      Complex.star_def, map_div₀, map_pow, map_add, Complex.conj_ofReal, Complex.conj_I,
      ampParam_rev, waveNumParam_rev, Complex.ofReal_neg, map_neg]
    have hneg : -Complex.I + -(waveNumParam n j : ℂ) = -(Complex.I + (waveNumParam n j : ℂ)) := by
      ring
    have hpow_neg : (-1 : ℂ) ^ (ell.val + 1) = -(-1 : ℂ) ^ ell.val := by rw [pow_succ']; ring
    have hsq : (-1 : ℂ) ^ ell.val * (-1 : ℂ) ^ ell.val = 1 := by rw [← mul_pow]; norm_num
    have hne : (-1 : ℂ) ^ ell.val ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hneg, neg_eq_neg_one_mul (Complex.I + (waveNumParam n j : ℂ)), mul_pow, hpow_neg,
      neg_mul, div_neg, neg_neg]
    field_simp [hne]; rw [sq, hsq, mul_one]

/-- Every real-parameterized combination $\mathbf{c} = \sum_{\ell=0}^n \varepsilon_\ell
\alpha_\ell \mathbf{s}_\ell$ satisfies $\widehat{\mathcal{P}}\mathbf{c}^* = \mathbf{c}$. -/
theorem ptCoeff_extParity (n : ℕ) (alpha : Fin (n + 1) → ℝ) :
    extParityOp n (fun i ↦ star (ptCoeff n alpha i)) = ptCoeff n alpha := by
  have hfun : (fun i ↦ star (ptCoeff n alpha i)) =
      ∑ ell : Fin (n + 1), (star (ptPhaseFactor ell.val) * (alpha ell : ℂ)) •
        (fun i ↦ star (genEigenvector n ell i)) := by
    ext i; rw [ptCoeff_def]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
  rw [hfun, extParityOp_sum]; ext i; rw [ptCoeff_def]
  simp only [Finset.sum_apply, extParityOp_smul, extParityOp_conj_genEigenvector, smul_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ell _ ↦ ?_
  rcases Nat.even_or_odd ell.val with he | ho
  · rw [ptPhaseFactor_even he, star_one, he.neg_one_pow]; ring
  · rw [ptPhaseFactor_odd ho, Complex.star_def, Complex.conj_I, ho.neg_one_pow]; ring

/-- Every vector rational rogue wave generated by `ptCoeff n alpha` is $\mathcal{PT}$-symmetric. -/
theorem ptCoeff_isPTSymmetric (n : ℕ) (alpha : Fin (n + 1) → ℝ) :
    IsPTSymmetric n (vectorRationalRW n (ptCoeff n alpha)) :=
  vectorRationalRW_isPTSymmetric_of_extParity_conj n (ptCoeff_extParity n alpha)

/-- Necessary and sufficient basis characterization of $\mathcal{PT}$-symmetry parameters:
$\widehat{\mathcal{P}}\mathbf{c}^* = \mathbf{c}$ if and only if $\mathbf{c} =
\sum_{\ell=0}^n \varepsilon_\ell \alpha_\ell \mathbf{s}_\ell$ for some $\alpha \in
\mathbb{R}^{n+1}$. -/
theorem extParity_iff_exists_ptCoeff (n : ℕ) (c : Fin (n + 1) → ℂ) :
    extParityOp n (fun i ↦ star (c i)) = c ↔
      ∃ alpha : Fin (n + 1) → ℝ, c = ptCoeff n alpha := by
  constructor
  · intro hc
    have hmem : c ∈ Submodule.span ℂ (Set.range (genEigenvector n)) := by
      rw [genEigenvector_span_eq_top]; trivial
    obtain ⟨beta, hbeta⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have hconj : extParityOp n (fun i ↦ star (c i)) =
        ∑ ell : Fin (n + 1), ((-1 : ℂ) ^ ell.val * star (beta ell)) • genEigenvector n ell := by
      have hstar : (fun i ↦ star (c i)) =
          ∑ ell : Fin (n + 1), star (beta ell) • (fun i ↦ star (genEigenvector n ell i)) := by
        rw [← hbeta]; ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Complex.star_def, map_sum, map_mul]
      rw [hstar, extParityOp_sum]; refine Finset.sum_congr rfl fun ell _ ↦ ?_
      rw [extParityOp_smul, extParityOp_conj_genEigenvector, smul_smul, mul_comm]
    have hzero : ∑ ell : Fin (n + 1),
        ((-1 : ℂ) ^ ell.val * star (beta ell) - beta ell) • genEigenvector n ell = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hconj, hc, hbeta, sub_self]
    have hcoeff := (Fintype.linearIndependent_iff.mp (genEigenvector_linearIndependent n)) _ hzero
    let alpha : Fin (n + 1) → ℝ := fun ell ↦ if Even ell.val then (beta ell).re else (beta ell).im
    refine ⟨alpha, ?_⟩
    rw [← hbeta, ptCoeff_def]; ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ell _ ↦ ?_
    have hrel := sub_eq_zero.mp (hcoeff ell)
    rcases Nat.even_or_odd ell.val with he | ho
    · rw [he.neg_one_pow, one_mul] at hrel
      have hre : ((beta ell).re : ℂ) = beta ell :=
        Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hrel)
      rw [ptPhaseFactor_even he, one_mul, show (alpha ell : ℂ) = beta ell by simp [alpha, he, hre]]
    · rw [ho.neg_one_pow, neg_one_mul] at hrel
      have hre0 : (beta ell).re = 0 := by
        have hre_eq := congrArg Complex.re hrel
        simp only [Complex.star_def, Complex.neg_re, Complex.conj_re] at hre_eq; linarith
      have him : Complex.I * ((beta ell).im : ℂ) = beta ell :=
        Complex.ext (by simp [hre0]) (by simp)
      rw [ptPhaseFactor_odd ho, show (alpha ell : ℂ) = ((beta ell).im : ℂ) by
        simp [alpha, Nat.not_even_iff_odd.mpr ho], him]
  · rintro ⟨alpha, rfl⟩; exact ptCoeff_extParity n alpha

/-- Explicit polynomial action of $\mathbf{A}(x,t)$ on the generalized eigenvector
$\mathbf{s}_\ell$: $\mathbf{A}(x,t)\mathbf{s}_\ell$ is a degree-$\ell$ polynomial linear
combination of $\{\mathbf{s}_0, \ldots, \mathbf{s}_\ell\}$. -/
theorem matrixA_mulVec_genEigenvector (n : ℕ) (ell : Fin (n + 1)) (x t : ℝ) :
    (matrixA n x t).mulVec (genEigenvector n ell) =
      ∑ k ∈ Finset.range (ell.val + 1),
        (∑ m ∈ Finset.range (k / 2 + 1),
          (((Complex.I * (x : ℂ) - (t : ℂ)) ^ (k - 2 * m) * (Complex.I * (t : ℂ)) ^ m) /
            ((2 : ℂ) ^ m * (Nat.factorial (k - 2 * m) : ℂ) * (Nat.factorial m : ℂ))) *
            (-1 : ℂ) ^ k) • genEigenvector n ⟨ell.val - k, by omega⟩ := by
  let coeff (s m : ℕ) : ℂ :=
    ((Complex.I * (x : ℂ) - (t : ℂ)) ^ s * (Complex.I * (t : ℂ)) ^ m) /
      ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ))
  have hLHS : (matrixA n x t).mulVec (genEigenvector n ell) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n / 2 + 1)).filter
          (fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 ≤ ell.val),
        (coeff p.1 p.2 * (-1 : ℂ) ^ (p.1 + 2 * p.2)) •
          genEigenvector n ⟨ell.val - (p.1 + 2 * p.2), by omega⟩ := by
    rw [matrixA_def]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1) ×ˢ Finset.range (n / 2 + 1)) (fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 ≤ ell.val)]
    have hzero : ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n / 2 + 1)).filter
        (fun p : ℕ × ℕ ↦ ¬ p.1 + 2 * p.2 ≤ ell.val),
        coeff p.1 p.2 • (((matrixB n) ^ (p.1 + 2 * p.2)).mulVec (genEigenvector n ell)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        simp only [Finset.mem_filter, not_le] at hp
        rw [matrixB_pow_mulVec_genEigenvector_of_lt n ell hp.2, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    rw [matrixB_pow_mulVec_genEigenvector_of_le n (p.1 + 2 * p.2) ell hp.2, smul_smul]
  have hRHS : (∑ k ∈ Finset.range (ell.val + 1),
      (∑ m ∈ Finset.range (k / 2 + 1), coeff (k - 2 * m) m * (-1 : ℂ) ^ k) •
        genEigenvector n ⟨ell.val - k, by omega⟩) =
      ∑ km ∈ (Finset.range (ell.val + 1)).sigma (fun k ↦ Finset.range (k / 2 + 1)),
        (coeff (km.1 - 2 * km.2) km.2 * (-1 : ℂ) ^ km.1) •
          genEigenvector n ⟨ell.val - km.1, by omega⟩ := by
    simp_rw [Finset.sum_smul]
    exact Finset.sum_sigma' (Finset.range (ell.val + 1)) (fun k ↦ Finset.range (k / 2 + 1))
      fun k m ↦ (coeff (k - 2 * m) m * (-1 : ℂ) ^ k) • genEigenvector n ⟨ell.val - k, by omega⟩
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + 2 * p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p1 _ p2 _ h; have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
    dsimp at h1 h2; exact Prod.ext (by omega) h2
  · intro km hkm; rcases km with ⟨k, m⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hkm
    have helln : ell.val ≤ n := Nat.le_of_lt_succ ell.isLt
    have hm_le_div : m ≤ k / 2 := by omega
    have hdiv_le : k / 2 ≤ n / 2 := Nat.div_le_div_right (by omega)
    refine ⟨(k - 2 * m, m), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · simp [show k - 2 * m + 2 * m = k by omega]
  · intro p _; simp [show p.1 + 2 * p.2 - 2 * p.2 = p.1 by omega]

/-- Projective invariance of the vector rational rogue wave formula under nonzero scalar
rescaling of the parameter vector $\mathbf{c}$. -/
theorem vectorRationalRW_smul (n : ℕ) {r : ℂ} (hr : r ≠ 0) (c : Fin (n + 1) → ℂ)
    (j : Fin n) (x t : ℝ) :
    vectorRationalRW n (r • c) j x t = vectorRationalRW n c j x t := by
  rw [vectorRationalRW_def, vectorRationalRW_def]; dsimp only
  rw [Matrix.mulVec_smul, show vecNormSq (r • ((matrixA n x t).mulVec c)) =
      Complex.normSq r * vecNormSq ((matrixA n x t).mulVec c) by
      simp [vecNormSq_def, Complex.normSq_mul, Finset.mul_sum]]
  have hnorm_r : (Complex.normSq r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hr).ne'
  simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.ofReal_mul]
  rw [show r * ((matrixA n x t).mulVec c j.succ) *
      (starRingEnd ℂ r * starRingEnd ℂ ((matrixA n x t).mulVec c 0)) =
      (Complex.normSq r : ℂ) * ((matrixA n x t).mulVec c j.succ *
        starRingEnd ℂ ((matrixA n x t).mulVec c 0)) by rw [← Complex.mul_conj r]; ring]
  congr 1; field_simp [hnorm_r]

/-- Reduction to the continuous-wave background (with asymptotic phase factor
$\mathrm{e}^{-2\mathrm{i}\theta_j}$) for the $\ell = 0$ member of the $\mathcal{PT}$-symmetric
family. -/
theorem vectorRationalRW_ptCoeff_zero (n : ℕ) {alpha : Fin (n + 1) → ℝ}
    (h0 : alpha ⟨0, Nat.succ_pos n⟩ ≠ 0)
    (hrest : ∀ k : Fin (n + 1), k.val ≠ 0 → alpha k = 0)
    (j : Fin n) (x t : ℝ) :
    vectorRationalRW n (ptCoeff n alpha) j x t =
      bgBackground n j x t * Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) := by
  let s0 := genEigenvector n ⟨0, Nat.succ_pos n⟩
  have hpt : ptCoeff n alpha = (alpha ⟨0, Nat.succ_pos n⟩ : ℂ) • s0 := by
    ext i; rw [ptCoeff_def]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
    · simp [s0]
    · intro k _ hk; simp [hrest k (fun h ↦ hk (Fin.ext h))]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hpt, vectorRationalRW_smul n (Complex.ofReal_ne_zero.mpr h0)]
  have hAs0 : (matrixA n x t).mulVec s0 = s0 := by
    simpa [s0] using matrixA_mulVec_genEigenvector n ⟨0, Nat.succ_pos n⟩ x t
  have hs0_succ : ∀ m : Fin n, s0 m.succ = Complex.exp (-Complex.I * (thetaParam n m : ℂ)) := by
    intro m; dsimp only [s0]
    rw [genEigenvector_succ, zero_add, pow_one, complex_I_add_waveNumParam, ampParam_def,
      Complex.ofReal_div, Complex.ofReal_one]
    have hsin : (Real.sin (thetaParam n m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_thetaParam_pos n m).ne'
    have hexp : (Complex.exp (Complex.I * (thetaParam n m : ℂ)))⁻¹ =
        Complex.exp (-Complex.I * (thetaParam n m : ℂ)) := by rw [← Complex.exp_neg, neg_mul]
    field_simp [hsin]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hs00 : s0 0 = 1 := genEigenvector_zero n ⟨0, Nat.succ_pos n⟩
  have hnorm_s0 : vecNormSq s0 = (n : ℝ) + 1 := by
    rw [vecNormSq_def, Fin.sum_univ_succ, hs00]
    have hterm : ∀ m : Fin n, Complex.normSq (s0 m.succ) = 1 := fun m ↦ by
      rw [hs0_succ m, Complex.normSq_eq_norm_sq, show -Complex.I * (thetaParam n m : ℂ) =
        ((-thetaParam n m : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp [hterm, add_comm]
  rw [vectorRationalRW_def]; dsimp only
  rw [hAs0, hs0_succ j, hs00, hnorm_s0]
  simp only [star_one, mul_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  let θ : ℂ := (thetaParam n j : ℂ)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have ha_inv : (ampParam n j : ℂ)⁻¹ = (Real.sin (thetaParam n j) : ℂ) := by
    rw [ampParam_def, Complex.ofReal_div, Complex.ofReal_one, one_div, inv_inv]
  have hsin_exp : 2 * Complex.I * (Real.sin (thetaParam n j) : ℂ) =
      Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ) := by
    have h1 : Complex.exp (Complex.I * θ) =
        Complex.cos (thetaParam n j) + Complex.sin (thetaParam n j) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have h2 : Complex.exp (-Complex.I * θ) =
        Complex.cos (thetaParam n j) - Complex.sin (thetaParam n j) * Complex.I := by
      rw [neg_mul, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]; ring
    rw [h1, h2, ← Complex.ofReal_sin]; ring
  calc bgBackground n j x t * (1 - 2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ) *
        Complex.exp (-Complex.I * θ) / ((n : ℂ) + 1))
      = bgBackground n j x t * (1 - (2 * Complex.I * (ampParam n j : ℂ)⁻¹) *
          Complex.exp (-Complex.I * θ)) := by congr 1; field_simp [hn1]
    _ = bgBackground n j x t * (1 - (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) *
          Complex.exp (-Complex.I * θ)) := by rw [ha_inv, hsin_exp]
    _ = bgBackground n j x t * Complex.exp (-2 * Complex.I * θ) := by
        rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add,
          show Complex.I * θ + -Complex.I * θ = 0 by ring, Complex.exp_zero, sub_sub_cancel]
        congr 2; ring

/-- Spatial translation invariance of the $n$-component focusing NLS system. -/
theorem isNLSSolution_translate_x {n : ℕ} {q : Fin n → ℝ → ℝ → ℂ}
    (hq : isNLSSolution n q) (x₀ : ℝ) :
    isNLSSolution n (fun j x t ↦ q j (x + x₀) t) := by
  rw [isNLSSolution_def] at hq ⊢
  rcases hq with ⟨hqt, hqx, hqxx, hpde⟩
  have hdx : ∀ j x t, HasDerivAt (fun ξ ↦ q j (ξ + x₀) t)
      (deriv (fun ζ ↦ q j ζ t) (x + x₀)) x := fun j x t ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (hqx j (x + x₀) t).hasDerivAt.scomp x ((hasDerivAt_id x).add_const x₀)
  have hdx_fun : ∀ j t, (fun ξ ↦ deriv (fun ζ ↦ q j (ζ + x₀) t) ξ) =
      fun ξ ↦ deriv (fun ζ ↦ q j ζ t) (ξ + x₀) := fun j t ↦
    funext fun ξ ↦ (hdx j ξ t).deriv
  have hdxx : ∀ j x t, HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ q j (ζ + x₀) t) ξ)
      (deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) (x + x₀)) x := fun j x t ↦ by
    rw [hdx_fun j t]
    simpa [Function.comp_def, smul_eq_mul] using
      (hqxx j (x + x₀) t).hasDerivAt.scomp x ((hasDerivAt_id x).add_const x₀)
  refine ⟨fun j x t ↦ hqt j (x + x₀) t,
    fun j x t ↦ (hdx j x t).differentiableAt,
    fun j x t ↦ (hdxx j x t).differentiableAt,
    fun j x t ↦ ?_⟩
  rw [(hdxx j x t).deriv]
  exact hpde j (x + x₀) t

/-- Spatial translation invariance of $\mathcal{PT}$-symmetry. -/
theorem isPTSymmetric_translate_x {n : ℕ} {q : Fin n → ℝ → ℝ → ℂ}
    (hq : IsPTSymmetric n q) (x₀ : ℝ) :
    IsPTSymmetric n (fun j x t ↦ q j (x + x₀) t) := fun j x t ↦ by
  simpa [ptOp_apply] using hq j (x + x₀) t

/-- Spatial translation covariance of `vectorRationalRW`: shifting $x \mapsto x + x_0$ multiplies
the $j$-th component by the unimodular phase $\mathrm{e}^{\mathrm{i} k_j x_0}$ and transforms
the parameter vector via $\mathbf{c} \mapsto \mathbf{A}(x_0, 0)\mathbf{c}$
(`v48.tex`, lines 192–194). -/
theorem vectorRationalRW_translate_x (n : ℕ) (c : Fin (n + 1) → ℂ) (x₀ : ℝ)
    (j : Fin n) (x t : ℝ) :
    vectorRationalRW n c j (x + x₀) t =
      Complex.exp (Complex.I * (waveNumParam n j : ℂ) * (x₀ : ℂ)) *
        vectorRationalRW n ((matrixA n x₀ 0).mulVec c) j x t := by
  rw [vectorRationalRW_def, vectorRationalRW_def]; dsimp only
  have hA : (matrixA n (x + x₀) t).mulVec c =
      (matrixA n x t).mulVec ((matrixA n x₀ 0).mulVec c) := by
    rw [Matrix.mulVec_mulVec, ← matrixA_add, add_zero]
  have hbg : bgBackground n j (x + x₀) t =
      Complex.exp (Complex.I * (waveNumParam n j : ℂ) * (x₀ : ℂ)) *
        bgBackground n j x t := by
    have hph : Complex.I * (cwPhase (waveNumParam n j)
          (cwFrequency (ampParam n) (waveNumParam n) j) (x + x₀) t : ℂ) =
        Complex.I * (cwPhase (waveNumParam n j)
          (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) +
        Complex.I * (waveNumParam n j : ℂ) * (x₀ : ℂ) := by
      rw [cwPhase_def, cwPhase_def]; push_cast; ring
    rw [bgBackground_def, cwBackground_def, cwBackground_def, hph, Complex.exp_add]
    ring
  rw [hA, hbg]; ring

/-- Real Taylor-shift coefficient induced on generalized eigenvector coordinate $m$ by
translating index $m + k$ under $\mathbf{A}(x_0, 0)$. -/
def ptShiftCoeff (m k : ℕ) (x₀ : ℝ) : ℝ :=
  (if Even k then (-1 : ℝ) ^ (k / 2) else (-1 : ℝ) ^ (m + k / 2)) *
    x₀ ^ k / (k.factorial : ℝ)

lemma ptShiftCoeff_def (m k : ℕ) (x₀ : ℝ) :
    ptShiftCoeff m k x₀ =
      (if Even k then (-1 : ℝ) ^ (k / 2) else (-1 : ℝ) ^ (m + k / 2)) *
        x₀ ^ k / (k.factorial : ℝ) := by
  unfold ptShiftCoeff; rfl

/-- Real coefficient vector induced on the generalized eigenvector basis by the spatial
propagator $\mathbf{A}(x_0, 0)$ acting on `ptCoeff n alpha`. -/
def ptSpatialShift (n : ℕ) (x₀ : ℝ) (alpha : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun m ↦ ∑ r : Fin (n + 1),
    if m.val ≤ r.val then ptShiftCoeff m.val (r.val - m.val) x₀ * alpha r else 0

lemma ptSpatialShift_def (n : ℕ) (x₀ : ℝ) (alpha : Fin (n + 1) → ℝ) :
    ptSpatialShift n x₀ alpha = fun m ↦ ∑ r : Fin (n + 1),
      if m.val ≤ r.val then ptShiftCoeff m.val (r.val - m.val) x₀ * alpha r else 0 := by
  unfold ptSpatialShift; rfl

/-- Exact action of the spatial propagator $\mathbf{A}(x_0, 0)$ on `ptCoeff n alpha`: it
preserves the real $\mathcal{PT}$-parameterized generalized-eigenvector expansion
(`v48.tex`, lines 192–194). -/
theorem matrixA_x_mulVec_ptCoeff (n : ℕ) (x₀ : ℝ) (alpha : Fin (n + 1) → ℝ) :
    (matrixA n x₀ 0).mulVec (ptCoeff n alpha) = ptCoeff n (ptSpatialShift n x₀ alpha) := by
  have hAs : ∀ r : Fin (n + 1), (matrixA n x₀ 0).mulVec (genEigenvector n r) =
      ∑ m : Fin (n + 1),
        (if m.val ≤ r.val then (-Complex.I * (x₀ : ℂ)) ^ (r.val - m.val) /
          ((r.val - m.val).factorial : ℂ) else 0) • genEigenvector n m := by
    intro r
    rw [matrixA_mulVec_genEigenvector n r x₀ 0]
    have hcoeff : ∀ k : ℕ,
        (∑ m ∈ Finset.range (k / 2 + 1),
          (((Complex.I * (x₀ : ℂ) - ((0 : ℝ) : ℂ)) ^ (k - 2 * m) *
              (Complex.I * ((0 : ℝ) : ℂ)) ^ m) /
            ((2 : ℂ) ^ m * ((k - 2 * m).factorial : ℂ) * (m.factorial : ℂ))) *
            (-1 : ℂ) ^ k) =
        (-Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) := by
      intro k
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          one_mul, Complex.ofReal_zero, sub_zero, neg_mul, mul_pow]
        rw [← neg_one_mul (Complex.I * (x₀ : ℂ)), mul_pow, mul_pow]; ring
      · intro m _ hm; simp [hm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
    have hfilter : (∑ m : Fin (n + 1),
        (if m.val ≤ r.val then (-Complex.I * (x₀ : ℂ)) ^ (r.val - m.val) /
          ((r.val - m.val).factorial : ℂ) else 0) • genEigenvector n m) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ r.val),
          ((-Complex.I * (x₀ : ℂ)) ^ (r.val - m.val) /
            ((r.val - m.val).factorial : ℂ)) • genEigenvector n m := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [hfilter]
    refine Finset.sum_bij (fun k _ ↦ (⟨r.val - k, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_range] at hk₁ hk₂
      have h1 := congrArg Fin.val heq; dsimp at h1; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨r.val - m.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      rw [hcoeff k, show r.val - (r.val - k) = k by omega]
  have hpt : ptCoeff n alpha =
      ∑ r : Fin (n + 1), (ptPhaseFactor r.val * (alpha r : ℂ)) • genEigenvector n r := by
    ext i; rw [ptCoeff_def]; simp [Finset.sum_apply]
  change Matrix.mulVecLin (matrixA n x₀ 0) (ptCoeff n alpha) = _
  rw [hpt, map_sum]
  simp_rw [map_smul, show ∀ r, Matrix.mulVecLin (matrixA n x₀ 0) (genEigenvector n r) =
    (matrixA n x₀ 0).mulVec (genEigenvector n r) from fun _ ↦ rfl, hAs, Finset.smul_sum]
  rw [Finset.sum_comm]
  ext i
  rw [ptCoeff_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ptSpatialShift_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hm : m.val ≤ r.val
  · simp only [hm, ↓reduceIte, Complex.ofReal_mul]
    have hrel := shiftPhaseCoeff_mul_ptPhaseFactor m.val (r.val - m.val) x₀
    rw [← ptShiftCoeff_def m.val (r.val - m.val) x₀,
      show m.val + (r.val - m.val) = r.val by omega] at hrel
    calc (ptPhaseFactor r.val * (alpha r : ℂ)) *
          (((-Complex.I * (x₀ : ℂ)) ^ (r.val - m.val) / ((r.val - m.val).factorial : ℂ)) *
            genEigenvector n m i)
        = (ptPhaseFactor r.val * (-Complex.I * (x₀ : ℂ)) ^ (r.val - m.val) /
            ((r.val - m.val).factorial : ℂ)) * (alpha r : ℂ) * genEigenvector n m i := by ring
      _ = ((ptShiftCoeff m.val (r.val - m.val) x₀ : ℂ) * ptPhaseFactor m.val) *
            (alpha r : ℂ) * genEigenvector n m i := by rw [← hrel]
      _ = ptPhaseFactor m.val * ((ptShiftCoeff m.val (r.val - m.val) x₀ : ℂ) *
            (alpha r : ℂ)) * genEigenvector n m i := by ring
  · simp [hm]

/-- Subspace of free shape parameters $(\alpha_0, \ldots, \alpha_{\ell-2}, 0, \ldots, 0)$ in
$\mathbb{R}^{n+1}$ for an $(n, \ell)$-rogue wave after normalizing $\alpha_\ell = 1$ and shifting
away $\alpha_{\ell-1}$ via spatial translation (`v48.tex`, lines 192–194, 234). -/
def ptShapeSubmodule (n ell : ℕ) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {alpha | ∀ k : Fin (n + 1), ell - 1 ≤ k.val → alpha k = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' c _ ha k hk := by simp [ha k hk]

@[simp]
lemma ptShapeSubmodule_mem_iff (n ell : ℕ) (alpha : Fin (n + 1) → ℝ) :
    alpha ∈ ptShapeSubmodule n ell ↔ ∀ k : Fin (n + 1), ell - 1 ≤ k.val → alpha k = 0 :=
  Iff.rfl

/-- Dimension $\dim_{\mathbb{R}}(\text{shape space of }(n, \ell)) = \ell - 1$ for
$1 \le \ell \le n$. -/
theorem ptShapeSubmodule_finrank {n ell : ℕ} (hell : 1 ≤ ell) (hell_n : ell ≤ n) :
    Module.finrank ℝ (ptShapeSubmodule n ell) = ell - 1 := by
  let e : ptShapeSubmodule n ell ≃ₗ[ℝ] (Fin (ell - 1) → ℝ) :=
    { toFun := fun alpha i ↦ alpha.1 ⟨i.val, by omega⟩
      invFun := fun v ↦
        ⟨fun k ↦ if hk : k.val < ell - 1 then v ⟨k.val, hk⟩ else 0,
         fun k hk ↦ by simp [show ¬k.val < ell - 1 by omega]⟩
      left_inv := fun ⟨alpha, halpha⟩ ↦ Subtype.ext (funext fun k ↦ by
        dsimp; split_ifs with hk
        · rfl
        · exact (halpha k (by omega)).symm)
      right_inv := fun v ↦ funext fun i ↦ by dsimp; simp [i.isLt]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Normalized $(n, \ell)$-rogue wave coefficient vector with leading entry $\alpha_\ell = 1$,
prescribed translation-normalized entry $\alpha_{\ell-1} = a_{\mathrm{sub}}$, and free shape
parameters `shape ∈ ptShapeSubmodule n ell`. -/
def ptNormalizedParam (n ell : ℕ) (aSub : ℝ) (shape : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ shape k + if k.val = ell - 1 then aSub else if k.val = ell then 1 else 0

lemma ptNormalizedParam_def (n ell : ℕ) (aSub : ℝ) (shape : Fin (n + 1) → ℝ) :
    ptNormalizedParam n ell aSub shape =
      fun k ↦ shape k + if k.val = ell - 1 then aSub else if k.val = ell then 1 else 0 := by
  unfold ptNormalizedParam; rfl

/-- Spatial-shift normalization theorem (`v48.tex`, lines 192–194): any $\mathcal{PT}$-symmetric
degree-$\ell$ parameter vector ($\ell \ge 1$, $\alpha_\ell \neq 0$, $\alpha_r = 0$ for
$r > \ell$) reduces via rescaling and a unique spatial translation $x \mapsto x + x_0$ to a
normalized vector `ptNormalizedParam n ell aSub shape` with any target value `aSub` (such as
$-1/2$ for $\ell = 1$ or $1/2$ for $\ell = 2$) and `shape ∈ ptShapeSubmodule n ell`. -/
theorem ptCoeff_spatial_shift_normalization {n ell : ℕ} (hell : 1 ≤ ell) (hell_n : ell ≤ n)
    {alpha : Fin (n + 1) → ℝ} (hlead : alpha ⟨ell, by omega⟩ ≠ 0)
    (htop : ∀ k : Fin (n + 1), ell < k.val → alpha k = 0) (aSub : ℝ) :
    ∃ x₀ : ℝ, ∃ shape ∈ ptShapeSubmodule n ell, ∀ (j : Fin n) (x t : ℝ),
      vectorRationalRW n (ptCoeff n alpha) j (x + x₀) t =
        Complex.exp (Complex.I * (waveNumParam n j : ℂ) * (x₀ : ℂ)) *
          vectorRationalRW n (ptCoeff n (ptNormalizedParam n ell aSub shape)) j x t := by
  let scale : ℝ := (alpha ⟨ell, by omega⟩)⁻¹
  let beta : Fin (n + 1) → ℝ := scale • alpha
  have hbeta_top : beta ⟨ell, by omega⟩ = 1 := by
    simp [beta, scale, inv_mul_cancel₀ hlead]
  have hbeta_gt : ∀ k : Fin (n + 1), ell < k.val → beta k = 0 := fun k hk ↦ by
    simp [beta, htop k hk]
  let x₀ : ℝ := (-1 : ℝ) ^ ell * (beta ⟨ell - 1, by omega⟩ - aSub)
  let shifted : Fin (n + 1) → ℝ := ptSpatialShift n x₀ beta
  let shape : Fin (n + 1) → ℝ := fun k ↦ if k.val < ell - 1 then shifted k else 0
  have hshape_mem : shape ∈ ptShapeSubmodule n ell := by
    rw [ptShapeSubmodule_mem_iff]; intro k hk; simp [shape, show ¬k.val < ell - 1 by omega]
  have hshifted_gt : ∀ k : Fin (n + 1), ell < k.val → shifted k = 0 := fun k hk ↦ by
    dsimp only [shifted]; rw [ptSpatialShift_def]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · rw [hbeta_gt r (by omega), mul_zero]
    · rfl
  have hshifted_ell : shifted ⟨ell, by omega⟩ = 1 := by
    dsimp only [shifted]; rw [ptSpatialShift_def]; dsimp only
    rw [Finset.sum_eq_single (⟨ell, by omega⟩ : Fin (n + 1))]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, ptShiftCoeff_def, Even.zero, Nat.zero_div,
        pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, hbeta_top]
    · intro r _ hr
      split_ifs with hle
      · have hlt : ell < r.val := lt_of_le_of_ne hle (fun h ↦ hr (Fin.ext h.symm))
        rw [hbeta_gt r hlt, mul_zero]
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hshifted_sub : shifted ⟨ell - 1, by omega⟩ = aSub := by
    dsimp only [shifted]; rw [ptSpatialShift_def]
    let i0 : Fin (n + 1) := ⟨ell - 1, by omega⟩
    let i1 : Fin (n + 1) := ⟨ell, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]; omega
    let term : Fin (n + 1) → ℝ := fun r ↦
      if i0.val ≤ r.val then ptShiftCoeff i0.val (r.val - i0.val) x₀ * beta r else 0
    have hsub : (∑ r : Fin (n + 1), term r) = term i0 + term i1 := by
      have hpair : ∑ r ∈ ({i0, i1} : Finset (Fin (n + 1))), term r =
          ∑ r : Fin (n + 1), term r := by
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr; push Not at hr
        dsimp only [term]; split_ifs with hle
        · have hlt : ell < r.val := by
            have hne1 : r.val ≠ ell - 1 := fun h ↦ hr.1 (Fin.ext h)
            have hne2 : r.val ≠ ell := fun h ↦ hr.2 (Fin.ext h)
            dsimp only [i0] at hle; omega
          rw [hbeta_gt r hlt, mul_zero]
        · rfl
      rw [← hpair, Finset.sum_pair hi01]
    change (∑ r : Fin (n + 1), term r) = aSub
    rw [hsub]
    dsimp only [term]
    simp only [i0, i1, le_refl, ↓reduceIte, Nat.sub_self, show ell - 1 ≤ ell by omega,
      show ell - (ell - 1) = 1 by omega]
    have hc0 : ptShiftCoeff (ell - 1) 0 x₀ = 1 := by
      simp [ptShiftCoeff_def, Even.zero]
    have hc1 : ptShiftCoeff (ell - 1) 1 x₀ = -(-1 : ℝ) ^ ell * x₀ := by
      have hodd1 : ¬Even 1 := Nat.not_even_one
      simp only [ptShiftCoeff_def, hodd1, ↓reduceIte, show (1 : ℕ) / 2 = 0 by rfl, add_zero,
        pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hpow : (-1 : ℝ) ^ (ell - 1) = -(-1 : ℝ) ^ ell := by
        have := pow_succ (-1 : ℝ) (ell - 1)
        rw [show ell - 1 + 1 = ell by omega] at this; linarith
      rw [hpow]
    rw [hc0, hc1, hbeta_top]
    have hsq : (-1 : ℝ) ^ ell * (-1 : ℝ) ^ ell = 1 := by
      rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨ell, two_mul ell⟩
    dsimp only [x₀]
    calc 1 * beta ⟨ell - 1, by omega⟩ + -(-1 : ℝ) ^ ell *
            ((-1 : ℝ) ^ ell * (beta ⟨ell - 1, by omega⟩ - aSub)) * 1
        = beta ⟨ell - 1, by omega⟩ -
            ((-1 : ℝ) ^ ell * (-1 : ℝ) ^ ell) * (beta ⟨ell - 1, by omega⟩ - aSub) := by ring
      _ = aSub := by rw [hsq]; ring
  have hshifted_eq : shifted = ptNormalizedParam n ell aSub shape := by
    ext k; rw [ptNormalizedParam_def]
    by_cases hk1 : k.val < ell - 1
    · simp [shape, hk1, show k.val ≠ ell - 1 by omega, show k.val ≠ ell by omega]
    · by_cases hk2 : k.val = ell - 1
      · have hk_eq : k = ⟨ell - 1, by omega⟩ := Fin.ext hk2
        simp [shape, hk_eq, hshifted_sub]
      · by_cases hk3 : k.val = ell
        · have hk_eq : k = ⟨ell, by omega⟩ := Fin.ext hk3
          simp [shape, hk_eq, hshifted_ell, show ¬ell < ell - 1 by omega,
            show ell ≠ ell - 1 by omega]
        · have hgt : ell < k.val := by omega
          simp [shape, hk1, hk2, hk3, hshifted_gt k hgt]
  have hpt_scale : ptCoeff n beta = (scale : ℂ) • ptCoeff n alpha := by
    ext i; rw [ptCoeff_def, ptCoeff_def]
    simp only [Pi.smul_apply, smul_eq_mul, beta, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨x₀, shape, hshape_mem, fun j x t ↦ ?_⟩
  rw [← vectorRationalRW_smul n (Complex.ofReal_ne_zero.mpr (inv_ne_zero hlead))
      (ptCoeff n alpha) j (x + x₀) t,
    ← hpt_scale, vectorRationalRW_translate_x, matrixA_x_mulVec_ptCoeff,
    show ptSpatialShift n x₀ beta = ptNormalizedParam n ell aSub shape from hshifted_eq]

/-- Total nontrivial free-parameter dimension $\sum_{\ell=1}^n \dim_{\mathbb{R}}
(\text{shape space of }(n, \ell)) = n(n - 1)/2$ across the $(n, \ell)$ hierarchy
(`v48.tex`, lines 194, 234). -/
theorem ptFamily_free_param_count (n : ℕ) :
    ∑ ell ∈ Finset.Icc 1 n, Module.finrank ℝ (ptShapeSubmodule n ell) = n * (n - 1) / 2 := by
  have hcongr : ∑ ell ∈ Finset.Icc 1 n, Module.finrank ℝ (ptShapeSubmodule n ell) =
      ∑ ell ∈ Finset.Icc 1 n, (ell - 1) :=
    Finset.sum_congr rfl fun ell hell ↦ by
      rw [Finset.mem_Icc] at hell; exact ptShapeSubmodule_finrank hell.1 hell.2
  rw [hcongr, sum_Icc_sub_one n]

end

end

end Papers.arxiv_2012_15538
