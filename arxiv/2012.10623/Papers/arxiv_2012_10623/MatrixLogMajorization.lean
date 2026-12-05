module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.LogMajorization
public import Papers.arxiv_2012_10623.MatrixBures

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Gel'fand--Naimark Log-Majorization and Spectral Alignment Extremality

This module establishes concavity of the spectral profiles `cor1ConcaveProfile` and
`paperCor1ConcaveProfile`, proves both the upper and lower Gel'fand--Naimark log-majorization
bounds for positive definite real matrices (via compound matrices and Lidskii's multiplicative
inequality), and deduces spectral alignment extremality of `gaussianEntropicClosedForm` and
`paperGaussianEntropicClosedForm` for Qijun Tong and Kei Kobayashi, *Entropy-regularized optimal
transport on multivariate normal and $q$-normal distributions* (`arXiv:2012.10623`), under
standard Lean axioms.

## Main declarations

- `hasDerivAt_cor1ConcaveProfile`, `strictConcaveOn_cor1ConcaveProfile`,
  `concaveOn_cor1ConcaveProfile`, `strictConcaveOn_paperCor1ConcaveProfile`,
  `concaveOn_paperCor1ConcaveProfile`: derivatives and strict concavity on `Set.univ` of both
  spectral profiles for `0 ≤ lam`.
- `gelfandNaimark_log_majorization_upper`, `posDef_mul_posDef_mul`,
  `lidskii_multiplicative_le`, `gelfandNaimark_log_majorization_lower`,
  `gelfandNaimark_log_majorization`: two-sided Gel'fand--Naimark log-majorization for positive
  definite matrices.
- `gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile`,
  `weaklySupermajorizedBy_cor1ConcaveProfile`,
  `weaklySupermajorizedBy_paperCor1ConcaveProfile`,
  `gaussianEntropicClosedForm_min_of_aligned`, `gaussianEntropicClosedForm_max_of_antialigned`,
  `gaussianEntropicClosedForm_aligned_bounds`,
  `paperGaussianEntropicClosedForm_aligned_bounds`: spectral decomposition, weak
  supermajorization of transformed log-eigenvalues, and simultaneous-diagonalization minimizers
  and maximizers of the Gaussian entropic optimal transport closed form.

## Source correspondence

- `paper_eng.tex`, Section 3, Corollary 3.3.2 and proof (L512--583):
  `concaveOn_cor1ConcaveProfile`, `concaveOn_paperCor1ConcaveProfile`,
  `gelfandNaimark_log_majorization_upper`, `gelfandNaimark_log_majorization_lower`,
  `weaklySupermajorizedBy_cor1ConcaveProfile`, `gaussianEntropicClosedForm_min_of_aligned`,
  `gaussianEntropicClosedForm_max_of_antialigned`, `gaussianEntropicClosedForm_aligned_bounds`.

## Formalization notes

See `README.md#formalization-notes` for the coefficient `-λ / 2` vs `-2 λ` in the proof
display of Corollary 3.3.2 (concavity and weak supermajorization hold for both
`cor1ConcaveProfile` and `paperCor1ConcaveProfile`).
-/

public section

noncomputable section

open Matrix Real Set
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Strict Concavity of `cor1ConcaveProfile` and `paperCor1ConcaveProfile` -/

section ConcaveProfiles

private lemma sqrt_exp_add_sq_pos (lam x : ℝ) : 0 < Real.sqrt (Real.exp x + lam ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (Real.exp_pos x) (sq_nonneg lam))

private lemma sqrt_exp_add_sq_sub_pos {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 < Real.sqrt (Real.exp x + lam ^ 2) - lam := by
  have hlt : lam < Real.sqrt (Real.exp x + lam ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hlam]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam) (lt_add_of_pos_left _ (Real.exp_pos x))
  linarith

private lemma exp_div_sqrt_sub_eq_add {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    Real.exp x / (Real.sqrt (Real.exp x + lam ^ 2) - lam) =
      Real.sqrt (Real.exp x + lam ^ 2) + lam := by
  rw [div_eq_iff (sqrt_exp_add_sq_sub_pos hlam x).ne']
  have hsq : Real.sqrt (Real.exp x + lam ^ 2) ^ 2 = Real.exp x + lam ^ 2 :=
    Real.sq_sqrt (by positivity)
  linarith [show (Real.sqrt (Real.exp x + lam ^ 2) + lam) *
      (Real.sqrt (Real.exp x + lam ^ 2) - lam) =
      Real.sqrt (Real.exp x + lam ^ 2) ^ 2 - lam ^ 2 by ring]

private lemma hasDerivAt_sqrt_exp_add_sq (lam x : ℝ) :
    HasDerivAt (fun t ↦ Real.sqrt (Real.exp t + lam ^ 2))
      (Real.exp x / (2 * Real.sqrt (Real.exp x + lam ^ 2))) x := by
  have hrad : HasDerivAt (fun t ↦ Real.exp t + lam ^ 2) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).add_const (lam ^ 2)
  exact hrad.sqrt (by positivity)

private lemma hasDerivAt_log_sqrt_exp_sub {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (Real.sqrt (Real.exp t + lam ^ 2) - lam))
      ((Real.sqrt (Real.exp x + lam ^ 2) + lam) / (2 * Real.sqrt (Real.exp x + lam ^ 2))) x := by
  have hsub : HasDerivAt (fun t ↦ Real.sqrt (Real.exp t + lam ^ 2) - lam)
      (Real.exp x / (2 * Real.sqrt (Real.exp x + lam ^ 2))) x := by
    simpa using (hasDerivAt_sqrt_exp_add_sq lam x).sub_const lam
  have hlog := hsub.log (sqrt_exp_add_sq_sub_pos hlam x).ne'
  refine hlog.congr_deriv ?_
  have hs : Real.sqrt (Real.exp x + lam ^ 2) ≠ 0 := (sqrt_exp_add_sq_pos lam x).ne'
  rw [div_div, mul_comm (2 * _), ← div_div, exp_div_sqrt_sub_eq_add hlam x]

/-- Exact derivative `(cor1ConcaveProfile lam)'(x) = -(√(e^x + λ²) + λ)` for `0 ≤ lam`. -/
theorem hasDerivAt_cor1ConcaveProfile {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasDerivAt (cor1ConcaveProfile lam)
      (-(Real.sqrt (Real.exp x + lam ^ 2) + lam)) x := by
  rw [show cor1ConcaveProfile lam = fun t ↦
      -2 * Real.sqrt (Real.exp t + lam ^ 2) -
        2 * lam * Real.log (Real.sqrt (Real.exp t + lam ^ 2) - lam) from
    funext (cor1ConcaveProfile_def lam)]
  have h1 := (hasDerivAt_sqrt_exp_add_sq lam x).const_mul (-2)
  have h2 := (hasDerivAt_log_sqrt_exp_sub hlam x).const_mul (2 * lam)
  refine (h1.sub h2).congr_deriv ?_
  set s := Real.sqrt (Real.exp x + lam ^ 2)
  have hs : s ≠ 0 := (sqrt_exp_add_sq_pos lam x).ne'
  have hsq : s ^ 2 = Real.exp x + lam ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hs]
  linarith

/-- Strict concavity of `cor1ConcaveProfile lam` on `Set.univ` for `0 ≤ lam`. -/
theorem strictConcaveOn_cor1ConcaveProfile {lam : ℝ} (hlam : 0 ≤ lam) :
    StrictConcaveOn ℝ Set.univ (cor1ConcaveProfile lam) := by
  have hdiff : Differentiable ℝ (cor1ConcaveProfile lam) :=
    fun x ↦ (hasDerivAt_cor1ConcaveProfile hlam x).differentiableAt
  refine StrictAnti.strictConcaveOn_univ_of_deriv hdiff.continuous fun x y hxy ↦ ?_
  rw [(hasDerivAt_cor1ConcaveProfile hlam x).deriv,
    (hasDerivAt_cor1ConcaveProfile hlam y).deriv, neg_lt_neg_iff, add_lt_add_iff_right]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.exp_lt_exp.mpr hxy])

/-- Concavity of `cor1ConcaveProfile lam` on `Set.univ` for `0 ≤ lam`. -/
theorem concaveOn_cor1ConcaveProfile {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ Set.univ (cor1ConcaveProfile lam) :=
  (strictConcaveOn_cor1ConcaveProfile hlam).concaveOn

private lemma strictMono_exp_div_sqrt (lam : ℝ) :
    StrictMono (fun x : ℝ ↦ Real.exp x / (2 * Real.sqrt (Real.exp x + lam ^ 2))) := by
  intro x y hxy
  dsimp only
  have hu : 0 < Real.exp x := Real.exp_pos x
  have hv : 0 < Real.exp y := Real.exp_pos y
  have huv : 0 < Real.exp y - Real.exp x := sub_pos.mpr (Real.exp_lt_exp.mpr hxy)
  have hdx : 0 < 2 * Real.sqrt (Real.exp x + lam ^ 2) := by positivity
  have hdy : 0 < 2 * Real.sqrt (Real.exp y + lam ^ 2) := by positivity
  rw [div_lt_div_iff₀ hdx hdy]
  have hsq_lt : (Real.exp x * (2 * Real.sqrt (Real.exp y + lam ^ 2))) ^ 2 <
      (Real.exp y * (2 * Real.sqrt (Real.exp x + lam ^ 2))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hid : (Real.exp y) ^ 2 * (2 ^ 2 * (Real.exp x + lam ^ 2)) -
        (Real.exp x) ^ 2 * (2 ^ 2 * (Real.exp y + lam ^ 2)) =
        4 * (Real.exp x * Real.exp y * (Real.exp y - Real.exp x)) +
          4 * ((Real.exp y - Real.exp x) * (Real.exp y + Real.exp x) * lam ^ 2) := by ring
    have h1 : 0 < Real.exp x * Real.exp y * (Real.exp y - Real.exp x) := by positivity
    have h2 : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp y + Real.exp x) * lam ^ 2 := by
      positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- Strict concavity of `paperCor1ConcaveProfile lam` on `Set.univ` for `0 ≤ lam`. -/
theorem strictConcaveOn_paperCor1ConcaveProfile {lam : ℝ} (hlam : 0 ≤ lam) :
    StrictConcaveOn ℝ Set.univ (paperCor1ConcaveProfile lam) := by
  have hlin : paperCor1ConcaveProfile lam = fun x ↦
      (1 / 4 : ℝ) * cor1ConcaveProfile lam x -
        (3 / 2 : ℝ) * Real.sqrt (Real.exp x + lam ^ 2) := by
    ext x
    rw [paperCor1ConcaveProfile_def, cor1ConcaveProfile_def]
    ring
  have hd : ∀ x : ℝ, HasDerivAt (paperCor1ConcaveProfile lam)
      ((1 / 4 : ℝ) * (-(Real.sqrt (Real.exp x + lam ^ 2) + lam)) -
        (3 / 2 : ℝ) * (Real.exp x / (2 * Real.sqrt (Real.exp x + lam ^ 2)))) x := fun x ↦ by
    rw [hlin]
    exact ((hasDerivAt_cor1ConcaveProfile hlam x).const_mul (1 / 4 : ℝ)).sub
      ((hasDerivAt_sqrt_exp_add_sq lam x).const_mul (3 / 2 : ℝ))
  have hdiff : Differentiable ℝ (paperCor1ConcaveProfile lam) := fun x ↦ (hd x).differentiableAt
  refine StrictAnti.strictConcaveOn_univ_of_deriv hdiff.continuous fun x y hxy ↦ ?_
  rw [(hd x).deriv, (hd y).deriv]
  have hlt1 : -(Real.sqrt (Real.exp y + lam ^ 2) + lam) <
      -(Real.sqrt (Real.exp x + lam ^ 2) + lam) := by
    rw [neg_lt_neg_iff, add_lt_add_iff_right]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.exp_lt_exp.mpr hxy])
  have hlt2 := strictMono_exp_div_sqrt lam hxy
  linarith

/-- Concavity of `paperCor1ConcaveProfile lam` on `Set.univ` for `0 ≤ lam`. -/
theorem concaveOn_paperCor1ConcaveProfile {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ Set.univ (paperCor1ConcaveProfile lam) :=
  (strictConcaveOn_paperCor1ConcaveProfile hlam).concaveOn

end ConcaveProfiles

/-! ### 2. Gel'fand--Naimark Log-Majorization via Compound Matrices and Lidskii's Inequality -/

section GelfandNaimark

/-- Descending eigenvalue tuple `Fin n → ℝ` of a Hermitian `n × n` matrix. -/
private def eigFin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

private lemma eigFin_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    Antitone (eigFin hM) := fun _ _ hij ↦
  hM.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)

private lemma eigFin_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    0 < eigFin hM.isHermitian i := by
  dsimp [eigFin]
  rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hM.eigenvalues_pos _

private lemma prod_eigFin_eq_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (∏ i : Fin n, eigFin hM i) = M.det := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  symm
  rw [hM.det_eq_prod_eigenvalues, ← Equiv.prod_comp e, ← Equiv.prod_comp c]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, hM.eigenvalues_apply_equivOfCardEq]
  rfl

private lemma sum_eigFin_eq_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (∑ i : Fin n, eigFin hM i) = M.trace := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  symm
  rw [hM.trace_eq_sum_eigenvalues, ← Equiv.sum_comp e, ← Equiv.sum_comp c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, hM.eigenvalues_apply_equivOfCardEq]
  rfl

private lemma eigFin_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    eigFin hM.inv.isHermitian i = (eigFin hM.isHermitian i.rev)⁻¹ := by
  dsimp [eigFin]
  rw [hM.eigenvalues₀_inv]
  exact congrArg Inv.inv (congrArg hM.isHermitian.eigenvalues₀ (Fin.ext (by simp)))

private lemma eigFin_cfc_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    eigFin (posDef_cfc_sqrt hA).isHermitian i = Real.sqrt (eigFin hA.isHermitian i) := by
  have h1 : buresInnerMatrix 0 A 1 = CFC.sqrt A := by
    rw [buresInnerMatrix_def, zero_pow two_ne_zero, zero_smul, add_zero, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have h2 : CFC.sqrt A * (1 : Matrix (Fin n) (Fin n) ℝ) * CFC.sqrt A = A := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hb := eigenvalues₀_buresInnerMatrix 0 hA PosDef.one
    (posDef_buresInnerMatrix 0 hA PosDef.one).isHermitian
    (posDef_sqrt_mul_mul_sqrt hA PosDef.one).isHermitian
    (Fin.cast (Fintype.card_fin n).symm i)
  have hcongr1 := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
    (posDef_cfc_sqrt hA).isHermitian (posDef_buresInnerMatrix 0 hA PosDef.one).isHermitian
    (congrArg Matrix.charpoly h1.symm)
  have hcongr2 := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
    (posDef_sqrt_mul_mul_sqrt hA PosDef.one).isHermitian hA.isHermitian
    (congrArg Matrix.charpoly h2)
  dsimp [eigFin]
  rw [congrFun hcongr1 _, hb, congrFun hcongr2 _, zero_pow two_ne_zero, add_zero]

private lemma det_sqrt_mul_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A * B * CFC.sqrt A).det = A.det * B.det := by
  calc (CFC.sqrt A * B * CFC.sqrt A).det
      = ((CFC.sqrt A * CFC.sqrt A) * B).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
          ring
    _ = A.det * B.det := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.det_mul]

private lemma prefixSum_eq_sum_castLE {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    TauCeti.prefixSum k x = ∑ r : Fin k, x (Fin.castLE hk r) := by
  rw [TauCeti.prefixSum_def]
  have hmap := Finset.sum_map Finset.univ (Fin.castLEEmb hk) x
  simp only [Fin.castLEEmb_apply] at hmap
  rw [← hmap]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩

private lemma majorizedBy_cast_iff {m n : ℕ} (h : m = n) {x y : Fin m → ℝ} :
    TauCeti.MajorizedBy (fun i : Fin n ↦ x (Fin.cast h.symm i))
      (fun i : Fin n ↦ y (Fin.cast h.symm i)) ↔ TauCeti.MajorizedBy x y := by
  subst h; rfl

private lemma fin_rev_cast {m n : ℕ} (h : m = n) (i : Fin n) :
    (Fin.cast h.symm i).rev = Fin.cast h.symm i.rev := by
  subst h; rfl

/-- **Upper Gel'fand--Naimark log-majorization** on `Matrix (Fin n) (Fin n) ℝ`: for positive
definite `A, B`, the log-eigenvalues of `A^{1/2} B A^{1/2}` are majorized by
`i ↦ log(λ_i^\downarrow(A) λ_i^\downarrow(B))`. -/
theorem gelfandNaimark_log_majorization_upper {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hProd : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian) :
    TauCeti.MajorizedBy
      (fun i ↦ Real.log (hProd.eigenvalues₀ i))
      (fun i ↦ Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i)) := by
  have hProd_eq : hProd = (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian := Subsingleton.elim _ _
  subst hProd_eq
  rw [← majorizedBy_cast_iff (Fintype.card_fin n)]
  set α : Fin n → ℝ := eigFin hA.isHermitian
  set β : Fin n → ℝ := eigFin hB.isHermitian
  set ν : Fin n → ℝ := eigFin (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian
  change TauCeti.MajorizedBy (fun i ↦ Real.log (ν i)) (fun i ↦ Real.log (α i * β i))
  have hα_eq : α = eigFin hA.isHermitian := rfl
  have hβ_eq : β = eigFin hB.isHermitian := rfl
  have hν_eq : ν = eigFin (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian := rfl
  have hα_pos : ∀ i, 0 < α i := eigFin_pos hA
  have hβ_pos : ∀ i, 0 < β i := eigFin_pos hB
  have hν_pos : ∀ i, 0 < ν i := eigFin_pos (posDef_sqrt_mul_mul_sqrt hA hB)
  have hα_anti : Antitone α := eigFin_antitone hA.isHermitian
  have hβ_anti : Antitone β := eigFin_antitone hB.isHermitian
  have hν_anti : Antitone ν := eigFin_antitone (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian
  have hu_anti : Antitone (fun i ↦ Real.log (ν i)) :=
    fun i j hij ↦ Real.log_le_log (hν_pos j) (hν_anti hij)
  have hv_anti : Antitone (fun i ↦ Real.log (α i * β i)) := fun i j hij ↦
    Real.log_le_log (mul_pos (hα_pos j) (hβ_pos j))
      (mul_le_mul (hα_anti hij) (hβ_anti hij) (hβ_pos j).le (hα_pos i).le)
  have hsum : (∑ i : Fin n, Real.log (ν i)) = ∑ i : Fin n, Real.log (α i * β i) := by
    rw [← Real.log_prod (fun i _ ↦ (hν_pos i).ne'),
      ← Real.log_prod (fun i _ ↦ (mul_pos (hα_pos i) (hβ_pos i)).ne'),
      Finset.prod_mul_distrib]
    congr 1
    calc (∏ i : Fin n, ν i)
        = (CFC.sqrt A * B * CFC.sqrt A).det := by rw [hν_eq, prod_eigFin_eq_det]
      _ = A.det * B.det := det_sqrt_mul_mul_sqrt hA
      _ = (∏ i : Fin n, α i) * (∏ i : Fin n, β i) := by
            rw [hα_eq, hβ_eq, prod_eigFin_eq_det hA.isHermitian,
              prod_eigFin_eq_det hB.isHermitian]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_iff.mpr fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone hu_anti, TauCeti.decSort_eq_self_of_antitone hv_anti,
    ← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (fun i ↦ Real.log (α i * β i))]
  set m := min k n
  have hm : m ≤ n := min_le_right k n
  rw [prefixSum_eq_sum_castLE hm, prefixSum_eq_sum_castLE hm,
    ← Real.log_prod (fun r _ ↦ (hν_pos _).ne'),
    ← Real.log_prod (fun r _ ↦ (mul_pos (hα_pos _) (hβ_pos _)).ne')]
  refine Real.log_le_log (Finset.prod_pos fun r _ ↦ hν_pos _) ?_
  classical
  have hnorm_prod := (posDef_sqrt_mul_mul_sqrt hA hB).posSemidef.l2_opNorm_compoundMatrix hm
  have hnorm_B := hB.posSemidef.l2_opNorm_compoundMatrix hm
  have hnorm_sA := (posDef_cfc_sqrt hA).posSemidef.l2_opNorm_compoundMatrix hm
  have heq_ν : (∏ r : Fin m, ν (Fin.castLE hm r)) =
      ‖Matrix.compoundMatrix m (CFC.sqrt A * B * CFC.sqrt A)‖ := by
    rw [hnorm_prod]
    exact Finset.prod_congr rfl fun r _ ↦ congrArg _ (Fin.ext rfl)
  have heq_B : (∏ r : Fin m, β (Fin.castLE hm r)) = ‖Matrix.compoundMatrix m B‖ := by
    rw [hnorm_B]
    exact Finset.prod_congr rfl fun r _ ↦ congrArg _ (Fin.ext rfl)
  have heq_sA : (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r))) =
      ‖Matrix.compoundMatrix m (CFC.sqrt A)‖ := by
    rw [hnorm_sA]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hα_eq, ← eigFin_cfc_sqrt hA (Fin.castLE hm r)]
    exact congrArg _ (Fin.ext rfl)
  have hsubmul : ‖Matrix.compoundMatrix m (CFC.sqrt A * B * CFC.sqrt A)‖ ≤
      ‖Matrix.compoundMatrix m (CFC.sqrt A)‖ * ‖Matrix.compoundMatrix m B‖ *
        ‖Matrix.compoundMatrix m (CFC.sqrt A)‖ := by
    rw [Matrix.compoundMatrix_mul, Matrix.compoundMatrix_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hprod_id : (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r))) *
      (∏ r : Fin m, β (Fin.castLE hm r)) *
        (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r))) =
      ∏ r : Fin m, (α (Fin.castLE hm r) * β (Fin.castLE hm r)) := by
    calc (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r))) *
          (∏ r : Fin m, β (Fin.castLE hm r)) *
            (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r)))
        = ((∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r))) *
            (∏ r : Fin m, Real.sqrt (α (Fin.castLE hm r)))) *
              (∏ r : Fin m, β (Fin.castLE hm r)) := by ring
      _ = (∏ r : Fin m, α (Fin.castLE hm r)) * (∏ r : Fin m, β (Fin.castLE hm r)) := by
            rw [← Finset.prod_mul_distrib]
            exact congrArg (· * _)
              (Finset.prod_congr rfl fun r _ ↦ Real.mul_self_sqrt (hα_pos _).le)
      _ = ∏ r : Fin m, (α (Fin.castLE hm r) * β (Fin.castLE hm r)) :=
            Finset.prod_mul_distrib.symm
  rw [heq_ν, ← hprod_id, heq_sA, heq_B]
  exact hsubmul

/-- Positivity of isometric compression `Uᵀ * M * U` when `M.PosDef` and `Uᵀ * U = 1`. -/
private lemma posDef_transpose_mul_mul_of_isometry {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * M * U).PosDef := by
  refine hM.conjTranspose_mul_mul_same fun u v huv ↦ ?_
  have h1 : (Uᵀ * U) *ᵥ u = (Uᵀ * U) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  simpa [hU] using h1

/-- Descending Cauchy--Poincaré interlacing bounds for `Uᵀ * M * U` (`Uᵀ * U = 1`). -/
private lemma eigFin_interlaces_step {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsHermitian) {U : Matrix (Fin (m + 1)) (Fin m) ℝ} (hU : Uᵀ * U = 1) (j : Fin m) :
    eigFin hM j.succ ≤ eigFin (isHermitian_conjTranspose_mul_mul U hM) j ∧
      eigFin (isHermitian_conjTranspose_mul_mul U hM) j ≤ eigFin hM j.castSucc := by
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hM
    (show Uᴴ * U = 1 by simpa [conjTranspose_eq_transpose_of_trivial] using hU)
  set idx : Fin (Fintype.card (Fin m)) := (Fin.cast (Fintype.card_fin m).symm j).rev
  have hlo := hinter.le_eigenvaluesInc idx
  have hhi := hinter.eigenvaluesInc_le idx
  simp only [IsHermitian.eigenvaluesInc_def] at hlo hhi
  dsimp only [eigFin]
  refine ⟨?_, ?_⟩
  · refine (le_of_eq (congrArg hM.eigenvalues₀ (Fin.ext ?_))).trans
      (hlo.trans (le_of_eq (congrArg (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
        (Fin.ext ?_))))
    · simp only [idx, Fin.val_rev, Fin.val_cast, Fin.val_castLE, Fin.val_succ, Fintype.card_fin]
      have := j.isLt; omega
    · simp [idx]
  · refine (le_of_eq (congrArg (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
        (Fin.ext ?_))).trans
      (hhi.trans (le_of_eq (congrArg hM.eigenvalues₀ (Fin.ext ?_))))
    · simp [idx]
    · simp only [idx, Fin.val_rev, Fin.val_cast, Fin.val_castSucc, Fintype.card_fin]
      have := j.isLt; omega

/-- Existence of an isometric eigenbasis compression realizing any order-embedded subtuple of
descending eigenvalues. -/
private lemma exists_isometry_compression_eigFin {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (f : Fin r ↪o Fin n) :
    ∃ (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1),
      ∀ j : Fin r, eigFin (posDef_transpose_mul_mul_of_isometry hM hU).isHermitian j =
        eigFin hM.isHermitian (f j) := by
  have hTM := isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let w := hTM.eigenvectorBasis finrank_euclideanSpace
  let c : Fin n → Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm
  set U : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun p j ↦ (w (c (f j))).ofLp p
  have hinner : ∀ i j : Fin r,
      (∑ p : Fin n, (w (c (f i))).ofLp p * (w (c (f j))).ofLp p) = if i = j then 1 else 0 := by
    intro i j
    have horth := orthonormal_iff_ite.mp w.orthonormal (c (f i)) (c (f j))
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    have hcomm : (∑ p : Fin n, (w (c (f i))).ofLp p * (w (c (f j))).ofLp p) =
        ∑ p : Fin n, (w (c (f j))).ofLp p * (w (c (f i))).ofLp p :=
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hcomm, horth]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : c (f i) ≠ c (f j) := fun h ↦ hij (f.injective ((Fin.cast_injective _) h))
      simp [hij, hne]
  have hUU : Uᵀ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hinner i j,
      Matrix.one_apply]
  have hUMU : Uᵀ * M * U = Matrix.diagonal (fun j : Fin r ↦ eigFin hM.isHermitian (f j)) := by
    have hMU : ∀ p : Fin n, ∀ j : Fin r,
        (M * U) p j = eigFin hM.isHermitian (f j) * (w (c (f j))).ofLp p := fun p j ↦ by
      have heig := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp p)
        (hTM.apply_eigenvectorBasis finrank_euclideanSpace (c (f j)))
      have hlhs : (M * U) p j = ((toEuclideanLin M) (w (c (f j)))).ofLp p := by
        simp only [U, toLpLin_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [hlhs, heig]
      rfl
    ext i j
    calc (Uᵀ * M * U) i j = (Uᵀ * (M * U)) i j := by rw [Matrix.mul_assoc]
      _ = ∑ p : Fin n, (w (c (f i))).ofLp p *
            (eigFin hM.isHermitian (f j) * (w (c (f j))).ofLp p) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, hMU]
      _ = eigFin hM.isHermitian (f j) *
            ∑ p : Fin n, (w (c (f i))).ofLp p * (w (c (f j))).ofLp p := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = Matrix.diagonal (fun k : Fin r ↦ eigFin hM.isHermitian (f k)) i j := by
            rw [hinner i j]
            by_cases hij : i = j <;> simp [hij]
  refine ⟨U, hUU, fun j ↦ ?_⟩
  have hD_herm : (Matrix.diagonal (fun k : Fin r ↦ eigFin hM.isHermitian (f k))).IsHermitian :=
    isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
    (posDef_transpose_mul_mul_of_isometry hM hUU).isHermitian hD_herm
    (congrArg Matrix.charpoly hUMU)
  dsimp [eigFin]
  rw [hcongr]
  have hmono_rev : Monotone (fun k : Fin r ↦ eigFin hM.isHermitian (f k.rev)) :=
    fun a b hab ↦ eigFin_antitone hM.isHermitian (f.monotone (Fin.rev_le_rev.mpr hab))
  have hD_rev :
      (Matrix.diagonal (fun k : Fin r ↦ eigFin hM.isHermitian (f k.rev))).IsHermitian :=
    isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hchar : (Matrix.diagonal (fun k : Fin r ↦ eigFin hM.isHermitian (f k))).charpoly =
      (Matrix.diagonal (fun k : Fin r ↦ eigFin hM.isHermitian (f k.rev))).charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp Fin.revPerm _).symm
  rw [IsHermitian.eigenvalues₀_eq_of_charpoly_eq hD_herm hD_rev hchar,
    ← IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
    IsHermitian.eigenvaluesInc_diagonal hmono_rev]
  exact congrArg (fun k ↦ eigFin hM.isHermitian (f k)) (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
    have := j.isLt; omega))

/-- Polar-isometry factorization of `R * U` for `hR : R.PosDef` and `Uᵀ * U = 1`. -/
private lemma polar_isometry_of_posDef_mul {n r : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    ∃ (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ),
      S.PosDef ∧ Vᵀ * V = 1 ∧ S * S = Uᵀ * (R * R) * U ∧
        ∀ P : Matrix (Fin n) (Fin n) ℝ, Uᵀ * (R * P * R) * U = S * (Vᵀ * P * V) * S := by
  have hRR : (R * R).PosDef := by
    have h1 := hR.isUnit.posDef_star_left_conjugate_iff.mpr (PosDef.one (n := Fin n) (R := ℝ))
    rwa [Matrix.mul_one, star_eq_conjTranspose, hR.isHermitian.eq] at h1
  have hG : (Uᵀ * (R * R) * U).PosDef := posDef_transpose_mul_mul_of_isometry hRR hU
  set S : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (Uᵀ * (R * R) * U)
  have hS : S.PosDef := posDef_cfc_sqrt hG
  have hSS : S * S = Uᵀ * (R * R) * U := CFC.sqrt_mul_sqrt_self _ hG.posSemidef.nonneg
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hS_symm : Sᵀ = S := isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := isHermitian_iff_isSymm.mp hS.inv.isHermitian
  have hR_symm : Rᵀ = R := isHermitian_iff_isSymm.mp hR.isHermitian
  set V : Matrix (Fin n) (Fin r) ℝ := R * U * S⁻¹
  have hVV : Vᵀ * V = 1 := by
    calc Vᵀ * V = (S⁻¹ * Uᵀ * R) * (R * U * S⁻¹) := by
            simp only [V, Matrix.transpose_mul, hSinv_symm, hR_symm, Matrix.mul_assoc]
      _ = S⁻¹ * (Uᵀ * (R * R) * U) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
  have hVS : V * S = R * U := by
    dsimp [V]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one]
  refine ⟨S, V, hS, hVV, hSS, fun P ↦ ?_⟩
  have hSVT : S * Vᵀ = Uᵀ * R := by
    have htr := congrArg Matrix.transpose hVS
    simpa [Matrix.transpose_mul, hS_symm, hR_symm] using htr
  calc Uᵀ * (R * P * R) * U = (Uᵀ * R) * P * (R * U) := by simp only [Matrix.mul_assoc]
    _ = (S * Vᵀ) * P * (V * S) := by rw [← hSVT, ← hVS]
    _ = S * (Vᵀ * P * V) * S := by simp only [Matrix.mul_assoc]

/-- Complement-reversal product identity used in the `0, last ∈ range I` case of Lidskii's
multiplicative inequality. -/
private lemma prod_inv_rev_compl_eq_div {m k : ℕ} (I : Fin k ↪o Fin (m + 1))
    {g : Fin (m + 1) → ℝ} (hg : ∀ i, 0 < g i) :
    let S : Finset (Fin (m + 1)) := Finset.univ.map I.toEmbedding
    let T_rev : Finset (Fin (m + 1)) := Sᶜ.map ⟨Fin.rev, Fin.rev_injective⟩
    ∀ (k' : ℕ) (hcard : T_rev.card = k'),
      (∏ s : Fin k', (g (T_rev.orderEmbOfFin hcard s).rev)⁻¹) =
        (∏ r : Fin k, g (I r)) / (∏ i : Fin (m + 1), g i) := by
  intro S T_rev k' hcard
  set J := T_rev.orderEmbOfFin hcard
  have hJ_map : Finset.univ.map J.toEmbedding = T_rev := by
    ext x
    simp [J]
  have hprod_J : (∏ s : Fin k', (g (J s).rev)⁻¹) = ∏ y ∈ Sᶜ, (g y)⁻¹ := by
    have h1 :=
      (Finset.prod_map Finset.univ J.toEmbedding (fun x : Fin (m + 1) ↦ (g x.rev)⁻¹)).symm
    rw [hJ_map] at h1
    simp only [RelEmbedding.coe_toEmbedding] at h1
    rw [h1, Finset.prod_map]
    exact Finset.prod_congr rfl fun y _ ↦ by simp
  rw [hprod_J, Finset.prod_inv_distrib]
  have hcompl := Finset.prod_mul_prod_compl S g
  have hS_prod : (∏ y ∈ S, g y) = ∏ r : Fin k, g (I r) :=
    Finset.prod_map Finset.univ I.toEmbedding g
  rw [hS_prod] at hcompl
  have htot_pos : 0 < ∏ i : Fin (m + 1), g i := Finset.prod_pos fun i _ ↦ hg i
  have hSc_pos : 0 < ∏ y ∈ Sᶜ, g y := Finset.prod_pos fun y _ ↦ hg y
  rw [eq_div_iff htot_pos.ne', inv_mul_eq_iff_eq_mul₀ hSc_pos.ne', mul_comm, hcompl]

private theorem lidskii_multiplicative_le_aux :
    ∀ (n : ℕ) {P R : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (_ : R.PosDef)
      (hRPR : (R * P * R).PosDef) (hR2 : (R * R).PosDef) {k : ℕ} (hk : k ≤ n)
      (I : Fin k ↪o Fin n),
      (∏ r : Fin k, eigFin hRPR.isHermitian (I r)) ≤
        (∏ r : Fin k, eigFin hP.isHermitian (Fin.castLE hk r)) *
          (∏ r : Fin k, eigFin hR2.isHermitian (I r))
  | 0, _, _, _, _, _, _, k, hk, _ => by
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      simp
  | m + 1, P, R, hP, hR, hRPR, hR2, k, hk, I => by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · have hbij : Function.Bijective I :=
          (Fintype.bijective_iff_injective_and_card I).mpr ⟨I.injective, rfl⟩
        let eI : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective I hbij
        have h1 : (∏ r : Fin (m + 1), eigFin hRPR.isHermitian (I r)) = (R * P * R).det :=
          (Equiv.prod_comp eI (eigFin hRPR.isHermitian)).trans (prod_eigFin_eq_det _)
        have h2 : (∏ r : Fin (m + 1), eigFin hP.isHermitian (Fin.castLE le_rfl r)) = P.det := by
          simpa using prod_eigFin_eq_det hP.isHermitian
        have h3 : (∏ r : Fin (m + 1), eigFin hR2.isHermitian (I r)) = (R * R).det :=
          (Equiv.prod_comp eI (eigFin hR2.isHermitian)).trans (prod_eigFin_eq_det _)
        rw [h1, h2, h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
        exact le_of_eq (by ring)
      have hk_m : k ≤ m := Nat.lt_succ_iff.mp hk_lt
      -- Helper solving Case 1 (`I ⟨k - 1, _⟩ < m`) for arbitrary `(P₀, R₀)` at dimension `m + 1`.
      have hcase1 : ∀ {P₀ R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
          (hP₀ : P₀.PosDef) (hR₀ : R₀.PosDef) (hRPR₀ : (R₀ * P₀ * R₀).PosDef)
          (hR2₀ : (R₀ * R₀).PosDef) {q : ℕ} (hq_pos : 0 < q) (hq_m : q ≤ m)
          (hq : q ≤ m + 1) (J : Fin q ↪o Fin (m + 1))
          (hlast : (J ⟨q - 1, Nat.sub_lt hq_pos zero_lt_one⟩).val < m),
          (∏ r : Fin q, eigFin hRPR₀.isHermitian (J r)) ≤
            (∏ r : Fin q, eigFin hP₀.isHermitian (Fin.castLE hq r)) *
              (∏ r : Fin q, eigFin hR2₀.isHermitian (J r)) := by
        intro P₀ R₀ hP₀ hR₀ hRPR₀ hR2₀ q hq_pos hq_m hq J hlast
        have hJ_lt : ∀ r : Fin q, (J r).val < m := fun r ↦
          lt_of_le_of_lt (J.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt r.isLt)))
            hlast
        let J' : Fin q ↪o Fin m :=
          OrderEmbedding.ofStrictMono (fun r ↦ ⟨(J r).val, hJ_lt r⟩) fun a b hab ↦
            Fin.lt_def.mpr (J.strictMono hab)
        have hJ_eq : ∀ r : Fin q, J r = (J' r).castSucc := fun r ↦ Fin.ext rfl
        obtain ⟨U, hU, heigU⟩ := exists_isometry_compression_eigFin hRPR₀ Fin.castSuccOrderEmb
        simp only [Fin.castSuccOrderEmb_apply] at heigU
        obtain ⟨S, V, hS, hV, hSS, hpull⟩ := polar_isometry_of_posDef_mul hR₀ hU
        set P' := Vᵀ * P₀ * V
        have hP' : P'.PosDef := posDef_transpose_mul_mul_of_isometry hP₀ hV
        have hSP'S : (S * P' * S).PosDef := by
          rw [← hpull P₀]; exact posDef_transpose_mul_mul_of_isometry hRPR₀ hU
        have hS2 : (S * S).PosDef := by
          rw [hSS]; exact posDef_transpose_mul_mul_of_isometry hR2₀ hU
        have hih := lidskii_multiplicative_le_aux m hP' hS hSP'S hS2 hq_m J'
        have hlhs : (∏ r : Fin q, eigFin hRPR₀.isHermitian (J r)) =
            ∏ r : Fin q, eigFin hSP'S.isHermitian (J' r) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [hJ_eq r, ← heigU (J' r)]
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            (posDef_transpose_mul_mul_of_isometry hRPR₀ hU).isHermitian hSP'S.isHermitian
            (congrArg Matrix.charpoly (hpull P₀))
          exact congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin m).symm i)) hcongr) _
        have hrhs1 : (∏ r : Fin q, eigFin hP'.isHermitian (Fin.castLE hq_m r)) ≤
            ∏ r : Fin q, eigFin hP₀.isHermitian (Fin.castLE hq r) := by
          refine Finset.prod_le_prod₀ (fun r _ ↦ (eigFin_pos hP' _).le) fun r _ ↦ ?_
          have hint := (eigFin_interlaces_step hP₀.isHermitian hV (Fin.castLE hq_m r)).2
          exact hint.trans_eq (congrArg (eigFin hP₀.isHermitian) (Fin.ext rfl))
        have hrhs2 : (∏ r : Fin q, eigFin hS2.isHermitian (J' r)) ≤
            ∏ r : Fin q, eigFin hR2₀.isHermitian (J r) := by
          refine Finset.prod_le_prod₀ (fun r _ ↦ (eigFin_pos hS2 _).le) fun r _ ↦ ?_
          rw [hJ_eq r]
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            hS2.isHermitian (posDef_transpose_mul_mul_of_isometry hR2₀ hU).isHermitian
            (congrArg Matrix.charpoly hSS)
          have heq_eig : eigFin hS2.isHermitian (J' r) =
              eigFin (isHermitian_conjTranspose_mul_mul U hR2₀.isHermitian) (J' r) :=
            congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin m).symm i)) hcongr) _
          rw [heq_eig]
          exact (eigFin_interlaces_step hR2₀.isHermitian hU (J' r)).2
        rw [hlhs]
        exact hih.trans (mul_le_mul hrhs1 hrhs2
          (Finset.prod_nonneg fun r _ ↦ (eigFin_pos hS2 _).le)
          (Finset.prod_nonneg fun r _ ↦ (eigFin_pos hP₀ _).le))
      by_cases hlast : (I ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩).val < m
      · exact hcase1 hP hR hRPR hR2 hk_pos hk_m hk I hlast
      by_cases hzero : 0 < (I ⟨0, hk_pos⟩).val
      · -- Case 2: `0 ∉ range I`, so `I` factors through `Fin.succ`.
        have hI_pos : ∀ r : Fin k, 0 < (I r).val := fun r ↦
          lt_of_lt_of_le hzero (I.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
        let I' : Fin k ↪o Fin m :=
          OrderEmbedding.ofStrictMono
            (fun r ↦ ⟨(I r).val - 1, by have := (I r).isLt; have := hI_pos r; omega⟩)
            fun a b hab ↦ by
              have hlt : (I a).val < (I b).val := I.strictMono hab
              have ha0 := hI_pos a
              exact Fin.lt_def.mpr (by dsimp; omega)
        have hI_eq : ∀ r : Fin k, I r = (I' r).succ := fun r ↦
          Fin.ext (by
            change (I r).val = ((I r).val - 1) + 1
            have := hI_pos r; omega)
        obtain ⟨U, hU, heigU⟩ := exists_isometry_compression_eigFin hR2 (Fin.succOrderEmb m)
        change ∀ j : Fin m, _ = eigFin hR2.isHermitian j.succ at heigU
        obtain ⟨S, V, hS, hV, hSS, hpull⟩ := polar_isometry_of_posDef_mul hR hU
        set P' := Vᵀ * P * V
        have hP' : P'.PosDef := posDef_transpose_mul_mul_of_isometry hP hV
        have hSP'S : (S * P' * S).PosDef := by
          rw [← hpull P]; exact posDef_transpose_mul_mul_of_isometry hRPR hU
        have hS2 : (S * S).PosDef := by
          rw [hSS]; exact posDef_transpose_mul_mul_of_isometry hR2 hU
        have hih := lidskii_multiplicative_le_aux m hP' hS hSP'S hS2 hk_m I'
        have hlhs : (∏ r : Fin k, eigFin hRPR.isHermitian (I r)) ≤
            ∏ r : Fin k, eigFin hSP'S.isHermitian (I' r) := by
          refine Finset.prod_le_prod₀ (fun r _ ↦ (eigFin_pos hRPR _).le) fun r _ ↦ ?_
          rw [hI_eq r]
          have hint := (eigFin_interlaces_step hRPR.isHermitian hU (I' r)).1
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            (isHermitian_conjTranspose_mul_mul U hRPR.isHermitian) hSP'S.isHermitian
            (congrArg Matrix.charpoly (hpull P))
          have heq_eig : eigFin (isHermitian_conjTranspose_mul_mul U hRPR.isHermitian) (I' r) =
              eigFin hSP'S.isHermitian (I' r) :=
            congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin m).symm i)) hcongr) _
          exact hint.trans_eq heq_eig
        have hrhs1 : (∏ r : Fin k, eigFin hP'.isHermitian (Fin.castLE hk_m r)) ≤
            ∏ r : Fin k, eigFin hP.isHermitian (Fin.castLE hk r) := by
          refine Finset.prod_le_prod₀ (fun r _ ↦ (eigFin_pos hP' _).le) fun r _ ↦ ?_
          exact ((eigFin_interlaces_step hP.isHermitian hV (Fin.castLE hk_m r)).2).trans_eq
            (congrArg (eigFin hP.isHermitian) (Fin.ext rfl))
        have hrhs2 : (∏ r : Fin k, eigFin hS2.isHermitian (I' r)) =
            ∏ r : Fin k, eigFin hR2.isHermitian (I r) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [hI_eq r, ← heigU (I' r)]
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            hS2.isHermitian (posDef_transpose_mul_mul_of_isometry hR2 hU).isHermitian
            (congrArg Matrix.charpoly hSS)
          exact congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin m).symm i)) hcongr) _
        exact hlhs.trans (hih.trans (hrhs2 ▸ mul_le_mul_of_nonneg_right hrhs1
          (Finset.prod_nonneg fun r _ ↦ (eigFin_pos hS2 _).le)))
      · -- Case 3: `I ⟨0, _⟩ = 0` and `I ⟨k - 1, _⟩ = m`; pass to `(P⁻¹, R⁻¹)` on reversed compl.
        have hI0 : I ⟨0, hk_pos⟩ = 0 := Fin.ext (Nat.eq_zero_of_not_pos hzero)
        set k' := m + 1 - k
        have hk'_pos : 0 < k' := by omega
        have hk'_m : k' ≤ m := by omega
        have hk' : k' ≤ m + 1 := by omega
        set S : Finset (Fin (m + 1)) := Finset.univ.map I.toEmbedding
        set T_rev : Finset (Fin (m + 1)) := Sᶜ.map ⟨Fin.rev, Fin.rev_injective⟩
        have hcard : T_rev.card = k' := by
          rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, Finset.card_map,
            Finset.card_fin]
        set J : Fin k' ↪o Fin (m + 1) := T_rev.orderEmbOfFin hcard
        have hJ_last : (J ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩).val < m := by
          have hmem : J ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩ ∈ T_rev :=
            Finset.orderEmbOfFin_mem T_rev hcard _
          by_contra hge
          have heq_last : J ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩ = Fin.last m :=
            Fin.ext (by
              have := (J ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩).isLt
              dsimp [Fin.last]; omega)
          rw [heq_last] at hmem
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hy_eq⟩
          have hy0 : y = 0 := Fin.rev_injective (by simpa using hy_eq)
          rw [hy0, Finset.mem_compl, Finset.mem_map] at hy
          exact hy ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hI0⟩
        have hRPR_inv_eq : R⁻¹ * P⁻¹ * R⁻¹ = (R * P * R)⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
        have hR2_inv_eq : R⁻¹ * R⁻¹ = (R * R)⁻¹ := (Matrix.mul_inv_rev R R).symm
        have hRPR_inv : (R⁻¹ * P⁻¹ * R⁻¹).PosDef := hRPR_inv_eq.symm ▸ hRPR.inv
        have hR2_inv : (R⁻¹ * R⁻¹).PosDef := hR2_inv_eq.symm ▸ hR2.inv
        have hinv_ineq := hcase1 hP.inv hR.inv hRPR_inv hR2_inv hk'_pos hk'_m hk' J hJ_last
        -- Rewrite LHS and RHS second factor via `prod_inv_rev_compl_eq_div`.
        have hlhs_inv : (∏ s : Fin k', eigFin hRPR_inv.isHermitian (J s)) =
            (∏ r : Fin k, eigFin hRPR.isHermitian (I r)) / (R * P * R).det := by
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            hRPR_inv.isHermitian hRPR.inv.isHermitian (congrArg Matrix.charpoly hRPR_inv_eq)
          have h1 : (∏ s : Fin k', eigFin hRPR_inv.isHermitian (J s)) =
              ∏ s : Fin k', (eigFin hRPR.isHermitian (J s).rev)⁻¹ := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [← eigFin_inv hRPR (J s)]
            exact congrFun
              (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin (m + 1)).symm i)) hcongr) _
          rw [h1, prod_inv_rev_compl_eq_div I (eigFin_pos hRPR) k' hcard,
            prod_eigFin_eq_det hRPR.isHermitian]
        have hrhs2_inv : (∏ s : Fin k', eigFin hR2_inv.isHermitian (J s)) =
            (∏ r : Fin k, eigFin hR2.isHermitian (I r)) / (R * R).det := by
          have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
            hR2_inv.isHermitian hR2.inv.isHermitian (congrArg Matrix.charpoly hR2_inv_eq)
          have h1 : (∏ s : Fin k', eigFin hR2_inv.isHermitian (J s)) =
              ∏ s : Fin k', (eigFin hR2.isHermitian (J s).rev)⁻¹ := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [← eigFin_inv hR2 (J s)]
            exact congrFun
              (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin (m + 1)).symm i)) hcongr) _
          rw [h1, prod_inv_rev_compl_eq_div I (eigFin_pos hR2) k' hcard,
            prod_eigFin_eq_det hR2.isHermitian]
        -- Rewrite RHS first factor via `prod_inv_rev_compl_eq_div` on `Fin.castLEOrderEmb hk`.
        have hrhs1_inv : (∏ s : Fin k', eigFin hP.inv.isHermitian (Fin.castLE hk' s)) =
            (∏ r : Fin k, eigFin hP.isHermitian (Fin.castLE hk r)) / P.det := by
          set S₀ : Finset (Fin (m + 1)) := Finset.univ.map (Fin.castLEOrderEmb hk).toEmbedding
          set T₀_rev : Finset (Fin (m + 1)) := S₀ᶜ.map ⟨Fin.rev, Fin.rev_injective⟩
          have hcard₀ : T₀_rev.card = k' := by
            rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, Finset.card_map,
              Finset.card_fin]
          have hJ₀_eq : Fin.castLEOrderEmb hk' = T₀_rev.orderEmbOfFin hcard₀ := by
            refine Finset.orderEmbOfFin_unique' hcard₀ fun s ↦ ?_
            rw [Finset.mem_map]
            refine ⟨(Fin.castLE hk' s).rev, ?_, by simp⟩
            rw [Finset.mem_compl, Finset.mem_map]
            rintro ⟨r, _, hr⟩
            have hval := congrArg Fin.val hr
            simp only [Fin.castLEOrderEmb_apply, RelEmbedding.coe_toEmbedding, Fin.val_castLE,
              Fin.val_rev] at hval
            have := r.isLt; have := s.isLt; omega
          have h1 : (∏ s : Fin k', eigFin hP.inv.isHermitian (Fin.castLE hk' s)) =
              ∏ s : Fin k',
                (eigFin hP.isHermitian (T₀_rev.orderEmbOfFin hcard₀ s).rev)⁻¹ := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [eigFin_inv hP, ← hJ₀_eq]; rfl
          rw [h1,
            prod_inv_rev_compl_eq_div (Fin.castLEOrderEmb hk) (eigFin_pos hP) k' hcard₀,
            prod_eigFin_eq_det hP.isHermitian]
          rfl
        rw [hlhs_inv, hrhs1_inv, hrhs2_inv, div_mul_div_comm] at hinv_ineq
        have hdet_eq : (R * P * R).det = P.det * (R * R).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
        rw [← hdet_eq] at hinv_ineq
        exact (div_le_div_iff_of_pos_right hRPR.det_pos).mp hinv_ineq

/-- Congruence `R * P * R` of positive definite `P` by positive definite `R` is positive
definite. -/
theorem posDef_mul_posDef_mul {ι : Type*} [Fintype ι] {P R : Matrix ι ι ℝ}
    (hP : P.PosDef) (hR : R.PosDef) : (R * P * R).PosDef := by
  classical
  have h1 := hR.isUnit.posDef_star_left_conjugate_iff.mpr hP
  rwa [star_eq_conjTranspose, hR.isHermitian.eq] at h1

/-- The square `R * R` of a positive definite real matrix is positive definite. -/
theorem posDef_mul_self {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (R * R).PosDef := by
  classical
  have h1 := hR.isUnit.posDef_star_left_conjugate_iff.mpr (PosDef.one (n := ι) (R := ℝ))
  rwa [Matrix.mul_one, star_eq_conjTranspose, hR.isHermitian.eq] at h1

/-- **Lidskii--Wielandt multiplicative inequality**: for positive definite `n × n` real matrices
`P, R`, any `k ≤ n`, and any order embedding `I : Fin k ↪o Fin n`,
`∏_{r < k} λ_{I(r)}^\downarrow(R P R) ≤ (∏_{r < k} λ_r^\downarrow(P)) *
  (∏_{r < k} λ_{I(r)}^\downarrow(R^2))`. -/
theorem lidskii_multiplicative_le (n : ℕ) {P R : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hR : R.PosDef) {k : ℕ} (hk : k ≤ n) (I : Fin k ↪o Fin n)
    (hRPR : (R * P * R).IsHermitian := (posDef_mul_posDef_mul hP hR).isHermitian)
    (hR2 : (R * R).IsHermitian := (posDef_mul_self hR).isHermitian) :
    (∏ r : Fin k, hRPR.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I r))) ≤
      (∏ r : Fin k,
          hP.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk r))) *
        (∏ r : Fin k,
          hR2.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I r))) := by
  have h1 : hRPR = (posDef_mul_posDef_mul hP hR).isHermitian := Subsingleton.elim _ _
  have h2 : hR2 = (posDef_mul_self hR).isHermitian := Subsingleton.elim _ _
  subst h1; subst h2
  exact lidskii_multiplicative_le_aux n hP hR (posDef_mul_posDef_mul hP hR)
    (posDef_mul_self hR) hk I

/-- **Lower Gel'fand--Naimark log-majorization** on `Matrix (Fin n) (Fin n) ℝ`: for positive
definite `A, B`, the anti-aligned log-product tuple
`i ↦ log(λ_i^\downarrow(A) λ_{n - 1 - i}^\downarrow(B))` is majorized by the log-eigenvalues of
`A^{1/2} B A^{1/2}`. -/
theorem gelfandNaimark_log_majorization_lower {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hProd : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian) :
    TauCeti.MajorizedBy
      (fun i ↦ Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev))
      (fun i ↦ Real.log (hProd.eigenvalues₀ i)) := by
  have hProd_eq : hProd = (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian := Subsingleton.elim _ _
  subst hProd_eq
  rw [← majorizedBy_cast_iff (Fintype.card_fin n)]
  simp_rw [fin_rev_cast (Fintype.card_fin n)]
  set α : Fin n → ℝ := eigFin hA.isHermitian
  set β : Fin n → ℝ := eigFin hB.isHermitian
  set ν : Fin n → ℝ := eigFin (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian
  change TauCeti.MajorizedBy (fun i ↦ Real.log (α i * β i.rev)) (fun i ↦ Real.log (ν i))
  have hα_eq : α = eigFin hA.isHermitian := rfl
  have hβ_eq : β = eigFin hB.isHermitian := rfl
  have hν_eq : ν = eigFin (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian := rfl
  have hα_pos : ∀ i, 0 < α i := eigFin_pos hA
  have hβ_pos : ∀ i, 0 < β i := eigFin_pos hB
  have hν_pos : ∀ i, 0 < ν i := eigFin_pos (posDef_sqrt_mul_mul_sqrt hA hB)
  have hν_anti : Antitone ν := eigFin_antitone (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian
  have hy_anti : Antitone (fun i ↦ Real.log (ν i)) :=
    fun i j hij ↦ Real.log_le_log (hν_pos j) (hν_anti hij)
  have hsum : (∑ i : Fin n, Real.log (α i * β i.rev)) = ∑ i : Fin n, Real.log (ν i) := by
    have h1 : (∑ i : Fin n, Real.log (α i * β i.rev)) =
        (∑ i : Fin n, Real.log (α i)) + ∑ i : Fin n, Real.log (β i) := by
      simp_rw [Real.log_mul (hα_pos _).ne' (hβ_pos _).ne', Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp Fin.revPerm (fun j ↦ Real.log (β j))
    rw [h1, ← Real.log_prod (fun i _ ↦ (hα_pos i).ne'),
      ← Real.log_prod (fun i _ ↦ (hβ_pos i).ne'),
      ← Real.log_mul (Finset.prod_pos fun i _ ↦ hα_pos i).ne'
        (Finset.prod_pos fun i _ ↦ hβ_pos i).ne',
      ← Real.log_prod (fun i _ ↦ (hν_pos i).ne'),
      hα_eq, hβ_eq, hν_eq,
      prod_eigFin_eq_det hA.isHermitian, prod_eigFin_eq_det hB.isHermitian,
      prod_eigFin_eq_det (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian,
      det_sqrt_mul_mul_sqrt hA]
  set P := CFC.sqrt B * A * CFC.sqrt B
  set R := (CFC.sqrt B)⁻¹
  have hP : P.PosDef := posDef_sqrt_mul_mul_sqrt hB hA
  have hR : R.PosDef := (posDef_cfc_sqrt hB).inv
  have hB_det : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt hB).isUnit
  have hRPR_eq : R * P * R = A := by
    calc R * (CFC.sqrt B * A * CFC.sqrt B) * R
        = (R * CFC.sqrt B) * A * (CFC.sqrt B * R) := by simp only [Matrix.mul_assoc]
      _ = A := by
            dsimp [R]
            rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.mul_nonsing_inv _ hB_det,
              Matrix.one_mul, Matrix.mul_one]
  have hR2_eq : R * R = B⁻¹ := by
    dsimp [R]
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hP_eig : eigFin hP.isHermitian = ν := by
    ext i; dsimp [eigFin, ν, P]
    have hcomm := Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_comm hB.posSemidef hA.posSemidef
    exact congrFun hcomm _
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_iff.mpr fun k ↦ ?_, hsum⟩
  set x : Fin n → ℝ := fun i ↦ Real.log (α i * β i.rev)
  rw [TauCeti.decSort_eq_self_of_antitone hy_anti, ← TauCeti.prefixSum_min k,
    ← TauCeti.prefixSum_min k (fun i ↦ Real.log (ν i))]
  set m := min k n
  have hm : m ≤ n := min_le_right k n
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc x
  set S : Finset (Fin n) := (Finset.univ.map (Fin.castLEEmb hm)).map σ.toEmbedding
  have hScard : S.card = m := by simp [S]
  have hdec_sum : TauCeti.prefixSum m (TauCeti.decSort x) = ∑ i ∈ S, x i := by
    rw [prefixSum_eq_sum_castLE hm, Finset.sum_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
  set I : Fin m ↪o Fin n := S.orderEmbOfFin hScard
  have hI_sum : (∑ i ∈ S, x i) = ∑ r : Fin m, x (I r) := by
    have hmap : Finset.univ.map I.toEmbedding = S := by
      ext z; simp [I]
    rw [← hmap, Finset.sum_map]; rfl
  rw [hdec_sum, hI_sum, prefixSum_eq_sum_castLE hm]
  dsimp only [x]
  rw [← Real.log_prod (fun r _ ↦ (mul_pos (hα_pos _) (hβ_pos _)).ne'),
    ← Real.log_prod (fun r _ ↦ (hν_pos _).ne')]
  refine Real.log_le_log (Finset.prod_pos fun r _ ↦ mul_pos (hα_pos _) (hβ_pos _)) ?_
  have hlid :=
    lidskii_multiplicative_le_aux n hP hR (hRPR_eq.symm ▸ hA) (hR2_eq.symm ▸ hB.inv) hm I
  have heqA : (∏ r : Fin m, eigFin (hRPR_eq.symm ▸ hA : (R * P * R).PosDef).isHermitian (I r)) =
      ∏ r : Fin m, α (I r) := by
    have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
      (hRPR_eq.symm ▸ hA : (R * P * R).PosDef).isHermitian hA.isHermitian
      (congrArg Matrix.charpoly hRPR_eq)
    exact Finset.prod_congr rfl fun r _ ↦
      congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin n).symm i)) hcongr) _
  have heqP : (∏ r : Fin m, eigFin hP.isHermitian (Fin.castLE hm r)) =
      ∏ r : Fin m, ν (Fin.castLE hm r) := by rw [hP_eig]
  have heqB : (∏ r : Fin m, eigFin (hR2_eq.symm ▸ hB.inv : (R * R).PosDef).isHermitian (I r)) =
      ∏ r : Fin m, (β (I r).rev)⁻¹ := by
    have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
      (hR2_eq.symm ▸ hB.inv : (R * R).PosDef).isHermitian hB.inv.isHermitian
      (congrArg Matrix.charpoly hR2_eq)
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h1 : eigFin (hR2_eq.symm ▸ hB.inv : (R * R).PosDef).isHermitian (I r) =
        eigFin hB.inv.isHermitian (I r) :=
      congrFun (congrArg (fun f i ↦ f (Fin.cast (Fintype.card_fin n).symm i)) hcongr) _
    rw [h1, eigFin_inv hB (I r), hβ_eq]
  rw [heqA, heqP, heqB, Finset.prod_inv_distrib] at hlid
  have hB_prod_pos : 0 < ∏ r : Fin m, β (I r).rev := Finset.prod_pos fun r _ ↦ hβ_pos _
  rw [Finset.prod_mul_distrib, ← le_mul_inv_iff₀ hB_prod_pos]
  exact hlid

/-- Combined two-sided **Gel'fand--Naimark log-majorization** for positive definite
`A, B : Matrix (Fin n) (Fin n) ℝ`. -/
theorem gelfandNaimark_log_majorization {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hProd : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian) :
    TauCeti.MajorizedBy
        (fun i ↦ Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev))
        (fun i ↦ Real.log (hProd.eigenvalues₀ i)) ∧
      TauCeti.MajorizedBy
        (fun i ↦ Real.log (hProd.eigenvalues₀ i))
        (fun i ↦ Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i)) :=
  ⟨gelfandNaimark_log_majorization_lower hA hB hProd,
    gelfandNaimark_log_majorization_upper hA hB hProd⟩

end GelfandNaimark

/-! ### 3. Spectral Alignment Extremality for Gaussian Entropic Optimal Transport -/

section AlignmentExtremality

/-- Spectral representation of `gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂` via
`cor1ConcaveProfile lam` evaluated at the log-eigenvalues of `S₁^{1/2} S₂ S₁^{1/2}`. -/
theorem gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian) :
    gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ =
      (∑ i : Fin (Fintype.card ι), cor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i))) +
        (‖μ₁ - μ₂‖ ^ 2 + S₁.trace + S₂.trace -
          2 * lam * (Fintype.card ι : ℝ) * Real.log (2 * lam) -
          4 * lam * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) -
          2 * lam * (Fintype.card ι : ℝ)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hν_pos : ∀ i : Fin (Fintype.card ι), 0 < hProd.eigenvalues₀ i := fun i ↦ by
    rw [← hProd.eigenvalues_apply_equivOfCardEq]
    exact (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos (e i)
  have hfac_pos : ∀ i : Fin (Fintype.card ι),
      0 < Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) - lam := fun i ↦ by
    have hlt : lam < Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hlam]
      exact Real.sqrt_lt_sqrt (sq_nonneg lam) (lt_add_of_pos_left _ (hν_pos i))
    linarith
  rw [gaussianEntropicClosedForm_def]
  dsimp only
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_buresInnerMatrix_eq_sum_eigenvalues₀ lam hS₁ hS₂ hProd,
    det_symCrossCovOpt_eq_prod_eigenvalues₀ lam hS₁ hS₂ hProd,
    Real.log_prod (fun i _ ↦ (hfac_pos i).ne')]
  have hsum_eq : (∑ i : Fin (Fintype.card ι),
      cor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i))) =
      -2 * (∑ i : Fin (Fintype.card ι), Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2)) -
        2 * lam * ∑ i : Fin (Fintype.card ι),
          Real.log (Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) - lam) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cor1ConcaveProfile_def, Real.exp_log (hν_pos i)]
  rw [hsum_eq]
  ring

/-- Weak supermajorization chain for `cor1ConcaveProfile lam` across anti-aligned, general, and
aligned eigenvalues (`0 ≤ lam`). -/
theorem weaklySupermajorizedBy_cor1ConcaveProfile {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hProd : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian) :
    TauCeti.WeaklySupermajorizedBy
        (fun i ↦ cor1ConcaveProfile lam
          (Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev)))
        (fun i ↦ cor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i))) ∧
      TauCeti.WeaklySupermajorizedBy
        (fun i ↦ cor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i)))
        (fun i ↦ cor1ConcaveProfile lam
          (Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i))) :=
  ⟨(gelfandNaimark_log_majorization_lower hA hB hProd).weaklySupermajorizedBy_comp_concaveOn
      (concaveOn_cor1ConcaveProfile hlam) (fun _ ↦ Set.mem_univ _),
    (gelfandNaimark_log_majorization_upper hA hB hProd).weaklySupermajorizedBy_comp_concaveOn
      (concaveOn_cor1ConcaveProfile hlam) (fun _ ↦ Set.mem_univ _)⟩

/-- Weak supermajorization chain for `paperCor1ConcaveProfile lam` across anti-aligned, general,
and aligned eigenvalues (`0 ≤ lam`). -/
theorem weaklySupermajorizedBy_paperCor1ConcaveProfile {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hProd : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hA hB).isHermitian) :
    TauCeti.WeaklySupermajorizedBy
        (fun i ↦ paperCor1ConcaveProfile lam
          (Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev)))
        (fun i ↦ paperCor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i))) ∧
      TauCeti.WeaklySupermajorizedBy
        (fun i ↦ paperCor1ConcaveProfile lam (Real.log (hProd.eigenvalues₀ i)))
        (fun i ↦ paperCor1ConcaveProfile lam
          (Real.log (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i))) :=
  ⟨(gelfandNaimark_log_majorization_lower hA hB hProd).weaklySupermajorizedBy_comp_concaveOn
      (concaveOn_paperCor1ConcaveProfile hlam) (fun _ ↦ Set.mem_univ _),
    (gelfandNaimark_log_majorization_upper hA hB hProd).weaklySupermajorizedBy_comp_concaveOn
      (concaveOn_paperCor1ConcaveProfile hlam) (fun _ ↦ Set.mem_univ _)⟩

private lemma posDef_orthogonal_conj_diagonal {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Γᵀ * Matrix.diagonal d * Γ).PosDef := by
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have hU : IsUnit Γ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have h1 := congrArg Matrix.det hΓΓ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hstar : star Γ = Γᵀ := rfl
  rw [← hstar]
  exact hU.posDef_star_left_conjugate_iff.mpr (posDef_diagonal_iff.mpr hd)

private lemma cfc_sqrt_orthogonal_conj_diagonal {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    CFC.sqrt (Γᵀ * Matrix.diagonal d * Γ) =
      Γᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Γ := by
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  set W := Γᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Γ
  have hW_psd : W.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal fun i : Fin n ↦ Real.sqrt_nonneg (d i)).conjTranspose_mul_mul_same Γ
  have hW_sq : W * W = Γᵀ * Matrix.diagonal d * Γ := by
    have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = Matrix.diagonal d := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hd i).le]
      · simp [hij]
    calc W * W = Γᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * (Γ * Γᵀ) *
            Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Γ := by simp only [W, Matrix.mul_assoc]
      _ = Γᵀ * Matrix.diagonal d * Γ := by rw [hΓΓ, Matrix.mul_one, hdiag]
  exact CFC.sqrt_unique hW_sq hW_psd.nonneg

private lemma sqrt_mul_aligned_mul_sqrt {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d₁ f : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) :
    let S₁ := Γᵀ * Matrix.diagonal d₁ * Γ
    CFC.sqrt S₁ * (Γᵀ * Matrix.diagonal f * Γ) * CFC.sqrt S₁ =
      Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * f i) * Γ := by
  intro S₁
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * Matrix.diagonal f *
      Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) =
      Matrix.diagonal (fun i ↦ d₁ i * f i) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [mul_diagonal, diagonal_apply_eq]
      calc Real.sqrt (d₁ i) * f i * Real.sqrt (d₁ i)
          = (Real.sqrt (d₁ i) * Real.sqrt (d₁ i)) * f i := by ring
        _ = d₁ i * f i := by rw [Real.mul_self_sqrt (hd₁ i).le]
    · simp [hij]
  calc CFC.sqrt S₁ * (Γᵀ * Matrix.diagonal f * Γ) * CFC.sqrt S₁
      = (Γᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * Γ) *
          (Γᵀ * Matrix.diagonal f * Γ) *
          (Γᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * Γ) := by
          rw [cfc_sqrt_orthogonal_conj_diagonal hΓ hd₁]
    _ = Γᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i)) * (Γ * Γᵀ) * Matrix.diagonal f *
          (Γ * Γᵀ) * Matrix.diagonal (fun i ↦ Real.sqrt (d₁ i))) * Γ := by
          simp only [Matrix.mul_assoc]
    _ = Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * f i) * Γ := by
          rw [hΓΓ, Matrix.mul_one, Matrix.mul_one, hdiag]

private lemma eigFin_orthogonal_conj_diagonal_of_antitone {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {f : Fin n → ℝ}
    (hf_anti : Antitone f) (hM : (Γᵀ * Matrix.diagonal f * Γ).IsHermitian) :
    eigFin hM = f := by
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have hD_herm : (Matrix.diagonal f).IsHermitian :=
    isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hchar : (Γᵀ * Matrix.diagonal f * Γ).charpoly = (Matrix.diagonal f).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hΓΓ, Matrix.one_mul]
  have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq hM hD_herm hchar
  have hD_rev : (Matrix.diagonal (fun k : Fin n ↦ f k.rev)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hchar_rev : (Matrix.diagonal f).charpoly =
      (Matrix.diagonal (fun k : Fin n ↦ f k.rev)).charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp Fin.revPerm _).symm
  have hmono_rev : Monotone (fun k : Fin n ↦ f k.rev) :=
    fun a b hab ↦ hf_anti (Fin.rev_le_rev.mpr hab)
  ext i
  dsimp [eigFin]
  rw [hcongr, IsHermitian.eigenvalues₀_eq_of_charpoly_eq hD_herm hD_rev hchar_rev,
    ← IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
    IsHermitian.eigenvaluesInc_diagonal hmono_rev]
  exact congrArg f (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
    have := i.isLt; omega))

private lemma sum_eigFin_orthogonal_conj_diagonal {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {f : Fin n → ℝ} (hf_pos : ∀ i, 0 < f i)
    (hM : (Γᵀ * Matrix.diagonal f * Γ).IsHermitian) (g : ℝ → ℝ) :
    (∑ i : Fin n, g (eigFin hM i)) = ∑ i : Fin n, g (f i) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc f
  have hanti : Antitone (TauCeti.decSort f) := TauCeti.decSort_antitone f
  have hpos_sort : ∀ i, 0 < TauCeti.decSort f i := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hf_pos _
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have hM_sort : (Γᵀ * Matrix.diagonal (TauCeti.decSort f) * Γ).IsHermitian :=
    (posDef_orthogonal_conj_diagonal hΓ hpos_sort).isHermitian
  have hchar : (Γᵀ * Matrix.diagonal f * Γ).charpoly =
      (Γᵀ * Matrix.diagonal (TauCeti.decSort f) * Γ).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hΓΓ, Matrix.one_mul,
      Matrix.charpoly_mul_comm (Γᵀ * Matrix.diagonal (TauCeti.decSort f)) Γ,
      ← Matrix.mul_assoc, hΓΓ, Matrix.one_mul, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    simp_rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact (Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (f i)).symm
  have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq hM hM_sort hchar
  have heq : eigFin hM = TauCeti.decSort f := by
    rw [← eigFin_orthogonal_conj_diagonal_of_antitone hΓ hanti hM_sort]
    ext i
    exact congrFun (congrArg (fun u j ↦ u (Fin.cast (Fintype.card_fin n).symm j)) hcongr) i
  rw [heq, TauCeti.decSort_eq_comp_sortDesc]
  exact Equiv.sum_comp σ (fun i ↦ g (f i))

/-- **Spectral alignment minimum** of `gaussianEntropicClosedForm`: when
`S₁ = Γᵀ * diagonal d₁ * Γ` (`Γ` orthogonal, `d₁` antitone and positive) and `S₂` is positive
definite with descending eigenvalues `d₂`, `gaussianEntropicClosedForm` is minimized at
`Γᵀ * diagonal d₂ * Γ`. -/
theorem gaussianEntropicClosedForm_min_of_aligned {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    gaussianEntropicClosedForm lam μ₁ μ₂ S₁ (Γᵀ * Matrix.diagonal d₂ * Γ) ≤
      gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ := by
  have hd₂_pos : ∀ i, 0 < d₂ i := fun i ↦ heig₂ i ▸ eigFin_pos hS₂ i
  have hS₁ : S₁.PosDef := hS₁_eq ▸ posDef_orthogonal_conj_diagonal hΓ hd₁_pos
  set S₂_min := Γᵀ * Matrix.diagonal d₂ * Γ
  have hS₂_min : S₂_min.PosDef := posDef_orthogonal_conj_diagonal hΓ hd₂_pos
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have htr_min : S₂_min.trace = S₂.trace := by
    calc S₂_min.trace = (Γ * Γᵀ * Matrix.diagonal d₂).trace := by
            dsimp [S₂_min]; rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ∑ i : Fin n, d₂ i := by rw [hΓΓ, Matrix.one_mul, Matrix.trace_diagonal]
      _ = S₂.trace := by
            rw [← sum_eigFin_eq_trace hS₂.isHermitian]
            exact Finset.sum_congr rfl fun i _ ↦ (heig₂ i).symm
  rw [gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile hlam μ₁ μ₂ hS₁ hS₂_min,
    gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile hlam μ₁ μ₂ hS₁ hS₂, htr_min]
  refine add_le_add_left ?_ _
  let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [← Equiv.sum_comp eFin, ← Equiv.sum_comp eFin]
  have hd₁_eig : eigFin hS₁.isHermitian = d₁ := by
    subst hS₁_eq; exact eigFin_orthogonal_conj_diagonal_of_antitone hΓ hd₁_anti _
  have hd₁_eig' : ∀ i : Fin n,
      hS₁.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₁ i :=
    congrFun hd₁_eig
  have hprod_min : CFC.sqrt S₁ * S₂_min * CFC.sqrt S₁ =
      Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Γ := by
    rw [hS₁_eq]; exact sqrt_mul_aligned_mul_sqrt hΓ hd₁_pos
  have hsum_min : (∑ i : Fin n, cor1ConcaveProfile lam (Real.log
      ((posDef_sqrt_mul_mul_sqrt hS₁ hS₂_min).isHermitian.eigenvalues₀ (eFin i)))) =
      ∑ i : Fin n, cor1ConcaveProfile lam (Real.log (d₁ i * d₂ i)) := by
    change (∑ i : Fin n, cor1ConcaveProfile lam (Real.log
        (eigFin (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_min).isHermitian i))) = _
    have hM : (Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Γ).IsHermitian :=
      (posDef_orthogonal_conj_diagonal hΓ fun i ↦ mul_pos (hd₁_pos i) (hd₂_pos i)).isHermitian
    have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_min).isHermitian hM (congrArg Matrix.charpoly hprod_min)
    have heq : eigFin (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_min).isHermitian = eigFin hM := by
      ext i
      exact congrFun (congrArg (fun u j ↦ u (Fin.cast (Fintype.card_fin n).symm j)) hcongr) i
    rw [heq]
    exact sum_eigFin_orthogonal_conj_diagonal hΓ (fun i ↦ mul_pos (hd₁_pos i) (hd₂_pos i)) hM
      (fun t ↦ cor1ConcaveProfile lam (Real.log t))
  rw [hsum_min]
  have hmaj :=
    (majorizedBy_cast_iff (Fintype.card_fin n)).mpr (gelfandNaimark_log_majorization_upper hS₁ hS₂)
  simp_rw [hd₁_eig', heig₂] at hmaj
  exact hmaj.sum_comp_ge_of_concaveOn (concaveOn_cor1ConcaveProfile hlam) fun _ ↦ Set.mem_univ _

/-- **Spectral anti-alignment maximum** of `gaussianEntropicClosedForm`: when
`S₁ = Γᵀ * diagonal d₁ * Γ` (`Γ` orthogonal, `d₁` antitone and positive) and `S₂` is positive
definite with descending eigenvalues `d₂`, `gaussianEntropicClosedForm` is maximized at
`Γᵀ * diagonal (d₂ ∘ Fin.rev) * Γ`. -/
theorem gaussianEntropicClosedForm_max_of_antialigned {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ ≤
      gaussianEntropicClosedForm lam μ₁ μ₂ S₁ (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ) := by
  have hd₂_pos : ∀ i, 0 < d₂ i := fun i ↦ heig₂ i ▸ eigFin_pos hS₂ i
  have hS₁ : S₁.PosDef := hS₁_eq ▸ posDef_orthogonal_conj_diagonal hΓ hd₁_pos
  set S₂_max := Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ
  have hS₂_max : S₂_max.PosDef := posDef_orthogonal_conj_diagonal hΓ fun i ↦ hd₂_pos i.rev
  have hΓΓ : Γ * Γᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hΓ
  have htr_max : S₂_max.trace = S₂.trace := by
    calc S₂_max.trace = (Γ * Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev)).trace := by
            dsimp [S₂_max]; rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ∑ i : Fin n, d₂ i.rev := by rw [hΓΓ, Matrix.one_mul, Matrix.trace_diagonal]; rfl
      _ = ∑ i : Fin n, d₂ i := Equiv.sum_comp Fin.revPerm d₂
      _ = S₂.trace := by
            rw [← sum_eigFin_eq_trace hS₂.isHermitian]
            exact Finset.sum_congr rfl fun i _ ↦ (heig₂ i).symm
  rw [gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile hlam μ₁ μ₂ hS₁ hS₂,
    gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile hlam μ₁ μ₂ hS₁ hS₂_max, htr_max]
  refine add_le_add_left ?_ _
  let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [← Equiv.sum_comp eFin, ← Equiv.sum_comp eFin]
  have hd₁_eig : eigFin hS₁.isHermitian = d₁ := by
    subst hS₁_eq; exact eigFin_orthogonal_conj_diagonal_of_antitone hΓ hd₁_anti _
  have hd₁_eig' : ∀ i : Fin n,
      hS₁.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₁ i :=
    congrFun hd₁_eig
  have hprod_max : CFC.sqrt S₁ * S₂_max * CFC.sqrt S₁ =
      Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i.rev) * Γ := by
    rw [hS₁_eq]; exact sqrt_mul_aligned_mul_sqrt hΓ hd₁_pos
  have hsum_max : (∑ i : Fin n, cor1ConcaveProfile lam (Real.log
      ((posDef_sqrt_mul_mul_sqrt hS₁ hS₂_max).isHermitian.eigenvalues₀ (eFin i)))) =
      ∑ i : Fin n, cor1ConcaveProfile lam (Real.log (d₁ i * d₂ i.rev)) := by
    change (∑ i : Fin n, cor1ConcaveProfile lam (Real.log
        (eigFin (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_max).isHermitian i))) = _
    have hM : (Γᵀ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i.rev) * Γ).IsHermitian :=
      (posDef_orthogonal_conj_diagonal hΓ fun i ↦ mul_pos (hd₁_pos i) (hd₂_pos i.rev)).isHermitian
    have hcongr := IsHermitian.eigenvalues₀_eq_of_charpoly_eq
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_max).isHermitian hM (congrArg Matrix.charpoly hprod_max)
    have heq : eigFin (posDef_sqrt_mul_mul_sqrt hS₁ hS₂_max).isHermitian = eigFin hM := by
      ext i
      exact congrFun (congrArg (fun u j ↦ u (Fin.cast (Fintype.card_fin n).symm j)) hcongr) i
    rw [heq]
    exact sum_eigFin_orthogonal_conj_diagonal hΓ
      (fun i ↦ mul_pos (hd₁_pos i) (hd₂_pos i.rev)) hM
      (fun t ↦ cor1ConcaveProfile lam (Real.log t))
  rw [hsum_max]
  have hmaj :=
    (majorizedBy_cast_iff (Fintype.card_fin n)).mpr (gelfandNaimark_log_majorization_lower hS₁ hS₂)
  simp_rw [fin_rev_cast (Fintype.card_fin n), hd₁_eig', heig₂] at hmaj
  exact hmaj.sum_comp_ge_of_concaveOn (concaveOn_cor1ConcaveProfile hlam) fun _ ↦ Set.mem_univ _

/-- Combined spectral alignment minimum and anti-alignment maximum for
`gaussianEntropicClosedForm` (`0 ≤ lam`), independent of `lam`. -/
theorem gaussianEntropicClosedForm_aligned_bounds {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    gaussianEntropicClosedForm lam μ₁ μ₂ S₁ (Γᵀ * Matrix.diagonal d₂ * Γ) ≤
        gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ ∧
      gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ ≤
        gaussianEntropicClosedForm lam μ₁ μ₂ S₁ (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ) :=
  ⟨gaussianEntropicClosedForm_min_of_aligned hlam μ₁ μ₂ hΓ hd₁_anti hd₁_pos hS₁_eq hS₂ heig₂,
    gaussianEntropicClosedForm_max_of_antialigned hlam μ₁ μ₂ hΓ hd₁_anti hd₁_pos hS₁_eq hS₂
      heig₂⟩

/-- Combined spectral alignment minimum and anti-alignment maximum for
`paperGaussianEntropicClosedForm` (`0 ≤ lam`). -/
theorem paperGaussianEntropicClosedForm_aligned_bounds {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {Γ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    {d₁ d₂ : Fin n → ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd₁_anti : Antitone d₁) (hd₁_pos : ∀ i, 0 < d₁ i)
    (hS₁_eq : S₁ = Γᵀ * Matrix.diagonal d₁ * Γ) (hS₂ : S₂.PosDef)
    (heig₂ : ∀ i : Fin n,
      hS₂.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = d₂ i) :
    paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ (Γᵀ * Matrix.diagonal d₂ * Γ) ≤
        paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ ∧
      paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ ≤
        paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁
          (Γᵀ * Matrix.diagonal (d₂ ∘ Fin.rev) * Γ) := by
  have hshift : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ X =
        gaussianEntropicClosedForm lam μ₁ μ₂ S₁ X +
          (2 * lam * (Fintype.card (Fin n) : ℝ) * Real.log (2 * lam) -
            2 * lam * (Fintype.card (Fin n) : ℝ) * Real.log (2 * Real.pi * lam)) := fun X ↦ by
    rw [paperGaussianEntropicClosedForm_def, gaussianEntropicClosedForm_def]
    dsimp only
    ring
  obtain ⟨hmin, hmax⟩ := gaussianEntropicClosedForm_aligned_bounds hlam μ₁ μ₂ hΓ
    hd₁_anti hd₁_pos hS₁_eq hS₂ heig₂
  rw [hshift, hshift, hshift]
  exact ⟨add_le_add_left hmin _, add_le_add_left hmax _⟩

/-- Genuine-carrier counterexample on `Fin 2` (`lam = 1`, `S₁ = diag(1, 4)`, `S₂ = diag(1, 4)`,
`S₂' = diag(4, 1)`) showing that replacing `-2 * lam` by `-lam / 2` in the log-determinant term
(that is, summing `paperCor1ConcaveProfile` instead of `cor1ConcaveProfile`) does not reproduce
differences of `gaussianEntropicClosedForm` when eigenvectors vary at fixed eigenvalues. -/
theorem paperCor1ConcaveProfile_sum_ne_counterexample :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let S₂' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    ∃ (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (h₂' : S₂'.PosDef),
      gaussianEntropicClosedForm 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 S₁ S₂ -
          gaussianEntropicClosedForm 1 (0 : EuclideanSpace ℝ (Fin 2)) 0 S₁ S₂' ≠
        (∑ i : Fin (Fintype.card (Fin 2)), paperCor1ConcaveProfile 1
            (Real.log ((posDef_sqrt_mul_mul_sqrt h₁ h₂).isHermitian.eigenvalues₀ i))) -
          (∑ i : Fin (Fintype.card (Fin 2)), paperCor1ConcaveProfile 1
            (Real.log ((posDef_sqrt_mul_mul_sqrt h₁ h₂').isHermitian.eigenvalues₀ i))) := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let S₂' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have h₁ : S₁.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h₂ : S₂.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h₂' : S₂'.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  refine ⟨h₁, h₂, h₂', fun heq ↦ ?_⟩
  have heq₁ := gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile (lam := 1) zero_le_one
    (0 : EuclideanSpace ℝ (Fin 2)) 0 h₁ h₂
  have heq₂ := gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile (lam := 1) zero_le_one
    (0 : EuclideanSpace ℝ (Fin 2)) 0 h₁ h₂'
  have htr : S₂.trace = S₂'.trace := by simp [S₂, S₂', Matrix.trace_diagonal]; norm_num
  rw [heq₁, heq₂, htr] at heq
  set hP := (posDef_sqrt_mul_mul_sqrt h₁ h₂).isHermitian
  set hP' := (posDef_sqrt_mul_mul_sqrt h₁ h₂').isHermitian
  have hν_pos : ∀ i : Fin (Fintype.card (Fin 2)), 0 < hP.eigenvalues₀ i := fun i ↦ by
    rw [← hP.eigenvalues_apply_equivOfCardEq]
    exact (posDef_sqrt_mul_mul_sqrt h₁ h₂).eigenvalues_pos _
  have hν'_pos : ∀ i : Fin (Fintype.card (Fin 2)), 0 < hP'.eigenvalues₀ i := fun i ↦ by
    rw [← hP'.eigenvalues_apply_equivOfCardEq]
    exact (posDef_sqrt_mul_mul_sqrt h₁ h₂').eigenvalues_pos _
  have hsqrt_diag : ∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) →
      CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
    intro d hd
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)))
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hd i)]
    · simp [hij]
  have hsym_diag : ∀ a b : Fin 2 → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      symCrossCovOpt 1 (Matrix.diagonal a) (Matrix.diagonal b) =
        Matrix.diagonal (fun i ↦ Real.sqrt (a i * b i + 1) - 1) := by
    intro a b ha hb
    rw [symCrossCovOpt_def, buresInnerMatrix_def, hsqrt_diag a ha]
    have hprod : Matrix.diagonal (fun i ↦ Real.sqrt (a i)) * Matrix.diagonal b *
        Matrix.diagonal (fun i ↦ Real.sqrt (a i)) + (1 : ℝ) ^ 2 • 1 =
        Matrix.diagonal (fun i ↦ a i * b i + 1) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, one_pow, mul_one]
        calc Real.sqrt (a i) * b i * Real.sqrt (a i) + 1
            = (Real.sqrt (a i) * Real.sqrt (a i)) * b i + 1 := by ring
          _ = a i * b i + 1 := by rw [Real.mul_self_sqrt (ha i)]
      · simp [hij]
    rw [hprod, hsqrt_diag _ (fun i ↦ by nlinarith [ha i, hb i])]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet1 : (symCrossCovOpt 1 S₁ S₂).det =
      (Real.sqrt 17 - 1) * (Real.sqrt 2 - 1) := by
    rw [hsym_diag ![1, 4] ![1, 4] (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [mul_comm]
  have hdet2 : (symCrossCovOpt 1 S₁ S₂').det = (Real.sqrt 5 - 1) ^ 2 := by
    rw [hsym_diag ![1, 4] ![4, 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [sq]
  have hfac_pos : ∀ i : Fin (Fintype.card (Fin 2)),
      0 < Real.sqrt (hP.eigenvalues₀ i + 1 ^ 2) - 1 := fun i ↦ by
    have hlt : 1 < Real.sqrt (hP.eigenvalues₀ i + 1 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith [hν_pos i])
    linarith
  have hfac'_pos : ∀ i : Fin (Fintype.card (Fin 2)),
      0 < Real.sqrt (hP'.eigenvalues₀ i + 1 ^ 2) - 1 := fun i ↦ by
    have hlt : 1 < Real.sqrt (hP'.eigenvalues₀ i + 1 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith [hν'_pos i])
    linarith
  have hgap : ∀ (M : Fin (Fintype.card (Fin 2)) → ℝ), (∀ i, 0 < M i) →
      (∑ i, cor1ConcaveProfile 1 (Real.log (M i))) -
        (∑ i, paperCor1ConcaveProfile 1 (Real.log (M i))) =
      -(3 / 2 : ℝ) * ∑ i, Real.log (Real.sqrt (M i + 1 ^ 2) - 1) := fun M hM ↦ by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cor1ConcaveProfile_def, paperCor1ConcaveProfile_def, Real.exp_log (hM i), one_pow]
    ring
  have hlog_det1 : (∑ i : Fin (Fintype.card (Fin 2)),
      Real.log (Real.sqrt (hP.eigenvalues₀ i + 1 ^ 2) - 1)) =
      Real.log (symCrossCovOpt 1 S₁ S₂).det := by
    rw [det_symCrossCovOpt_eq_prod_eigenvalues₀ 1 h₁ h₂ hP,
      Real.log_prod fun i _ ↦ (hfac_pos i).ne']
  have hlog_det2 : (∑ i : Fin (Fintype.card (Fin 2)),
      Real.log (Real.sqrt (hP'.eigenvalues₀ i + 1 ^ 2) - 1)) =
      Real.log (symCrossCovOpt 1 S₁ S₂').det := by
    rw [det_symCrossCovOpt_eq_prod_eigenvalues₀ 1 h₁ h₂' hP',
      Real.log_prod fun i _ ↦ (hfac'_pos i).ne']
  have hdiff_zero :
      ((∑ i : Fin (Fintype.card (Fin 2)), cor1ConcaveProfile 1 (Real.log (hP.eigenvalues₀ i))) -
          (∑ i : Fin (Fintype.card (Fin 2)),
            paperCor1ConcaveProfile 1 (Real.log (hP.eigenvalues₀ i)))) -
        ((∑ i : Fin (Fintype.card (Fin 2)),
            cor1ConcaveProfile 1 (Real.log (hP'.eigenvalues₀ i))) -
          (∑ i : Fin (Fintype.card (Fin 2)),
            paperCor1ConcaveProfile 1 (Real.log (hP'.eigenvalues₀ i)))) = 0 := by
    linarith [heq]
  rw [hgap _ hν_pos, hgap _ hν'_pos, hlog_det1, hlog_det2, hdet1, hdet2] at hdiff_zero
  have hlog_eq : Real.log ((Real.sqrt 17 - 1) * (Real.sqrt 2 - 1)) =
      Real.log ((Real.sqrt 5 - 1) ^ 2) := by linarith
  have hp1 : 0 < (Real.sqrt 17 - 1) * (Real.sqrt 2 - 1) :=
    mul_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num)))
      (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have hp2 : 0 < (Real.sqrt 5 - 1) ^ 2 :=
    pow_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))) 2
  have hval_eq : (Real.sqrt 17 - 1) * (Real.sqrt 2 - 1) = (Real.sqrt 5 - 1) ^ 2 :=
    (Real.log_injOn_pos hp1 hp2) hlog_eq
  have hsqrt17 : Real.sqrt 17 < 4.13 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 1.42 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt5 : 2.23 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt17_nn : 0 ≤ Real.sqrt 17 - 1 :=
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num))
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 - 1 :=
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num))
  nlinarith

end AlignmentExtremality

end Papers.arxiv_2012_10623
