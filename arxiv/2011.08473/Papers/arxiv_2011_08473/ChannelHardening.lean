module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.SystemModel
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Channel Hardening and Rank-One Outer Product Analysis

This module formalizes the channel-hardening analysis in Section V-B-2 (Eqs. (33) and (34))
of `arXiv:2011.08473v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Exact rank-one outer product quadratic-form identity `rankOne_norm_sq_eq_quadForm_re`.
* Exact algebraic channel-hardening Gram and quadratic-form identities `channelHardening_gram_eq`
  and `channelHardening_power_eq` after substituting $\mathbf{H}_{RU}\mathbf{H}_{RU}^H \mapsto
  (ML)\mathbf{I}_{ML}$, plus `channelHardening_reflectedChannel_power_eq_of_unitary_left` in the
  $K \ge ML$ left-Gram case and `channelHardening_reflectedChannel_power_eq_of_aligned` in the
  coherent alignment case valid for any $K, M, L$.
* Sound Cauchy–Schwarz energy upper bounds `reflectedChannel_dotProduct_le_of_hardening` and
  per-user `reflectedChannel_apply_norm_sq_le_of_hardening` directly under the satisfiable
  hardening hypotheses Eq. (34) ($\mathbf{H}_{RU}^H \mathbf{H}_{RU} = (ML)\mathbf{I}_K$,
  $\mathbf{H}_{BR}^H \mathbf{H}_{BR} = (ML)\mathbf{I}_{NN_a}$).
* Rank-obstruction impossibility theorems `channelHardening_left_gram_ne_of_lt` and
  `vecMulVec_self_star_ne_smul_one_of_lt` proving that neither $\mathbf{H}_{RU}\mathbf{H}_{RU}^H =
  (ML)\mathbf{I}_{ML}$ ($K < ML$) nor the rank-one outer product replacement
  $\mathbf{h}_{RU,k}\mathbf{h}_{RU,k}^H = c\mathbf{I}_J$ ($J > 1, c \neq 0$) can hold.
* Concrete $K = 1, M = 1, L = 2, N = 1, N_a = 1$ counterexamples
  `exists_counterexample_channelHardening_rankOne_step` and
  `exists_counterexample_channelHardening_outerProduct_and_step` satisfying Eq. (34) with
  equality where $\mathbf{h}_{RU,0}\mathbf{h}_{RU,0}^H \neq 2\mathbf{I}_2$,
  $\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} = 0$, and Eq. (33) fails.
* Asymptotic channel-hardening convergence theorem
  `tendsto_reflectedChannel_power_div_sq_of_hardening` proving that as $M \times L \to \infty$,
  $(ML)^{-2} \|\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} \mathbf{v}\|^2 \to \|\mathbf{v}\|^2$
  under $(ML)^{-1}\mathbf{H}_{RU}^H\mathbf{H}_{RU} \to \mathbf{I}_K$,
  $(ML)^{-1}\mathbf{H}_{BR}^H\mathbf{H}_{BR} \to \mathbf{I}_{NN_a}$, and coherent alignment
  $\mathbf{Q}\mathbf{H}_{BR}\mathbf{v} = \mathbf{H}_{RU}\mathbf{u}$.
-/

public section

namespace Papers.arxiv_2011_08473

open Matrix
open scoped BigOperators Matrix

/-- A diagonal matrix $\mathbf{Q} = \mathrm{diag}(q)$ with $|q_j| = 1$ satisfies
$\mathbf{Q}^H \mathbf{Q} = \mathbf{I}$. -/
theorem conjTranspose_mul_self_diagonal_of_norm_eq_one {J : ℕ} (q : Fin J → ℂ)
    (hq : ∀ j : Fin J, ‖q j‖ = 1) :
    (Matrix.diagonal q)ᴴ * Matrix.diagonal q = (1 : Matrix (Fin J) (Fin J) ℂ) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', hq j,
    Complex.ofReal_one, one_pow]

/-- A diagonal matrix $\mathbf{Q} = \mathrm{diag}(q)$ with $|q_j| = 1$ satisfies
$\mathbf{Q} \mathbf{Q}^H = \mathbf{I}$. -/
theorem mul_conjTranspose_self_diagonal_of_norm_eq_one {J : ℕ} (q : Fin J → ℂ)
    (hq : ∀ j : Fin J, ‖q j‖ = 1) :
    Matrix.diagonal q * (Matrix.diagonal q)ᴴ = (1 : Matrix (Fin J) (Fin J) ℂ) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hq j, Complex.ofReal_one, one_pow]

/-- Rank-one outer-product quadratic-form identity:
$|\mathbf{h}_{RU}^H \mathbf{z}|^2 = \mathrm{Re}(\mathbf{z}^H (\mathbf{h}_{RU}\mathbf{h}_{RU}^H)
\mathbf{z})$. -/
theorem rankOne_norm_sq_eq_quadForm_re {J : ℕ} (h_ru z : Fin J → ℂ) :
    ‖dotProduct (star h_ru) z‖ ^ 2 =
      (star z ⬝ᵥ (Matrix.vecMulVec h_ru (star h_ru) *ᵥ z)).re := by
  have hmv : Matrix.vecMulVec h_ru (star h_ru) *ᵥ z = (star h_ru ⬝ᵥ z) • h_ru := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hstar : star (star h_ru ⬝ᵥ z) = star z ⬝ᵥ h_ru := by
    simp [dotProduct, star_sum, mul_comm]
  rw [hmv, dotProduct_smul, smul_eq_mul, ← hstar, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Channel hardening Gram matrix identity after substituting
$\mathbf{H}_{RU}\mathbf{H}_{RU}^H \mapsto (ML)\mathbf{I}_{ML}$ into Eq. (33). -/
theorem channelHardening_gram_eq {J A : ℕ}
    (H_BR : Matrix (Fin J) (Fin A) ℂ) (Q : Matrix (Fin J) (Fin J) ℂ) (M L : ℝ)
    (hQ : Qᴴ * Q = 1)
    (hH : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin A) (Fin A) ℂ)) :
    H_BRᴴ * Qᴴ * (((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin J) (Fin J) ℂ)) * Q * H_BR =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) • (1 : Matrix (Fin A) (Fin A) ℂ) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
  have hassoc : H_BRᴴ * Qᴴ * Q * H_BR = H_BRᴴ * (Qᴴ * Q) * H_BR := by simp only [Matrix.mul_assoc]
  rw [hassoc, hQ, Matrix.mul_one, hH, smul_smul]; congr 1; ring

/-- Channel hardening transmit-power quadratic-form identity after substituting
$\mathbf{H}_{RU}\mathbf{H}_{RU}^H \mapsto (ML)\mathbf{I}_{ML}$ into Eq. (33). -/
theorem channelHardening_power_eq {J A : ℕ}
    (H_BR : Matrix (Fin J) (Fin A) ℂ) (Q : Matrix (Fin J) (Fin J) ℂ) (v : Fin A → ℂ) (M L : ℝ)
    (hQ : Qᴴ * Q = 1)
    (hH : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin A) (Fin A) ℂ)) :
    star (H_BR *ᵥ v) ⬝ᵥ
        ((Qᴴ * (((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin J) (Fin J) ℂ)) * Q) *ᵥ (H_BR *ᵥ v)) =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) * (star v ⬝ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hmat : H_BRᴴ * (Qᴴ * (((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin J) (Fin J) ℂ)) * Q * H_BR) =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) • (1 : Matrix (Fin A) (Fin A) ℂ) := by
    simpa only [Matrix.mul_assoc] using channelHardening_gram_eq H_BR Q M L hQ hH
  rw [hmat, Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]

/-- Sound Cauchy–Schwarz energy bound under the satisfiable channel-hardening conditions
Eq. (34) ($\mathbf{H}_{RU}^H \mathbf{H}_{RU} = (ML)\mathbf{I}_K$,
$\mathbf{H}_{BR}^H \mathbf{H}_{BR} = (ML)\mathbf{I}_{NN_a}$): the reflected-channel output norm
squared is bounded above by $(ML)^2 \|\mathbf{v}\|^2$ for every unitary phase matrix
$\mathbf{Q} = \mathrm{diag}(e^{j\theta})$ and vector $\mathbf{v}$, valid across the entire
asymptotic regime $ML \to \infty$ (including $ML > K$). -/
theorem reflectedChannel_dotProduct_le_of_hardening {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) (θ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (v : Fin N × Fin Na → ℂ)
    (hHRU : H_RUᴴ * H_RU = ((M : ℂ) * (L : ℂ)) • 1)
    (hHBR : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • 1) :
    (star (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ⬝ᵥ
        (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v)).re ≤
      ((M : ℝ) * (L : ℝ)) ^ 2 * (star v ⬝ᵥ v).re := by
  let w : Fin M × Fin L → ℂ := phaseShiftMatrix θ *ᵥ (H_BR *ᵥ v)
  let y : Fin K → ℂ := H_RUᴴ *ᵥ w
  have hy_eq : reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v = y := by
    simp only [y, w, reflectedChannel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hy_eq]
  have hw_norm : star w ⬝ᵥ w = ((M : ℂ) * (L : ℂ)) * (star v ⬝ᵥ v) := by
    rw [show w = phaseShiftMatrix θ *ᵥ (H_BR *ᵥ v) from rfl, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, conjTranspose_mul_phaseShiftMatrix,
      Matrix.vecMul_one, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hHBR, Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  have hw_re : (star w ⬝ᵥ w).re = ((M : ℝ) * (L : ℝ)) * (star v ⬝ᵥ v).re := by
    rw [hw_norm]; simp [Complex.mul_re]
  have hy_re : (star y ⬝ᵥ y).re ≤ ((M : ℝ) * (L : ℝ)) * (star w ⬝ᵥ w).re := by
    have hML_nn : 0 ≤ (M : ℝ) * (L : ℝ) := by positivity
    have hw_nn : 0 ≤ (star w ⬝ᵥ w).re := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      exact Finset.sum_nonneg fun ml _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
    rcases eq_or_lt_of_le hML_nn with h0 | _
    · have hc0 : ((M : ℂ) * (L : ℂ)) = 0 := by exact_mod_cast h0.symm
      have hHRU0 : H_RU = 0 := by
        ext ml k
        have hkk := congrArg (fun X : Matrix (Fin K) (Fin K) ℂ ↦ (X k k).re) hHRU
        have hre0 : ∑ ml', ‖H_RU ml' k‖ ^ 2 = 0 := by
          simpa [Matrix.mul_apply, hc0, Complex.conj_mul', ← Complex.ofReal_pow] using hkk
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre0 ml
            (Finset.mem_univ ml)))
      have hy_zero : y = 0 := by simp [y, hHRU0]
      rw [hy_zero, dotProduct_zero, Complex.zero_re]; exact mul_nonneg hML_nn hw_nn
    · let c : ℂ := ((M : ℂ) * (L : ℂ))
      let z : Fin M × Fin L → ℂ := c • w - H_RU *ᵥ y
      have hz_nonneg : 0 ≤ (star z ⬝ᵥ z).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
        exact Finset.sum_nonneg fun ml _ ↦ by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
      have hz_expand : star z ⬝ᵥ z = (c * c) * (star w ⬝ᵥ w) - c * (star y ⬝ᵥ y) := by
        have hsw : star z = c • star w - star (H_RU *ᵥ y) := by ext ml; simp [z, c]
        have h1 : star w ⬝ᵥ (H_RU *ᵥ y) = star y ⬝ᵥ y := by
          rw [show y = H_RUᴴ *ᵥ w from rfl]; simp only [Matrix.dotProduct_mulVec]
          congr 1; ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        have h2 : (star y ᵥ* H_RUᴴ) ⬝ᵥ w = star y ⬝ᵥ y :=
          (Matrix.dotProduct_mulVec (star y) H_RUᴴ w).symm
        have h3 : (star y ᵥ* H_RUᴴ) ⬝ᵥ (H_RU *ᵥ y) = c * (star y ⬝ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHRU, Matrix.vecMul_smul,
            Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
        simp only [hsw, z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          Matrix.star_mulVec, h1, h2, h3]
        ring
      have hz_re : (star z ⬝ᵥ z).re =
          ((M : ℝ) * (L : ℝ)) ^ 2 * (star w ⬝ᵥ w).re -
            ((M : ℝ) * (L : ℝ)) * (star y ⬝ᵥ y).re := by
        rw [hz_expand, Complex.sub_re]
        have hc_ofReal : c = (((M : ℝ) * (L : ℝ) : ℝ) : ℂ) := by simp [c]
        have hc2_ofReal : c * c = ((((M : ℝ) * (L : ℝ)) ^ 2 : ℝ) : ℂ) := by
          rw [hc_ofReal, ← Complex.ofReal_mul, ← pow_two]
        rw [hc2_ofReal, hc_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      nlinarith
  calc (star y ⬝ᵥ y).re
      ≤ ((M : ℝ) * (L : ℝ)) * (star w ⬝ᵥ w).re := hy_re
    _ = ((M : ℝ) * (L : ℝ)) ^ 2 * (star v ⬝ᵥ v).re := by rw [hw_re]; ring

/-- Per-user channel-hardening power bound under Eq. (34)
($\mathbf{H}_{RU}^H \mathbf{H}_{RU} = (ML)\mathbf{I}_K$,
$\mathbf{H}_{BR}^H \mathbf{H}_{BR} = (ML)\mathbf{I}_{NN_a}$): for every user $k$,
$|\mathbf{e}_k^T \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} \mathbf{v}|^2 \le (ML)^2
\|\mathbf{v}\|^2$, bounding the per-user reflected channel power in Eq. (33). -/
theorem reflectedChannel_apply_norm_sq_le_of_hardening {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) (θ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (v : Fin N × Fin Na → ℂ)
    (hHRU : H_RUᴴ * H_RU = ((M : ℂ) * (L : ℂ)) • 1)
    (hHBR : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • 1)
    (k : Fin K) :
    ‖(reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) k‖ ^ 2 ≤
      ((M : ℝ) * (L : ℝ)) ^ 2 * (star v ⬝ᵥ v).re := by
  let y : Fin K → ℂ := reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v
  have hsum : (star y ⬝ᵥ y).re = ∑ k' : Fin K, ‖y k'‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖y k‖ ^ 2 ≤ (star y ⬝ᵥ y).re := by
    rw [hsum]
    exact Finset.single_le_sum (fun k' _ ↦ sq_nonneg ‖y k'‖) (Finset.mem_univ k)
  exact hle.trans (reflectedChannel_dotProduct_le_of_hardening H_RU θ H_BR v hHRU hHBR)

/-- Exact channel-hardening equality in the coherent alignment case: whenever
$\mathbf{Q} \mathbf{H}_{BR} \mathbf{v} = \mathbf{H}_{RU} \mathbf{u}$ lies in the column space of
$\mathbf{H}_{RU}$ (e.g., when phase alignment matches the rank-$K$ subspace), Eq. (34)
yields exact equality $\|\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} \mathbf{v}\|^2 =
(ML)^2 \|\mathbf{v}\|^2$ for any $K, M, L$. -/
theorem channelHardening_reflectedChannel_power_eq_of_aligned {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) (θ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (v : Fin N × Fin Na → ℂ) (u : Fin K → ℂ)
    (hHRU : H_RUᴴ * H_RU = ((M : ℂ) * (L : ℂ)) • 1)
    (hHBR : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • 1)
    (hAlign : phaseShiftMatrix θ *ᵥ (H_BR *ᵥ v) = H_RU *ᵥ u) :
    star (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ⬝ᵥ
        (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) * (star v ⬝ᵥ v) := by
  by_cases hML : ((M : ℂ) * (L : ℂ)) = 0
  · have hHRU0 : H_RU = 0 := by
      ext ml k
      have hkk := congrArg (fun X : Matrix (Fin K) (Fin K) ℂ ↦ (X k k).re) hHRU
      have hre0 : ∑ ml', ‖H_RU ml' k‖ ^ 2 = 0 := by
        simpa [Matrix.mul_apply, hML, Complex.conj_mul', ← Complex.ofReal_pow] using hkk
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre0 ml (Finset.mem_univ ml)))
    have hML2 : ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) = 0 := by
      calc ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) = ((M : ℂ) * (L : ℂ)) ^ 2 := by ring
        _ = 0 := by rw [hML]; norm_num
    simp [reflectedChannel_def, hHRU0, hML2]
  · have hnorm_u : ((M : ℂ) * (L : ℂ)) * (star u ⬝ᵥ u) =
        ((M : ℂ) * (L : ℂ)) * (star v ⬝ᵥ v) := by
      have hlhs : star (H_RU *ᵥ u) ⬝ᵥ (H_RU *ᵥ u) = ((M : ℂ) * (L : ℂ)) * (star u ⬝ᵥ u) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHRU,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
      have hrhs : star (phaseShiftMatrix θ *ᵥ (H_BR *ᵥ v)) ⬝ᵥ
          (phaseShiftMatrix θ *ᵥ (H_BR *ᵥ v)) = ((M : ℂ) * (L : ℂ)) * (star v ⬝ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          conjTranspose_mul_phaseShiftMatrix, Matrix.vecMul_one, Matrix.star_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHBR, Matrix.vecMul_smul,
          Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
      rw [← hlhs, ← hrhs, hAlign]
    have huv : star u ⬝ᵥ u = star v ⬝ᵥ v := mul_left_cancel₀ hML hnorm_u
    have href : reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v =
        ((M : ℂ) * (L : ℂ)) • u := by
      rw [reflectedChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hAlign, Matrix.mulVec_mulVec, hHRU, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hc : star ((M : ℂ) * (L : ℂ)) = (M : ℂ) * (L : ℂ) := by simp
    rw [href, star_smul, smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul, huv]
    ring

/-- Exact channel-hardening equality in the square ($K = ML$) or full left-Gram case
$\mathbf{H}_{RU}\mathbf{H}_{RU}^H = (ML)\mathbf{I}_{ML}$. -/
theorem channelHardening_reflectedChannel_power_eq_of_unitary_left {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) (θ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (v : Fin N × Fin Na → ℂ)
    (hHRU : H_RU * H_RUᴴ = ((M : ℂ) * (L : ℂ)) • 1)
    (hHBR : H_BRᴴ * H_BR = ((M : ℂ) * (L : ℂ)) • 1) :
    star (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ⬝ᵥ
        (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) * (star v ⬝ᵥ v) := by
  rw [reflectedChannel_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hgram : (H_RUᴴ * phaseShiftMatrix θ * H_BR)ᴴ * (H_RUᴴ * phaseShiftMatrix θ * H_BR) =
      ((M : ℂ) ^ 2 * (L : ℂ) ^ 2) • (1 : Matrix (Fin N × Fin Na) (Fin N × Fin Na) ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h1 : H_RU * (H_RUᴴ * (phaseShiftMatrix θ * H_BR)) =
        (H_RU * H_RUᴴ) * (phaseShiftMatrix θ * H_BR) := by simp only [Matrix.mul_assoc]
    rw [h1, hHRU, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul]
    have h2 : (phaseShiftMatrix θ)ᴴ * (phaseShiftMatrix θ * H_BR) =
        ((phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ) * H_BR := by simp only [Matrix.mul_assoc]
    rw [h2, conjTranspose_mul_phaseShiftMatrix, Matrix.one_mul, hHBR, smul_smul]; congr 1; ring
  rw [hgram, Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]

/-- Impossibility of the left-Gram identity $\mathbf{H}_{RU}\mathbf{H}_{RU}^H = (ML)\mathbf{I}_{ML}$
whenever $K < ML$ and $0 < ML$ ($\mathrm{rank}(\mathbf{H}_{RU}\mathbf{H}_{RU}^H) \le K < ML$). -/
theorem channelHardening_left_gram_ne_of_lt {K M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hK_lt : K < M * L) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) :
    H_RU * H_RUᴴ ≠ ((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) := by
  intro hEq
  have hML_ne : ((M : ℂ) * (L : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos hM hL).ne'
  have hmem : ((M : ℂ) * (L : ℂ)) ∈ nonZeroDivisors ℂ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hML_ne
  have hrank_le : (H_RU * H_RUᴴ).rank ≤ K :=
    (Matrix.rank_mul_le_left H_RU H_RUᴴ).trans
      ((Matrix.rank_le_card_width H_RU).trans_eq (Fintype.card_fin K))
  have hrank_eq :
      (((M : ℂ) * (L : ℂ)) • (1 : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)).rank = M * L := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hmem, Matrix.rank_one, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rw [hEq, hrank_eq] at hrank_le
  omega

/-- Rank obstruction for the rank-one outer product substitution in Eq. (33): for any
dimension $J > 1$, vector $\mathbf{h}_{RU} \in \mathbb{C}^J$, and nonzero scalar $c \neq 0$,
$\mathbf{h}_{RU}\mathbf{h}_{RU}^H \neq c \mathbf{I}_J$ because
$\mathrm{rank}(\mathbf{h}_{RU}\mathbf{h}_{RU}^H) \le 1 < J = \mathrm{rank}(c \mathbf{I}_J)$. -/
theorem vecMulVec_self_star_ne_smul_one_of_lt {J : ℕ} (hJ : 1 < J) (h_ru : Fin J → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    Matrix.vecMulVec h_ru (star h_ru) ≠ c • (1 : Matrix (Fin J) (Fin J) ℂ) := by
  intro hEq
  have hmem : c ∈ nonZeroDivisors ℂ := mem_nonZeroDivisors_iff_ne_zero.mpr hc
  have hrank_le : (Matrix.vecMulVec h_ru (star h_ru)).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le h_ru (star h_ru)
  have hrank_eq : (c • (1 : Matrix (Fin J) (Fin J) ℂ)).rank = J := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hmem, Matrix.rank_one, Fintype.card_fin]
  rw [hEq, hrank_eq] at hrank_le
  omega

/-- Concrete $K = 1, M = 1, L = 2, N = 1, N_a = 1$ counterexample satisfying Eq. (34)
($\mathbf{H}_{RU}^H \mathbf{H}_{RU} = 2\mathbf{I}_1$,
$\mathbf{H}_{BR}^H \mathbf{H}_{BR} = 2\mathbf{I}_1$) where Eq. (33) fails ($0 \neq 4$). -/
theorem exists_counterexample_channelHardening_rankOne_step :
    ∃ (H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ)
      (H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ)
      (θ : Fin 1 × Fin 2 → ℝ) (v : Fin 1 × Fin 1 → ℂ),
      H_RUᴴ * H_RU = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 ∧
      H_BRᴴ * H_BR = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 ∧
      v ≠ 0 ∧
      reflectedChannel H_RU (phaseShiftMatrix θ) H_BR = 0 ∧
      star (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ⬝ᵥ
          (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ≠
        (((1 : ℕ) : ℂ) ^ 2 * ((2 : ℕ) : ℂ) ^ 2) * (star v ⬝ᵥ v) := by
  let H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ :=
    Matrix.of fun ml _ ↦ if ml = (0, 0) then (Real.sqrt 2 : ℂ) else 0
  let H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ :=
    Matrix.of fun ml _ ↦ if ml = (0, 1) then (Real.sqrt 2 : ℂ) else 0
  let θ : Fin 1 × Fin 2 → ℝ := fun _ ↦ 0
  let v : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hHRU : H_RUᴴ * H_RU = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [H_RU, Matrix.mul_apply, hsq2]
  have hHBR : H_BRᴴ * H_BR = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [H_BR, Matrix.mul_apply, hsq2]
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h (0, 0); simp [v] at this
  have hRef : reflectedChannel H_RU (phaseShiftMatrix θ) H_BR = 0 := by
    ext k ⟨n, a⟩; fin_cases k; fin_cases n; fin_cases a
    simp [reflectedChannel_def, Matrix.mul_apply, H_RU, H_BR, phaseShiftMatrix_def, θ]
  refine ⟨H_RU, H_BR, θ, v, hHRU, hHBR, hv, hRef, ?_⟩
  rw [hRef, Matrix.zero_mulVec, dotProduct_zero]
  have hdot : star v ⬝ᵥ v = 1 := by simp [v, dotProduct]
  rw [hdot]; norm_num

/-- Concrete $K = 1, M = 1, L = 2, N = 1, N_a = 1$ counterexample simultaneously refuting the
rank-one outer-product identity $\mathbf{h}_{RU,0}\mathbf{h}_{RU,0}^H = 2\mathbf{I}_2$ in
Eq. (33) and showing that Eq. (34) ($\mathbf{H}_{RU}^H \mathbf{H}_{RU} =
2\mathbf{I}_1$, $\mathbf{H}_{BR}^H \mathbf{H}_{BR} = 2\mathbf{I}_1$) permits
$\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} = 0$ where Eq. (33) fails ($0 \neq 4$). -/
theorem exists_counterexample_channelHardening_outerProduct_and_step :
    ∃ (H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ)
      (H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ)
      (θ : Fin 1 × Fin 2 → ℝ) (v : Fin 1 × Fin 1 → ℂ),
      H_RUᴴ * H_RU = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 ∧
      H_BRᴴ * H_BR = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 ∧
      v ≠ 0 ∧
      Matrix.vecMulVec (fun ml ↦ H_RU ml 0) (star (fun ml ↦ H_RU ml 0)) ≠ (2 : ℂ) • 1 ∧
      reflectedChannel H_RU (phaseShiftMatrix θ) H_BR = 0 ∧
      star (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ⬝ᵥ
          (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *ᵥ v) ≠
        (((1 : ℕ) : ℂ) ^ 2 * ((2 : ℕ) : ℂ) ^ 2) * (star v ⬝ᵥ v) := by
  let H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ :=
    Matrix.of fun ml _ ↦ if ml = (0, 0) then (Real.sqrt 2 : ℂ) else 0
  let H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ :=
    Matrix.of fun ml _ ↦ if ml = (0, 1) then (Real.sqrt 2 : ℂ) else 0
  let θ : Fin 1 × Fin 2 → ℝ := fun _ ↦ 0
  let v : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hHRU : H_RUᴴ * H_RU = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [H_RU, Matrix.mul_apply, hsq2]
  have hHBR : H_BRᴴ * H_BR = (((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ)) • 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [H_BR, Matrix.mul_apply, hsq2]
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h (0, 0); simp [v] at this
  have hOuter :
      Matrix.vecMulVec (fun ml ↦ H_RU ml 0) (star (fun ml ↦ H_RU ml 0)) ≠ (2 : ℂ) • 1 := by
    intro hEq
    have h01 := congrFun (congrFun hEq (0, 1)) (0, 1)
    simp [H_RU, Matrix.vecMulVec_apply] at h01
  have hRef : reflectedChannel H_RU (phaseShiftMatrix θ) H_BR = 0 := by
    ext k ⟨n, a⟩; fin_cases k; fin_cases n; fin_cases a
    simp [reflectedChannel_def, Matrix.mul_apply, H_RU, H_BR, phaseShiftMatrix_def, θ]
  refine ⟨H_RU, H_BR, θ, v, hHRU, hHBR, hv, hOuter, hRef, ?_⟩
  rw [hRef, Matrix.zero_mulVec, dotProduct_zero]
  have hdot : star v ⬝ᵥ v = 1 := by simp [v, dotProduct]
  rw [hdot]; norm_num

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun L : ℕ ↦ ∑ i ∈ s, f i L) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_sum_norm_sub_one {J : Type*} [Fintype J] [DecidableEq J]
    {A : ℕ → Matrix J J ℂ} (hA : Filter.Tendsto A Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun L : ℕ ↦ ∑ i : J, ∑ j : J, ‖A L i j - (1 : Matrix J J ℂ) i j‖)
      Filter.atTop (nhds 0) := by
  refine tendsto_finset_sum_zero Finset.univ fun i _ ↦
    tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
  have hij : Filter.Tendsto (fun L : ℕ ↦ A L i j) Filter.atTop (nhds ((1 : Matrix J J ℂ) i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (by simpa using hij.sub (tendsto_const_nhds (x := (1 : Matrix J J ℂ) i j)))

private lemma tendsto_conjTranspose_mul_self_of_tendsto_one {J : Type*} [Fintype J] [DecidableEq J]
    {A : ℕ → Matrix J J ℂ} (hA : Filter.Tendsto A Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun L : ℕ ↦ (A L)ᴴ * A L) Filter.atTop (nhds 1) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hsum : Filter.Tendsto (fun L : ℕ ↦ ∑ k : J, star (A L k i) * A L k j)
      Filter.atTop (nhds (∑ k : J, star ((1 : Matrix J J ℂ) k i) * (1 : Matrix J J ℂ) k j)) := by
    classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hki : Filter.Tendsto (fun L : ℕ ↦ A L k i) Filter.atTop
          (nhds ((1 : Matrix J J ℂ) k i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA k) i
      have hkj : Filter.Tendsto (fun L : ℕ ↦ A L k j) Filter.atTop
          (nhds ((1 : Matrix J J ℂ) k j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA k) j
      simpa [Finset.sum_insert hk] using (hki.star.mul hkj).add ih
  have h1 : (∑ k : J, star ((1 : Matrix J J ℂ) k i) * (1 : Matrix J J ℂ) k j) =
      (1 : Matrix J J ℂ) i j := by
    have hmul : ((1 : Matrix J J ℂ)ᴴ * (1 : Matrix J J ℂ)) i j = (1 : Matrix J J ℂ) i j := by
      simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hmul
    exact hmul
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, h1] using hsum

private lemma norm_sq_le_star_dotProduct_re {J : Type*} [Fintype J] (x : J → ℂ) (i : J) :
    ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  have hsum : (star x ⬝ᵥ x).re = ∑ k : J, ‖x k‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsum]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ i)

private lemma star_dotProduct_re_nonneg {J : Type*} [Fintype J] (x : J → ℂ) :
    0 ≤ (star x ⬝ᵥ x).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _

private lemma abs_re_star_dotProduct_mulVec_le {J : Type*} [Fintype J]
    (E : Matrix J J ℂ) (x : J → ℂ) :
    |(star x ⬝ᵥ (E *ᵥ x)).re| ≤ (∑ i : J, ∑ j : J, ‖E i j‖) * (star x ⬝ᵥ x).re := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hexp : star x ⬝ᵥ (E *ᵥ x) = ∑ i : J, ∑ j : J, star (x i) * (E i j * x j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hprod : ‖x i‖ * ‖x j‖ ≤ (star x ⬝ᵥ x).re := by
    have hi := norm_sq_le_star_dotProduct_re x i
    have hj := norm_sq_le_star_dotProduct_re x j
    nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
  calc ‖star (x i) * (E i j * x j)‖
      = ‖E i j‖ * (‖x i‖ * ‖x j‖) := by
        rw [norm_mul, norm_mul, norm_star]
        ring
    _ ≤ ‖E i j‖ * (star x ⬝ᵥ x).re :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Asymptotic channel hardening limit (Eq. (34), $M \times L \to \infty$): if
$(ML)^{-1} \mathbf{H}_{RU,L}^H \mathbf{H}_{RU,L} \to \mathbf{I}_K$,
$(ML)^{-1} \mathbf{H}_{BR,L}^H \mathbf{H}_{BR,L} \to \mathbf{I}_{NN_a}$, and the RIS reflection
aligns $\mathbf{Q}_L \mathbf{H}_{BR,L} \mathbf{v} = \mathbf{H}_{RU,L} \mathbf{u}_L$, then
$(ML)^{-2} \|\mathbf{H}_{RU,L}^H \mathbf{Q}_L \mathbf{H}_{BR,L} \mathbf{v}\|^2 \to
\|\mathbf{v}\|^2$ as $L \to \infty$. -/
theorem tendsto_reflectedChannel_power_div_sq_of_hardening {K M N Na : ℕ} (hM : 0 < M)
    (H_RU : ∀ L : ℕ, Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : ∀ L : ℕ, Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (θ : ∀ L : ℕ, Fin M × Fin L → ℝ)
    (v : Fin N × Fin Na → ℂ) (u : ℕ → Fin K → ℂ)
    (hHRU : Filter.Tendsto
      (fun L : ℕ ↦ (((M : ℂ) * (L : ℂ))⁻¹) • ((H_RU L)ᴴ * H_RU L))
      Filter.atTop (nhds (1 : Matrix (Fin K) (Fin K) ℂ)))
    (hHBR : Filter.Tendsto
      (fun L : ℕ ↦ (((M : ℂ) * (L : ℂ))⁻¹) • ((H_BR L)ᴴ * H_BR L))
      Filter.atTop (nhds (1 : Matrix (Fin N × Fin Na) (Fin N × Fin Na) ℂ)))
    (hAlign : ∀ L : ℕ, phaseShiftMatrix (θ L) *ᵥ (H_BR L *ᵥ v) = H_RU L *ᵥ (u L)) :
    Filter.Tendsto
      (fun L : ℕ ↦ (((M : ℝ) * (L : ℝ)) ^ 2)⁻¹ *
        (star (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v) ⬝ᵥ
          (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v)).re)
      Filter.atTop (nhds (star v ⬝ᵥ v).re) := by
  let G : ℕ → Matrix (Fin K) (Fin K) ℂ :=
    fun L ↦ (((M : ℂ) * (L : ℂ))⁻¹) • ((H_RU L)ᴴ * H_RU L)
  let B : ℕ → Matrix (Fin N × Fin Na) (Fin N × Fin Na) ℂ :=
    fun L ↦ (((M : ℂ) * (L : ℂ))⁻¹) • ((H_BR L)ᴴ * H_BR L)
  let ε₁ : ℕ → ℝ :=
    fun L ↦ ∑ i : Fin K, ∑ j : Fin K, ‖G L i j - (1 : Matrix (Fin K) (Fin K) ℂ) i j‖
  let ε₂ : ℕ → ℝ :=
    fun L ↦ ∑ i : Fin K, ∑ j : Fin K,
      ‖((G L)ᴴ * G L) i j - (1 : Matrix (Fin K) (Fin K) ℂ) i j‖
  let εB : ℕ → ℝ :=
    fun L ↦ ∑ i : Fin N × Fin Na, ∑ j : Fin N × Fin Na,
      ‖B L i j - (1 : Matrix (Fin N × Fin Na) (Fin N × Fin Na) ℂ) i j‖
  let nu : ℕ → ℝ := fun L ↦ (star (u L) ⬝ᵥ u L).re
  let nv : ℝ := (star v ⬝ᵥ v).re
  let b : ℕ → ℝ := fun L ↦ (star v ⬝ᵥ (B L *ᵥ v)).re
  let f : ℕ → ℝ := fun L ↦ (((M : ℝ) * (L : ℝ)) ^ 2)⁻¹ *
    (star (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v) ⬝ᵥ
      (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v)).re
  have hε₁ : Filter.Tendsto ε₁ Filter.atTop (nhds 0) := tendsto_sum_norm_sub_one hHRU
  have hε₂ : Filter.Tendsto ε₂ Filter.atTop (nhds 0) :=
    tendsto_sum_norm_sub_one (tendsto_conjTranspose_mul_self_of_tendsto_one hHRU)
  have hεB : Filter.Tendsto εB Filter.atTop (nhds 0) := tendsto_sum_norm_sub_one hHBR
  have hb_sub : Filter.Tendsto (fun L : ℕ ↦ b L - nv) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun L ↦ ?_) (by simpa using hεB.mul (tendsto_const_nhds (x := nv)))
    have hdiff : b L - nv = (star v ⬝ᵥ ((B L - 1) *ᵥ v)).re := by
      simp only [b, nv, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    rw [Real.norm_eq_abs, hdiff]
    exact abs_re_star_dotProduct_mulVec_le (B L - 1) v
  have hb : Filter.Tendsto b Filter.atTop (nhds nv) := by
    have h := hb_sub.add (tendsto_const_nhds (x := nv))
    simpa using h
  have h_quad_eq : ∀ L : ℕ, 1 ≤ L → (star (u L) ⬝ᵥ (G L *ᵥ u L)).re = b L := by
    intro L hL
    have hc : ((M : ℂ) * (L : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos hM (Nat.succ_le_iff.mp hL)).ne'
    have hinner :
        star (H_RU L *ᵥ u L) ⬝ᵥ (H_RU L *ᵥ u L) =
          star (phaseShiftMatrix (θ L) *ᵥ (H_BR L *ᵥ v)) ⬝ᵥ
            (phaseShiftMatrix (θ L) *ᵥ (H_BR L *ᵥ v)) := by
      rw [hAlign L]
    have hlhs :
        star (H_RU L *ᵥ u L) ⬝ᵥ (H_RU L *ᵥ u L) =
          star (u L) ⬝ᵥ (((H_RU L)ᴴ * H_RU L) *ᵥ u L) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.dotProduct_mulVec]
    have hrhs :
        star (phaseShiftMatrix (θ L) *ᵥ (H_BR L *ᵥ v)) ⬝ᵥ
            (phaseShiftMatrix (θ L) *ᵥ (H_BR L *ᵥ v)) =
          star v ⬝ᵥ (((H_BR L)ᴴ * H_BR L) *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        conjTranspose_mul_phaseShiftMatrix, Matrix.vecMul_one, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    have hscaled :
        (((M : ℂ) * (L : ℂ))⁻¹) * (star (u L) ⬝ᵥ (((H_RU L)ᴴ * H_RU L) *ᵥ u L)) =
          (((M : ℂ) * (L : ℂ))⁻¹) * (star v ⬝ᵥ (((H_BR L)ᴴ * H_BR L) *ᵥ v)) := by
      rw [← hlhs, ← hrhs, hinner]
    have hG_vec :
        (((M : ℂ) * (L : ℂ))⁻¹) * (star (u L) ⬝ᵥ (((H_RU L)ᴴ * H_RU L) *ᵥ u L)) =
          star (u L) ⬝ᵥ (G L *ᵥ u L) := by
      simp only [G, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hB_vec :
        (((M : ℂ) * (L : ℂ))⁻¹) * (star v ⬝ᵥ (((H_BR L)ᴴ * H_BR L) *ᵥ v)) =
          star v ⬝ᵥ (B L *ᵥ v) := by
      simp only [B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hfull : star (u L) ⬝ᵥ (G L *ᵥ u L) = star v ⬝ᵥ (B L *ᵥ v) := by
      rw [← hG_vec, ← hB_vec, hscaled]
    exact congrArg Complex.re hfull
  have hf_eq : ∀ L : ℕ, 1 ≤ L → f L = (star (u L) ⬝ᵥ (((G L)ᴴ * G L) *ᵥ u L)).re := by
    intro L hL
    have hc : ((M : ℂ) * (L : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos hM (Nat.succ_le_iff.mp hL)).ne'
    have hc_real : ((M : ℝ) * (L : ℝ)) ≠ 0 := by
      exact_mod_cast (mul_pos hM (Nat.succ_le_iff.mp hL)).ne'
    have hgram_eq : (H_RU L)ᴴ * H_RU L = ((M : ℂ) * (L : ℂ)) • G L := by
      simp only [G, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hy :
        reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v =
          ((M : ℂ) * (L : ℂ)) • (G L *ᵥ u L) := by
      rw [reflectedChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hAlign L, Matrix.mulVec_mulVec, hgram_eq, Matrix.smul_mulVec]
    have hdot :
        star (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v) ⬝ᵥ
            (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v) =
          (((M : ℂ) * (L : ℂ)) ^ 2) * (star (u L) ⬝ᵥ (((G L)ᴴ * G L) *ᵥ u L)) := by
      rw [hy, star_smul, smul_dotProduct, dotProduct_smul, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
      have hstar_c : star ((M : ℂ) * (L : ℂ)) = (M : ℂ) * (L : ℂ) := by simp
      rw [hstar_c, smul_eq_mul, smul_eq_mul]
      ring
    have hre_dot :
        (star (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v) ⬝ᵥ
            (reflectedChannel (H_RU L) (phaseShiftMatrix (θ L)) (H_BR L) *ᵥ v)).re =
          ((M : ℝ) * (L : ℝ)) ^ 2 * (star (u L) ⬝ᵥ (((G L)ᴴ * G L) *ᵥ u L)).re := by
      rw [hdot]
      have hc2 : ((M : ℂ) * (L : ℂ)) ^ 2 = ((((M : ℝ) * (L : ℝ)) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc2, Complex.re_ofReal_mul]
    simp only [f, hre_dot, inv_mul_cancel_left₀ (pow_ne_zero 2 hc_real)]
  have h_nu_bound : ∀ᶠ L : ℕ in Filter.atTop, 1 ≤ L ∧ nu L ≤ 2 * (nv + 1) := by
    have h1 : ∀ᶠ L : ℕ in Filter.atTop, 1 ≤ L := Filter.eventually_ge_atTop 1
    have h2 : ∀ᶠ L : ℕ in Filter.atTop, ε₁ L ≤ 1 / 2 := by
      refine (Metric.tendsto_nhds.mp hε₁ (1 / 2) (by norm_num)).mono fun L hL ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)] at hL
      exact hL.le
    have h3 : ∀ᶠ L : ℕ in Filter.atTop, b L ≤ nv + 1 := by
      refine (Metric.tendsto_nhds.mp hb 1 zero_lt_one).mono fun L hL ↦ ?_
      rw [Real.dist_eq] at hL
      linarith [(abs_lt.mp hL).2]
    refine (h1.and (h2.and h3)).mono fun L ⟨hL1, hεL, hbL⟩ ↦ ⟨hL1, ?_⟩
    have hnu_nn : 0 ≤ nu L := star_dotProduct_re_nonneg (u L)
    have hdiff : b L - nu L = (star (u L) ⬝ᵥ ((G L - 1) *ᵥ u L)).re := by
      rw [← h_quad_eq L hL1]
      simp only [nu, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have habs : |b L - nu L| ≤ ε₁ L * nu L := by
      rw [hdiff]
      exact abs_re_star_dotProduct_mulVec_le (G L - 1) (u L)
    have hhalf : ε₁ L * nu L ≤ (1 / 2) * nu L := mul_le_mul_of_nonneg_right hεL hnu_nn
    linarith [(abs_le.mp (habs.trans hhalf)).1]
  have hnu_sub : Filter.Tendsto (fun L : ℕ ↦ b L - nu L) Filter.atTop (nhds 0) := by
    let a₁ : ℕ → ℝ := fun L ↦
      if 1 ≤ L ∧ nu L ≤ 2 * (nv + 1) then ε₁ L * (2 * (nv + 1)) else ‖b L - nu L‖
    have ha₁_lim : Filter.Tendsto a₁ Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_
        (by simpa using hε₁.mul (tendsto_const_nhds (x := 2 * (nv + 1))))
      exact h_nu_bound.mono fun L hL ↦ by simp [a₁, hL]
    refine squeeze_zero_norm (fun L ↦ ?_) ha₁_lim
    by_cases hL : 1 ≤ L ∧ nu L ≤ 2 * (nv + 1)
    · simp only [a₁, hL, Real.norm_eq_abs]
      have hdiff : b L - nu L = (star (u L) ⬝ᵥ ((G L - 1) *ᵥ u L)).re := by
        rw [← h_quad_eq L hL.1]
        simp only [nu, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      have hε_nn : 0 ≤ ε₁ L :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      rw [hdiff]
      exact (abs_re_star_dotProduct_mulVec_le (G L - 1) (u L)).trans
        (mul_le_mul_of_nonneg_left hL.2 hε_nn)
    · simp [a₁, hL]
  have hnu : Filter.Tendsto nu Filter.atTop (nhds nv) := by
    have h := hb.sub hnu_sub
    simpa using h
  have hf_sub : Filter.Tendsto (fun L : ℕ ↦ f L - nu L) Filter.atTop (nhds 0) := by
    let a₂ : ℕ → ℝ := fun L ↦
      if 1 ≤ L ∧ nu L ≤ 2 * (nv + 1) then ε₂ L * (2 * (nv + 1)) else ‖f L - nu L‖
    have ha₂_lim : Filter.Tendsto a₂ Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_
        (by simpa using hε₂.mul (tendsto_const_nhds (x := 2 * (nv + 1))))
      exact h_nu_bound.mono fun L hL ↦ by simp [a₂, hL]
    refine squeeze_zero_norm (fun L ↦ ?_) ha₂_lim
    by_cases hL : 1 ≤ L ∧ nu L ≤ 2 * (nv + 1)
    · simp only [a₂, hL, Real.norm_eq_abs]
      have hdiff : f L - nu L = (star (u L) ⬝ᵥ (((G L)ᴴ * G L - 1) *ᵥ u L)).re := by
        rw [hf_eq L hL.1]
        simp only [nu, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      have hε_nn : 0 ≤ ε₂ L :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      rw [hdiff]
      exact (abs_re_star_dotProduct_mulVec_le ((G L)ᴴ * G L - 1) (u L)).trans
        (mul_le_mul_of_nonneg_left hL.2 hε_nn)
    · simp [a₂, hL]
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds nv) := by
    have h := hnu.add hf_sub
    simpa using h
  exact hf_lim

end Papers.arxiv_2011_08473

end
