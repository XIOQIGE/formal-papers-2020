module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.SecurityPrivacyTradeoff
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.LinearAlgebra.Matrix.KroneckerPinv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Optimal Noisy Mechanism Design (SDP) and Power Network Simulation Example

Formalization of Section 5.1 (Eqs. (39), (40), Lemma 5.4, `main.tex:1339-1385`)
and Section 6 (Eqs. (41), (42), IEEE 39-bus 10-generator mechanism hierarchy
and noise-only monotonicity `main.tex:1388-1521`) of Katewa, Anguluri, and Pasqualetti
(`arXiv:2006.13416v1`):

- **SDP Trace Reformulation (`main.tex:1339-1385`)**:
  - `privTraceOffset`, `privTraceWeight`, `privTraceWeight_posSemidef`, and
    `sdpTraceLemma_privacy`: affine decomposition
    $\mathrm{Tr}(\Sigma_{e_i}) = g_i + T \cdot \mathrm{Tr}(G_i \Sigma_{\tilde{r}_i})$ with
    $G_i = ((S_i C_i)^+)^T (S_i C_i)^+ \ge 0$.
  - `snrBlockDiagSum`, `snrGainMatrix`, `snrTraceWeight`, `snrTraceOffset`,
    `snrTraceWeight_posSemidef`, and `sdpTraceLemma_snrPinv`: affine decomposition
    $\mathrm{Tr}(\Lambda^+) = l_1 + \mathrm{Tr}(L_1 \Sigma_{\tilde{r}_{-1}})$ with
    $L_1 = K_1^T D_1 K_1 \ge 0$.
  - `IsSdpPrivacyFeasible`, `sdpPrivacyObjective`, `sdp_feasible_mono_threshold`, and
    `sdp_opt_monotone_in_privacy_level`: monotonicity of the optimal SDP objective in the minimum
    desired privacy thresholds $\epsilon_i'$.
- **Swing-Equation Power Network & Mechanism Hierarchy (`main.tex:1388-1521`)**:
  - `swingEquationLaplacian`, `swingEquationLaplacian_isSymm`,
    `swingEquationLaplacian_posSemidef`, `swingPowerFlowCoupling`,
    `swingPowerFlowCoupling_symm`, `swingEquationLaplacian_powerFlow_posSemidef`,
    `swingContinuousStateMatrix`, `swingContinuousAttackMatrix`, `swingSampledStateMatrix`,
    `swingSampledAttackMatrix`, `swingContinuousStateMatrix_mul_sampledAttackMatrix`,
    `simSampleTime`, `simHorizon`.
  - Three IEEE 39-bus privacy mechanisms $\mathcal{M}^{(0)}, \mathcal{M}^{(1)}, \mathcal{M}^{(2)}$
    (`simMech₂_0`, `simMech₃_0`, `simMech₂_1`, `simMech₃_1`, `simMech₂_2`, `simMech₃_2`) and
    certified privacy ordering $\mathcal{M}^{(2)} \ge \mathcal{M}^{(1)} \ge \mathcal{M}^{(0)}$
    (`simExample_mechanism_chain`).
  - Noise-only $\sigma$-parameterized mechanisms `simNoiseOnlyMech₂`, `simNoiseOnlyMech₃` with
    privacy ordering `simNoiseOnly_morePrivate_of_le` and strict security–privacy trade-off
    `simNoiseOnly_strict_tradeoff`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory TauCeti.Probability
open scoped Kronecker MatrixOrder NNReal

/-! ### 1. Section 5.1: Semidefinite Optimization Trace Formulas -/

section SdpTraceFormulas

private lemma vecMul_mul_injective {m p n : Type*} [Fintype m] [Fintype p]
    {A : Matrix m p ℝ} {B : Matrix p n ℝ}
    (hA : Function.Injective A.vecMul) (hB : Function.Injective B.vecMul) :
    Function.Injective (A * B).vecMul := by
  intro v w hvw
  have h1 : (v ᵥ* A) ᵥ* B = (w ᵥ* A) ᵥ* B := by
    simpa only [Matrix.vecMul_vecMul] using hvw
  exact hA (hB h1)

private lemma one_kronecker_vecMul_injective {ι p q : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype p]
    {A : Matrix p q ℝ} (hA : Function.Injective A.vecMul) :
    Function.Injective ((1 : Matrix ι ι ℝ) ⊗ₖ A).vecMul := by
  have hker :
      ∀ v : ι × p → ℝ, v ᵥ* ((1 : Matrix ι ι ℝ) ⊗ₖ A) = 0 → v = 0 := by
    intro v hv
    ext ⟨t, i⟩
    have ht : (fun r ↦ v (t, r)) ᵥ* A = 0 := by
      ext j
      have htj := congrFun hv (t, j)
      simp only [vecMul, dotProduct, Fintype.sum_prod_type, kronecker_apply, Pi.zero_apply] at htj
      rw [Finset.sum_eq_single t] at htj
      · simpa [vecMul, dotProduct, one_apply_eq] using htj
      · intro s _ hst
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [one_apply_ne hst]
      · intro ht_mem
        exact absurd (Finset.mem_univ t) ht_mem
    have h0 := hA (ht.trans (zero_vecMul A).symm)
    exact congrFun h0 i
  intro v w hvw
  have hsub : (v - w) ᵥ* ((1 : Matrix ι ι ℝ) ⊗ₖ A) = 0 := by
    rw [sub_vecMul]
    exact sub_eq_zero.mpr hvw
  exact sub_eq_zero.mp (hker (v - w) hsub)

private lemma blockDiagonal'_vecMul_injective {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I → Type*} [∀ j, Fintype (p j)]
    {A : ∀ j : I, Matrix (p j) (q j) ℝ}
    (hA : ∀ j : I, Function.Injective (A j).vecMul) :
    Function.Injective (Matrix.blockDiagonal' A).vecMul := by
  have hker :
      ∀ v : ((j : I) × p j) → ℝ, v ᵥ* Matrix.blockDiagonal' A = 0 → v = 0 := by
    intro v hv
    ext ⟨j, i⟩
    have hj : (fun r ↦ v ⟨j, r⟩) ᵥ* A j = 0 := by
      ext k
      have hjk := congrFun hv ⟨j, k⟩
      simp only [vecMul, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        blockDiagonal'_apply, Pi.zero_apply] at hjk
      rw [Finset.sum_eq_single j] at hjk
      · simpa [vecMul, dotProduct] using hjk
      · intro s _ hsj
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hsj]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
    have h0 := hA j (hj.trans (zero_vecMul (A j)).symm)
    exact congrFun h0 i
  intro v w hvw
  have hsub : (v - w) ᵥ* Matrix.blockDiagonal' A = 0 := by
    rw [sub_vecMul]
    exact sub_eq_zero.mpr hvw
  exact sub_eq_zero.mp (hker (v - w) hsub)

private lemma one_kronecker_add {ι m n : Type*} [DecidableEq ι] (A B : Matrix m n ℝ) :
    (1 : Matrix ι ι ℝ) ⊗ₖ (A + B) =
      (1 : Matrix ι ι ℝ) ⊗ₖ A + (1 : Matrix ι ι ℝ) ⊗ₖ B := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp [mul_add]

private lemma trace_one_kronecker {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m m ℝ) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ A).trace = (Fintype.card ι : ℝ) * A.trace := by
  rw [Matrix.trace_kronecker, Matrix.trace_one]

/-- Baseline estimation error covariance trace $g_i = \mathrm{Tr}(H_i^+ (I_T \otimes
(S_i \Sigma_{v_i} S_i^T)) (H_i^+)^T)$ in the absence of artificial privacy noise
(`main.tex:1350`). -/
@[expose] noncomputable def privTraceOffset {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ) : ℝ :=
  let H := subsysObsMatrix mech C T
  (H.pinv * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * covV * mech.Sᵀ)) * H.pinvᵀ).trace

/-- Positive semidefinite trace weight matrix $G_i = ((S_i C_i)^+)^T (S_i C_i)^+$ for the
privacy constraint $\mathrm{Tr}(\Sigma_{e_i}) = g_i + T \cdot \mathrm{Tr}(G_i \Sigma_{\tilde{r}_i})$
(`main.tex:1351`). -/
@[expose] noncomputable def privTraceWeight {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) : Matrix m m ℝ :=
  (mech.S * C).pinvᵀ * (mech.S * C).pinv

/-- The privacy constraint trace weight $G_i = ((S_i C_i)^+)^T (S_i C_i)^+$ is positive
semidefinite (`main.tex:1351`, `1381`). -/
theorem privTraceWeight_posSemidef {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) :
    (privTraceWeight mech C).PosSemidef := by
  rw [privTraceWeight]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self (mech.S * C).pinv)

/-- **Section 5.1 Lemma 5.4 (privacy constraint, `main.tex:1350-1363`)**: if $C_i$ has full row
rank and $\Sigma_{v_i} > 0$, then
$\mathrm{Tr}(\Sigma_{e_i}) = g_i + T \cdot \mathrm{Tr}(G_i \Sigma_{\tilde{r}_i})$. -/
theorem sdpTraceLemma_privacy {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq m]
    (mech : PrivacyMechanism p m) {C : Matrix p n ℝ} (hC : Function.Injective C.vecMul)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    (subsysEstErrorCov mech C covV T).trace =
      privTraceOffset mech C covV T +
        (T : ℝ) * (privTraceWeight mech C * mech.covRTil).trace := by
  classical
  have hSC : Function.Injective (mech.S * C).vecMul := vecMul_mul_injective mech.hS hC
  have hH : Function.Injective (subsysObsMatrix mech C T).vecMul :=
    one_kronecker_vecMul_injective hSC
  have hSig : (subsysSharedNoiseCov mech covV T).PosDef :=
    subsysSharedNoiseCov_posDef mech hCovV T
  let H := subsysObsMatrix mech C T
  have hCovErr :
      subsysEstErrorCov mech C covV T =
        H.pinv * subsysSharedNoiseCov mech covV T * H.pinvᵀ := by
    rw [subsysEstErrorCov_def, subsysGramMatrix_def]
    exact gram_inv_pinv_eq H hSig hH
  have hNoiseSplit :
      subsysSharedNoiseCov mech covV T =
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * covV * mech.Sᵀ)) +
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.covRTil) := by
    rw [subsysSharedNoiseCov_def, one_kronecker_add]
  have hHpinv :
      H.pinv = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C).pinv := by
    rw [show H = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C) from rfl,
      Matrix.pinv_kronecker, Matrix.pinv_one]
  have hNoiseTerm :
      H.pinv * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.covRTil) * H.pinvᵀ =
        (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
          ((mech.S * C).pinv * mech.covRTil * (mech.S * C).pinvᵀ) := by
    rw [hHpinv, ← Matrix.kroneckerMap_transpose, transpose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hCovErr, hNoiseSplit, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hNoiseTerm,
    trace_one_kronecker, Fintype.card_fin]
  have hcyc :
      ((mech.S * C).pinv * mech.covRTil * (mech.S * C).pinvᵀ).trace =
        (privTraceWeight mech C * mech.covRTil).trace := by
    calc ((mech.S * C).pinv * mech.covRTil * (mech.S * C).pinvᵀ).trace
        = ((mech.S * C).pinvᵀ * ((mech.S * C).pinv * mech.covRTil)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (privTraceWeight mech C * mech.covRTil).trace := by
            rw [privTraceWeight, Matrix.mul_assoc]
  rw [hcyc]
  rfl

/-- Sum $D_1 = \sum_{t=1}^T D_{1,t} \in \mathbb{R}^{n_1 \times n_1}$ of the diagonal blocks of
the orthogonal projector $(M^T F_a)^+ (M^T F_a)$ (`main.tex:1342-1344`). -/
@[expose] noncomputable def snrBlockDiagSum {n₁ nRest p₁ r₁ k : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) :
    Matrix n₁ n₁ ℝ :=
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let P₁ := M₁.pinv * M₁
  ∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)

/-- Coupling gain matrix $K_1 = B_1 (S_{-1} C_{-1})^+$ mapping aggregated shared observations to
Subsystem 1's state space (`main.tex:1347`). -/
@[expose] noncomputable def snrGainMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) :
    Matrix n₁ ((j : I) × m j) ℝ :=
  sys.B₁ * (aggSelectionMatrix mech * aggOutputMatrix C).pinv

/-- Positive semidefinite SDP objective weight matrix $L_1 = K_1^T D_1 K_1$ in
$\mathrm{Tr}(\Lambda^+) = l_1 + \mathrm{Tr}(L_1 \Sigma_{\tilde{r}_{-1}})$ (`main.tex:1347`). -/
@[expose] noncomputable def snrTraceWeight {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) :
    Matrix ((j : I) × m j) ((j : I) × m j) ℝ :=
  let K₁ := snrGainMatrix sys mech C
  K₁ᵀ * snrBlockDiagSum sys T M * K₁

/-- Baseline SNR pseudoinverse trace $l_1$ independent of the artificial privacy noise covariances
$\Sigma_{\tilde{r}_{-1}}$ (`main.tex:1348-1349`). -/
@[expose] noncomputable def snrTraceOffset {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) : ℝ :=
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let P₁ := M₁.pinv * M₁
  let K₁ := snrGainMatrix sys mech C
  (M₁.pinv * Mᵀ * localNoiseCov sys T * M * M₁.pinvᵀ).trace +
    (P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
      (K₁ * aggSelectionMatrix mech * aggMeasNoiseCov covV *
        (aggSelectionMatrix mech)ᵀ * K₁ᵀ))).trace

/-- The SDP objective weight matrix $L_1 = K_1^T D_1 K_1$ is positive semidefinite
(`main.tex:1347`, `1380`). -/
theorem snrTraceWeight_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) :
    (snrTraceWeight sys mech C T M).PosSemidef := by
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let P₁ := M₁.pinv * M₁
  have hP₁_psd : P₁.PosSemidef := by
    have hP₁_symm : P₁ᵀ = P₁ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul M₁).eq
    have h1 : P₁ = P₁ᵀ * P₁ := by
      rw [hP₁_symm]
      calc P₁ = M₁.pinv * M₁ := rfl
        _ = (M₁.pinv * M₁ * M₁.pinv) * M₁ := by rw [pinv_mul_self_mul_pinv]
        _ = P₁ * P₁ := by simp only [P₁, Matrix.mul_assoc]
    rw [h1]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P₁
  have hD₁_psd : (snrBlockDiagSum sys T M).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · change (snrBlockDiagSum sys T M)ᴴ = snrBlockDiagSum sys T M
      rw [conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [snrBlockDiagSum, Matrix.transpose_apply, Matrix.sum_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsym := hP₁_psd.isHermitian.eq
      rw [conjTranspose_eq_transpose_of_trivial] at hsym
      change P₁ᵀ (t, i) (t, j) = P₁ (t, i) (t, j)
      exact congrFun (congrFun hsym (t, i)) (t, j)
    · intro x
      simp only [snrBlockDiagSum, sum_mulVec, dotProduct_sum, star_trivial]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      let xt : Fin T × n₁ → ℝ := fun si ↦ if si.1 = t then x si.2 else 0
      have hquad :
          x ⬝ᵥ ((Matrix.of fun i j ↦ P₁ (t, i) (t, j)) *ᵥ x) = xt ⬝ᵥ (P₁ *ᵥ xt) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.of_apply, xt]
        rw [Finset.sum_eq_single t]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst
            simp [hst]
          · intro ht
            exact absurd (Finset.mem_univ t) ht
        · intro s _ hst
          simp [hst]
        · intro ht
          exact absurd (Finset.mem_univ t) ht
      rw [hquad]
      simpa only [star_trivial] using hP₁_psd.dotProduct_mulVec_nonneg xt
  rw [snrTraceWeight]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hD₁_psd.conjTranspose_mul_mul_same (snrGainMatrix sys mech C)

private lemma trace_proj_mul_one_kronecker {T : ℕ} {n₁ : Type*} [Fintype n₁]
    (P₁ : Matrix (Fin T × n₁) (Fin T × n₁) ℝ) (A : Matrix n₁ n₁ ℝ) :
    (P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ A)).trace =
      ((∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)) * A).trace := by
  classical
  have hL :
      (P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ A)).trace =
        ∑ t : Fin T, ∑ i : n₁, ∑ j : n₁, P₁ (t, i) (t, j) * A j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single t]
    · simp only [one_apply_eq, one_mul]
    · intro s _ hst
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [one_apply_ne hst]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hR :
      ((∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)) * A).trace =
        ∑ t : Fin T, ∑ i : n₁, ∑ j : n₁, P₁ (t, i) (t, j) * A j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply,
      Finset.sum_mul]
    calc (∑ i : n₁, ∑ j : n₁, ∑ t : Fin T, P₁ (t, i) (t, j) * A j i)
        = ∑ i : n₁, ∑ t : Fin T, ∑ j : n₁, P₁ (t, i) (t, j) * A j i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : n₁, ∑ j : n₁, P₁ (t, i) (t, j) * A j i := Finset.sum_comm
  exact hL.trans hR.symm

/-- **Section 5.1 Lemma 5.4 (SNR pseudoinverse objective, `main.tex:1340-1353`, `1365-1375`)**:
if $F(I)$ and $C_j$ ($j \in \mathcal{S}_{-1}$) have full row rank, $\Sigma_{v_j} > 0$, and $M$ is
an elimination matrix, then
$\mathrm{Tr}(\Lambda^+) = l_1 + \mathrm{Tr}(L_1 \Sigma_{\tilde{r}_{-1}})$. -/
theorem sdpTraceLemma_snrPinv {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁] [DecidableEq k]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    {C : ∀ j : I, Matrix (p j) (n j) ℝ} (hC : ∀ j : I, Function.Injective (C j).vecMul)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    (T : ℕ) {M : Matrix (Fin T × p₁) k ℝ}
    (hFa : Function.Injective (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).vecMul)
    (hM : IsEliminationMatrix sys mech C covV T M) :
    (detSnrMatrix sys mech C covV T M).pinv.trace =
      snrTraceOffset sys mech C covV T M +
        (snrTraceWeight sys mech C T M * aggPrivNoiseCov mech).trace := by
  classical
  let Fa := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let M₁ := Mᵀ * Fa
  let P₁ := M₁.pinv * M₁
  let S_agg := aggSelectionMatrix mech
  let C_agg := aggOutputMatrix C
  let K₁ := snrGainMatrix sys mech C
  have hMt : Function.Injective Mᵀ.vecMul := by
    intro v w hvw
    apply hM.1
    simpa only [Matrix.vecMul_transpose] using hvw
  have hM₁ : Function.Injective M₁.vecMul := vecMul_mul_injective hMt hFa
  have hSigmaP : (processedNoiseCov sys mech C covV T M).PosDef :=
    processedNoiseCov_posDef hCovV hM
  have hLamPinv :
      (detSnrMatrix sys mech C covV T M).pinv =
        M₁.pinv * processedNoiseCov sys mech C covV T M * M₁.pinvᵀ := by
    rw [detSnrMatrix_def]
    exact gram_inv_pinv_eq M₁ hSigmaP hM₁
  have hS_agg : Function.Injective S_agg.vecMul :=
    blockDiagonal'_vecMul_injective fun j ↦ (mech j).hS
  have hC_agg : Function.Injective C_agg.vecMul :=
    blockDiagonal'_vecMul_injective hC
  have hSC_agg : Function.Injective (S_agg * C_agg).vecMul :=
    vecMul_mul_injective hS_agg hC_agg
  have hH : Function.Injective (sharedObsMatrix mech C T).vecMul :=
    one_kronecker_vecMul_injective hSC_agg
  have hHtildePinv :
      (sharedGramMatrix mech C covV T).pinv =
        (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
          ((S_agg * C_agg).pinv *
            (S_agg * aggMeasNoiseCov covV * S_aggᵀ + aggPrivNoiseCov mech) *
            (S_agg * C_agg).pinvᵀ) := by
    rw [sharedGramMatrix_def,
      gram_inv_pinv_eq (sharedObsMatrix mech C T) (sharedNoiseCov_posDef mech hCovV T) hH,
      sharedObsMatrix_def, sharedNoiseCov_def, Matrix.pinv_kronecker, Matrix.pinv_one,
      ← Matrix.kroneckerMap_transpose, transpose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hFx_kron :
      Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ =
        M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁) := by
    rw [impulseToeplitz_eq_mul_kronecker, Matrix.mul_assoc]
  have hFx_t_kron :
      (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M =
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁ᵀ) * M₁ᵀ := by
    simpa only [transpose_mul, transpose_transpose, ← Matrix.kroneckerMap_transpose,
      transpose_one] using congrArg Matrix.transpose hFx_kron
  have hP₁_symm : P₁ᵀ = P₁ := by
    have h := (isHermitian_pinv_mul M₁).eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hP₁_idem : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = M₁.pinv * M₁ * M₁.pinv * M₁ := by simp only [P₁, Matrix.mul_assoc]
      _ = P₁ := by rw [pinv_mul_self_mul_pinv]
  have hSigmaPSplit :
      processedNoiseCov sys mech C covV T M =
        Mᵀ * localNoiseCov sys T * M +
          M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
            (K₁ * S_agg * aggMeasNoiseCov covV * S_aggᵀ * K₁ᵀ)) * M₁ᵀ +
          M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
            (K₁ * aggPrivNoiseCov mech * K₁ᵀ)) * M₁ᵀ := by
    have hmid :
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁) *
            ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
              ((S_agg * C_agg).pinv *
                (S_agg * aggMeasNoiseCov covV * S_aggᵀ + aggPrivNoiseCov mech) *
                (S_agg * C_agg).pinvᵀ)) *
            ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁ᵀ) =
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
            (K₁ * S_agg * aggMeasNoiseCov covV * S_aggᵀ * K₁ᵀ)) +
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
            (K₁ * aggPrivNoiseCov mech * K₁ᵀ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        ← one_kronecker_add]
      congr 1
      dsimp [K₁, snrGainMatrix, S_agg, C_agg]
      simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    calc processedNoiseCov sys mech C covV T M
        = Mᵀ * localNoiseCov sys T * M +
            (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.B₁) *
              (sharedGramMatrix mech C covV T).pinv *
              ((impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M) := by
            rw [processedNoiseCov_def]
            simp only [Matrix.mul_assoc]
      _ = Mᵀ * localNoiseCov sys T * M +
            M₁ * (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁) *
              ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
                ((S_agg * C_agg).pinv *
                  (S_agg * aggMeasNoiseCov covV * S_aggᵀ + aggPrivNoiseCov mech) *
                  (S_agg * C_agg).pinvᵀ)) *
              ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.B₁ᵀ)) * M₁ᵀ := by
            rw [hFx_kron, hFx_t_kron, hHtildePinv]
            simp only [Matrix.mul_assoc]
      _ = Mᵀ * localNoiseCov sys T * M +
            M₁ * (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
              (K₁ * S_agg * aggMeasNoiseCov covV * S_aggᵀ * K₁ᵀ)) +
            ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
              (K₁ * aggPrivNoiseCov mech * K₁ᵀ))) * M₁ᵀ := by
            rw [hmid]
      _ = Mᵀ * localNoiseCov sys T * M +
            M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
              (K₁ * S_agg * aggMeasNoiseCov covV * S_aggᵀ * K₁ᵀ)) * M₁ᵀ +
            M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
              (K₁ * aggPrivNoiseCov mech * K₁ᵀ)) * M₁ᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  have hproj_trace :
      ∀ B : Matrix n₁ n₁ ℝ,
        (M₁.pinv * (M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * M₁ᵀ) * M₁.pinvᵀ).trace =
          (P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B)).trace := by
    intro B
    have hprod :
        M₁.pinv * (M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * M₁ᵀ) * M₁.pinvᵀ =
          P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * P₁ := by
      calc M₁.pinv * (M₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * M₁ᵀ) * M₁.pinvᵀ
          = (M₁.pinv * M₁) * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * (M₁ᵀ * M₁.pinvᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) * P₁ := by
              rw [← transpose_mul, hP₁_symm]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP₁_idem]
  rw [hLamPinv, hSigmaPSplit]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
  have h1 := hproj_trace (K₁ * S_agg * aggMeasNoiseCov covV * S_aggᵀ * K₁ᵀ)
  have h2 := hproj_trace (K₁ * aggPrivNoiseCov mech * K₁ᵀ)
  simp only [Matrix.mul_assoc] at h1 h2
  have hL_cyc :
      (P₁ * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (K₁ * (aggPrivNoiseCov mech * K₁ᵀ)))).trace =
        (snrTraceWeight sys mech C T M * aggPrivNoiseCov mech).trace := by
    rw [trace_proj_mul_one_kronecker]
    calc ((∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)) *
            (K₁ * (aggPrivNoiseCov mech * K₁ᵀ))).trace
        = ((∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)) *
            (K₁ * aggPrivNoiseCov mech) * K₁ᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (K₁ᵀ * ((∑ t : Fin T, Matrix.of fun i j ↦ P₁ (t, i) (t, j)) *
            (K₁ * aggPrivNoiseCov mech))).trace := Matrix.trace_mul_comm _ _
      _ = (snrTraceWeight sys mech C T M * aggPrivNoiseCov mech).trace := by
            simp only [snrTraceWeight, snrBlockDiagSum, K₁, P₁, M₁, Fa, Matrix.mul_assoc]
  rw [h1, h2, hL_cyc]
  simp only [snrTraceOffset, K₁, S_agg, P₁, M₁, Fa, Matrix.mul_assoc]

/-- Feasibility predicate for the semidefinite privacy design problem (Eq. (39),
`main.tex:1333-1336`): the artificial noise covariances $\{\Sigma_{\tilde{r}_j}\}_{j \in
\mathcal{S}_{-1}}$ are positive semidefinite and achieve $\mathrm{Tr}(\Sigma_{e_j}) \ge
\epsilon_j'$ for every $j \in \mathcal{S}_{-1}$. -/
@[expose] noncomputable def IsSdpPrivacyFeasible {I : Type*} {n p m : I → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (epsPrime : I → ℝ) (covRTil : ∀ j : I, Matrix (m j) (m j) ℝ) : Prop :=
  ∀ j : I, ∃ hCovR : (covRTil j).PosSemidef,
    epsPrime j ≤
      (subsysEstErrorCov
        { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR }
        (C j) (covV j) T).trace

/-- Objective value $\mathrm{Tr}(\Lambda^+)$ of the SDP (Eq. (39), `main.tex:1334`) at a
candidate artificial noise covariance family $\{\Sigma_{\tilde{r}_j}\}$. -/
@[expose] noncomputable def sdpPrivacyObjective {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁] [DecidableEq k]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (covV : ∀ j : I, Matrix (p j) (p j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ)
    (covRTil : ∀ j : I, Matrix (m j) (m j) ℝ) : ℝ :=
  @dite ℝ (∀ j : I, (covRTil j).PosSemidef) (Classical.propDecidable _)
    (fun h ↦
      (detSnrMatrix sys
        (fun j ↦ { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := h j })
        C covV T M).pinv.trace)
    (fun _ ↦ 0)

/-- Tightening the minimum privacy thresholds $\epsilon_j'^{(1)} \le \epsilon_j'^{(2)}$ shrinks
the feasible set of the SDP (Eqs. (39), (40), `main.tex:1378-1385`). -/
theorem sdp_feasible_mono_threshold {I : Type*} {n p m : I → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    {eps₁ eps₂ : I → ℝ} (heps : ∀ j : I, eps₁ j ≤ eps₂ j)
    {covRTil : ∀ j : I, Matrix (m j) (m j) ℝ}
    (hfeas : IsSdpPrivacyFeasible S hS C covV T eps₂ covRTil) :
    IsSdpPrivacyFeasible S hS C covV T eps₁ covRTil := by
  intro j
  obtain ⟨hCovR, hle⟩ := hfeas j
  exact ⟨hCovR, le_trans (heps j) hle⟩

/-- **Monotonicity of optimal SDP cost in privacy level (`main.tex:1506`, Figure 6)**:
increasing the required privacy thresholds $\epsilon_j'^{(1)} \le \epsilon_j'^{(2)}$ increases the
optimal value of $\min \mathrm{Tr}(\Lambda^+)$ whenever the stricter problem is feasible. -/
theorem sdp_opt_monotone_in_privacy_level {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁] [DecidableEq k]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    (T : ℕ) {M : Matrix (Fin T × p₁) k ℝ} (hM_inj : Function.Injective M.mulVec)
    {eps₁ eps₂ : I → ℝ} (heps : ∀ j : I, eps₁ j ≤ eps₂ j)
    (hne₂ : ∃ covRTil, IsSdpPrivacyFeasible S hS C covV T eps₂ covRTil) :
    sInf { val : ℝ | ∃ covRTil, IsSdpPrivacyFeasible S hS C covV T eps₁ covRTil ∧
        val = sdpPrivacyObjective sys S hS C covV T M covRTil } ≤
      sInf { val : ℝ | ∃ covRTil, IsSdpPrivacyFeasible S hS C covV T eps₂ covRTil ∧
        val = sdpPrivacyObjective sys S hS C covV T M covRTil } := by
  classical
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨covRTil, hfeas, rfl⟩
    have hCovR : ∀ j : I, (covRTil j).PosSemidef := fun j ↦ (hfeas j).choose
    rw [sdpPrivacyObjective]
    split_ifs
    let mech' : ∀ j : I, PrivacyMechanism (p j) (m j) :=
      fun j ↦ { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR j }
    have hSigmaP : (processedNoiseCov sys mech' C covV T M).PosDef := by
      have h1 : (Mᵀ * localNoiseCov sys T * M).PosDef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (localNoiseCov_posDef sys T).conjTranspose_mul_mul_same hM_inj
      have hSigmaR : (sharedNoiseCov mech' covV T).PosDef := sharedNoiseCov_posDef mech' hCovV T
      have hHtilde : (sharedGramMatrix mech' C covV T).PosSemidef := by
        rw [sharedGramMatrix_def]
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          hSigmaR.inv.posSemidef.conjTranspose_mul_mul_same (sharedObsMatrix mech' C T)
      have h2 :
          (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ * (sharedGramMatrix mech' C covV T).pinv *
              (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M).PosSemidef := by
        have hconj := hHtilde.pinv.conjTranspose_mul_mul_same
          ((impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M)
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
          Matrix.mul_assoc] using hconj
      rw [processedNoiseCov_def]
      exact h1.add_posSemidef h2
    have hlam_psd : (detSnrMatrix sys mech' C covV T M).PosSemidef := by
      rw [detSnrMatrix_def]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hSigmaP.inv.posSemidef.conjTranspose_mul_mul_same
          (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))
    exact hlam_psd.pinv.trace_nonneg
  · obtain ⟨covRTil, hfeas⟩ := hne₂
    exact ⟨sdpPrivacyObjective sys S hS C covV T M covRTil, covRTil, hfeas, rfl⟩
  · rintro val ⟨covRTil, hfeas, rfl⟩
    exact ⟨covRTil, sdp_feasible_mono_threshold S hS C covV T heps hfeas, rfl⟩

private lemma privTraceOffset_congr_S {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m]
    (mech₁ mech₂ : PrivacyMechanism p m) (hSeq : mech₁.S = mech₂.S)
    (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ) :
    privTraceOffset mech₁ C covV T = privTraceOffset mech₂ C covV T := by
  simp only [privTraceOffset, subsysObsMatrix_def, hSeq]

private lemma privTraceWeight_congr_S {n p m : Type*}
    [Fintype n] [Fintype p] [Fintype m]
    (mech₁ mech₂ : PrivacyMechanism p m) (hSeq : mech₁.S = mech₂.S) (C : Matrix p n ℝ) :
    privTraceWeight mech₁ C = privTraceWeight mech₂ C := by
  simp only [privTraceWeight, hSeq]

private lemma snrTraceOffset_congr_S {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech₁ mech₂ : ∀ j : I, PrivacyMechanism (p j) (m j))
    (hSeq : ∀ j : I, (mech₁ j).S = (mech₂ j).S)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (covV : ∀ j : I, Matrix (p j) (p j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) :
    snrTraceOffset sys mech₁ C covV T M = snrTraceOffset sys mech₂ C covV T M := by
  have hS_agg : aggSelectionMatrix mech₁ = aggSelectionMatrix mech₂ := by
    simp only [aggSelectionMatrix_def]
    congr 1; exact funext hSeq
  simp only [snrTraceOffset, snrGainMatrix, hS_agg]

private lemma snrTraceWeight_congr_S {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech₁ mech₂ : ∀ j : I, PrivacyMechanism (p j) (m j))
    (hSeq : ∀ j : I, (mech₁ j).S = (mech₂ j).S)
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (T : ℕ) (M : Matrix (Fin T × p₁) k ℝ) :
    snrTraceWeight sys mech₁ C T M = snrTraceWeight sys mech₂ C T M := by
  have hS_agg : aggSelectionMatrix mech₁ = aggSelectionMatrix mech₂ := by
    simp only [aggSelectionMatrix_def]
    congr 1; exact funext hSeq
  simp only [snrTraceWeight, snrGainMatrix, hS_agg]

/-- Constraint equivalence between `IsSdpPrivacyFeasible` (Eq. (39)) and the affine trace
inequalities $\mathrm{Tr}(G_j \Sigma_{\tilde{r}_j}) \ge (\epsilon_j' - g_j) / T$ (Eq. (40),
`main.tex:1378-1385`) when $T > 0$, each $C_j$ has full row rank, and $\Sigma_{v_j} > 0$. -/
theorem isSdpPrivacyFeasible_iff_trace {I : Type*} {n p m : I → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    {C : ∀ j : I, Matrix (p j) (n j) ℝ} (hC : ∀ j : I, Function.Injective (C j).vecMul)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    {T : ℕ} (hT : 0 < T) (epsPrime : I → ℝ) (covRTil : ∀ j : I, Matrix (m j) (m j) ℝ) :
    let mech0 : ∀ j : I, PrivacyMechanism (p j) (m j) := fun j ↦
      { S := S j, covRTil := 0, hS := hS j, hCovRTil := Matrix.PosSemidef.zero }
    IsSdpPrivacyFeasible S hS C covV T epsPrime covRTil ↔
      ∀ j : I, (covRTil j).PosSemidef ∧
        (epsPrime j - privTraceOffset (mech0 j) (C j) (covV j) T) / (T : ℝ) ≤
          (privTraceWeight (mech0 j) (C j) * covRTil j).trace := by
  classical
  intro mech0
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨fun hfeas j ↦ ?_, fun htrace j ↦ ?_⟩
  · obtain ⟨hCovR, hle⟩ := hfeas j
    let mechj : PrivacyMechanism (p j) (m j) :=
      { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR }
    have htr := sdpTraceLemma_privacy mechj (hC j) (hCovV j) T
    rw [privTraceOffset_congr_S mechj (mech0 j) rfl,
      privTraceWeight_congr_S mechj (mech0 j) rfl] at htr
    rw [htr] at hle
    exact ⟨hCovR, (div_le_iff₀ hT_pos).mpr (by linarith)⟩
  · obtain ⟨hCovR, hle⟩ := htrace j
    refine ⟨hCovR, ?_⟩
    let mechj : PrivacyMechanism (p j) (m j) :=
      { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR }
    have htr := sdpTraceLemma_privacy mechj (hC j) (hCovV j) T
    rw [privTraceOffset_congr_S mechj (mech0 j) rfl,
      privTraceWeight_congr_S mechj (mech0 j) rfl] at htr
    rw [htr]
    have hmul := (div_le_iff₀ hT_pos).mp hle
    linarith

/-- Objective equivalence between `sdpPrivacyObjective` (Eq. (39)) and the affine trace
functional $l_1 + \mathrm{Tr}(L_1 \Sigma_{\tilde{r}_{-1}})$ (Eq. (40), `main.tex:1378-1385`). -/
theorem sdpPrivacyObjective_eq_trace {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁] [DecidableEq k]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    {C : ∀ j : I, Matrix (p j) (n j) ℝ} (hC : ∀ j : I, Function.Injective (C j).vecMul)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    (T : ℕ) {M : Matrix (Fin T × p₁) k ℝ}
    (hFa : Function.Injective (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).vecMul)
    (hM : ∀ (covRTil : ∀ j : I, Matrix (m j) (m j) ℝ) (hCovR : ∀ j : I, (covRTil j).PosSemidef),
      IsEliminationMatrix sys
        (fun j ↦ { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR j })
        C covV T M)
    {covRTil : ∀ j : I, Matrix (m j) (m j) ℝ} (hCovR : ∀ j : I, (covRTil j).PosSemidef) :
    let mech0 : ∀ j : I, PrivacyMechanism (p j) (m j) := fun j ↦
      { S := S j, covRTil := 0, hS := hS j, hCovRTil := Matrix.PosSemidef.zero }
    sdpPrivacyObjective sys S hS C covV T M covRTil =
      snrTraceOffset sys mech0 C covV T M +
        (snrTraceWeight sys mech0 C T M * Matrix.blockDiagonal' covRTil).trace := by
  classical
  intro mech0
  rw [sdpPrivacyObjective]
  split_ifs
  let mech' : ∀ j : I, PrivacyMechanism (p j) (m j) :=
    fun j ↦ { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR j }
  have htr := sdpTraceLemma_snrPinv sys mech' hC hCovV T hFa (hM covRTil hCovR)
  rw [snrTraceOffset_congr_S sys mech' mech0 (fun _ ↦ rfl),
    snrTraceWeight_congr_S sys mech' mech0 (fun _ ↦ rfl)] at htr
  exact htr

/-- **Exact SDP equivalence Eq. (39) ↔ Eq. (40) (`main.tex:1378-1385`)**:
the original privacy optimization problem (`min Tr(Λ⁺)` subject to `Tr(Σ_{e_j}) ≥ ε_j'`) has the
exact same optimal value as its affine SDP trace reformulation
(`min l₁ + Tr(L₁ Σ_{r̃_{-1}})` subject to `Tr(G_j Σ_{r̃_j}) ≥ (ε_j' - g_j) / T`). -/
theorem sdp_opt_problem_equiv {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k : Type*} {n p m : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k] [DecidableEq n₁] [DecidableEq k]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (S : ∀ j : I, Matrix (m j) (p j) ℝ) (hS : ∀ j : I, Function.Injective (S j).vecMul)
    {C : ∀ j : I, Matrix (p j) (n j) ℝ} (hC : ∀ j : I, Function.Injective (C j).vecMul)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    {T : ℕ} (hT : 0 < T) {M : Matrix (Fin T × p₁) k ℝ}
    (hFa : Function.Injective (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).vecMul)
    (hM : ∀ (covRTil : ∀ j : I, Matrix (m j) (m j) ℝ) (hCovR : ∀ j : I, (covRTil j).PosSemidef),
      IsEliminationMatrix sys
        (fun j ↦ { S := S j, covRTil := covRTil j, hS := hS j, hCovRTil := hCovR j })
        C covV T M)
    (epsPrime : I → ℝ) :
    let mech0 : ∀ j : I, PrivacyMechanism (p j) (m j) := fun j ↦
      { S := S j, covRTil := 0, hS := hS j, hCovRTil := Matrix.PosSemidef.zero }
    sInf { val : ℝ | ∃ covRTil, IsSdpPrivacyFeasible S hS C covV T epsPrime covRTil ∧
        val = sdpPrivacyObjective sys S hS C covV T M covRTil } =
      sInf { val : ℝ | ∃ covRTil,
        (∀ j : I, (covRTil j).PosSemidef ∧
          (epsPrime j - privTraceOffset (mech0 j) (C j) (covV j) T) / (T : ℝ) ≤
            (privTraceWeight (mech0 j) (C j) * covRTil j).trace) ∧
        val = snrTraceOffset sys mech0 C covV T M +
          (snrTraceWeight sys mech0 C T M * Matrix.blockDiagonal' covRTil).trace } := by
  classical
  intro mech0
  congr 1
  ext val
  refine ⟨?_, ?_⟩
  · rintro ⟨covRTil, hfeas, rfl⟩
    have htrace := (isSdpPrivacyFeasible_iff_trace S hS hC hCovV hT epsPrime covRTil).mp hfeas
    have hCovR : ∀ j : I, (covRTil j).PosSemidef := fun j ↦ (htrace j).1
    exact ⟨covRTil, htrace, sdpPrivacyObjective_eq_trace sys S hS hC hCovV T hFa hM hCovR⟩
  · rintro ⟨covRTil, htrace, rfl⟩
    have hfeas := (isSdpPrivacyFeasible_iff_trace S hS hC hCovV hT epsPrime covRTil).mpr htrace
    have hCovR : ∀ j : I, (covRTil j).PosSemidef := fun j ↦ (htrace j).1
    exact ⟨covRTil, hfeas, (sdpPrivacyObjective_eq_trace sys S hS hC hCovV T hFa hM hCovR).symm⟩

end SdpTraceFormulas

/-! ### 2. Section 6: Power Network Swing Equations & IEEE 39-Bus Mechanism Hierarchy -/

section SimulationExample

open scoped Matrix.Norms.Operator

/-- Weighted network Laplacian $L_{ij} = -w_{ij}$ ($i \ne j$), $L_{ii} = \sum_{k \ne i} w_{ik}$
from the linearized generator swing equations (Eq. (41), `main.tex:1394-1404`). -/
@[expose] def swingEquationLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j

/-- Symmetry $L^T = L$ of `swingEquationLaplacian` for symmetric couplings $w_{ij} = w_{ji}$. -/
theorem swingEquationLaplacian_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {w : n → n → ℝ} (hw : ∀ i j : n, w i j = w j i) :
    (swingEquationLaplacian w).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [swingEquationLaplacian, hij, Ne.symm hij, hw j i]

/-- Positive semidefiniteness $L \ge 0$ of `swingEquationLaplacian` for symmetric nonnegative
couplings $w_{ij} = w_{ji} \ge 0$ (`main.tex:1401-1404`). -/
theorem swingEquationLaplacian_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {w : n → n → ℝ} (hw_symm : ∀ i j : n, w i j = w j i) (hw_nonneg : ∀ i j : n, 0 ≤ w i j) :
    (swingEquationLaplacian w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change (swingEquationLaplacian w)ᴴ = swingEquationLaplacian w
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (swingEquationLaplacian_isSymm hw_symm).eq
  · intro x
    have hquad :
        (2 : ℝ) * (x ⬝ᵥ (swingEquationLaplacian w *ᵥ x)) =
          ∑ i : n, ∑ j : n, w i j * (x i - x j) ^ 2 := by
      simp only [dotProduct, mulVec, swingEquationLaplacian, Matrix.of_apply]
      have hrow :
          ∀ i : n,
            x i * ∑ j : n, (if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j) * x j =
              ∑ j : n, w i j * (x i * x i - x i * x j) := by
        intro i
        have h1 :
            x i * ∑ j : n, (if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j) * x j =
              (∑ k ∈ Finset.univ.erase i, w i k * (x i * x i)) +
                ∑ j ∈ Finset.univ.erase i, w i j * (-(x i * x j)) := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp only [hij, ↓reduceIte]
            ring
        have h2 :
            ∑ j : n, w i j * (x i * x i - x i * x j) =
              ∑ j ∈ Finset.univ.erase i, (w i j * (x i * x i) + w i j * (-(x i * x j))) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [sub_self, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, h2, Finset.sum_add_distrib]
      simp_rw [hrow, Finset.mul_sum]
      calc ∑ i : n, ∑ j : n, (2 : ℝ) * (w i j * (x i * x i - x i * x j))
          = (∑ i : n, ∑ j : n, w i j * (x i * x i - x i * x j)) +
              (∑ i : n, ∑ j : n, w i j * (x i * x i - x i * x j)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : n, ∑ j : n, w i j * (x i * x i - x i * x j)) +
              (∑ i : n, ∑ j : n, w i j * (x j * x j - x j * x i)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hw_symm j i]
        _ = ∑ i : n, ∑ j : n, w i j * (x i - x j) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    have hnonneg : 0 ≤ (2 : ℝ) * (x ⬝ᵥ (swingEquationLaplacian w *ᵥ x)) := by
      rw [hquad]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hw_nonneg i j) (sq_nonneg _)
    simp only [star_trivial]
    linarith

/-- Linearized synchronous-generator active power-flow coupling weight
$w_{ij} = \frac{E_i E_j}{X_{ij}} \cos(\theta_i - \theta_j)$ (Eq. (42),
`main.tex:1402-1404`). -/
@[expose] noncomputable def swingPowerFlowCoupling {n : Type*}
    (E θ : n → ℝ) (X : n → n → ℝ) (i j : n) : ℝ :=
  E i * E j / X i j * Real.cos (θ i - θ j)

/-- Symmetry $w_{ij} = w_{ji}$ of `swingPowerFlowCoupling` when line reactances are symmetric
($X_{ij} = X_{ji}$). -/
theorem swingPowerFlowCoupling_symm {n : Type*}
    (E θ : n → ℝ) {X : n → n → ℝ} (hX : ∀ i j : n, X i j = X j i) (i j : n) :
    swingPowerFlowCoupling E θ X i j = swingPowerFlowCoupling E θ X j i := by
  simp only [swingPowerFlowCoupling, hX j i, mul_comm (E i) (E j), ← neg_sub (θ j) (θ i),
    Real.cos_neg]

/-- Positive semidefiniteness of the linearized power-network Laplacian
$L = \mathrm{swingEquationLaplacian}(w)$ (Eq. (42), `main.tex:1401-1404`) when line
reactances are symmetric and nonnegative ($X_{ij} = X_{ji} \ge 0$), internal voltages are
nonnegative ($E_i \ge 0$), and equilibrium angle differences satisfy
$|\theta_i - \theta_j| \le \pi / 2$. -/
theorem swingEquationLaplacian_powerFlow_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {E θ : n → ℝ} {X : n → n → ℝ}
    (hE : ∀ i : n, 0 ≤ E i)
    (hX_symm : ∀ i j : n, X i j = X j i)
    (hX_nonneg : ∀ i j : n, 0 ≤ X i j)
    (hθ : ∀ i j : n, |θ i - θ j| ≤ Real.pi / 2) :
    (swingEquationLaplacian (swingPowerFlowCoupling E θ X)).PosSemidef := by
  refine swingEquationLaplacian_posSemidef (swingPowerFlowCoupling_symm E θ hX_symm) fun i j ↦ ?_
  simp only [swingPowerFlowCoupling]
  have hcos : 0 ≤ Real.cos (θ i - θ j) := Real.cos_nonneg_of_mem_Icc (abs_le.mp (hθ i j))
  exact mul_nonneg (div_nonneg (mul_nonneg (hE i) (hE j)) (hX_nonneg i j)) hcos

/-- Continuous-time linearized swing-equation state matrix
$\tilde{A}_c = \begin{bmatrix} 0 & I \\ -M^{-1} L & -M^{-1} D \end{bmatrix}$
(Eq. (42), `main.tex:1399`). -/
@[expose] noncomputable def swingContinuousStateMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M D L : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 1 (-M⁻¹ * L) (-M⁻¹ * D)

/-- Continuous-time attack input matrix $\tilde{B}_c^a = \begin{bmatrix} 0 \\ M^{-1} B
\end{bmatrix}$ (Eq. (42), `main.tex:1399`). -/
@[expose] noncomputable def swingContinuousAttackMatrix {n r : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (B : Matrix n r ℝ) : Matrix (n ⊕ n) r ℝ :=
  Matrix.of (Sum.elim (fun _ _ ↦ 0) (fun i j ↦ (M⁻¹ * B) i j))

/-- Zero-order-hold sampled discrete-time state transition matrix $A = e^{A_c T_s}$
(`main.tex:1406`). -/
@[expose] noncomputable def swingSampledStateMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ac : Matrix ι ι ℝ) (Ts : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (Ts • Ac)

/-- Zero-order-hold sampled discrete-time attack input matrix
$B^a = \left(\int_0^{T_s} e^{A_c \tau}\,d\tau\right) B_c^a$ (`main.tex:1406`). -/
@[expose] noncomputable def swingSampledAttackMatrix {ι r : Type*}
    [Fintype ι] [DecidableEq ι]
    (Ac : Matrix ι ι ℝ) (Bc : Matrix ι r ℝ) (Ts : ℝ) : Matrix ι r ℝ :=
  (∫ τ in (0 : ℝ)..Ts, NormedSpace.exp (τ • Ac)) * Bc

/-- Fundamental zero-order-hold integral identity
$A_c B^a = (e^{A_c T_s} - I) B_c^a$ (`main.tex:1406`). -/
theorem swingContinuousStateMatrix_mul_sampledAttackMatrix {ι r : Type*}
    [Fintype ι] [DecidableEq ι]
    (Ac : Matrix ι ι ℝ) (Bc : Matrix ι r ℝ) (Ts : ℝ) :
    Ac * swingSampledAttackMatrix Ac Bc Ts = (swingSampledStateMatrix Ac Ts - 1) * Bc := by
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_exp_smul_const Ac τ)
    ((by fun_prop : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • Ac) * Ac).intervalIntegrable
      0 Ts)
  simp only [zero_smul, NormedSpace.exp_zero] at hint_eq
  have hL :
      (∫ τ in (0 : ℝ)..Ts, Ac * NormedSpace.exp (τ • Ac)) =
        Ac * ∫ τ in (0 : ℝ)..Ts, NormedSpace.exp (τ • Ac) :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) Ac).intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • Ac)).intervalIntegrable 0 Ts)
  have hcomm_int :
      (∫ τ in (0 : ℝ)..Ts, Ac * NormedSpace.exp (τ • Ac)) =
        ∫ τ in (0 : ℝ)..Ts, NormedSpace.exp (τ • Ac) * Ac :=
    intervalIntegral.integral_congr fun τ _ ↦
      (Commute.smul_right (Commute.refl Ac) τ).exp_right.eq
  rw [swingSampledAttackMatrix, ← Matrix.mul_assoc, ← hL, swingSampledStateMatrix]
  congr 1
  exact hcomm_int.trans hint_eq

/-- Sampling time $T_s = 0.1$ in the IEEE 39-bus simulation (`main.tex:1406`). -/
@[expose] noncomputable def simSampleTime : ℝ := 1 / 10

/-- Detection time horizon $T = 3$ in the IEEE 39-bus simulation (`main.tex:1407`). -/
@[expose] def simHorizon : ℕ := 3

private def selectPrefixRows (m p : ℕ) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private lemma selectPrefixRows_vecMul_apply {m p : ℕ} (v : Fin m → ℝ) (i : Fin m)
    (hi : (i : ℕ) < p) :
    (v ᵥ* selectPrefixRows m p) ⟨i, hi⟩ = v i := by
  simp only [selectPrefixRows, vecMul, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    have hne : (r : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hri
    simp [hne]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma selectPrefixRows_vecMul_injective {m p : ℕ} (hmp : m ≤ p) :
    Function.Injective (selectPrefixRows m p).vecMul := by
  intro v w hvw
  ext i
  have hi : (i : ℕ) < p := lt_of_lt_of_le i.isLt hmp
  have h0 := congrFun hvw ⟨i, hi⟩
  simpa only [selectPrefixRows_vecMul_apply] using h0

/-- Case 0 privacy mechanism $\mathcal{M}_2^{(0)}$ for Subsystem 2 ($S_2 = I_8$,
$\Sigma_{\tilde{r}_2} = 0$, `main.tex:1414-1418`). -/
noncomputable def simMech₂_0 : PrivacyMechanism (Fin 8) (Fin 8) where
  S := 1
  covRTil := 0
  hS := fun _ _ h ↦ by simpa [one_vecMul] using h
  hCovRTil := Matrix.PosSemidef.zero

/-- Case 0 privacy mechanism $\mathcal{M}_3^{(0)}$ for Subsystem 3 ($S_3 = I_6$,
$\Sigma_{\tilde{r}_3} = 0$, `main.tex:1414-1418`). -/
noncomputable def simMech₃_0 : PrivacyMechanism (Fin 6) (Fin 6) where
  S := 1
  covRTil := 0
  hS := fun _ _ h ↦ by simpa [one_vecMul] using h
  hCovRTil := Matrix.PosSemidef.zero

/-- Case 1 privacy mechanism $\mathcal{M}_2^{(1)}$ for Subsystem 2 ($S_2 = I_8$,
$\Sigma_{\tilde{r}_2} = 0$, `main.tex:1419-1420`). -/
noncomputable def simMech₂_1 : PrivacyMechanism (Fin 8) (Fin 8) := simMech₂_0

/-- Case 1 privacy mechanism $\mathcal{M}_3^{(1)}$ for Subsystem 3 ($S_3 = [e_1, e_2, e_3, e_4]^T$,
$\Sigma_{\tilde{r}_3} = I_4$, `main.tex:1420-1423`). -/
noncomputable def simMech₃_1 : PrivacyMechanism (Fin 6) (Fin 4) where
  S := selectPrefixRows 4 6
  covRTil := 1
  hS := selectPrefixRows_vecMul_injective (by decide : 4 ≤ 6)
  hCovRTil := Matrix.PosSemidef.one

/-- Case 2 privacy mechanism $\mathcal{M}_2^{(2)}$ for Subsystem 2
($S_2 = [e_1, \dots, e_6]^T$, $\Sigma_{\tilde{r}_2} = I_6$, `main.tex:1424-1428`). -/
noncomputable def simMech₂_2 : PrivacyMechanism (Fin 8) (Fin 6) where
  S := selectPrefixRows 6 8
  covRTil := 1
  hS := selectPrefixRows_vecMul_injective (by decide : 6 ≤ 8)
  hCovRTil := Matrix.PosSemidef.one

/-- Case 2 privacy mechanism $\mathcal{M}_3^{(2)}$ for Subsystem 3
($S_3 = [e_1, e_2, e_3, e_4]^T$, $\Sigma_{\tilde{r}_3} = I_4$, `main.tex:1424-1428`). -/
noncomputable def simMech₃_2 : PrivacyMechanism (Fin 6) (Fin 4) := simMech₃_1

/-- **Certified IEEE 39-bus privacy mechanism hierarchy (`main.tex:1431-1433`)**:
$\mathcal{M}_2^{(2)} \ge \mathcal{M}_2^{(1)} \ge \mathcal{M}_2^{(0)}$ and
$\mathcal{M}_3^{(2)} \ge \mathcal{M}_3^{(1)} \ge \mathcal{M}_3^{(0)}$ hold for all output
matrices $C_2, C_3$, positive-definite measurement noise covariances $\Sigma_{v_2}, \Sigma_{v_3}$,
and horizons $T$. -/
theorem simExample_mechanism_chain
    (C₂ : Matrix (Fin 8) (Fin 8) ℝ) (C₃ : Matrix (Fin 6) (Fin 6) ℝ)
    {covV₂ : Matrix (Fin 8) (Fin 8) ℝ} (hCovV₂ : covV₂.PosDef)
    {covV₃ : Matrix (Fin 6) (Fin 6) ℝ} (hCovV₃ : covV₃.PosDef) (T : ℕ) :
    MorePrivate simMech₂_1 simMech₂_0 C₂ covV₂ T ∧
      MorePrivate simMech₂_2 simMech₂_1 C₂ covV₂ T ∧
      MorePrivate simMech₂_2 simMech₂_0 C₂ covV₂ T ∧
      MorePrivate simMech₃_1 simMech₃_0 C₃ covV₃ T ∧
      MorePrivate simMech₃_2 simMech₃_1 C₃ covV₃ T ∧
      MorePrivate simMech₃_2 simMech₃_0 C₃ covV₃ T := by
  have h2_10 : MorePrivate simMech₂_1 simMech₂_0 C₂ covV₂ T :=
    MorePrivate.refl simMech₂_0 C₂ hCovV₂ T
  have h2_21 : MorePrivate simMech₂_2 simMech₂_1 C₂ covV₂ T := by
    refine morePrivate_of_factor_and_noise_le hCovV₂ T
      (P := selectPrefixRows 6 8)
      (selectPrefixRows_vecMul_injective (by decide : 6 ≤ 8)) ?_ ?_
    · change selectPrefixRows 6 8 = selectPrefixRows 6 8 * 1
      rw [Matrix.mul_one]
    · simp only [simMech₂_1, simMech₂_0, simMech₂_2, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.le_iff, sub_zero]
      exact Matrix.PosSemidef.one
  have h2_20 : MorePrivate simMech₂_2 simMech₂_0 C₂ covV₂ T := h2_21.trans hCovV₂ T h2_10
  have h3_10 : MorePrivate simMech₃_1 simMech₃_0 C₃ covV₃ T := by
    refine morePrivate_of_factor_and_noise_le hCovV₃ T
      (P := selectPrefixRows 4 6)
      (selectPrefixRows_vecMul_injective (by decide : 4 ≤ 6)) ?_ ?_
    · change selectPrefixRows 4 6 = selectPrefixRows 4 6 * 1
      rw [Matrix.mul_one]
    · simp only [simMech₃_1, simMech₃_0, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.le_iff, sub_zero]
      exact Matrix.PosSemidef.one
  have h3_21 : MorePrivate simMech₃_2 simMech₃_1 C₃ covV₃ T :=
    MorePrivate.refl simMech₃_1 C₃ hCovV₃ T
  have h3_20 : MorePrivate simMech₃_2 simMech₃_0 C₃ covV₃ T := h3_10
  exact ⟨h2_10, h2_21, h2_20, h3_10, h3_21, h3_20⟩

/-- Noise-only $\sigma$-parameterized privacy mechanism $S = I$, $\Sigma_{\tilde{r}} = \sigma^2 I$
(`main.tex:1495-1498`). -/
@[expose] noncomputable def simNoiseOnlyMech (p : Type*) [Fintype p] [DecidableEq p]
    (σ : ℝ) : PrivacyMechanism p p where
  S := 1
  covRTil := σ ^ 2 • 1
  hS := fun _ _ h ↦ by simpa [one_vecMul] using h
  hCovRTil := Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- Selection matrix of `simNoiseOnlyMech p σ` is the identity matrix $I_p$. -/
@[simp]
theorem simNoiseOnlyMech_S (p : Type*) [Fintype p] [DecidableEq p] (σ : ℝ) :
    (simNoiseOnlyMech p σ).S = 1 :=
  rfl

/-- Artificial privacy noise covariance of `simNoiseOnlyMech p σ` is $\sigma^2 I_p$. -/
@[simp]
theorem simNoiseOnlyMech_covRTil (p : Type*) [Fintype p] [DecidableEq p] (σ : ℝ) :
    (simNoiseOnlyMech p σ).covRTil = σ ^ 2 • 1 :=
  rfl

/-- Noise-only $\sigma$-parameterized privacy mechanism for Subsystem 2
($S_2 = I_8$, $\Sigma_{\tilde{r}_2} = \sigma^2 I_8$, `main.tex:1495-1498`). -/
noncomputable def simNoiseOnlyMech₂ (σ : ℝ) : PrivacyMechanism (Fin 8) (Fin 8) :=
  simNoiseOnlyMech (Fin 8) σ

/-- Noise-only $\sigma$-parameterized privacy mechanism for Subsystem 3
($S_3 = I_6$, $\Sigma_{\tilde{r}_3} = \sigma^2 I_6$, `main.tex:1495-1498`). -/
noncomputable def simNoiseOnlyMech₃ (σ : ℝ) : PrivacyMechanism (Fin 6) (Fin 6) :=
  simNoiseOnlyMech (Fin 6) σ

/-- Increasing the noise parameter $0 \le \sigma_1 \le \sigma_2$ strictly increases privacy in the
noise-only mechanism family (`main.tex:1498-1501`). -/
theorem simNoiseOnly_morePrivate_of_le {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    MorePrivate (simNoiseOnlyMech p σ₂) (simNoiseOnlyMech p σ₁) C covV T := by
  refine morePrivate_of_factor_and_noise_le hCovV T (P := (1 : Matrix p p ℝ))
    (fun _ _ h ↦ by simpa [one_vecMul] using h) (Matrix.one_mul _).symm ?_
  change (1 : Matrix p p ℝ) * (σ₁ ^ 2 • (1 : Matrix p p ℝ)) * (1 : Matrix p p ℝ)ᵀ ≤
    σ₂ ^ 2 • (1 : Matrix p p ℝ)
  rw [Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.le_iff, ← sub_smul]
  have hsq : 0 ≤ σ₂ ^ 2 - σ₁ ^ 2 := by nlinarith
  exact Matrix.PosSemidef.one.smul hsq

/-- **Strict security–privacy trade-off in noise-only sharing (`main.tex:1501-1505`,
Figure 5)**: for any noise-only privacy family $S_j = I$,
$\Sigma_{\tilde{r}_j}(\sigma) = \sigma^2 I$, increasing $0 \le \sigma_1 \le \sigma_2$ keeps
$q(\sigma_1) = q(\sigma_2)$ fixed while decreasing detection probability
$P_D(q(\sigma_2), \lambda(\sigma_2), P_F) \le P_D(q(\sigma_1), \lambda(\sigma_1), P_F)$. -/
theorem simNoiseOnly_strict_tradeoff {I : Type*} [Fintype I] [DecidableEq I]
    {n₁ p₁ r₁ k₁ k₂ : Type*} {n p : I → Type*}
    [Fintype n₁] [Fintype p₁] [Fintype r₁] [Fintype k₁] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq k₁] [DecidableEq k₂]
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (p j)]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂)
    (hM₁ : IsFullEliminationMatrix sys (fun j ↦ simNoiseOnlyMech (p j) σ₁) C covV T M₁)
    (hM₂ : IsFullEliminationMatrix sys (fun j ↦ simNoiseOnlyMech (p j) σ₂) C covV T M₂) :
    detDof sys T M₁ = detDof sys T M₂ ∧
      ∀ (a : Fin T × n₁ → ℝ) {pf : ℝ}, 0 < pf → pf < 1 →
        detProb (detDof sys T M₂)
          (detSnr sys (fun j ↦ simNoiseOnlyMech (p j) σ₂) C covV T M₂ a) pf ≤
        detProb (detDof sys T M₁)
          (detSnr sys (fun j ↦ simNoiseOnlyMech (p j) σ₁) C covV T M₁ a) pf := by
  refine cor_limit_meas_via_add_noise hCovV hM₁ hM₂ (fun _ ↦ rfl) (fun j ↦ ?_)
  change σ₁ ^ 2 • (1 : Matrix (p j) (p j) ℝ) ≤ σ₂ ^ 2 • (1 : Matrix (p j) (p j) ℝ)
  rw [Matrix.le_iff, ← sub_smul]
  have hsq : 0 ≤ σ₂ ^ 2 - σ₁ ^ 2 := by nlinarith
  exact Matrix.PosSemidef.one.smul hsq

end SimulationExample

end Papers.arxiv_2006_13416

end
