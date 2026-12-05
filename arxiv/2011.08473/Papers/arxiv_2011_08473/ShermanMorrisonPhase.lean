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

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2011_08473.DigitalBeamforming

import Mathlib.Tactic.FieldSimp

/-!
# Elementwise RIS Separation and Two-Step Sherman–Morrison Expansion

This module formalizes the RIS-based analog beamforming transmit-power objective, its exact
monotone equivalence with zero-forcing system energy efficiency, exact elementwise rank-one
channel separation (both for the reflected link and retaining the direct link $\mathbf{H}_D$), and
the two-step rank-one Sherman–Morrison rational trace expansion under standard Lean axioms
(`arXiv:2011.08473v1`).

## Main declarations

* **Power-Minimization Bridge and Elementwise Channel Separation**: `analogPowerObj`,
  `analogPowerObj_re_eq_sum_bsTransmitPower`, `conjTranspose_mul_zfBeamformer_eq_inv`,
  `analogPowerObj_zfBeamformer_eq_trace_inv`, `analogPowerObj_reflectedChannel_eq_trace_inv`,
  `energyEfficiency_zfBeamformer_le_iff_analogPowerObj_re_le`, `eraseDiagElem`,
  `eq_eraseDiagElem_add_single`, `phaseShiftMatrix_eq_eraseDiagElem_add_single`,
  `scaledRISUserChannel`, `risElemResidualMatrix`, `risElemRankOneMatrix`,
  `invSqrtPowerDiag_mul_reflectedChannel_eq`, `invSqrtPowerDiag_mul_equivChannel_eq`,
  `elemConstMatrix`, `elemCrossMatrix`, `mul_conjTranspose_elemDecomp`,
  `analogPowerObj_reflectedChannel_eq_elemDecomp`, `analogPowerObj_equivChannel_eq_elemDecomp`,
  `elemCrossMatrix_vecMulVec`, `exists_counterexample_swapped_elemDecomp`.
* **Two-Step Sherman–Morrison Rational Trace Expansion**: `isUnit_add_smul_vecMulVec_iff`,
  `inv_add_smul_vecMulVec_eq_sub_trace`, `traceInvE1`–`traceInvE8`,
  `coeffA1`–`coeffA8`, `coeffA3Paper`, `coeffA3Exact`, `rationalPhaseNum`, `rationalPhaseDen`,
  `shermanMorrison_step1_inv`, `shermanMorrison_step1_isUnit`, `shermanMorrison_step1_trace`,
  `shermanMorrison_step1_trace_mul_conjTranspose`,
  `shermanMorrison_step1_trace_sq_mul_conjTranspose`,
  `shermanMorrison_step2_trace_eq_rationalPhase`, `coeffA3Exact_eq_coeffA3Paper_of_two_mul_eq`,
  `exists_counterexample_coeffA3Paper`, `exists_counterexample_E1_eig`.

## Source correspondence

* `arXiv:2011.08473v1`, Section IV-B, Equations (18a)–(22) (lines 439–486):
  power-minimization equivalence `energyEfficiency_zfBeamformer_le_iff_analogPowerObj_re_le`,
  elementwise RIS separation (with and without $\mathbf{H}_D$), and Sherman–Morrison reduction.
* `arXiv:2011.08473v1`, Appendix A, Table III (lines 809–848): invariants
  $E_1$–$E_8$, coefficients $a_1$–$a_8$, and `shermanMorrison_step2_trace_eq_rationalPhase`.

## Formalization notes

* `arXiv:2011.08473v1`, Section IV-B, line 477: Swaps $\mathbf{C}_j$ and $\mathbf{D}_j$ and
  writes $\mathbf{D}_j = \mathbf{A}_j + \mathbf{A}_j^H$ omitting $\mathbf{B}_j$; expanding
  $(\mathbf{A}_j + q_j \mathbf{B}_j)(\mathbf{A}_j + q_j \mathbf{B}_j)^H$ yields
  $\mathbf{D}_j = \mathbf{A}_j \mathbf{A}_j^H + \mathbf{B}_j \mathbf{B}_j^H$ and
  $\mathbf{C}_j = \mathbf{A}_j \mathbf{B}_j^H$ (`exists_counterexample_swapped_elemDecomp`).
* `arXiv:2011.08473v1`, Appendix A, line 812: Writes $E_1 = \mathrm{eig}(\mathbf{A}_j)$ instead of
  $\mathrm{Tr}(\mathbf{D}_j^{-1})$ (`exists_counterexample_E1_eig`).
* `arXiv:2011.08473v1`, Appendix A, Table III (line 834): Omits $+ 2 E_1 E_3 - E_2$ in
  $a_3$ (`exists_counterexample_coeffA3Paper`).
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### RIS-Based Analog Beamforming Power Objective and Elementwise Separation -/

/-- RIS-based analog beamforming power minimization objective
$f(\mathbf{Q}) = \mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D) \in \mathbb{C}$. -/
def analogPowerObj {K N Na : ℕ} (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) : ℂ :=
  (V_Dᴴ * V_D).trace
theorem analogPowerObj_def {K N Na : ℕ} (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    analogPowerObj V_D = (V_Dᴴ * V_D).trace := by rfl

/-- Real part of $f(\mathbf{Q}) = \mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D)$ equals
$\sum_{n=1}^N p_t^{(n)}$. -/
theorem analogPowerObj_re_eq_sum_bsTransmitPower {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    (analogPowerObj V_D).re = ∑ n : Fin N, bsTransmitPower V_D n :=
  (sum_bsTransmitPower_eq_trace_re V_D).symm

/-- When $\mathbf{H}\mathbf{H}^H$ is invertible and $p_k > 0$,
$\mathbf{V}_D^H \mathbf{V}_D =
(\mathbf{P}^{-1/2} \mathbf{H}\mathbf{H}^H \mathbf{P}^{-1/2})^{-1}$. -/
theorem conjTranspose_mul_zfBeamformer_eq_inv {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    (zfBeamformer H p)ᴴ * zfBeamformer H p =
      (invSqrtPowerDiag p * (H * Hᴴ) * invSqrtPowerDiag p)⁻¹ := by
  rw [conjTranspose_mul_zfBeamformer hH p]
  have h1 := invSqrtPowerDiag_mul_sqrtPowerDiag hp
  have h2 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (H * Hᴴ)).mp hH)
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (invSqrtPowerDiag p * (H * Hᴴ) * invSqrtPowerDiag p) *
        (sqrtPowerDiag p * (H * Hᴴ)⁻¹ * sqrtPowerDiag p)
      = invSqrtPowerDiag p * (H * Hᴴ) * (invSqrtPowerDiag p * sqrtPowerDiag p) *
          (H * Hᴴ)⁻¹ * sqrtPowerDiag p := by simp only [Matrix.mul_assoc]
    _ = invSqrtPowerDiag p * ((H * Hᴴ) * (H * Hᴴ)⁻¹) * sqrtPowerDiag p := by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, h1]

/-- Under zero-forcing precoding with invertible $\mathbf{H}\mathbf{H}^H$ and $p_k > 0$,
$f(\mathbf{Q}) =
\mathrm{Tr}((\mathbf{P}^{-1/2} \mathbf{H}\mathbf{H}^H \mathbf{P}^{-1/2})^{-1})$. -/
theorem analogPowerObj_zfBeamformer_eq_trace_inv {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    analogPowerObj (zfBeamformer H p) =
      ((invSqrtPowerDiag p * H * Hᴴ * invSqrtPowerDiag p)⁻¹).trace := by
  rw [analogPowerObj, conjTranspose_mul_zfBeamformer_eq_inv hH hp]; simp only [Matrix.mul_assoc]

/-- Reflected-channel inverse-Gram trace representation when $\mathbf{H}_D$ is omitted. -/
theorem analogPowerObj_reflectedChannel_eq_trace_inv {K M L N Na : ℕ}
    {H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ} {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    {H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ}
    (hH : IsUnit (reflectedChannel H_RU Q H_BR * (reflectedChannel H_RU Q H_BR)ᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    analogPowerObj (zfBeamformer (reflectedChannel H_RU Q H_BR) p) =
      ((invSqrtPowerDiag p * H_RUᴴ * Q * H_BR *
        H_BRᴴ * Qᴴ * H_RU * invSqrtPowerDiag p)⁻¹).trace := by
  rw [analogPowerObj_zfBeamformer_eq_trace_inv hH hp]
  simp only [reflectedChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Exact equivalence justifying Eq. (18a): for fixed non-negative user powers $p$ with
positive weighted sum rate $B R(p) > 0$, uniform amplifier weight $\omega > 0$, and positive
static power $\mathcal{P}_s > 0$, maximizing zero-forcing system energy efficiency across
channels $\mathbf{H}$ with invertible $\mathbf{H}\mathbf{H}^H$ is equivalent to minimizing
$\mathrm{Re}(f(\mathbf{Q})) = \mathrm{Re}(\mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D))$. -/
theorem energyEfficiency_zfBeamformer_le_iff_analogPowerObj_re_le {K N Na M : ℕ}
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (B σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (hNum_pos : 0 < B * zfPowerAllocNum p σ) (hω : 0 < ω)
    (hPs : 0 < staticPower P_B P_R L P_U)
    {H₁ H₂ : Matrix (Fin K) (Fin N × Fin Na) ℂ}
    (hH₁ : IsUnit (H₁ * H₁ᴴ)) (hH₂ : IsUnit (H₂ * H₂ᴴ)) :
    energyEfficiency B H₁ (zfBeamformer H₁ p) σ (fun _ ↦ ω) P_B P_R L P_U ≤
      energyEfficiency B H₂ (zfBeamformer H₂ p) σ (fun _ ↦ ω) P_B P_R L P_U ↔
    (analogPowerObj (zfBeamformer H₂ p)).re ≤ (analogPowerObj (zfBeamformer H₁ p)).re := by
  have hEE : ∀ H : Matrix (Fin K) (Fin N × Fin Na) ℂ, IsUnit (H * Hᴴ) →
      energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U =
        B * zfPowerAllocNum p σ /
          (ω * (analogPowerObj (zfBeamformer H p)).re + staticPower P_B P_R L P_U) := by
    intro H hH
    rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ, totalPower_const_omega,
      analogPowerObj_def]
  have hDen : ∀ H : Matrix (Fin K) (Fin N × Fin Na) ℂ,
      0 < ω * (analogPowerObj (zfBeamformer H p)).re + staticPower P_B P_R L P_U := by
    intro H
    rw [analogPowerObj_def, ← totalPower_const_omega]
    exact totalPower_pos (zfBeamformer H p) (fun _ ↦ hω.le) hPs
  rw [hEE H₁ hH₁, hEE H₂ hH₂, div_le_div_iff_of_pos_left hNum_pos (hDen H₁) (hDen H₂),
    add_le_add_iff_right, mul_le_mul_iff_right₀ hω]

/-- Matrix $\mathbf{Q}^{(-j)}$ obtained by zeroing the $(j, j)$ entry of $\mathbf{Q}$. -/
def eraseDiagElem {I : Type*} [DecidableEq I] (Q : Matrix I I ℂ) (j : I) : Matrix I I ℂ :=
  Matrix.of (fun i₁ i₂ ↦ if i₁ = j ∧ i₂ = j then 0 else Q i₁ i₂)
theorem eraseDiagElem_def {I : Type*} [DecidableEq I] (Q : Matrix I I ℂ) (j : I) :
    eraseDiagElem Q j = Matrix.of (fun i₁ i₂ ↦ if i₁ = j ∧ i₂ = j then 0 else Q i₁ i₂) := by rfl

@[simp] theorem eraseDiagElem_apply_same {I : Type*} [DecidableEq I] (Q : Matrix I I ℂ) (j : I) :
    eraseDiagElem Q j j j = 0 := by simp [eraseDiagElem]

theorem eraseDiagElem_apply_of_ne {I : Type*} [DecidableEq I]
    (Q : Matrix I I ℂ) (j i₁ i₂ : I) (h : ¬(i₁ = j ∧ i₂ = j)) :
    eraseDiagElem Q j i₁ i₂ = Q i₁ i₂ := by simp [eraseDiagElem, h]

/-- Decomposition $\mathbf{Q} = \mathbf{Q}^{(-j)} + Q_{j,j} \mathbf{E}_{j,j}$ at $(j, j)$. -/
theorem eq_eraseDiagElem_add_single {I : Type*} [DecidableEq I] (Q : Matrix I I ℂ) (j : I) :
    Q = eraseDiagElem Q j + Q j j • Matrix.single j j 1 := by
  ext i₁ i₂; by_cases h₁ : i₁ = j
  · subst h₁; by_cases h₂ : i₂ = i₁
    · subst h₂; simp [eraseDiagElem]
    · simp [eraseDiagElem, Matrix.single, h₂, Ne.symm h₂]
  · simp [eraseDiagElem, Matrix.single, h₁, Ne.symm h₁]

/-- Diagonal RIS phase-shift matrix decomposition separating element $(m, l)$:
$\mathbf{Q} = \mathbf{Q}^{(-(m,l))} + e^{j\theta_{m,l}} \mathbf{E}_{(m,l),(m,l)}$. -/
theorem phaseShiftMatrix_eq_eraseDiagElem_add_single {M L : ℕ}
    (θ : Fin M × Fin L → ℝ) (ml : Fin M × Fin L) :
    phaseShiftMatrix θ =
      eraseDiagElem (phaseShiftMatrix θ) ml +
        risElementResponse (θ ml) • Matrix.single ml ml 1 := by
  simpa [phaseShiftMatrix_apply_same] using eq_eraseDiagElem_add_single (phaseShiftMatrix θ) ml

/-- Scaled RIS-user channel $\widetilde{\mathbf{P}} = \mathbf{P}^{-1/2} \mathbf{H}_{RU}^H$. -/
noncomputable def scaledRISUserChannel {K M L : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) :
    Matrix (Fin K) (Fin M × Fin L) ℂ := invSqrtPowerDiag p * H_RUᴴ
theorem scaledRISUserChannel_def {K M L : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ) :
    scaledRISUserChannel p H_RU = invSqrtPowerDiag p * H_RUᴴ := by rfl

/-- Residual cascade matrix $\mathbf{A}_j = \widetilde{\mathbf{P}} \mathbf{Q}^{(-j)}
\mathbf{H}_{BR}$ independent of the $j$-th RIS element phase. -/
noncomputable def risElemResidualMatrix {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) : Matrix (Fin K) (Fin N × Fin Na) ℂ :=
  scaledRISUserChannel p H_RU * eraseDiagElem Q ml * H_BR
theorem risElemResidualMatrix_def {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (ml : Fin M × Fin L) :
    risElemResidualMatrix p H_RU Q H_BR ml =
      scaledRISUserChannel p H_RU * eraseDiagElem Q ml * H_BR := by rfl

/-- Updating $\theta$ at coordinate $(m, l)$ leaves $\mathbf{A}_{(m,l)}$ invariant. -/
theorem risElemResidualMatrix_phaseShiftMatrix_update_self {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ : Fin M × Fin L → ℝ) (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) (φ : ℝ) :
    risElemResidualMatrix p H_RU (phaseShiftMatrix (Function.update θ ml φ)) H_BR ml =
      risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml := by
  rw [risElemResidualMatrix, risElemResidualMatrix]; congr 2; ext ml₁ ml₂
  by_cases h : ml₁ = ml ∧ ml₂ = ml
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [eraseDiagElem_apply_of_ne _ _ _ _ h, eraseDiagElem_apply_of_ne _ _ _ _ h]
    by_cases hd : ml₁ = ml₂
    · subst hd; simp [show ml₁ ≠ ml from fun hEq ↦ h ⟨hEq, hEq⟩]
    · rw [phaseShiftMatrix_apply_ne _ hd, phaseShiftMatrix_apply_ne _ hd]

/-- Rank-one outer-product matrix $\mathbf{B}_j = \widetilde{\mathbf{P}}^{(j)}
\mathbf{H}_{BR}^{(j)}$ formed by column $j$ of $\widetilde{\mathbf{P}}$ and row $j$ of
$\mathbf{H}_{BR}$. -/
noncomputable def risElemRankOneMatrix {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) : Matrix (Fin K) (Fin N × Fin Na) ℂ :=
  Matrix.vecMulVec (fun k ↦ scaledRISUserChannel p H_RU k ml) (H_BR ml)
theorem risElemRankOneMatrix_def {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (ml : Fin M × Fin L) :
    risElemRankOneMatrix p H_RU H_BR ml =
      Matrix.vecMulVec (fun k ↦ scaledRISUserChannel p H_RU k ml) (H_BR ml) := by rfl

/-- Exact elementwise matrix factorization of the scaled RIS-reflected channel:
$\mathbf{P}^{-1/2} \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} =
\mathbf{A}_{(m,l)} + e^{j\theta_{m,l}} \mathbf{B}_{(m,l)}$. -/
theorem invSqrtPowerDiag_mul_reflectedChannel_eq {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ : Fin M × Fin L → ℝ) (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) :
    invSqrtPowerDiag p * reflectedChannel H_RU (phaseShiftMatrix θ) H_BR =
      risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml +
        risElementResponse (θ ml) • risElemRankOneMatrix p H_RU H_BR ml := by
  have hSingle : scaledRISUserChannel p H_RU * Matrix.single ml ml (1 : ℂ) * H_BR =
      risElemRankOneMatrix p H_RU H_BR ml := by
    ext k na; rw [Matrix.mul_apply, Fintype.sum_eq_single ml]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single ml]
      · simp [risElemRankOneMatrix, Matrix.vecMulVec_apply]
      · intro ml₂ hne; simp [Matrix.single, Ne.symm hne]
    · intro ml₁ hne
      have h0 : (scaledRISUserChannel p H_RU * Matrix.single ml ml (1 : ℂ)) k ml₁ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun ml₂ _ ↦ by simp [Matrix.single, Ne.symm hne])
      rw [h0, zero_mul]
  calc invSqrtPowerDiag p * reflectedChannel H_RU (phaseShiftMatrix θ) H_BR
      = scaledRISUserChannel p H_RU * phaseShiftMatrix θ * H_BR := by
        simp only [reflectedChannel_def, scaledRISUserChannel, Matrix.mul_assoc]
    _ = scaledRISUserChannel p H_RU * (eraseDiagElem (phaseShiftMatrix θ) ml +
          risElementResponse (θ ml) • Matrix.single ml ml 1) * H_BR := by
        conv_lhs => rw [phaseShiftMatrix_eq_eraseDiagElem_add_single θ ml]
    _ = risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml +
          risElementResponse (θ ml) • risElemRankOneMatrix p H_RU H_BR ml := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSingle,
          risElemResidualMatrix]

/-- Exact elementwise matrix factorization of the scaled equivalent channel retaining the direct
link $\mathbf{H}_D$:
$\mathbf{P}^{-1/2} \mathbf{H} = (\mathbf{P}^{-1/2} \mathbf{H}_D + \mathbf{A}_{(m,l)}) +
e^{j\theta_{m,l}} \mathbf{B}_{(m,l)}$. -/
theorem invSqrtPowerDiag_mul_equivChannel_eq {K M L N Na : ℕ}
    (p : Fin K → ℝ) (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ : Fin M × Fin L → ℝ) (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) :
    invSqrtPowerDiag p * equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR =
      (invSqrtPowerDiag p * H_D +
        risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml) +
        risElementResponse (θ ml) • risElemRankOneMatrix p H_RU H_BR ml := by
  rw [equivChannel_eq_add_reflectedChannel, Matrix.mul_add,
    invSqrtPowerDiag_mul_reflectedChannel_eq, add_assoc]

/-- Constant Hermitian part $\mathbf{D}_j = \mathbf{A}_j \mathbf{A}_j^H +
\mathbf{B}_j \mathbf{B}_j^H \in \mathbb{C}^{K \times K}$ at RIS element $j$. -/
def elemConstMatrix {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) : Matrix (Fin K) (Fin K) ℂ := A_j * A_jᴴ + B_j * B_jᴴ
theorem elemConstMatrix_def {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) : elemConstMatrix A_j B_j = A_j * A_jᴴ + B_j * B_jᴴ := by rfl

/-- Cross-term matrix $\mathbf{C}_j = \mathbf{A}_j \mathbf{B}_j^H \in \mathbb{C}^{K \times K}$. -/
def elemCrossMatrix {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) : Matrix (Fin K) (Fin K) ℂ := A_j * B_jᴴ
theorem elemCrossMatrix_def {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) : elemCrossMatrix A_j B_j = A_j * B_jᴴ := by rfl

/-- Elementwise Gram matrix separation for $q_j \overline{q}_j = 1$:
$(\mathbf{A}_j + q_j \mathbf{B}_j)(\mathbf{A}_j + q_j \mathbf{B}_j)^H =
\mathbf{D}_j + \overline{q}_j \mathbf{C}_j + q_j \mathbf{C}_j^H$. -/
theorem mul_conjTranspose_elemDecomp {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) {q_j : ℂ} (hq : q_j * star q_j = 1) :
    (A_j + q_j • B_j) * (A_j + q_j • B_j)ᴴ =
      elemConstMatrix A_j B_j + star q_j • elemCrossMatrix A_j B_j +
        q_j • (elemCrossMatrix A_j B_j)ᴴ := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hq, one_smul, elemConstMatrix, elemCrossMatrix, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  abel

/-- Elementwise Gram matrix separation specialized to $q_j = e^{j\theta}$. -/
theorem mul_conjTranspose_elemDecomp_risElementResponse {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) (θ : ℝ) :
    (A_j + risElementResponse θ • B_j) * (A_j + risElementResponse θ • B_j)ᴴ =
      elemConstMatrix A_j B_j + star (risElementResponse θ) • elemCrossMatrix A_j B_j +
        risElementResponse θ • (elemCrossMatrix A_j B_j)ᴴ :=
  mul_conjTranspose_elemDecomp A_j B_j (risElementResponse_mul_star θ)

/-- Exact representation of the reflected-channel RIS power objective at element $(m, l)$ as
$\mathrm{Tr}((\mathbf{D}_{(m,l)} + \overline{q}_{m,l} \mathbf{C}_{(m,l)} +
q_{m,l} \mathbf{C}_{(m,l)}^H)^{-1})$. -/
theorem analogPowerObj_reflectedChannel_eq_elemDecomp {K M L N Na : ℕ}
    {H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ} {θ : Fin M × Fin L → ℝ}
    {H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ}
    (hH : IsUnit (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR *
      (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR)ᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (ml : Fin M × Fin L) :
    let A_ml := risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml
    let B_ml := risElemRankOneMatrix p H_RU H_BR ml
    analogPowerObj (zfBeamformer (reflectedChannel H_RU (phaseShiftMatrix θ) H_BR) p) =
      ((elemConstMatrix A_ml B_ml +
        star (risElementResponse (θ ml)) • elemCrossMatrix A_ml B_ml +
        risElementResponse (θ ml) • (elemCrossMatrix A_ml B_ml)ᴴ)⁻¹).trace := by
  dsimp only
  have hGram : invSqrtPowerDiag p * H_RUᴴ * phaseShiftMatrix θ * H_BR *
        H_BRᴴ * (phaseShiftMatrix θ)ᴴ * H_RU * invSqrtPowerDiag p =
      (invSqrtPowerDiag p * reflectedChannel H_RU (phaseShiftMatrix θ) H_BR) *
        (invSqrtPowerDiag p * reflectedChannel H_RU (phaseShiftMatrix θ) H_BR)ᴴ := by
    simp only [reflectedChannel_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, invSqrtPowerDiag_conjTranspose, Matrix.mul_assoc]
  rw [analogPowerObj_reflectedChannel_eq_trace_inv hH hp, hGram,
    invSqrtPowerDiag_mul_reflectedChannel_eq p H_RU θ H_BR ml,
    mul_conjTranspose_elemDecomp_risElementResponse]

/-- Exact representation of the full equivalent-channel RIS power objective (retaining the direct
link $\mathbf{H}_D$) at element $(m, l)$ as
$\mathrm{Tr}((\mathbf{D}_{(m,l)} + \overline{q}_{m,l} \mathbf{C}_{(m,l)} +
q_{m,l} \mathbf{C}_{(m,l)}^H)^{-1})$ with
$\mathbf{A}_{(m,l)} = \mathbf{P}^{-1/2} \mathbf{H}_D +
\widetilde{\mathbf{P}} \mathbf{Q}^{(-(m,l))} \mathbf{H}_{BR}$. -/
theorem analogPowerObj_equivChannel_eq_elemDecomp {K M L N Na : ℕ}
    {H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ}
    {H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ} {θ : Fin M × Fin L → ℝ}
    {H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ}
    (hH : IsUnit (equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR *
      (equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR)ᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) (ml : Fin M × Fin L) :
    let A_ml := invSqrtPowerDiag p * H_D +
      risElemResidualMatrix p H_RU (phaseShiftMatrix θ) H_BR ml
    let B_ml := risElemRankOneMatrix p H_RU H_BR ml
    analogPowerObj (zfBeamformer (equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR) p) =
      ((elemConstMatrix A_ml B_ml +
        star (risElementResponse (θ ml)) • elemCrossMatrix A_ml B_ml +
        risElementResponse (θ ml) • (elemCrossMatrix A_ml B_ml)ᴴ)⁻¹).trace := by
  dsimp only
  set H := equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR
  have hGram : invSqrtPowerDiag p * H * Hᴴ * invSqrtPowerDiag p =
      (invSqrtPowerDiag p * H) * (invSqrtPowerDiag p * H)ᴴ := by
    simp only [Matrix.conjTranspose_mul, invSqrtPowerDiag_conjTranspose, Matrix.mul_assoc]
  rw [analogPowerObj_zfBeamformer_eq_trace_inv hH hp, hGram,
    invSqrtPowerDiag_mul_equivChannel_eq p H_D H_RU θ H_BR ml,
    mul_conjTranspose_elemDecomp_risElementResponse]

/-- Rank-one outer-product structure of $\mathbf{C}_j = \mathbf{A}_j \mathbf{B}_j^H$. -/
theorem elemCrossMatrix_vecMulVec {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j : Matrix (Fin K) Idx ℂ) (p_j : Fin K → ℂ) (h_j : Idx → ℂ) :
    elemCrossMatrix A_j (Matrix.vecMulVec p_j h_j) =
      Matrix.vecMulVec (A_j *ᵥ star h_j) (star p_j) := by
  ext k₁ k₂
  simp only [elemCrossMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, StarMul.star_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun _ _ ↦ ?_); ring

/-- Counterexample refuting the swapped formulas for $\mathbf{C}_j$ and $\mathbf{D}_j$. -/
theorem exists_counterexample_swapped_elemDecomp :
    ∃ (A_j B_j : Matrix (Fin 1) (Fin 1) ℂ) (θ : ℝ),
      (A_j + risElementResponse θ • B_j) * (A_j + risElementResponse θ • B_j)ᴴ ≠
        (A_j + A_jᴴ) + star (risElementResponse θ) • (A_j * A_jᴴ + B_j * B_jᴴ) +
          risElementResponse θ • (A_j * A_jᴴ + B_j * B_jᴴ)ᴴ := by
  refine ⟨Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 1), 0, fun hEq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hEq
  simp [Matrix.mul_apply] at h00; norm_num at h00

/-! ### Two-Step Sherman–Morrison Rational Function Expansion -/

/-- Trace invariant $E_1 = \mathrm{Tr}(\mathbf{D}_j^{-1})$. -/
def traceInvE1 {K : ℕ} (D_inv : Matrix (Fin K) (Fin K) ℂ) : ℂ := D_inv.trace
theorem traceInvE1_def {K : ℕ} (D_inv : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE1 D_inv = D_inv.trace := by rfl
/-- Trace invariant $E_2 = \mathrm{Tr}(\mathbf{D}_j^{-2} \mathbf{C}_j)$. -/
def traceInvE2 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ := (D_inv ^ 2 * C).trace
theorem traceInvE2_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE2 D_inv C = (D_inv ^ 2 * C).trace := by rfl
/-- Trace invariant $E_3 = \mathrm{Tr}(\mathbf{D}_j^{-1} \mathbf{C}_j)$. -/
def traceInvE3 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ := (D_inv * C).trace
theorem traceInvE3_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE3 D_inv C = (D_inv * C).trace := by rfl
/-- Trace invariant $E_4 = \mathrm{Tr}(\mathbf{D}_j^{-2} \mathbf{C}_j^H)$. -/
def traceInvE4 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ := (D_inv ^ 2 * Cᴴ).trace
theorem traceInvE4_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE4 D_inv C = (D_inv ^ 2 * Cᴴ).trace := by rfl
/-- Trace invariant $E_5 = \mathrm{Tr}(\mathbf{D}_j^{-2} \mathbf{C}_j \mathbf{D}_j^{-1}
\mathbf{C}_j^H + \mathbf{D}_j^{-1} \mathbf{C}_j \mathbf{D}_j^{-2} \mathbf{C}_j^H)$. -/
def traceInvE5 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ :=
  (D_inv ^ 2 * C * D_inv * Cᴴ + D_inv * C * D_inv ^ 2 * Cᴴ).trace
theorem traceInvE5_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE5 D_inv C = (D_inv ^ 2 * C * D_inv * Cᴴ + D_inv * C * D_inv ^ 2 * Cᴴ).trace := by
  rfl
/-- Trace invariant $E_6 = \mathrm{Tr}((\mathbf{D}_j^{-1} \mathbf{C}_j \mathbf{D}_j^{-1})^2
\mathbf{C}_j^H)$. -/
def traceInvE6 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ :=
  ((D_inv * C * D_inv) ^ 2 * Cᴴ).trace
theorem traceInvE6_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE6 D_inv C = ((D_inv * C * D_inv) ^ 2 * Cᴴ).trace := by rfl
/-- Trace invariant $E_7 = \mathrm{Tr}(\mathbf{D}_j^{-1} \mathbf{C}_j \mathbf{D}_j^{-1}
\mathbf{C}_j^H)$. -/
def traceInvE7 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ :=
  (D_inv * C * D_inv * Cᴴ).trace
theorem traceInvE7_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE7 D_inv C = (D_inv * C * D_inv * Cᴴ).trace := by rfl
/-- Trace invariant $E_8 = \mathrm{Tr}(\mathbf{D}_j^{-1} \mathbf{C}_j^H)$. -/
def traceInvE8 {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) : ℂ := (D_inv * Cᴴ).trace
theorem traceInvE8_def {K : ℕ} (D_inv C : Matrix (Fin K) (Fin K) ℂ) :
    traceInvE8 D_inv C = (D_inv * Cᴴ).trace := by rfl

/-- Rational numerator coefficient $a_1 = E_1 E_8 - E_4$. -/
def coeffA1 (E₁ E₄ E₈ : ℂ) : ℂ := E₁ * E₈ - E₄
theorem coeffA1_def (E₁ E₄ E₈ : ℂ) : coeffA1 E₁ E₄ E₈ = E₁ * E₈ - E₄ := by rfl
/-- Rational numerator coefficient $a_2 = (2 E_1 E_3 - E_2) E_8 - E_1 E_7 + E_5 - 2 E_3 E_4 +
E_1$. -/
def coeffA2 (E₁ E₂ E₃ E₄ E₅ E₇ E₈ : ℂ) : ℂ :=
  (2 * E₁ * E₃ - E₂) * E₈ - E₁ * E₇ + E₅ - 2 * E₃ * E₄ + E₁
theorem coeffA2_def (E₁ E₂ E₃ E₄ E₅ E₇ E₈ : ℂ) :
    coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈ =
      (2 * E₁ * E₃ - E₂) * E₈ - E₁ * E₇ + E₅ - 2 * E₃ * E₄ + E₁ := by rfl
/-- Literal rational numerator coefficient $a_{3,\mathrm{paper}} = (E_1 E_3^2 - E_2 E_3) E_8 +
(E_2 - E_1 E_3) E_7 - E_6 + E_3 E_5 - E_3^2 E_4$. -/
def coeffA3Paper (E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℂ) : ℂ :=
  (E₁ * E₃ ^ 2 - E₂ * E₃) * E₈ + (E₂ - E₁ * E₃) * E₇ - E₆ + E₃ * E₅ - E₃ ^ 2 * E₄
theorem coeffA3Paper_def (E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℂ) :
    coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ =
      (E₁ * E₃ ^ 2 - E₂ * E₃) * E₈ + (E₂ - E₁ * E₃) * E₇ - E₆ + E₃ * E₅ - E₃ ^ 2 * E₄ := by rfl
/-- Exact rational numerator coefficient $a_{3,\mathrm{exact}} = a_{3,\mathrm{paper}} +
2 E_1 E_3 - E_2$. -/
def coeffA3Exact (E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℂ) : ℂ :=
  coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ + 2 * E₁ * E₃ - E₂
theorem coeffA3Exact_def (E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℂ) :
    coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ =
      coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ + 2 * E₁ * E₃ - E₂ := by rfl
/-- Rational numerator coefficient $a_4 = E_1 E_3^2 - E_2 E_3$. -/
def coeffA4 (E₁ E₂ E₃ : ℂ) : ℂ := E₁ * E₃ ^ 2 - E₂ * E₃
theorem coeffA4_def (E₁ E₂ E₃ : ℂ) : coeffA4 E₁ E₂ E₃ = E₁ * E₃ ^ 2 - E₂ * E₃ := by rfl
/-- Rational denominator coefficient $a_5 = E_8$. -/
def coeffA5 (E₈ : ℂ) : ℂ := E₈
theorem coeffA5_def (E₈ : ℂ) : coeffA5 E₈ = E₈ := by rfl
/-- Rational denominator coefficient $a_6 = 2 E_3 E_8 - E_7 + 1$. -/
def coeffA6 (E₃ E₇ E₈ : ℂ) : ℂ := 2 * E₃ * E₈ - E₇ + 1
theorem coeffA6_def (E₃ E₇ E₈ : ℂ) : coeffA6 E₃ E₇ E₈ = 2 * E₃ * E₈ - E₇ + 1 := by rfl
/-- Rational denominator coefficient $a_7 = E_3^2 E_8 - E_3 E_7 + 2 E_3$. -/
def coeffA7 (E₃ E₇ E₈ : ℂ) : ℂ := E₃ ^ 2 * E₈ - E₃ * E₇ + 2 * E₃
theorem coeffA7_def (E₃ E₇ E₈ : ℂ) : coeffA7 E₃ E₇ E₈ = E₃ ^ 2 * E₈ - E₃ * E₇ + 2 * E₃ := by rfl
/-- Rational denominator coefficient $a_8 = E_3^2$. -/
def coeffA8 (E₃ : ℂ) : ℂ := E₃ ^ 2
theorem coeffA8_def (E₃ : ℂ) : coeffA8 E₃ = E₃ ^ 2 := by rfl

/-- Degree-3 numerator polynomial $a_1 q^3 + a_2 q^2 + a_3 q + a_4$ in $q \in \mathbb{C}$. -/
def rationalPhaseNum (a₁ a₂ a₃ a₄ q : ℂ) : ℂ := a₁ * q ^ 3 + a₂ * q ^ 2 + a₃ * q + a₄
theorem rationalPhaseNum_def (a₁ a₂ a₃ a₄ q : ℂ) :
    rationalPhaseNum a₁ a₂ a₃ a₄ q = a₁ * q ^ 3 + a₂ * q ^ 2 + a₃ * q + a₄ := by rfl

/-- Degree-3 denominator polynomial $a_5 q^3 + a_6 q^2 + a_7 q + a_8$ in $q \in \mathbb{C}$. -/
def rationalPhaseDen (a₅ a₆ a₇ a₈ q : ℂ) : ℂ := a₅ * q ^ 3 + a₆ * q ^ 2 + a₇ * q + a₈
theorem rationalPhaseDen_def (a₅ a₆ a₇ a₈ q : ℂ) :
    rationalPhaseDen a₅ a₆ a₇ a₈ q = a₅ * q ^ 3 + a₆ * q ^ 2 + a₇ * q + a₈ := by rfl

private theorem trace_mul_vecMulVec {K : ℕ}
    (X : Matrix (Fin K) (Fin K) ℂ) (u w : Fin K → ℂ) :
    (X * Matrix.vecMulVec u w).trace = w ⬝ᵥ (X *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ ?_); ring

private theorem vecMulVec_conjTranspose {K : ℕ} (u v : Fin K → ℂ) :
    (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private theorem vecMulVec_mul_mul_vecMulVec {K : ℕ}
    (X : Matrix (Fin K) (Fin K) ℂ) (u w : Fin K → ℂ) :
    Matrix.vecMulVec u w * X * Matrix.vecMulVec u w =
      (X * Matrix.vecMulVec u w).trace • Matrix.vecMulVec u w := by
  ext i j
  rw [trace_mul_vecMulVec]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem vecMulVec_mulVec {K : ℕ} (u w v : Fin K → ℂ) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem mul_shermanMorrison_inv_eq_one {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℂ} (hA : IsUnit A) (c : ℂ) (u w : Fin K → ℂ)
    (hd : 1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace ≠ 0) :
    (A + c • Matrix.vecMulVec u w) *
      (A⁻¹ - (c / (1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace)) •
        (A⁻¹ * Matrix.vecMulVec u w * A⁻¹)) = 1 := by
  set M := Matrix.vecMulVec u w
  set t := (A⁻¹ * M).trace
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hM : M * A⁻¹ * M = t • M := vecMulVec_mul_mul_vecMulVec A⁻¹ u w
  calc
    (A + c • M) * (A⁻¹ - (c / (1 + c * t)) • (A⁻¹ * M * A⁻¹))
      = A * A⁻¹ - (c / (1 + c * t)) • ((A * A⁻¹) * M * A⁻¹) +
          c • (M * A⁻¹) - ((c / (1 + c * t)) * c) • ((M * A⁻¹ * M) * A⁻¹) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc, smul_add, smul_smul]
        abel
    _ = 1 + (c - c / (1 + c * t) - (c / (1 + c * t)) * c * t) • (M * A⁻¹) := by
        rw [hAA, Matrix.one_mul, hM, Matrix.smul_mul, smul_smul, sub_smul, sub_smul]
        abel
    _ = 1 := by
        have hcoeff : c - c / (1 + c * t) - (c / (1 + c * t)) * c * t = 0 := by
          field_simp [hd]; ring
        rw [hcoeff, zero_smul, add_zero]

/-- Trace-form rank-one Sherman–Morrison invertibility criterion:
`A + c • u wᵀ` is invertible iff `1 + c * Tr(A⁻¹ u wᵀ) ≠ 0`. -/
theorem isUnit_add_smul_vecMulVec_iff {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℂ} (hA : IsUnit A) (c : ℂ) (u w : Fin K → ℂ) :
    IsUnit (A + c • Matrix.vecMulVec u w) ↔
      1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace ≠ 0 := by
  constructor
  · intro hU hd0
    set B := A + c • Matrix.vecMulVec u w
    set v := A⁻¹ *ᵥ u
    have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    have hBv : B *ᵥ v = 0 := by
      calc
        B *ᵥ v = A *ᵥ (A⁻¹ *ᵥ u) + c • (Matrix.vecMulVec u w *ᵥ v) := by
          dsimp [B]; rw [Matrix.add_mulVec, Matrix.smul_mulVec]
        _ = (A * A⁻¹) *ᵥ u + c • ((w ⬝ᵥ v) • u) := by
          rw [Matrix.mulVec_mulVec, vecMulVec_mulVec]
        _ = (1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace) • u := by
          rw [hAA, Matrix.one_mulVec, trace_mul_vecMulVec, smul_smul, add_smul, one_smul]
        _ = 0 := by rw [hd0, zero_smul]
    have hv0 : v = 0 := by
      have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hU)
      calc
        v = (1 : Matrix (Fin K) (Fin K) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (B⁻¹ * B) *ᵥ v := by rw [hBB]
        _ = B⁻¹ *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v B⁻¹ B).symm
        _ = 0 := by rw [hBv, Matrix.mulVec_zero]
    have htr0 : (A⁻¹ * Matrix.vecMulVec u w).trace = 0 := by
      rw [trace_mul_vecMulVec]; change w ⬝ᵥ v = 0; rw [hv0, dotProduct_zero]
    rw [htr0, mul_zero, add_zero] at hd0
    exact one_ne_zero hd0
  · intro hd
    have hmul := mul_shermanMorrison_inv_eq_one hA c u w hd
    have hdet : ((A + c • Matrix.vecMulVec u w) *
        (A⁻¹ - (c / (1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace)) •
          (A⁻¹ * Matrix.vecMulVec u w * A⁻¹))).det = 1 := by
      rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

/-- Trace-form rank-one Sherman–Morrison inversion formula. -/
theorem inv_add_smul_vecMulVec_eq_sub_trace {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℂ} (hA : IsUnit A) (c : ℂ) (u w : Fin K → ℂ)
    (hd : 1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace ≠ 0) :
    (A + c • Matrix.vecMulVec u w)⁻¹ =
      A⁻¹ - (c / (1 + c * (A⁻¹ * Matrix.vecMulVec u w).trace)) •
        (A⁻¹ * Matrix.vecMulVec u w * A⁻¹) :=
  Matrix.inv_eq_right_inv (mul_shermanMorrison_inv_eq_one hA c u w hd)

/-- First Sherman–Morrison inversion step for $\mathbf{M}_1 = \mathbf{D} + \overline{q} \mathbf{C}$
with rank-one $\mathbf{C} = \mathbf{u} \mathbf{v}^H$. -/
theorem shermanMorrison_step1_inv {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (q : ℂ) (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0) :
    (D + star q • Matrix.vecMulVec u (star v))⁻¹ =
      D⁻¹ - (star q / (1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)))) •
        (D⁻¹ * Matrix.vecMulVec u (star v) * D⁻¹) :=
  inv_add_smul_vecMulVec_eq_sub_trace hD (star q) u (star v) hd1

/-- Invertibility of $\mathbf{M}_1 = \mathbf{D} + \overline{q} \mathbf{C}$ when $\mathbf{D}$ is
invertible and $1 + \overline{q} E_3 \neq 0$. -/
theorem shermanMorrison_step1_isUnit {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (q : ℂ) (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0) :
    IsUnit (D + star q • Matrix.vecMulVec u (star v)) :=
  (isUnit_add_smul_vecMulVec_iff hD (star q) u (star v)).mpr hd1

/-- Trace of the first Sherman–Morrison inverse:
$\mathrm{Tr}((\mathbf{D} + \overline{q} \mathbf{C})^{-1}) = E_1 -
\frac{\overline{q} E_2}{1 + \overline{q} E_3}$. -/
theorem shermanMorrison_step1_trace {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (q : ℂ) (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0) :
    ((D + star q • Matrix.vecMulVec u (star v))⁻¹).trace =
      traceInvE1 D⁻¹ - star q * traceInvE2 D⁻¹ (Matrix.vecMulVec u (star v)) /
        (1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v))) := by
  set C := Matrix.vecMulVec u (star v)
  rw [shermanMorrison_step1_inv hD q u v hd1, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have htr : (D⁻¹ * C * D⁻¹).trace = traceInvE2 D⁻¹ C := by
    rw [Matrix.trace_mul_comm (D⁻¹ * C) D⁻¹, ← Matrix.mul_assoc, ← sq, traceInvE2]
  rw [htr, traceInvE1, div_mul_eq_mul_div]

/-- Trace of $(\mathbf{D} + \overline{q} \mathbf{C})^{-1} \mathbf{C}^H$:
$\mathrm{Tr}(\mathbf{M}_1^{-1} \mathbf{C}^H) = E_8 -
\frac{\overline{q} E_7}{1 + \overline{q} E_3}$. -/
theorem shermanMorrison_step1_trace_mul_conjTranspose {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (q : ℂ) (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0) :
    ((D + star q • Matrix.vecMulVec u (star v))⁻¹ *
        (Matrix.vecMulVec u (star v))ᴴ).trace =
      traceInvE8 D⁻¹ (Matrix.vecMulVec u (star v)) -
        star q * traceInvE7 D⁻¹ (Matrix.vecMulVec u (star v)) /
          (1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v))) := by
  rw [shermanMorrison_step1_inv hD q u v hd1, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, traceInvE8, traceInvE7, div_mul_eq_mul_div]

/-- Trace of $(\mathbf{D} + \overline{q} \mathbf{C})^{-2} \mathbf{C}^H$:
$\mathrm{Tr}(\mathbf{M}_1^{-2} \mathbf{C}^H) = E_4 -
\frac{\overline{q} E_5}{1 + \overline{q} E_3} +
\frac{\overline{q}^2 E_6}{(1 + \overline{q} E_3)^2}$. -/
theorem shermanMorrison_step1_trace_sq_mul_conjTranspose {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (q : ℂ) (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0) :
    (((D + star q • Matrix.vecMulVec u (star v))⁻¹) ^ 2 *
        (Matrix.vecMulVec u (star v))ᴴ).trace =
      traceInvE4 D⁻¹ (Matrix.vecMulVec u (star v)) -
        star q * traceInvE5 D⁻¹ (Matrix.vecMulVec u (star v)) /
          (1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v))) +
        (star q) ^ 2 * traceInvE6 D⁻¹ (Matrix.vecMulVec u (star v)) /
          (1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v))) ^ 2 := by
  set C := Matrix.vecMulVec u (star v)
  set α := star q / (1 + star q * traceInvE3 D⁻¹ C)
  rw [shermanMorrison_step1_inv hD q u v hd1]
  have hsq : (D⁻¹ - α • (D⁻¹ * C * D⁻¹)) ^ 2 * Cᴴ =
      D⁻¹ ^ 2 * Cᴴ - α • (D⁻¹ ^ 2 * C * D⁻¹ * Cᴴ + D⁻¹ * C * D⁻¹ ^ 2 * Cᴴ) +
        (α ^ 2) • ((D⁻¹ * C * D⁻¹) ^ 2 * Cᴴ) := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul, Matrix.mul_assoc]; abel
  rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ← traceInvE4, ← traceInvE5, ← traceInvE6]
  dsimp only [α]; rw [div_pow]; ring

private theorem star_div_one_add_star_mul {q E₃ : ℂ} (hq : q * star q = 1) :
    star q / (1 + star q * E₃) = 1 / (q + E₃) := by
  have hq_ne : q ≠ 0 := left_ne_zero_of_mul_eq_one hq
  have h1 : q * (1 + star q * E₃) = q + E₃ := by linear_combination E₃ * hq
  rw [← mul_div_mul_left (star q) _ hq_ne, hq, h1]

/-- **Two-step Sherman–Morrison rational expansion**: for invertible $\mathbf{D} \in
\mathbb{C}^{K \times K}$, rank-one $\mathbf{C} = \mathbf{u} \mathbf{v}^H$, and unit-modulus
$q \in \mathbb{C}$ ($q \overline{q} = 1$), when both Sherman–Morrison denominators are non-zero,
$$\mathrm{Tr}((\mathbf{D} + \overline{q} \mathbf{C} + q \mathbf{C}^H)^{-1}) =
\frac{a_1 q^3 + a_2 q^2 + a_{3,\mathrm{exact}} q + a_4}{a_5 q^3 + a_6 q^2 + a_7 q + a_8}.$$ -/
theorem shermanMorrison_step2_trace_eq_rationalPhase {K : ℕ}
    {D : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) {q : ℂ} (hq : q * star q = 1)
    (u v : Fin K → ℂ)
    (hd1 : 1 + star q * traceInvE3 D⁻¹ (Matrix.vecMulVec u (star v)) ≠ 0)
    (hd2 : 1 + q * ((D + star q • Matrix.vecMulVec u (star v))⁻¹ *
      (Matrix.vecMulVec u (star v))ᴴ).trace ≠ 0) :
    let C := Matrix.vecMulVec u (star v)
    let E₁ := traceInvE1 D⁻¹; let E₂ := traceInvE2 D⁻¹ C
    let E₃ := traceInvE3 D⁻¹ C; let E₄ := traceInvE4 D⁻¹ C
    let E₅ := traceInvE5 D⁻¹ C; let E₆ := traceInvE6 D⁻¹ C
    let E₇ := traceInvE7 D⁻¹ C; let E₈ := traceInvE8 D⁻¹ C
    ((D + star q • C + q • Cᴴ)⁻¹).trace =
      rationalPhaseNum (coeffA1 E₁ E₄ E₈) (coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈)
        (coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈) (coeffA4 E₁ E₂ E₃) q /
      rationalPhaseDen (coeffA5 E₈) (coeffA6 E₃ E₇ E₈) (coeffA7 E₃ E₇ E₈) (coeffA8 E₃) q := by
  dsimp only
  have hM₁ := shermanMorrison_step1_isUnit hD q u v hd1
  have hCH := vecMulVec_conjTranspose u v
  have hd2' : 1 + q * ((D + star q • Matrix.vecMulVec u (star v))⁻¹ *
      Matrix.vecMulVec v (star u)).trace ≠ 0 := by rwa [← hCH]
  have hStep2 : (D + star q • Matrix.vecMulVec u (star v) + q • (Matrix.vecMulVec u (star v))ᴴ)⁻¹ =
      (D + star q • Matrix.vecMulVec u (star v))⁻¹ -
        (q / (1 + q * ((D + star q • Matrix.vecMulVec u (star v))⁻¹ *
          (Matrix.vecMulVec u (star v))ᴴ).trace)) •
          ((D + star q • Matrix.vecMulVec u (star v))⁻¹ * (Matrix.vecMulVec u (star v))ᴴ *
            (D + star q • Matrix.vecMulVec u (star v))⁻¹) := by
    rw [hCH]; exact inv_add_smul_vecMulVec_eq_sub_trace hM₁ q v (star u) hd2'
  have htrM₁sq : ((D + star q • Matrix.vecMulVec u (star v))⁻¹ * (Matrix.vecMulVec u (star v))ᴴ *
        (D + star q • Matrix.vecMulVec u (star v))⁻¹).trace =
      (((D + star q • Matrix.vecMulVec u (star v))⁻¹) ^ 2 *
        (Matrix.vecMulVec u (star v))ᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← sq]
  rw [shermanMorrison_step1_trace_mul_conjTranspose hD q u v hd1] at hd2
  rw [hStep2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrM₁sq,
    shermanMorrison_step1_trace hD q u v hd1,
    shermanMorrison_step1_trace_mul_conjTranspose hD q u v hd1,
    shermanMorrison_step1_trace_sq_mul_conjTranspose hD q u v hd1]
  set C := Matrix.vecMulVec u (star v)
  set E₁ := traceInvE1 D⁻¹; set E₂ := traceInvE2 D⁻¹ C; set E₃ := traceInvE3 D⁻¹ C
  set E₄ := traceInvE4 D⁻¹ C; set E₅ := traceInvE5 D⁻¹ C; set E₆ := traceInvE6 D⁻¹ C
  set E₇ := traceInvE7 D⁻¹ C; set E₈ := traceInvE8 D⁻¹ C
  have hstar := star_div_one_add_star_mul (E₃ := E₃) hq
  have hRew : ∀ X : ℂ, star q * X / (1 + star q * E₃) = X / (q + E₃) := fun X ↦ by
    rw [← div_mul_eq_mul_div, hstar, one_div_mul_eq_div]
  have hE₆ : (star q) ^ 2 * E₆ / (1 + star q * E₃) ^ 2 = E₆ / (q + E₃) ^ 2 := by
    rw [← div_mul_eq_mul_div, ← div_pow, hstar, div_pow, one_pow, one_div_mul_eq_div]
  rw [hRew E₂, hRew E₅, hE₆, hRew E₇]; rw [hRew E₇] at hd2
  have hqE₃ : q + E₃ ≠ 0 := by
    have hmul : q * (1 + star q * E₃) = q + E₃ := by linear_combination E₃ * hq
    rw [← hmul]; exact mul_ne_zero (left_ne_zero_of_mul_eq_one hq) hd1
  have h1 : 1 + q * (E₈ - E₇ / (q + E₃)) =
      ((q + E₃) * (1 + q * E₈) - q * E₇) / (q + E₃) := by field_simp [hqE₃]; ring
  have hDen_inner_ne : (q + E₃) * (1 + q * E₈) - q * E₇ ≠ 0 := fun h0 ↦
    hd2 (by rw [h1, h0, zero_div])
  have hDen_fac : rationalPhaseDen (coeffA5 E₈) (coeffA6 E₃ E₇ E₈) (coeffA7 E₃ E₇ E₈)
      (coeffA8 E₃) q = (q + E₃) * ((q + E₃) * (1 + q * E₈) - q * E₇) := by
    simp only [rationalPhaseDen, coeffA5, coeffA6, coeffA7, coeffA8]; ring
  rw [h1, hDen_fac]
  simp only [rationalPhaseNum, coeffA1, coeffA2, coeffA3Exact, coeffA3Paper, coeffA4]
  field_simp [hqE₃, hDen_inner_ne]; ring

/-- When $2 E_1 E_3 = E_2$, `coeffA3Exact` coincides with `coeffA3Paper`. -/
theorem coeffA3Exact_eq_coeffA3Paper_of_two_mul_eq
    {E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℂ} (h : 2 * E₁ * E₃ = E₂) :
    coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ = coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ := by
  rw [coeffA3Exact, h, add_sub_cancel_right]

private def ceP : Fin 1 → ℝ := fun _ ↦ 1

private def ceHRU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ := Matrix.of (fun _ _ ↦ 1)

private def ceTheta0 : Fin 1 × Fin 2 → ℝ := fun _ ↦ 0

private def ceHBR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ := Matrix.of (fun _ _ ↦ 1)

private theorem witness_risSystem_elemDecomp :
    let A_j := risElemResidualMatrix ceP ceHRU (phaseShiftMatrix ceTheta0) ceHBR (0, 0)
    let B_j := risElemRankOneMatrix ceP ceHRU ceHBR (0, 0)
    let D_j := elemConstMatrix A_j B_j
    let C_j := elemCrossMatrix A_j B_j
    (∀ k, 0 < ceP k) ∧ ceHRU ≠ 0 ∧ ceHBR ≠ 0 ∧ A_j ≠ 0 ∧ B_j ≠ 0 ∧
    A_j = Matrix.of (fun _ _ ↦ 1) ∧ B_j = Matrix.of (fun _ _ ↦ 1) ∧
    D_j = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    D_j⁻¹ = (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    IsUnit D_j ∧ C_j = (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    IsUnit (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR *
      (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR)ᴴ) ∧
    (1 : ℂ) = risElementResponse (ceTheta0 (0, 0)) ∧
    1 + star (1 : ℂ) * traceInvE3 D_j⁻¹ C_j ≠ 0 ∧
    1 + (1 : ℂ) * ((D_j + star (1 : ℂ) • C_j)⁻¹ * C_jᴴ).trace ≠ 0 ∧
    ((D_j + star (1 : ℂ) • C_j + (1 : ℂ) • C_jᴴ)⁻¹).trace = (4⁻¹ : ℂ) := by
  dsimp only
  set A_j := risElemResidualMatrix ceP ceHRU (phaseShiftMatrix ceTheta0) ceHBR (0, 0)
  set B_j := risElemRankOneMatrix ceP ceHRU ceHBR (0, 0)
  set D_j := elemConstMatrix A_j B_j
  set C_j := elemCrossMatrix A_j B_j
  have hp_pos : ∀ k : Fin 1, 0 < ceP k := fun _ ↦ by norm_num [ceP]
  have hHRU_ne : ceHRU ≠ 0 := fun h0 ↦ by
    simpa [ceHRU] using congrArg (fun M : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ ↦ M (0, 0) 0) h0
  have hHBR_ne : ceHBR ≠ 0 := fun h0 ↦ by
    simpa [ceHBR] using
      congrArg (fun M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ ↦ M (0, 0) (0, 0)) h0
  have hInvSqrt : invSqrtPowerDiag ceP = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ceP]
  have hScaled : scaledRISUserChannel ceP ceHRU = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    rw [scaledRISUserChannel_def, hInvSqrt, Matrix.one_mul]
    ext i j; simp [ceHRU]
  have hQ : phaseShiftMatrix ceTheta0 = 1 := by
    ext ml₁ ml₂
    by_cases h : ml₁ = ml₂
    · subst h; simp [ceTheta0]
    · simp [phaseShiftMatrix_apply_ne _ h, h]
  have hAj : A_j = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    ext i ⟨n, a⟩; fin_cases i; fin_cases n; fin_cases a
    simp only [A_j, risElemResidualMatrix_def, hScaled, hQ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
    simp [eraseDiagElem, ceHBR]
  have hBj : B_j = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    ext i ⟨n, a⟩; fin_cases i; fin_cases n; fin_cases a
    simp [B_j, risElemRankOneMatrix_def, hScaled, ceHBR, Matrix.vecMulVec_apply]
  have hAj_ne : A_j ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1 × Fin 1) ℂ ↦ M 0 (0, 0)) h0
    simp [hAj] at h00
  have hBj_ne : B_j ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1 × Fin 1) ℂ ↦ M 0 (0, 0)) h0
    simp [hBj] at h00
  have hDj : D_j = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [D_j, elemConstMatrix_def, hAj, hBj, Matrix.mul_apply]; norm_num
  have hDj_inv : D_j⁻¹ = (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hDj]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have hDj_unit : IsUnit D_j := by
    rw [hDj]; refine ⟨⟨(2 : ℂ) • 1, (2⁻¹ : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i; fin_cases j; simp
  have hCj : C_j = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [C_j, elemCrossMatrix_def, hAj, hBj, Matrix.mul_apply]
  have hGramUnit : IsUnit (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR *
      (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR)ᴴ) := by
    have hGram : reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR *
        (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR)ᴴ =
        (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j
      simp [reflectedChannel_def, hQ, ceHRU, ceHBR, Matrix.mul_apply]
      norm_num
    rw [hGram]; refine ⟨⟨(4 : ℂ) • 1, (4⁻¹ : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i; fin_cases j; simp
  have hq_resp : (1 : ℂ) = risElementResponse (ceTheta0 (0, 0)) := by simp [ceTheta0]
  have hd1 : 1 + star (1 : ℂ) * traceInvE3 D_j⁻¹ C_j ≠ 0 := by
    simp [traceInvE3_def, hDj_inv, hCj, Matrix.trace]; norm_num
  have hM1_inv : (D_j + star (1 : ℂ) • C_j)⁻¹ = (3⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hM1 : D_j + star (1 : ℂ) • C_j = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [hDj, hCj]; norm_num
    rw [hM1]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have hd2 : 1 + (1 : ℂ) * ((D_j + star (1 : ℂ) • C_j)⁻¹ * C_jᴴ).trace ≠ 0 := by
    rw [hM1_inv]; simp [hCj, Matrix.trace]; norm_num
  have hM2_inv : (D_j + star (1 : ℂ) • C_j + (1 : ℂ) • C_jᴴ)⁻¹ =
      (4⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hM2 : D_j + star (1 : ℂ) • C_j + (1 : ℂ) • C_jᴴ =
        (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [hDj, hCj]; norm_num
    rw [hM2]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have hTr : ((D_j + star (1 : ℂ) • C_j + (1 : ℂ) • C_jᴴ)⁻¹).trace = (4⁻¹ : ℂ) := by
    rw [hM2_inv]; simp [Matrix.trace]
  exact ⟨hp_pos, hHRU_ne, hHBR_ne, hAj_ne, hBj_ne, hAj, hBj, hDj, hDj_inv, hDj_unit, hCj,
    hGramUnit, hq_resp, hd1, hd2, hTr⟩

/-- Concrete non-degenerate RIS system ($K = 1, M = 1, L = 2, N = 1, N_a = 1$) refuting the
literal Table III formula `coeffA3Paper`: with $p_1 = 1$, $\mathbf{H}_{RU} =
\mathbf{1}_{2 \times 1}$, $\theta_0 = 0$, $\mathbf{H}_{BR} = \mathbf{1}_{2 \times 1}$, and
$q = e^{j(\theta_0)_{0,0}} = 1$, we obtain $\mathbf{A}_j = 1 \neq 0$, $\mathbf{B}_j = 1 \neq 0$,
$\mathbf{D}_j = 2$, $\mathbf{C}_j = 1$, and exact trace / analog power objective $\frac{1}{4} \neq
\frac{1}{6}$ from `coeffA3Paper`. -/
theorem exists_counterexample_coeffA3Paper :
    ∃ (p : Fin 1 → ℝ) (H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ)
      (θ₀ : Fin 1 × Fin 2 → ℝ) (H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ) (q : ℂ),
      let ml₀ : Fin 1 × Fin 2 := (0, 0)
      let A_j := risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR ml₀
      let B_j := risElemRankOneMatrix p H_RU H_BR ml₀
      let D_j := elemConstMatrix A_j B_j
      let C_j := elemCrossMatrix A_j B_j
      let E₁ := traceInvE1 D_j⁻¹; let E₂ := traceInvE2 D_j⁻¹ C_j
      let E₃ := traceInvE3 D_j⁻¹ C_j; let E₄ := traceInvE4 D_j⁻¹ C_j
      let E₅ := traceInvE5 D_j⁻¹ C_j; let E₆ := traceInvE6 D_j⁻¹ C_j
      let E₇ := traceInvE7 D_j⁻¹ C_j; let E₈ := traceInvE8 D_j⁻¹ C_j
      (∀ k, 0 < p k) ∧ H_RU ≠ 0 ∧ H_BR ≠ 0 ∧ A_j ≠ 0 ∧ B_j ≠ 0 ∧
      IsUnit (reflectedChannel H_RU (phaseShiftMatrix θ₀) H_BR *
        (reflectedChannel H_RU (phaseShiftMatrix θ₀) H_BR)ᴴ) ∧
      IsUnit D_j ∧ q = risElementResponse (θ₀ ml₀) ∧ q * star q = 1 ∧
      1 + star q * E₃ ≠ 0 ∧ 1 + q * ((D_j + star q • C_j)⁻¹ * C_jᴴ).trace ≠ 0 ∧
      ((D_j + star q • C_j + q • C_jᴴ)⁻¹).trace ≠
        rationalPhaseNum (coeffA1 E₁ E₄ E₈) (coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈)
          (coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈) (coeffA4 E₁ E₂ E₃) q /
        rationalPhaseDen (coeffA5 E₈) (coeffA6 E₃ E₇ E₈) (coeffA7 E₃ E₇ E₈) (coeffA8 E₃) q ∧
      analogPowerObj (zfBeamformer (reflectedChannel H_RU (phaseShiftMatrix θ₀) H_BR) p) ≠
        rationalPhaseNum (coeffA1 E₁ E₄ E₈) (coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈)
          (coeffA3Paper E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈) (coeffA4 E₁ E₂ E₃) q /
        rationalPhaseDen (coeffA5 E₈) (coeffA6 E₃ E₇ E₈) (coeffA7 E₃ E₇ E₈)
          (coeffA8 E₃) q := by
  obtain ⟨hp_pos, hHRU_ne, hHBR_ne, hAj_ne, hBj_ne, _, _, _, hDj_inv, hDj_unit, hCj,
    hGramUnit, hq_resp, hd1, hd2, hTr⟩ := witness_risSystem_elemDecomp
  refine ⟨ceP, ceHRU, ceTheta0, ceHBR, 1, hp_pos, hHRU_ne, hHBR_ne, hAj_ne, hBj_ne, hGramUnit,
    hDj_unit, hq_resp, by simp, hd1, hd2, ?_⟩
  have hObj :
      analogPowerObj (zfBeamformer (reflectedChannel ceHRU (phaseShiftMatrix ceTheta0) ceHBR) ceP) =
        (4⁻¹ : ℂ) := by
    rw [analogPowerObj_reflectedChannel_eq_elemDecomp hGramUnit hp_pos (0, 0), ← hq_resp]
    exact hTr
  rw [hTr, hObj, hDj_inv, hCj]
  simp only [sq, traceInvE1_def, traceInvE2_def, traceInvE3_def, traceInvE4_def,
    traceInvE5_def, traceInvE6_def, traceInvE7_def, traceInvE8_def, coeffA1_def, coeffA2_def,
    coeffA3Paper_def, coeffA4_def, coeffA5_def, coeffA6_def, coeffA7_def, coeffA8_def,
    rationalPhaseNum_def, rationalPhaseDen_def]
  refine ⟨by norm_num, by norm_num⟩

/-- Concrete non-degenerate RIS system ($K = 1, M = 1, L = 2, N = 1, N_a = 1$) refuting
$E_1 = \mathrm{eig}(\mathbf{A}_j)$: with $p_1 = 1$, $\mathbf{H}_{RU} = \mathbf{1}_{2 \times 1}$,
$\theta_0 = 0$, $\mathbf{H}_{BR} = \mathbf{1}_{2 \times 1}$, and $q = 1$, we obtain
$\mathbf{A}_j = 1 \neq 0$, $\mathbf{B}_j = 1 \neq 0$, $\mathbf{D}_j = 2$, and $\mathbf{C}_j = 1$,
so $\mathbf{A}_j$ has unique eigenvalue $\mu = 1 \neq \frac{1}{2} = \mathrm{Tr}(\mathbf{D}_j^{-1})$
and produces rational trace $\frac{3}{4} \neq \frac{1}{4}$. -/
theorem exists_counterexample_E1_eig :
    ∃ (p : Fin 1 → ℝ) (H_RU : Matrix (Fin 1 × Fin 2) (Fin 1) ℂ)
      (θ₀ : Fin 1 × Fin 2 → ℝ) (H_BR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℂ) (q : ℂ),
      let ml₀ : Fin 1 × Fin 2 := (0, 0)
      let A_j := risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR ml₀
      let B_j := risElemRankOneMatrix p H_RU H_BR ml₀
      let D_j := elemConstMatrix A_j B_j
      let C_j := elemCrossMatrix A_j B_j
      let E₂ := traceInvE2 D_j⁻¹ C_j; let E₃ := traceInvE3 D_j⁻¹ C_j
      let E₄ := traceInvE4 D_j⁻¹ C_j; let E₅ := traceInvE5 D_j⁻¹ C_j
      let E₆ := traceInvE6 D_j⁻¹ C_j; let E₇ := traceInvE7 D_j⁻¹ C_j
      let E₈ := traceInvE8 D_j⁻¹ C_j
      let A_sq : Matrix (Fin 1) (Fin 1) ℂ :=
        Matrix.reindex (Equiv.refl (Fin 1)) finProdFinEquiv A_j
      (∀ k, 0 < p k) ∧ H_RU ≠ 0 ∧ H_BR ≠ 0 ∧ A_j ≠ 0 ∧ B_j ≠ 0 ∧
      IsUnit D_j ∧ q = risElementResponse (θ₀ ml₀) ∧ q * star q = 1 ∧
      (∃ μ : ℂ, ∃ v : Fin 1 → ℂ, v ≠ 0 ∧ A_sq *ᵥ v = μ • v) ∧
      (∀ μ : ℂ, (∃ v : Fin 1 → ℂ, v ≠ 0 ∧ A_sq *ᵥ v = μ • v) →
        μ ≠ traceInvE1 D_j⁻¹ ∧
        ((D_j + star q • C_j + q • C_jᴴ)⁻¹).trace ≠
          rationalPhaseNum (coeffA1 μ E₄ E₈) (coeffA2 μ E₂ E₃ E₄ E₅ E₇ E₈)
            (coeffA3Exact μ E₂ E₃ E₄ E₅ E₆ E₇ E₈) (coeffA4 μ E₂ E₃) q /
          rationalPhaseDen (coeffA5 E₈) (coeffA6 E₃ E₇ E₈) (coeffA7 E₃ E₇ E₈)
            (coeffA8 E₃) q) := by
  obtain ⟨hp_pos, hHRU_ne, hHBR_ne, hAj_ne, hBj_ne, hAj, _, _, hDj_inv, hDj_unit, hCj,
    _, hq_resp, _, _, hTr⟩ := witness_risSystem_elemDecomp
  have hAsq : Matrix.reindex (Equiv.refl (Fin 1)) finProdFinEquiv
      (risElemResidualMatrix ceP ceHRU (phaseShiftMatrix ceTheta0) ceHBR (0, 0)) = 1 := by
    ext i j; fin_cases i; fin_cases j
    change risElemResidualMatrix ceP ceHRU (phaseShiftMatrix ceTheta0) ceHBR (0, 0) 0 (0, 0) = 1
    rw [hAj]; rfl
  refine ⟨ceP, ceHRU, ceTheta0, ceHBR, 1, hp_pos, hHRU_ne, hHBR_ne, hAj_ne, hBj_ne, hDj_unit,
    hq_resp, by simp, ?_, ?_⟩
  · refine ⟨1, fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    rw [hAsq, Matrix.one_mulVec, one_smul]
  · rintro μ ⟨v, hv, hAv⟩
    rw [hAsq, Matrix.one_mulVec] at hAv
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    have hμ1 : μ = 1 := by
      have h0 : v 0 = μ * v 0 := by simpa using congrFun hAv 0
      exact mul_right_cancel₀ hv0 (by simpa using h0.symm)
    subst hμ1
    rw [hTr, hDj_inv, hCj]
    simp [sq, traceInvE1_def, traceInvE2_def, traceInvE3_def, traceInvE4_def,
      traceInvE5_def, traceInvE6_def, traceInvE7_def, traceInvE8_def, coeffA1_def, coeffA2_def,
      coeffA3Exact_def, coeffA3Paper_def, coeffA4_def, coeffA5_def, coeffA6_def, coeffA7_def,
      coeffA8_def, rationalPhaseNum_def, rationalPhaseDen_def]
    norm_num

end Papers.arxiv_2011_08473

end
