module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Model, Cascaded Channels, and Optimal Power Elimination

Formalizes Section II and the power-elimination identities of Section III-A of Cai, Zhao, Xu,
and Zhang (`arXiv:2012.07218v1`):

1. **System parameters and unit-modulus constraints**: `SystemParams` (`κU`, `κA`, `σASq`,
   `σDSq`, `γA`, `γD > 0`), rate constants `γBar1`, `γBar2`, `γBar3`, and the unit-modulus torus
   `IsUnitModulus`.
2. **Cascaded IRS channels & effective power gains**: `cascadedChannel`
   ($\mathrm{Diag}(\overline{f_1})f_2$), equivalence with diagonal passive beamforming matrices
   $\mathbf{\Theta} = \mathrm{Diag}(\boldsymbol{\theta})$, and the effective channel power gains
   $\lambda_U, \lambda_D, \lambda_{DU}$ (Case 1), $\omega_D, \omega_{DU}$ (Case 2), and
   $\xi_U, \xi_{DU}$ (Case 3).
3. **FD and HD power minimization & optimal transmit powers**: feasibility predicates for
   Cases 1–3 in full-duplex (`IsFeasibleFD1`–`IsFeasibleFD3`) and half-duplex
   (`IsFeasibleHD1`–`IsFeasibleHD3`), exact optimal transmit powers $p_U^*, p_A^*$ (Eqs. (7)–(8)),
   and reduced passive-beamforming power objectives
   $L_1, \tilde{L}_1, L_2, \tilde{L}_2, L_3, \tilde{L}_3$.
4. **Channel gain maximization (CGM) beamforming**: phase-aligned unit-modulus vectors
   $\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}, \boldsymbol{\theta}_{DU}^{**}$
   (Eqs. (11), (20)), global maximization of $\lambda_U, \lambda_D, \omega_D, \xi_U$, and global
   optimality for HD power minimization.

## Main declarations

- `Papers.arxiv_2012_07218.SystemParams`, `γBar1`, `γBar2`, `γBar3`.
- `Papers.arxiv_2012_07218.IsUnitModulus`, `cascadedChannel`,
  `star_dotProduct_cascadedChannel_eq`.
- `Papers.arxiv_2012_07218.Case1Channels`, `Case2Channels`, `Case3Channels`.
- `Papers.arxiv_2012_07218.IsFeasibleFD1`, `IsFeasibleHD1`, `optPU1`, `optPA1`, `L1`, `tildeL1`,
  `L1_le_weightedPower_of_isFeasibleFD1`, `tildeL1_le_weightedPower_of_isFeasibleHD1`.
- `Papers.arxiv_2012_07218.IsFeasibleFD2`, `IsFeasibleHD2`, `optPU2`, `optPA2`, `L2`, `tildeL2`,
  `IsFeasibleFD3`, `IsFeasibleHD3`, `optPU3`, `optPA3`, `L3`, `tildeL3`.
- `Papers.arxiv_2012_07218.phaseAlignVec`, `cgmThetaU`, `cgmThetaD`, `cgmThetaDU2`,
  `cgmThetaDU3`, `lambdaU_le_cgmThetaU`, `lambdaD_le_cgmThetaD`, `tildeL1_cgm_le`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{Section2:system}` (`eq:case3`, `eq:case1`, `eq:case2`, `problemhd1`): system model,
  cascaded channels, effective power gains, and FD/HD optimization problems.
- `\label{subsectionIVA}` (`optimal_p_1`, `optimal_p_2`, `eq:31`, `eq:34`, `eq:suboptimal1111`,
  `obj_case2`, `problemhd22`, `obj_case2_HD`, `eq:suboptima2222`, `powerconsumption2222`):
  optimal transmit powers, reduced objectives, and CGM passive beamforming.

## Formalization Notes

In Eqs. (11) and (20), the manuscript
prints $\exp(j(\angle h\,\mathbf{1} - \angle \mathbf{v}))$, whereas under conjugate-transpose
inner products $\mathbf{v}^H\boldsymbol{\theta} = \sum_i \overline{v_i}\theta_i$ phase alignment
requires $\exp(j(\angle h\,\mathbf{1} + \angle \mathbf{v}))$. `phaseAlignVec` implements the
repaired `+` formula; see `README.md#formalization-notes` and
`Papers/arxiv_2012_07218/ErrataCounterexamples.lean`.
-/

@[expose] public section

open Matrix Real

namespace Papers.arxiv_2012_07218

/-! ### System Parameters and Unit-Modulus Constraints -/

/-- Positive system parameters for the two-user IRS-aided communication model:
power weights $\kappa_U, \kappa_A > 0$, receiver noise variances $\sigma_A^2, \sigma_D^2 > 0$,
and target spectral efficiencies $\gamma_A, \gamma_D > 0$ (in bits/s/Hz). -/
@[ext]
structure SystemParams where
  /-- Uplink transmit power weight $\kappa_U > 0$. -/
  κU : ℝ
  /-- Downlink transmit power weight $\kappa_A > 0$. -/
  κA : ℝ
  /-- Noise variance $\sigma_A^2 > 0$ at the access point. -/
  σASq : ℝ
  /-- Noise variance $\sigma_D^2 > 0$ at the downlink user. -/
  σDSq : ℝ
  /-- Uplink target rate $\gamma_A > 0$ (bits/s/Hz). -/
  γA : ℝ
  /-- Downlink target rate $\gamma_D > 0$ (bits/s/Hz). -/
  γD : ℝ
  /-- Positivity of $\kappa_U$. -/
  κU_pos : 0 < κU
  /-- Positivity of $\kappa_A$. -/
  κA_pos : 0 < κA
  /-- Positivity of $\sigma_A^2$. -/
  σASq_pos : 0 < σASq
  /-- Positivity of $\sigma_D^2$. -/
  σDSq_pos : 0 < σDSq
  /-- Positivity of $\gamma_A$. -/
  γA_pos : 0 < γA
  /-- Positivity of $\gamma_D$. -/
  γD_pos : 0 < γD

/-- Coefficient $\bar{\gamma}_1 \triangleq \kappa_A (2^{\gamma_D} - 1)\sigma_A^2(2^{\gamma_A} - 1)$
from Eq. (9). -/
noncomputable def γBar1 (P : SystemParams) : ℝ :=
  P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1)

/-- Coefficient $\bar{\gamma}_2 \triangleq \kappa_A (2^{\gamma_D} - 1)\sigma_D^2$
from Eq. (9). -/
noncomputable def γBar2 (P : SystemParams) : ℝ :=
  P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq

/-- Coefficient $\bar{\gamma}_3 \triangleq \kappa_U (2^{\gamma_A} - 1)\sigma_A^2$
from Eq. (9). -/
noncomputable def γBar3 (P : SystemParams) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * P.σASq

theorem γBar1_def (P : SystemParams) :
    γBar1 P = P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) := rfl

theorem γBar2_def (P : SystemParams) :
    γBar2 P = P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq := rfl

theorem γBar3_def (P : SystemParams) :
    γBar3 P = P.κU * ((2 : ℝ) ^ P.γA - 1) * P.σASq := rfl

theorem two_rpow_γA_sub_one_pos (P : SystemParams) : 0 < (2 : ℝ) ^ P.γA - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ P.γA := Real.one_lt_rpow (by norm_num) P.γA_pos
  linarith

theorem two_rpow_γD_sub_one_pos (P : SystemParams) : 0 < (2 : ℝ) ^ P.γD - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ P.γD := Real.one_lt_rpow (by norm_num) P.γD_pos
  linarith

theorem γBar1_pos (P : SystemParams) : 0 < γBar1 P := by
  rw [γBar1_def]
  have h1 := P.κA_pos
  have h2 := two_rpow_γD_sub_one_pos P
  have h3 := P.σASq_pos
  have h4 := two_rpow_γA_sub_one_pos P
  positivity

theorem γBar2_pos (P : SystemParams) : 0 < γBar2 P := by
  rw [γBar2_def]
  have h1 := P.κA_pos
  have h2 := two_rpow_γD_sub_one_pos P
  have h3 := P.σDSq_pos
  positivity

theorem γBar3_pos (P : SystemParams) : 0 < γBar3 P := by
  rw [γBar3_def]
  have h1 := P.κU_pos
  have h2 := two_rpow_γA_sub_one_pos P
  have h3 := P.σASq_pos
  positivity

/-- Unit-modulus constraint $|\theta(n)| = 1$ for all $n \in \{1, \dots, N\}$ on the passive
reflection coefficients of an IRS (Eqs. (3d), (4d), (5d)). -/
def IsUnitModulus {n : ℕ} (θ : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖θ i‖ = 1

theorem isUnitModulus_def {n : ℕ} (θ : Fin n → ℂ) :
    IsUnitModulus θ = ∀ i : Fin n, ‖θ i‖ = 1 := rfl

/-- Cascaded IRS channel vector $\mathrm{Diag}(\mathrm{conj}(\mathbf{f}_1))\mathbf{f}_2$,
whose $i$-th entry is $\overline{f_{1, i}} f_{2, i}$. -/
def cascadedChannel {n : ℕ} (f₁ f₂ : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ star (f₁ i) * f₂ i

@[simp]
theorem cascadedChannel_apply {n : ℕ} (f₁ f₂ : Fin n → ℂ) (i : Fin n) :
    cascadedChannel f₁ f₂ i = star (f₁ i) * f₂ i := rfl

/-- Equivalence between the quadratic form $\mathbf{f}_2^H \mathrm{Diag}(\boldsymbol{\theta})
\mathbf{f}_1$ through a diagonal passive beamforming matrix $\mathbf{\Theta} =
\mathrm{Diag}(\boldsymbol{\theta})$ and the inner product
$(\mathrm{Diag}(\mathrm{conj}(\mathbf{f}_1))\mathbf{f}_2)^H \boldsymbol{\theta}$. -/
theorem star_dotProduct_cascadedChannel_eq {n : ℕ} (f₁ f₂ θ : Fin n → ℂ) :
    star (cascadedChannel f₁ f₂) ⬝ᵥ θ = star f₂ ⬝ᵥ (Matrix.diagonal θ *ᵥ f₁) := by
  simp only [dotProduct, Pi.star_apply, cascadedChannel_apply, star_mul', star_star,
    Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Channel Configurations and Effective Power Gains (Cases 1, 2, 3) -/

/-- Channel realization for **Case 1** (distributed deployment): IRS 1 near the UL user has
$N_1 = \rho N$ elements and IRS 2 near the DL user has $N_2 = (1 - \rho) N$ elements. -/
@[ext]
structure Case1Channels (N₁ N₂ : ℕ) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL co-channel interference coefficient $g$. -/
  g : ℂ
  /-- UL-to-IRS 1 channel vector $\mathbf{f}_{IU} \in \mathbb{C}^{N_1}$. -/
  fIU : Fin N₁ → ℂ
  /-- IRS 1-to-AP channel vector $\mathbf{f}_{AI} \in \mathbb{C}^{N_1}$. -/
  fAI : Fin N₁ → ℂ
  /-- IRS 1-to-DL channel vector $\mathbf{f}_{DI} \in \mathbb{C}^{N_1}$. -/
  fDI : Fin N₁ → ℂ
  /-- AP-to-IRS 2 channel vector $\mathbf{g}_{IA} \in \mathbb{C}^{N_2}$. -/
  gIA : Fin N₂ → ℂ
  /-- IRS 2-to-DL channel vector $\mathbf{g}_{DI} \in \mathbb{C}^{N_2}$. -/
  gDI : Fin N₂ → ℂ
  /-- UL-to-IRS 2 channel vector $\mathbf{g}_{IU} \in \mathbb{C}^{N_2}$. -/
  gIU : Fin N₂ → ℂ

namespace Case1Channels

variable {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)

/-- Cascaded UL-IRS 1-AP channel
$\mathbf{f}_{AU} \triangleq \mathrm{Diag}(\overline{\mathbf{f}_{IU}})\mathbf{f}_{AI}$. -/
def fAU : Fin N₁ → ℂ := cascadedChannel C.fIU C.fAI

/-- Cascaded AP-IRS 2-DL channel
$\mathbf{g}_{DA} \triangleq \mathrm{Diag}(\overline{\mathbf{g}_{IA}})\mathbf{g}_{DI}$. -/
def gDA : Fin N₂ → ℂ := cascadedChannel C.gIA C.gDI

/-- Cascaded UL-IRS 1-DL interference channel
$\mathbf{f}_{DU} \triangleq \mathrm{Diag}(\overline{\mathbf{f}_{IU}})\mathbf{f}_{DI}$. -/
def fDU : Fin N₁ → ℂ := cascadedChannel C.fIU C.fDI

/-- Cascaded UL-IRS 2-DL interference channel
$\mathbf{g}_{DU} \triangleq \mathrm{Diag}(\overline{\mathbf{g}_{IU}})\mathbf{g}_{DI}$. -/
def gDU : Fin N₂ → ℂ := cascadedChannel C.gIU C.gDI

theorem fAU_def : C.fAU = cascadedChannel C.fIU C.fAI := rfl
theorem gDA_def : C.gDA = cascadedChannel C.gIA C.gDI := rfl
theorem fDU_def : C.fDU = cascadedChannel C.fIU C.fDI := rfl
theorem gDU_def : C.gDU = cascadedChannel C.gIU C.gDI := rfl

/-- Effective UL channel power gain $\lambda_U(\boldsymbol{\theta}_U) \triangleq
|h_{AU} + \mathbf{f}_{AU}^H \boldsymbol{\theta}_U|^2$. -/
noncomputable def lambdaU (θU : Fin N₁ → ℂ) : ℝ :=
  ‖C.hAU + star C.fAU ⬝ᵥ θU‖ ^ 2

/-- Effective DL channel power gain $\lambda_D(\boldsymbol{\theta}_D) \triangleq
|h_{DA} + \mathbf{g}_{DA}^H \boldsymbol{\theta}_D|^2$. -/
noncomputable def lambdaD (θD : Fin N₂ → ℂ) : ℝ :=
  ‖C.hDA + star C.gDA ⬝ᵥ θD‖ ^ 2

/-- Effective UL-to-DL interference power gain $\lambda_{DU}(\boldsymbol{\theta}_U,
\boldsymbol{\theta}_D) \triangleq |g + \mathbf{f}_{DU}^H \boldsymbol{\theta}_U +
\mathbf{g}_{DU}^H \boldsymbol{\theta}_D|^2$. -/
noncomputable def lambdaDU (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℝ :=
  ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ^ 2

theorem lambdaU_def (θU : Fin N₁ → ℂ) : C.lambdaU θU = ‖C.hAU + star C.fAU ⬝ᵥ θU‖ ^ 2 := rfl
theorem lambdaD_def (θD : Fin N₂ → ℂ) : C.lambdaD θD = ‖C.hDA + star C.gDA ⬝ᵥ θD‖ ^ 2 := rfl
theorem lambdaDU_def (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    C.lambdaDU θU θD = ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ^ 2 := rfl

theorem lambdaU_nonneg (θU : Fin N₁ → ℂ) : 0 ≤ C.lambdaU θU := sq_nonneg _
theorem lambdaD_nonneg (θD : Fin N₂ → ℂ) : 0 ≤ C.lambdaD θD := sq_nonneg _
theorem lambdaDU_nonneg (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : 0 ≤ C.lambdaDU θU θD := sq_nonneg _

end Case1Channels

/-- Channel realization for **Case 2** (centralized IRS of size $N$ placed near the DL user). -/
@[ext]
structure Case2Channels (N : ℕ) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL interference coefficient $g$. -/
  g : ℂ
  /-- AP-to-IRS channel vector $\tilde{\mathbf{g}}_{IA} \in \mathbb{C}^N$. -/
  gTildeIA : Fin N → ℂ
  /-- IRS-to-DL channel vector $\tilde{\mathbf{g}}_{DI} \in \mathbb{C}^N$. -/
  gTildeDI : Fin N → ℂ
  /-- UL-to-IRS channel vector $\tilde{\mathbf{g}}_{IU} \in \mathbb{C}^N$. -/
  gTildeIU : Fin N → ℂ

namespace Case2Channels

variable {N : ℕ} (C : Case2Channels N)

/-- Cascaded AP-IRS-DL channel
$\tilde{\mathbf{g}}_{DA} \triangleq
\mathrm{Diag}(\overline{\tilde{\mathbf{g}}_{IA}})\tilde{\mathbf{g}}_{DI}$. -/
def gTildeDA : Fin N → ℂ := cascadedChannel C.gTildeIA C.gTildeDI

/-- Cascaded UL-IRS-DL channel
$\tilde{\mathbf{g}}_{DU} \triangleq
\mathrm{Diag}(\overline{\tilde{\mathbf{g}}_{IU}})\tilde{\mathbf{g}}_{DI}$. -/
def gTildeDU : Fin N → ℂ := cascadedChannel C.gTildeIU C.gTildeDI

theorem gTildeDA_def : C.gTildeDA = cascadedChannel C.gTildeIA C.gTildeDI := rfl
theorem gTildeDU_def : C.gTildeDU = cascadedChannel C.gTildeIU C.gTildeDI := rfl

/-- Effective DL channel power gain $\omega_D(\boldsymbol{\theta}_{DU}) \triangleq
|h_{DA} + \tilde{\mathbf{g}}_{DA}^H \boldsymbol{\theta}_{DU}|^2$. -/
noncomputable def omegaD (θDU : Fin N → ℂ) : ℝ :=
  ‖C.hDA + star C.gTildeDA ⬝ᵥ θDU‖ ^ 2

/-- Effective UL-to-DL interference power gain $\omega_{DU}(\boldsymbol{\theta}_{DU}) \triangleq
|g + \tilde{\mathbf{g}}_{DU}^H \boldsymbol{\theta}_{DU}|^2$. -/
noncomputable def omegaDU (θDU : Fin N → ℂ) : ℝ :=
  ‖C.g + star C.gTildeDU ⬝ᵥ θDU‖ ^ 2

theorem omegaD_def (θDU : Fin N → ℂ) : C.omegaD θDU = ‖C.hDA + star C.gTildeDA ⬝ᵥ θDU‖ ^ 2 := rfl
theorem omegaDU_def (θDU : Fin N → ℂ) : C.omegaDU θDU = ‖C.g + star C.gTildeDU ⬝ᵥ θDU‖ ^ 2 := rfl

theorem omegaD_nonneg (θDU : Fin N → ℂ) : 0 ≤ C.omegaD θDU := sq_nonneg _
theorem omegaDU_nonneg (θDU : Fin N → ℂ) : 0 ≤ C.omegaDU θDU := sq_nonneg _

end Case2Channels

/-- Channel realization for **Case 3** (centralized IRS of size $N$ placed near the UL user). -/
@[ext]
structure Case3Channels (N : ℕ) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL interference coefficient $g$. -/
  g : ℂ
  /-- UL-to-IRS channel vector $\tilde{\mathbf{f}}_{IU} \in \mathbb{C}^N$. -/
  fTildeIU : Fin N → ℂ
  /-- IRS-to-AP channel vector $\tilde{\mathbf{f}}_{AI} \in \mathbb{C}^N$. -/
  fTildeAI : Fin N → ℂ
  /-- IRS-to-DL channel vector $\tilde{\mathbf{f}}_{DI} \in \mathbb{C}^N$. -/
  fTildeDI : Fin N → ℂ

namespace Case3Channels

variable {N : ℕ} (C : Case3Channels N)

/-- Cascaded UL-IRS-AP channel
$\tilde{\mathbf{f}}_{AU} \triangleq
\mathrm{Diag}(\overline{\tilde{\mathbf{f}}_{IU}})\tilde{\mathbf{f}}_{AI}$. -/
def fTildeAU : Fin N → ℂ := cascadedChannel C.fTildeIU C.fTildeAI

/-- Cascaded UL-IRS-DL channel
$\tilde{\mathbf{f}}_{DU} \triangleq
\mathrm{Diag}(\overline{\tilde{\mathbf{f}}_{DI}})\tilde{\mathbf{f}}_{IU}$. -/
def fTildeDU : Fin N → ℂ := cascadedChannel C.fTildeDI C.fTildeIU

theorem fTildeAU_def : C.fTildeAU = cascadedChannel C.fTildeIU C.fTildeAI := rfl
theorem fTildeDU_def : C.fTildeDU = cascadedChannel C.fTildeDI C.fTildeIU := rfl

/-- Effective UL channel power gain $\xi_U(\boldsymbol{\theta}_{DU}) \triangleq
|h_{AU} + \tilde{\mathbf{f}}_{AU}^H \boldsymbol{\theta}_{DU}|^2$. -/
noncomputable def xiU (θDU : Fin N → ℂ) : ℝ :=
  ‖C.hAU + star C.fTildeAU ⬝ᵥ θDU‖ ^ 2

/-- Effective UL-to-DL interference power gain $\xi_{DU}(\boldsymbol{\theta}_{DU}) \triangleq
|g + \tilde{\mathbf{f}}_{DU}^H \boldsymbol{\theta}_{DU}|^2$. -/
noncomputable def xiDU (θDU : Fin N → ℂ) : ℝ :=
  ‖C.g + star C.fTildeDU ⬝ᵥ θDU‖ ^ 2

theorem xiU_def (θDU : Fin N → ℂ) : C.xiU θDU = ‖C.hAU + star C.fTildeAU ⬝ᵥ θDU‖ ^ 2 := rfl
theorem xiDU_def (θDU : Fin N → ℂ) : C.xiDU θDU = ‖C.g + star C.fTildeDU ⬝ᵥ θDU‖ ^ 2 := rfl

theorem xiU_nonneg (θDU : Fin N → ℂ) : 0 ≤ C.xiU θDU := sq_nonneg _
theorem xiDU_nonneg (θDU : Fin N → ℂ) : 0 ≤ C.xiDU θDU := sq_nonneg _

end Case3Channels

/-! ### Feasibility and Reduced Power Objectives for FD and HD Systems -/

/-- Weighted sum transmit power objective $\kappa_U p_U + \kappa_A p_A$ (Eq. (3a)). -/
def weightedPower (P : SystemParams) (pU pA : ℝ) : ℝ :=
  P.κU * pU + P.κA * pA

theorem weightedPower_def (P : SystemParams) (pU pA : ℝ) :
    weightedPower P pU pA = P.κU * pU + P.κA * pA := rfl

/-- Feasibility predicate for the **FD Case 1** power minimization problem (Eq. (3)), requiring
$p_U, p_A \ge 0$, UL and DL base-2 Shannon rate constraints, and
unit-modulus reflection vectors. -/
def IsFeasibleFD1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (pU pA : ℝ) (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ Real.logb 2 (1 + pU * C.lambdaU θU / P.σASq) ∧
  P.γD ≤ Real.logb 2 (1 + pA * C.lambdaD θD / (pU * C.lambdaDU θU θD + P.σDSq)) ∧
  IsUnitModulus θU ∧ IsUnitModulus θD

/-- Feasibility predicate for the **HD Case 1** power minimization problem (Eq. (6)), with
factor $1/2$ bandwidth/time split and no UL-to-DL interference. -/
def IsFeasibleHD1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (pU pA : ℝ) (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pU * C.lambdaU θU / ((1 / 2 : ℝ) * P.σASq)) ∧
  P.γD ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pA * C.lambdaD θD / ((1 / 2 : ℝ) * P.σDSq)) ∧
  IsUnitModulus θU ∧ IsUnitModulus θD

/-- Optimal FD Case 1 uplink transmit power $p_U^*(\boldsymbol{\theta}_U) =
\frac{(2^{\gamma_A}-1)\sigma_A^2}{\lambda_U(\boldsymbol{\theta}_U)}$ (Eq. (7)). -/
noncomputable def optPU1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) : ℝ :=
  ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.lambdaU θU

/-- Optimal FD Case 1 downlink transmit power $p_A^*(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$
(Eq. (8)). -/
noncomputable def optPA1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℝ :=
  ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.lambdaDU θU θD /
      (C.lambdaD θD * C.lambdaU θU) +
    ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.lambdaD θD

/-- Reduced FD Case 1 power objective $L_1(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)
\triangleq \kappa_U p_U^* + \kappa_A p_A^*$ (Eq. (9)). -/
noncomputable def L1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℝ :=
  γBar1 P * C.lambdaDU θU θD / (C.lambdaD θD * C.lambdaU θU) +
    γBar2 P / C.lambdaD θD + γBar3 P / C.lambdaU θU

/-- Reduced HD Case 1 power objective $\tilde{L}_1(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$
(Eq. (10)). -/
noncomputable def tildeL1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) : ℝ :=
  P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU θU) +
    P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD θD)

theorem L1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    L1 P C θU θD =
      γBar1 P * C.lambdaDU θU θD / (C.lambdaD θD * C.lambdaU θU) +
        γBar2 P / C.lambdaD θD + γBar3 P / C.lambdaU θU := rfl

theorem tildeL1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    tildeL1 P C θU θD =
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU θU) +
        P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD θD) := rfl

/-- Helper equivalence: for $x > -1$, $\gamma \le \log_2(1 + x) \iff 2^\gamma - 1 \le x$. -/
private theorem rpow_sub_one_le_iff_le_logb {γ x : ℝ} (hx : -1 < x) :
    (2 : ℝ) ^ γ - 1 ≤ x ↔ γ ≤ Real.logb 2 (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1x]
  constructor <;> intro h <;> linarith

/-- **Exact optimal power elimination for FD Case 1 (Eqs. (7)–(9)).**
For any feasible tuple $(p_U, p_A, \boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$ of problem (3)
with nonvanishing effective channel gains $\lambda_U(\boldsymbol{\theta}_U),
\lambda_D(\boldsymbol{\theta}_D) > 0$, we have $p_U^* \le p_U$, $p_A^* \le p_A$, and
$L_1(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D) \le \kappa_U p_U + \kappa_A p_A$. -/
theorem L1_le_weightedPower_of_isFeasibleFD1 {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {pU pA : ℝ} {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ}
    (hfeas : IsFeasibleFD1 P C pU pA θU θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD) :
    optPU1 P C θU ≤ pU ∧ optPA1 P C θU θD ≤ pA ∧
      L1 P C θU θD ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _, _⟩
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hlamDU := C.lambdaDU_nonneg θU θD
  have hargA : -1 < pU * C.lambdaU θU / P.σASq := by
    have : 0 ≤ pU * C.lambdaU θU / P.σASq := by positivity
    linarith
  have hdenD : 0 < pU * C.lambdaDU θU θD + P.σDSq := by positivity
  have hargD : -1 < pA * C.lambdaD θD / (pU * C.lambdaDU θU θD + P.σDSq) := by
    have : 0 ≤ pA * C.lambdaD θD / (pU * C.lambdaDU θU θD + P.σDSq) := by positivity
    linarith
  have hA' : (2 : ℝ) ^ P.γA - 1 ≤ pU * C.lambdaU θU / P.σASq :=
    (rpow_sub_one_le_iff_le_logb hargA).mpr hrateA
  have hD' : (2 : ℝ) ^ P.γD - 1 ≤ pA * C.lambdaD θD / (pU * C.lambdaDU θU θD + P.σDSq) :=
    (rpow_sub_one_le_iff_le_logb hargD).mpr hrateD
  have hpU_lb : optPU1 P C θU ≤ pU := by
    rw [optPU1, div_le_iff₀ hlamU]
    rw [le_div_iff₀ hσA] at hA'
    linarith
  have hD'' : ((2 : ℝ) ^ P.γD - 1) * (pU * C.lambdaDU θU θD + P.σDSq) ≤ pA * C.lambdaD θD := by
    rwa [le_div_iff₀ hdenD] at hD'
  have h2D_pos := two_rpow_γD_sub_one_pos P
  have hpA_lb : optPA1 P C θU θD ≤ pA := by
    rw [optPA1]
    have hmon :
        ((2 : ℝ) ^ P.γD - 1) * (optPU1 P C θU * C.lambdaDU θU θD + P.σDSq) ≤
          ((2 : ℝ) ^ P.γD - 1) * (pU * C.lambdaDU θU θD + P.σDSq) := by
      gcongr
    have hcomb :
        ((2 : ℝ) ^ P.γD - 1) * (optPU1 P C θU * C.lambdaDU θU θD + P.σDSq) / C.lambdaD θD ≤ pA := by
      rw [div_le_iff₀ hlamD]
      exact hmon.trans hD''
    convert hcomb using 1
    rw [optPU1]
    field_simp [hlamU.ne', hlamD.ne']
  refine ⟨hpU_lb, hpA_lb, ?_⟩
  have heq : weightedPower P (optPU1 P C θU) (optPA1 P C θU θD) = L1 P C θU θD := by
    rw [weightedPower_def, optPU1, optPA1, L1_def, γBar1_def, γBar2_def, γBar3_def]
    field_simp [hlamU.ne', hlamD.ne']
    ring
  rw [← heq, weightedPower_def, weightedPower_def]
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  nlinarith

/-- Achievement of $L_1(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$ by the optimal powers
$(p_U^*, p_A^*)$ in problem (3) whenever $\lambda_U(\boldsymbol{\theta}_U),
\lambda_D(\boldsymbol{\theta}_D) > 0$ and $(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$ are
unit-modulus. -/
theorem isFeasibleFD1_optPowers {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ} (hθU : IsUnitModulus θU) (hθD : IsUnitModulus θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD) :
    IsFeasibleFD1 P C (optPU1 P C θU) (optPA1 P C θU θD) θU θD := by
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hlamDU := C.lambdaDU_nonneg θU θD
  have hpU_pos : 0 < optPU1 P C θU := by
    rw [optPU1]
    positivity
  have hpA_pos : 0 < optPA1 P C θU θD := by
    rw [optPA1]
    positivity
  refine ⟨hpU_pos.le, hpA_pos.le, ?_, ?_, hθU, hθD⟩
  · have hargA : -1 < optPU1 P C θU * C.lambdaU θU / P.σASq := by
      have : 0 ≤ optPU1 P C θU * C.lambdaU θU / P.σASq := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb hargA, optPU1]
    have heq : ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.lambdaU θU * C.lambdaU θU / P.σASq =
        (2 : ℝ) ^ P.γA - 1 := by
      field_simp [hlamU.ne', hσA.ne']
    exact heq.ge
  · have hdenD : 0 < optPU1 P C θU * C.lambdaDU θU θD + P.σDSq := by positivity
    have hargD : -1 < optPA1 P C θU θD * C.lambdaD θD /
        (optPU1 P C θU * C.lambdaDU θU θD + P.σDSq) := by
      have : 0 ≤ optPA1 P C θU θD * C.lambdaD θD /
          (optPU1 P C θU * C.lambdaDU θU θD + P.σDSq) := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb hargD, optPU1, optPA1]
    have heq :
        (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.lambdaDU θU θD /
            (C.lambdaD θD * C.lambdaU θU) +
          ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.lambdaD θD) * C.lambdaD θD /
          (((2 : ℝ) ^ P.γA - 1) * P.σASq / C.lambdaU θU * C.lambdaDU θU θD + P.σDSq) =
        (2 : ℝ) ^ P.γD - 1 := by
      field_simp [hlamU.ne', hlamD.ne', hdenD.ne']
    exact heq.ge

/-- **Exact optimal power elimination for HD Case 1 (Eq. (10)).**
For any feasible tuple of problem (6) with $\lambda_U(\boldsymbol{\theta}_U),
\lambda_D(\boldsymbol{\theta}_D) > 0$, $\tilde{L}_1(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)
\le \kappa_U p_U + \kappa_A p_A$. -/
theorem tildeL1_le_weightedPower_of_isFeasibleHD1 {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {pU pA : ℝ} {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ}
    (hfeas : IsFeasibleHD1 P C pU pA θU θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD) :
    tildeL1 P C θU θD ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _, _⟩
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hrateA' : 2 * P.γA ≤ Real.logb 2 (1 + pU * C.lambdaU θU / ((1 / 2 : ℝ) * P.σASq)) := by
    linarith
  have hrateD' : 2 * P.γD ≤ Real.logb 2 (1 + pA * C.lambdaD θD / ((1 / 2 : ℝ) * P.σDSq)) := by
    linarith
  have hargA : -1 < pU * C.lambdaU θU / ((1 / 2 : ℝ) * P.σASq) := by
    have : 0 ≤ pU * C.lambdaU θU / ((1 / 2 : ℝ) * P.σASq) := by positivity
    linarith
  have hargD : -1 < pA * C.lambdaD θD / ((1 / 2 : ℝ) * P.σDSq) := by
    have : 0 ≤ pA * C.lambdaD θD / ((1 / 2 : ℝ) * P.σDSq) := by positivity
    linarith
  have hA' := (rpow_sub_one_le_iff_le_logb hargA).mpr hrateA'
  have hD' := (rpow_sub_one_le_iff_le_logb hargD).mpr hrateD'
  rw [le_div_iff₀ (by positivity)] at hA' hD'
  have hpU_lb : ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU θU) ≤ pU := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpA_lb : ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD θD) ≤ pA := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [tildeL1_def, weightedPower_def]
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  have htermU : P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU θU) ≤ P.κU * pU := by
    have := mul_le_mul_of_nonneg_left hpU_lb hκU.le
    convert this using 1
    ring
  have htermD : P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD θD) ≤ P.κA * pA := by
    have := mul_le_mul_of_nonneg_left hpA_lb hκA.le
    convert this using 1
    ring
  linarith

/-- Feasibility predicate for **FD Case 2** (Eq. (4)). -/
def IsFeasibleFD2 {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (pU pA : ℝ) (θDU : Fin N → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ Real.logb 2 (1 + pU * ‖C.hAU‖ ^ 2 / P.σASq) ∧
  P.γD ≤ Real.logb 2 (1 + pA * C.omegaD θDU / (pU * C.omegaDU θDU + P.σDSq)) ∧
  IsUnitModulus θDU

/-- Feasibility predicate for **HD Case 2** (Eq. (18)). -/
def IsFeasibleHD2 {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (pU pA : ℝ) (θDU : Fin N → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pU * ‖C.hAU‖ ^ 2 / ((1 / 2 : ℝ) * P.σASq)) ∧
  P.γD ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pA * C.omegaD θDU / ((1 / 2 : ℝ) * P.σDSq)) ∧
  IsUnitModulus θDU

/-- Optimal FD Case 2 uplink transmit power $p_U^* =
\frac{(2^{\gamma_A}-1)\sigma_A^2}{|h_{AU}|^2}$ (Eq. (15)). -/
noncomputable def optPU2 {N : ℕ} (P : SystemParams) (C : Case2Channels N) : ℝ :=
  ((2 : ℝ) ^ P.γA - 1) * P.σASq / ‖C.hAU‖ ^ 2

/-- Optimal FD Case 2 downlink transmit power $p_A^*(\boldsymbol{\theta}_{DU})$ (Eq. (16)). -/
noncomputable def optPA2 {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (θDU : Fin N → ℂ) : ℝ :=
  ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.omegaDU θDU /
      (‖C.hAU‖ ^ 2 * C.omegaD θDU) +
    ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.omegaD θDU

/-- Reduced FD Case 2 power objective $L_2(\boldsymbol{\theta}_{DU})$
(Eq. (17)). -/
noncomputable def L2 {N : ℕ} (P : SystemParams) (C : Case2Channels N) (θDU : Fin N → ℂ) : ℝ :=
  γBar1 P * C.omegaDU θDU / (‖C.hAU‖ ^ 2 * C.omegaD θDU) +
    γBar2 P / C.omegaD θDU + γBar3 P / ‖C.hAU‖ ^ 2

/-- Reduced HD Case 2 power objective $\tilde{L}_2(\boldsymbol{\theta}_{DU})$
(Eq. (19)). -/
noncomputable def tildeL2 {N : ℕ} (P : SystemParams) (C : Case2Channels N) (θDU : Fin N → ℂ) : ℝ :=
  P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * ‖C.hAU‖ ^ 2) +
    P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.omegaD θDU)

theorem optPU2_def {N : ℕ} (P : SystemParams) (C : Case2Channels N) :
    optPU2 P C = ((2 : ℝ) ^ P.γA - 1) * P.σASq / ‖C.hAU‖ ^ 2 := rfl

theorem optPA2_def {N : ℕ} (P : SystemParams) (C : Case2Channels N) (θDU : Fin N → ℂ) :
    optPA2 P C θDU =
      ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.omegaDU θDU /
          (‖C.hAU‖ ^ 2 * C.omegaD θDU) +
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.omegaD θDU := rfl

theorem L2_def {N : ℕ} (P : SystemParams) (C : Case2Channels N) (θDU : Fin N → ℂ) :
    L2 P C θDU =
      γBar1 P * C.omegaDU θDU / (‖C.hAU‖ ^ 2 * C.omegaD θDU) +
        γBar2 P / C.omegaD θDU + γBar3 P / ‖C.hAU‖ ^ 2 := rfl

theorem tildeL2_def {N : ℕ} (P : SystemParams) (C : Case2Channels N) (θDU : Fin N → ℂ) :
    tildeL2 P C θDU =
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * ‖C.hAU‖ ^ 2) +
        P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.omegaD θDU) := rfl

/-- Feasibility predicate for **FD Case 3** (Eq. (5)). -/
def IsFeasibleFD3 {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (pU pA : ℝ) (θDU : Fin N → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ Real.logb 2 (1 + pU * C.xiU θDU / P.σASq) ∧
  P.γD ≤ Real.logb 2 (1 + pA * ‖C.hDA‖ ^ 2 / (pU * C.xiDU θDU + P.σDSq)) ∧
  IsUnitModulus θDU

/-- Feasibility predicate for **HD Case 3**. -/
def IsFeasibleHD3 {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (pU pA : ℝ) (θDU : Fin N → ℂ) : Prop :=
  0 ≤ pU ∧ 0 ≤ pA ∧
  P.γA ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pU * C.xiU θDU / ((1 / 2 : ℝ) * P.σASq)) ∧
  P.γD ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pA * ‖C.hDA‖ ^ 2 / ((1 / 2 : ℝ) * P.σDSq)) ∧
  IsUnitModulus θDU

/-- Optimal FD Case 3 uplink transmit power
$p_U^*(\tilde{\boldsymbol{\theta}}_{DU}) = \frac{(2^{\gamma_A}-1)\sigma_A^2}{\xi_U}$. -/
noncomputable def optPU3 {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (θDU : Fin N → ℂ) : ℝ :=
  ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.xiU θDU

/-- Optimal FD Case 3 downlink transmit power
$p_A^*(\tilde{\boldsymbol{\theta}}_{DU})$. -/
noncomputable def optPA3 {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (θDU : Fin N → ℂ) : ℝ :=
  ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.xiDU θDU /
      (‖C.hDA‖ ^ 2 * C.xiU θDU) +
    ((2 : ℝ) ^ P.γD - 1) * P.σDSq / ‖C.hDA‖ ^ 2

/-- Reduced FD Case 3 power objective $L_3(\tilde{\boldsymbol{\theta}}_{DU})$
(Eq. (23)). -/
noncomputable def L3 {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) : ℝ :=
  γBar1 P * C.xiDU θDU / (‖C.hDA‖ ^ 2 * C.xiU θDU) +
    γBar3 P / C.xiU θDU + γBar2 P / ‖C.hDA‖ ^ 2

/-- Reduced HD Case 3 power objective $\tilde{L}_3(\tilde{\boldsymbol{\theta}}_{DU})$. -/
noncomputable def tildeL3 {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) : ℝ :=
  P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.xiU θDU) +
    P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * ‖C.hDA‖ ^ 2)

theorem optPU3_def {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) :
    optPU3 P C θDU = ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.xiU θDU := rfl

theorem optPA3_def {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) :
    optPA3 P C θDU =
      ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.xiDU θDU /
          (‖C.hDA‖ ^ 2 * C.xiU θDU) +
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq / ‖C.hDA‖ ^ 2 := rfl

theorem L3_def {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) :
    L3 P C θDU =
      γBar1 P * C.xiDU θDU / (‖C.hDA‖ ^ 2 * C.xiU θDU) +
        γBar3 P / C.xiU θDU + γBar2 P / ‖C.hDA‖ ^ 2 := rfl

theorem tildeL3_def {N : ℕ} (P : SystemParams) (C : Case3Channels N) (θDU : Fin N → ℂ) :
    tildeL3 P C θDU =
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.xiU θDU) +
        P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * ‖C.hDA‖ ^ 2) := rfl

/-! ### Channel Gain Maximization (CGM) Passive Beamforming -/

/-- Phase-aligned unit-modulus passive beamforming vector $\exp(j(\angle h\,\mathbf{1} +
\angle \mathbf{v}))$, defined via unit-modulus normalization so it remains valid even when
$h = 0$ or $v_i = 0$. Note: Eqs. (11) and (20) print a minus sign; because
$\mathbf{v}^H\boldsymbol{\theta}$
conjugates $\mathbf{v}$, phase alignment requires $+$. -/
noncomputable def phaseAlignVec (h : ℂ) {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦
    (if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) *
      (if v i = 0 then (1 : ℂ) else v i / (‖v i‖ : ℂ))

theorem phaseAlignVec_def (h : ℂ) {n : ℕ} (v : Fin n → ℂ) :
    phaseAlignVec h v =
      fun i ↦
        (if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) *
          (if v i = 0 then (1 : ℂ) else v i / (‖v i‖ : ℂ)) := rfl

/-- Every entry of `phaseAlignVec h v` has modulus $1$. -/
theorem isUnitModulus_phaseAlignVec (h : ℂ) {n : ℕ} (v : Fin n → ℂ) :
    IsUnitModulus (phaseAlignVec h v) := by
  intro i
  simp only [phaseAlignVec, norm_mul]
  have h1 : ‖if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)‖ = 1 := by
    split_ifs with hh
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hh)]
  have h2 : ‖if v i = 0 then (1 : ℂ) else v i / (‖v i‖ : ℂ)‖ = 1 := by
    split_ifs with hv
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hv)]
  rw [h1, h2, mul_one]

/-- Exact coherent alignment identity:
$\mathbf{v}^H \boldsymbol{\theta}^{**} = u_h \sum_{i} \|v_i\|$, where $|u_h| = 1$ and
$u_h \|h\| = h$. -/
theorem star_dotProduct_phaseAlignVec (h : ℂ) {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ phaseAlignVec h v =
      (if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) * ((∑ i : Fin n, ‖v i‖ : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, phaseAlignVec, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hv : v i = 0
  · simp [hv]
  · have hnv : (‖v i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    have hconj : star (v i) * v i = ((‖v i‖ : ℂ) * (‖v i‖ : ℂ)) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq]
    simp only [hv, ↓reduceIte]
    calc
      star (v i) * ((if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) * (v i / (‖v i‖ : ℂ)))
        = (if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) * ((star (v i) * v i) / (‖v i‖ : ℂ)) := by
            ring
      _ = (if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)) * (‖v i‖ : ℂ) := by
          rw [hconj]
          field_simp [hnv]

/-- Modulus of the CGM inner product:
$|\mathbf{v}^H \boldsymbol{\theta}^{**}| = \sum_i \|v_i\|$. -/
theorem norm_star_dotProduct_phaseAlignVec (h : ℂ) {n : ℕ} (v : Fin n → ℂ) :
    ‖star v ⬝ᵥ phaseAlignVec h v‖ = ∑ i : Fin n, ‖v i‖ := by
  rw [star_dotProduct_phaseAlignVec, norm_mul]
  have h1 : ‖if h = 0 then (1 : ℂ) else h / (‖h‖ : ℂ)‖ = 1 := by
    split_ifs with hh
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hh)]
  rw [h1, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]

/-- Maximum achievable coherent gain:
$\|h + \mathbf{v}^H \boldsymbol{\theta}^{**}\|^2 = (\|h\| + \sum_i \|v_i\|)^2$. -/
theorem norm_sq_add_star_dotProduct_phaseAlignVec (h : ℂ) {n : ℕ} (v : Fin n → ℂ) :
    ‖h + star v ⬝ᵥ phaseAlignVec h v‖ ^ 2 = (‖h‖ + ∑ i : Fin n, ‖v i‖) ^ 2 := by
  rw [star_dotProduct_phaseAlignVec]
  by_cases hh : h = 0
  · simp only [hh, ↓reduceIte, one_mul, zero_add, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
  · have hnh : (‖h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
    have h1 : ‖h / (‖h‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hh)]
    have heq : h + h / (‖h‖ : ℂ) * ((∑ i : Fin n, ‖v i‖ : ℝ) : ℂ) =
        (h / (‖h‖ : ℂ)) * (((‖h‖ + ∑ i : Fin n, ‖v i‖ : ℝ)) : ℂ) := by
      rw [Complex.ofReal_add]
      field_simp [hnh]
    have hsum_nonneg : 0 ≤ ‖h‖ + ∑ i : Fin n, ‖v i‖ :=
      add_nonneg (norm_nonneg h) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    simp only [hh, ↓reduceIte, heq, norm_mul, h1, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hsum_nonneg]

/-- Upper bound for any unit-modulus vector $\boldsymbol{\theta}$:
$\|h + \mathbf{v}^H \boldsymbol{\theta}\|^2 \le (\|h\| + \sum_i \|v_i\|)^2$. -/
theorem norm_sq_add_star_dotProduct_le {n : ℕ} (h : ℂ) (v θ : Fin n → ℂ)
    (hθ : IsUnitModulus θ) :
    ‖h + star v ⬝ᵥ θ‖ ^ 2 ≤ (‖h‖ + ∑ i : Fin n, ‖v i‖) ^ 2 := by
  have htri : ‖h + star v ⬝ᵥ θ‖ ≤ ‖h‖ + ‖star v ⬝ᵥ θ‖ := norm_add_le _ _
  have hdot : ‖star v ⬝ᵥ θ‖ ≤ ∑ i : Fin n, ‖v i‖ := by
    calc
      ‖star v ⬝ᵥ θ‖ = ‖∑ i : Fin n, star (v i) * θ i‖ := rfl
      _ ≤ ∑ i : Fin n, ‖star (v i) * θ i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star, hθ i, mul_one]
  have hle : ‖h + star v ⬝ᵥ θ‖ ≤ ‖h‖ + ∑ i : Fin n, ‖v i‖ := by linarith
  nlinarith [norm_nonneg (h + star v ⬝ᵥ θ)]

/-- CGM passive beamforming vector $\boldsymbol{\theta}_U^{**}$ at IRS 1 in Case 1 (Eq. (11)). -/
noncomputable def cgmThetaU {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) : Fin N₁ → ℂ :=
  phaseAlignVec C.hAU C.fAU

/-- CGM passive beamforming vector $\boldsymbol{\theta}_D^{**}$ at IRS 2 in Case 1 (Eq. (11)). -/
noncomputable def cgmThetaD {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) : Fin N₂ → ℂ :=
  phaseAlignVec C.hDA C.gDA

/-- CGM passive beamforming vector $\boldsymbol{\theta}_{DU}^{**}$ in Case 2 (Eq. (20)). -/
noncomputable def cgmThetaDU2 {N : ℕ} (C : Case2Channels N) : Fin N → ℂ :=
  phaseAlignVec C.hDA C.gTildeDA

/-- CGM passive beamforming vector $\tilde{\boldsymbol{\theta}}_{DU}^{**}$ in Case 3. -/
noncomputable def cgmThetaDU3 {N : ℕ} (C : Case3Channels N) : Fin N → ℂ :=
  phaseAlignVec C.hAU C.fTildeAU

theorem cgmThetaU_def {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    cgmThetaU C = phaseAlignVec C.hAU C.fAU := rfl

theorem cgmThetaD_def {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    cgmThetaD C = phaseAlignVec C.hDA C.gDA := rfl

theorem cgmThetaDU2_def {N : ℕ} (C : Case2Channels N) :
    cgmThetaDU2 C = phaseAlignVec C.hDA C.gTildeDA := rfl

theorem cgmThetaDU3_def {N : ℕ} (C : Case3Channels N) :
    cgmThetaDU3 C = phaseAlignVec C.hAU C.fTildeAU := rfl

theorem isUnitModulus_cgmThetaU {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    IsUnitModulus (cgmThetaU C) := isUnitModulus_phaseAlignVec _ _

theorem isUnitModulus_cgmThetaD {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) :
    IsUnitModulus (cgmThetaD C) := isUnitModulus_phaseAlignVec _ _

theorem isUnitModulus_cgmThetaDU2 {N : ℕ} (C : Case2Channels N) :
    IsUnitModulus (cgmThetaDU2 C) := isUnitModulus_phaseAlignVec _ _

theorem isUnitModulus_cgmThetaDU3 {N : ℕ} (C : Case3Channels N) :
    IsUnitModulus (cgmThetaDU3 C) := isUnitModulus_phaseAlignVec _ _

/-- Global optimality of $\boldsymbol{\theta}_U^{**}$ for the UL effective channel power gain
$\lambda_U$ over all unit-modulus vectors. -/
theorem lambdaU_le_cgmThetaU {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) {θU : Fin N₁ → ℂ}
    (hθU : IsUnitModulus θU) :
    C.lambdaU θU ≤ C.lambdaU (cgmThetaU C) := by
  rw [Case1Channels.lambdaU_def, Case1Channels.lambdaU_def, cgmThetaU,
    norm_sq_add_star_dotProduct_phaseAlignVec]
  exact norm_sq_add_star_dotProduct_le _ _ _ hθU

/-- Global optimality of $\boldsymbol{\theta}_D^{**}$ for the DL effective channel power gain
$\lambda_D$ over all unit-modulus vectors. -/
theorem lambdaD_le_cgmThetaD {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂) {θD : Fin N₂ → ℂ}
    (hθD : IsUnitModulus θD) :
    C.lambdaD θD ≤ C.lambdaD (cgmThetaD C) := by
  rw [Case1Channels.lambdaD_def, Case1Channels.lambdaD_def, cgmThetaD,
    norm_sq_add_star_dotProduct_phaseAlignVec]
  exact norm_sq_add_star_dotProduct_le _ _ _ hθD

/-- Global optimality of $(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ for the
HD Case 1 objective $\tilde{L}_1$ over all unit-modulus pairs with positive channel gains. -/
theorem tildeL1_cgm_le {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ} (hθU : IsUnitModulus θU) (hθD : IsUnitModulus θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD) :
    tildeL1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeL1 P C θU θD := by
  have hU_le := lambdaU_le_cgmThetaU C hθU
  have hD_le := lambdaD_le_cgmThetaD C hθD
  have hnumU : 0 < P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq := by
    have h1 := P.κU_pos
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * P.γA) :=
      Real.one_lt_rpow (by norm_num) (by linarith [P.γA_pos])
    have h3 := P.σASq_pos
    positivity
  have hnumD : 0 < P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq := by
    have h1 := P.κA_pos
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * P.γD) :=
      Real.one_lt_rpow (by norm_num) (by linarith [P.γD_pos])
    have h3 := P.σDSq_pos
    positivity
  rw [tildeL1_def, tildeL1_def]
  have h1 : P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU (cgmThetaU C)) ≤
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.lambdaU θU) :=
    div_le_div_of_nonneg_left hnumU.le (by positivity) (by linarith)
  have h2 : P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD (cgmThetaD C)) ≤
      P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.lambdaD θD) :=
    div_le_div_of_nonneg_left hnumD.le (by positivity) (by linarith)
  linarith

/-- Global optimality of $\boldsymbol{\theta}_{DU}^{**}$ for $\omega_D$ in Case 2. -/
theorem omegaD_le_cgmThetaDU2 {N : ℕ} (C : Case2Channels N) {θDU : Fin N → ℂ}
    (hθDU : IsUnitModulus θDU) :
    C.omegaD θDU ≤ C.omegaD (cgmThetaDU2 C) := by
  rw [Case2Channels.omegaD_def, Case2Channels.omegaD_def, cgmThetaDU2,
    norm_sq_add_star_dotProduct_phaseAlignVec]
  exact norm_sq_add_star_dotProduct_le _ _ _ hθDU

/-- Global optimality of $\tilde{\boldsymbol{\theta}}_{DU}^{**}$ for $\xi_U$ in Case 3. -/
theorem xiU_le_cgmThetaDU3 {N : ℕ} (C : Case3Channels N) {θDU : Fin N → ℂ}
    (hθDU : IsUnitModulus θDU) :
    C.xiU θDU ≤ C.xiU (cgmThetaDU3 C) := by
  rw [Case3Channels.xiU_def, Case3Channels.xiU_def, cgmThetaDU3,
    norm_sq_add_star_dotProduct_phaseAlignVec]
  exact norm_sq_add_star_dotProduct_le _ _ _ hθDU

end Papers.arxiv_2012_07218
