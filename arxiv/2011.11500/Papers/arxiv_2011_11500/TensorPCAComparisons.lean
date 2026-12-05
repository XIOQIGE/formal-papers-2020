module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11500.AMP
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Planted $k$-Densest Sub-Hypergraph: Tensor-PCA Formulation and Literature Comparisons

This module formalizes the symmetric tensor-PCA embedding, distinct-index reduction, Table 1 SNR
rescaling equivalences, literature statistical/algorithmic thresholds, threshold comparisons, and
non-vacuity witnesses of Luca Corinzia, Paolo Penna, Wojciech Szpankowski, and Joachim M. Buhmann,
*Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*
(`arXiv:2011.11500v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_11500.TensorPCAInstance`,
  `Papers.arxiv_2011_11500.plantedSubHypergraphAsTensorPCA`,
  `Papers.arxiv_2011_11500.distinctIndexMask_planted_eq`,
  `Papers.arxiv_2011_11500.normalizedSNR_of_tensorPCA_iff`: tensor-PCA embedding and Table 1 SNR
  rescalings.
* `Papers.arxiv_2011_11500.gammaRichardLB`, `Papers.arxiv_2011_11500.gammaRichardUB`,
  `Papers.arxiv_2011_11500.gammaPerrySpherical`,
  `Papers.arxiv_2011_11500.gammaPerryRademacher`, `Papers.arxiv_2011_11500.gammaMMSE`,
  `Papers.arxiv_2011_11500.gammaSOS`, `Papers.arxiv_2011_11500.betaMontanari`,
  `Papers.arxiv_2011_11500.lambdaJagannath`,
  `Papers.arxiv_2011_11500.one_div_sqrt_two_le_lambdaJagannath`: literature tensor-PCA thresholds
  and nontriviality of $\lambda_c$.
* `Papers.arxiv_2011_11500.tendsto_gammaRichardLB_atTop`,
  `Papers.arxiv_2011_11500.sos_vs_amp_exponent_iff`,
  `Papers.arxiv_2011_11500.tendsto_gammaAMP_div_gammaSOS_zero`,
  `Papers.arxiv_2011_11500.gammaOldLB`, `Papers.arxiv_2011_11500.gammaOldUB`,
  `Papers.arxiv_2011_11500.tendsto_gammaOldLB_zero`,
  `Papers.arxiv_2011_11500.tendsto_gammaUBExact_lt_gammaOldUB`: threshold hierarchy and
  prior-bound comparisons.

## Source correspondence

* `appendix/appendix_tensor_pca.tex`:
  * Definition 4, Definition 5 (Condition 1), Eq. (42),
    Table 1: `TensorPCAInstance`, `plantedSubHypergraphAsTensorPCA`,
    `normalizedSNR_of_tensorPCA_iff`, `normalizedSNR_of_richardMontanari_iff`,
    `normalizedSNR_of_montanariPerry_iff`, `normalizedSNR_of_jagannathArous_iff`,
    `normalizedSNR_of_nilesWeedZadik_iff`.
  * Lines 62--94: `gammaRichardLB`, `gammaRichardUB`, `gammaPerrySpherical`,
    `gammaPerryRademacher`, `gammaMMSE`, `gammaSOS`, `betaMontanari`, `jagannathFun`,
    `lambdaJagannath`, `one_div_sqrt_two_le_lambdaJagannath`, `sos_vs_amp_exponent_iff`,
    `tendsto_gammaAMP_div_gammaSOS_zero`.
* `appendix/prior_bounds_from_us.tex`:
  * Appendix D.2: `gammaOldLB`, `gammaOldUBSubcritical`, `gammaOldUBCritical`,
    `gammaOldUB`, `tendsto_gammaOldLB_zero`, `tendsto_gammaUBExact_lt_gammaOldUB`.

## Source notation notes

* `appendix/appendix_tensor_pca.tex:91` writes `\beta_d^2` on the left of a square-root infimum
  defining `betaMontanari`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter Set
open scoped Topology Papers.arxiv_2011_11500

/-! ### 1. Tensor-PCA Embedding and SNR Rescalings (`appendix/appendix_tensor_pca.tex:1-58`) -/

/-- Symmetric order-$d$ Tensor-PCA observation instance $\mathbf{Y} = \tau \mathbf{v}^{\otimes d}
+ \mathbf{Z}$ with unit signal $\mathbf{v}$ and permutation-symmetric noise $\mathbf{Z}$
(Definition 4). -/
structure TensorPCAInstance (p d : ℕ) where
  /-- Planted unit signal vector $\mathbf{v} \in \mathbb{R}^p$. -/
  signal : Fin p → ℝ
  /-- Signal-to-noise ratio $\tau \ge 0$. -/
  snr : ℝ
  /-- Permutation-symmetric noise tensor $\mathbf{Z}$. -/
  noise : (Fin d → Fin p) → ℝ
  /-- Unit norm constraint $\sum_{i=1}^p v_i^2 = 1$. -/
  signal_unit : ∑ i : Fin p, signal i ^ 2 = 1
  /-- Nonnegativity of $\tau$. -/
  snr_nonneg : 0 ≤ snr
  /-- Coordinate permutation symmetry of $\mathbf{Z}$. -/
  noise_sym : ∀ (π : Equiv.Perm (Fin d)) (idx : Fin d → Fin p), noise (idx ∘ π) = noise idx

/-- Observed tensor $\mathbf{Y} = \tau \mathbf{v}^{\otimes d} + \mathbf{Z}$ of a
`TensorPCAInstance`. -/
def TensorPCAInstance.tensor {p d : ℕ} (inst : TensorPCAInstance p d) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ inst.snr * tensorOuterPow inst.signal d idx + inst.noise idx

theorem TensorPCAInstance.tensor_def {p d : ℕ} (inst : TensorPCAInstance p d) :
    inst.tensor = fun idx ↦ inst.snr * tensorOuterPow inst.signal d idx + inst.noise idx := by
  rfl

/-- Observed tensor of a `TensorPCAInstance` is permutation-symmetric. -/
theorem TensorPCAInstance.tensor_sym {p d : ℕ} (inst : TensorPCAInstance p d)
    (π : Equiv.Perm (Fin d)) (idx : Fin d → Fin p) :
    inst.tensor (idx ∘ π) = inst.tensor idx := by
  simp only [TensorPCAInstance.tensor, inst.noise_sym π idx, tensorOuterPow_apply,
    Function.comp_apply]
  congr 2
  exact Equiv.prod_comp π (fun j ↦ inst.signal (idx j))

/-- Unit-normalized planted indicator vector $\mathbf{v} = \mathbf{x} / \sqrt{k}$
(`appendix/appendix_tensor_pca.tex:11`). -/
def plantedUnitVec {p k : ℕ} (x : Solution p k) : Fin p → ℝ :=
  fun i ↦ (1 / Real.sqrt k) * solutionIndicator x i

theorem plantedUnitVec_def {p k : ℕ} (x : Solution p k) :
    plantedUnitVec x = fun i ↦ (1 / Real.sqrt k) * solutionIndicator x i := by
  rfl

/-- `plantedUnitVec x` has unit Euclidean norm whenever `1 ≤ k`. -/
theorem sum_sq_plantedUnitVec {p k : ℕ} (hk : 1 ≤ k) (x : Solution p k) :
    ∑ i : Fin p, plantedUnitVec x i ^ 2 = 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  simp_rw [plantedUnitVec_def, mul_pow, one_div, inv_pow, Real.sq_sqrt hk_pos.le,
    ← Finset.mul_sum, sq, solutionIndicator_mul_self, sum_solutionIndicator]
  exact inv_mul_cancel₀ hk_pos.ne'

/-- Restriction of an order-$d$ tensor to entries with distinct indices
(Definition 5 (Condition 1)). -/
def distinctIndexMask {p d : ℕ} (U : (Fin d → Fin p) → ℝ) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ if Function.Injective idx then U idx else 0

theorem distinctIndexMask_def {p d : ℕ} (U : (Fin d → Fin p) → ℝ) :
    distinctIndexMask U = fun idx ↦ if Function.Injective idx then U idx else 0 := by
  rfl

/-- Embeds a planted $k$-densest sub-hypergraph instance `(β, x, Z)` as a symmetric
`TensorPCAInstance` with unit signal $\mathbf{x}/\sqrt{k}$ and SNR $\beta \sqrt{k^d}$
(`appendix/appendix_tensor_pca.tex:7-35`). -/
def plantedSubHypergraphAsTensorPCA {p k d : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    (x : Solution p k) (Z : ObsVec p d) : TensorPCAInstance p d where
  signal := plantedUnitVec x
  snr := β * Real.sqrt ((k : ℝ) ^ d)
  noise := embedSymObsTensor Z
  signal_unit := sum_sq_plantedUnitVec hk x
  snr_nonneg := mul_nonneg hβ (Real.sqrt_nonneg _)
  noise_sym := embedSymObsTensor_comp_perm Z

/-- On distinct-index tuples, `plantedSubHypergraphAsTensorPCA` recovers
$\beta \mathbf{x}^{\otimes d} + \mathbf{Z}$, and vanishes on repeated-index tuples
(Definition 5 (Condition 1)). -/
theorem distinctIndexMask_planted_eq {p k d : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    (x : Solution p k) (Z : ObsVec p d) (idx : Fin d → Fin p) :
    distinctIndexMask (plantedSubHypergraphAsTensorPCA hk hβ x Z).tensor idx =
      if Function.Injective idx then
        β * tensorOuterPow (solutionIndicator x) d idx + embedSymObsTensor Z idx
      else 0 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : Function.Injective idx
  · simp only [distinctIndexMask, TensorPCAInstance.tensor, plantedSubHypergraphAsTensorPCA,
      plantedUnitVec, tensorOuterPow_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_div, inv_pow, h, ↓reduceIte]
    have hsqrt_pow : Real.sqrt ((k : ℝ) ^ d) = (Real.sqrt k) ^ d :=
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
        (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hk_pos.le])
    have hpow : Real.sqrt ((k : ℝ) ^ d) * (Real.sqrt k ^ d)⁻¹ = 1 := by
      rw [hsqrt_pow, mul_inv_cancel₀ (pow_ne_zero d (Real.sqrt_pos.mpr hk_pos).ne')]
    congr 1
    calc β * Real.sqrt ((k : ℝ) ^ d) *
          ((Real.sqrt k ^ d)⁻¹ * ∏ j : Fin d, solutionIndicator x (idx j))
        = β * (Real.sqrt ((k : ℝ) ^ d) * (Real.sqrt k ^ d)⁻¹) *
            ∏ j : Fin d, solutionIndicator x (idx j) := by ring
      _ = β * ∏ j : Fin d, solutionIndicator x (idx j) := by rw [hpow, mul_one]
  · simp [distinctIndexMask, h]

/-- Non-vacuity witness for `TensorPCAInstance` instantiated via
`plantedSubHypergraphAsTensorPCA` at $p = 4, k = 2, d = 2, \beta = 1$. -/
theorem exists_nonvacuous_tensorPCAInstance :
    ∃ inst : TensorPCAInstance 4 2, 0 < inst.snr ∧ (∑ i : Fin 4, inst.signal i ^ 2) = 1 := by
  let x : Solution 4 2 := Solution.mkOfCard ({0, 1} : Finset (Fin 4)) (by decide)
  let inst := plantedSubHypergraphAsTensorPCA (d := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 1)
    x (0 : ObsVec 4 2)
  refine ⟨inst, ?_, inst.signal_unit⟩
  dsimp [inst, plantedSubHypergraphAsTensorPCA]
  positivity

/-- Generic tensor-PCA SNR equivalence (Eq. (42)):
$\beta \sqrt{k^d} = \mu / \sigma \iff \gamma = \frac{\mu}{\sigma} \sqrt{\frac{\binom{k}{d}}
{k^{d+1} \cdot 2\log p}}$. -/
theorem normalizedSNR_of_tensorPCA_iff {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (β μ σ : ℝ) :
    β * Real.sqrt ((k : ℝ) ^ d) = μ / σ ↔
      normalizedSNR p k d β =
        (μ / σ) * Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := by exact_mod_cast Nat.choose_pos hdk
  let c : ℝ := Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p)))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hnorm_eq : normalizedSNR p k d β = (β * Real.sqrt ((k : ℝ) ^ d)) * c := by
    rw [normalizedSNR_def, mul_assoc, ← Real.sqrt_mul (pow_nonneg hk_pos.le d)]
    congr 2; rw [pow_succ']; field_simp [hk_pos.ne', hlog_pos.ne']
  rw [hnorm_eq]
  exact (mul_left_injective₀ hc_pos.ne').eq_iff.symm

/-- Table 1 (Table 1) SNR rescaling for Richard--Montanari (`\sigma^2 = 1/(p(d-1)!)`). -/
theorem normalizedSNR_of_richardMontanari_iff {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (β βRM : ℝ) :
    β * Real.sqrt ((k : ℝ) ^ d) = βRM / Real.sqrt (1 / ((p : ℝ) * (Nat.factorial (d - 1) : ℝ))) ↔
      normalizedSNR p k d β =
        (βRM / Real.sqrt (1 / ((p : ℝ) * (Nat.factorial (d - 1) : ℝ)))) *
          Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p))) :=
  normalizedSNR_of_tensorPCA_iff hp hd hdk β βRM _

/-- Table 1 (Table 1) SNR rescaling for Montanari--Reichl / Perry et al.
(`\sigma^2 = 2/(p d!)`). -/
theorem normalizedSNR_of_montanariPerry_iff {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (β βMP : ℝ) :
    β * Real.sqrt ((k : ℝ) ^ d) = βMP / Real.sqrt (2 / ((p : ℝ) * (Nat.factorial d : ℝ))) ↔
      normalizedSNR p k d β =
        (βMP / Real.sqrt (2 / ((p : ℝ) * (Nat.factorial d : ℝ)))) *
          Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p))) :=
  normalizedSNR_of_tensorPCA_iff hp hd hdk β βMP _

/-- Table 1 (Table 1) SNR rescaling for Jagannath--Lopatto--Miolane and Ben Arous et al.
(`\mu = \lambda \sqrt{p}`, `\sigma = 1`). -/
theorem normalizedSNR_of_jagannathArous_iff {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (β lam : ℝ) :
    β * Real.sqrt ((k : ℝ) ^ d) = lam * Real.sqrt p ↔
      normalizedSNR p k d β =
        (lam * Real.sqrt p) *
          Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p))) := by
  simpa using normalizedSNR_of_tensorPCA_iff hp hd hdk β (lam * Real.sqrt p) 1

/-- Table 1 (Table 1) SNR rescaling for Niles-Weed--Zadik
(`\mu = \sqrt{\lambda_p}`, `\sigma = 1`). -/
theorem normalizedSNR_of_nilesWeedZadik_iff {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (β lamP : ℝ) :
    β * Real.sqrt ((k : ℝ) ^ d) = Real.sqrt lamP ↔
      normalizedSNR p k d β =
        Real.sqrt lamP *
          Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) ^ (d + 1) * (2 * Real.log p))) := by
  simpa using normalizedSNR_of_tensorPCA_iff hp hd hdk β (Real.sqrt lamP) 1

/-! ### 2. Literature Thresholds and Comparisons (`appendix_tensor_pca`, `prior_bounds_from_us`) -/

/-- Richard--Montanari tensor-PCA lower bound translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:64`). -/
def gammaRichardLB (p k d : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
    (k : ℝ) ^ (d + 1) * (1 / (20 * Real.log p)))

theorem gammaRichardLB_def (p k d : ℕ) :
    gammaRichardLB p k d = Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
      (k : ℝ) ^ (d + 1) * (1 / (20 * Real.log p))) := by
  rfl

/-- Richard--Montanari tensor-PCA upper bound translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:66`). -/
def gammaRichardUB (p k d : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
    (k : ℝ) ^ (d + 1) * (Real.log d / (2 * Real.log p)))

theorem gammaRichardUB_def (p k d : ℕ) :
    gammaRichardUB p k d = Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
      (k : ℝ) ^ (d + 1) * (Real.log d / (2 * Real.log p))) := by
  rfl

/-- Perry et al. spherical-prior threshold translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:71`). -/
def gammaPerrySpherical (p k d : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
    (k : ℝ) ^ (d + 1) * (Real.log d / (2 * Real.log p)))

theorem gammaPerrySpherical_def (p k d : ℕ) :
    gammaPerrySpherical p k d = Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) *
      (Nat.choose k d : ℝ) / (k : ℝ) ^ (d + 1) * (Real.log d / (2 * Real.log p))) := by
  rfl

/-- Perry et al. Rademacher-prior threshold translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:73`). -/
def gammaPerryRademacher (p k d : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose k d : ℝ) /
    (k : ℝ) ^ (d + 1) * (Real.log d / (4 * Real.log p)))

theorem gammaPerryRademacher_def (p k d : ℕ) :
    gammaPerryRademacher p k d = Real.sqrt ((p : ℝ) * (Nat.factorial d : ℝ) *
      (Nat.choose k d : ℝ) / (k : ℝ) ^ (d + 1) * (Real.log d / (4 * Real.log p))) := by
  rfl

/-- Niles-Weed--Zadik sparse tensor-PCA MMSE threshold translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:78`). -/
def gammaMMSE (αk : ℝ) : ℝ := Real.sqrt (1 - αk)

theorem gammaMMSE_def (αk : ℝ) : gammaMMSE αk = Real.sqrt (1 - αk) := by
  rfl

/-- Hopkins et al. Sum-of-Squares algorithmic upper bound translated to $\gamma$
(`appendix/appendix_tensor_pca.tex:84`). -/
def gammaSOS (p k d : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) ^ ((d : ℝ) / 2) * (Nat.choose k d : ℝ) / (k : ℝ) ^ (d - 1) *
    (1 / (2 * Real.sqrt (Real.log p))))

theorem gammaSOS_def (p k d : ℕ) :
    gammaSOS p k d = Real.sqrt ((p : ℝ) ^ ((d : ℝ) / 2) * (Nat.choose k d : ℝ) /
      (k : ℝ) ^ (d - 1) * (1 / (2 * Real.sqrt (Real.log p)))) := by
  rfl

/-- Montanari--Richard implicit detection threshold (`appendix/appendix_tensor_pca.tex:91`). -/
def betaMontanari (d : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ q ∈ Set.Ioo (0 : ℝ) 1, x = Real.sqrt (-Real.log (1 - q ^ 2) / q ^ d)}

theorem betaMontanari_def (d : ℕ) :
    betaMontanari d =
      sInf {x : ℝ | ∃ q ∈ Set.Ioo (0 : ℝ) 1, x = Real.sqrt (-Real.log (1 - q ^ 2) / q ^ d)} := by
  rfl

/-- Auxiliary function $f_\lambda(t) = \lambda^2 t^d + \log(1 - t) + t$ in the
Jagannath--Lopatto--Miolane detection threshold (`appendix/appendix_tensor_pca.tex:94`). -/
def jagannathFun (d : ℕ) (lam t : ℝ) : ℝ := lam ^ 2 * t ^ d + Real.log (1 - t) + t

theorem jagannathFun_def (d : ℕ) (lam t : ℝ) :
    jagannathFun d lam t = lam ^ 2 * t ^ d + Real.log (1 - t) + t := by
  rfl

/-- Jagannath--Lopatto--Miolane implicit detection threshold $\lambda_c$
(`appendix/appendix_tensor_pca.tex:92`). -/
def lambdaJagannath (d : ℕ) : ℝ :=
  sSup {lam : ℝ | 0 ≤ lam ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, jagannathFun d lam t ≤ 0}

theorem lambdaJagannath_def (d : ℕ) :
    lambdaJagannath d =
      sSup {lam : ℝ | 0 ≤ lam ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, jagannathFun d lam t ≤ 0} := by
  rfl

/-- Prior lower bound $\gamma_{lb} = \sqrt{1/d}$ (`appendix/prior_bounds_from_us.tex:4`). -/
def gammaOldLB (d : ℕ) : ℝ := Real.sqrt (1 / (d : ℝ))

theorem gammaOldLB_def (d : ℕ) : gammaOldLB d = Real.sqrt (1 / (d : ℝ)) := by
  rfl

/-- Subcritical constant regime of the prior upper bound $\gamma_{ub} = \sqrt{2}$
(`appendix/prior_bounds_from_us.tex:10`). -/
def gammaOldUBSubcritical : ℝ := Real.sqrt 2

theorem gammaOldUBSubcritical_def : gammaOldUBSubcritical = Real.sqrt 2 := by
  rfl

/-- Critical constant regime of the prior upper bound
$\gamma_{ub} = 2\sqrt{1 + c(1 + \log 2)}$ (`appendix/prior_bounds_from_us.tex:11`). -/
def gammaOldUBCritical (c : ℝ) : ℝ := 2 * Real.sqrt (1 + c * (1 + Real.log 2))

theorem gammaOldUBCritical_def (c : ℝ) :
    gammaOldUBCritical c = 2 * Real.sqrt (1 + c * (1 + Real.log 2)) := by
  rfl

/-- Polynomial-sparsity regime ($\alpha_k \in (0, 1)$) of the prior upper bound
$\gamma_{ub} = 2\sqrt{\frac{\binom{k}{d}}{k \log p} \frac{1 + \log 2}{1 - \alpha_k}}$
(`appendix/prior_bounds_from_us.tex:12`). -/
def gammaOldUB (p k d : ℕ) (αk : ℝ) : ℝ :=
  2 * Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * Real.log p) * ((1 + Real.log 2) / (1 - αk)))

theorem gammaOldUB_def (p k d : ℕ) (αk : ℝ) :
    gammaOldUB p k d αk =
      2 * Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * Real.log p) *
        ((1 + Real.log 2) / (1 - αk))) := by
  rfl

/-- Exact identification of the MMSE threshold with the sub-square-root Gaussian lower bound
(`appendix/appendix_tensor_pca.tex:78-80`). -/
theorem gammaMMSE_eq_gammaLBG_true (αk : ℝ) : gammaMMSE αk = gammaLBG true αk := by
  rw [gammaMMSE_def, gammaLBG_def]; simp

/-- Strict ordering of the information-theoretic lower bounds for `αk < 1`:
$\gamma_{\mathrm{LB},\mathrm{G}}(\text{false}) < \gamma_{\mathrm{LB},\mathrm{F}} <
\gamma_{\mathrm{LB},\mathrm{G}}(\text{true})$. -/
theorem gammaLBG_false_lt_gammaLBF_lt_gammaLBG_true {αk : ℝ} (h1 : αk < 1) :
    gammaLBG false αk < gammaLBF αk ∧ gammaLBF αk < gammaLBG true αk := by
  have hpos : 0 < 1 - αk := sub_pos.mpr h1
  have hsqrt_pos : 0 < Real.sqrt (1 - αk) := Real.sqrt_pos.mpr hpos
  have hsqrt_e : Real.sqrt 2 < Real.sqrt (Real.exp 1) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  rw [gammaLBG_def, gammaLBF_def, gammaLBG_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_div hpos.le 2]
  exact ⟨div_lt_div_of_pos_left hsqrt_pos (Real.sqrt_pos.mpr (by norm_num)) hsqrt_e,
    div_lt_self hsqrt_pos ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))⟩

/-- Monotone ordering from the tight lower bound through linear-fraction recovery to exact
recovery: $\gamma_{\mathrm{LB},\mathrm{G}}(\text{true}) \le \gamma_{\mathrm{UB}}^{(\lambda k)}
\le \gamma_{\mathrm{UB}}$ for `0 ≤ αk`. -/
theorem gammaLBG_true_le_gammaUBLinear_le_gammaUBExact {αk : ℝ} (h0 : 0 ≤ αk) :
    gammaLBG true αk ≤ gammaUBLinear αk ∧ gammaUBLinear αk ≤ gammaUBExact αk := by
  rw [gammaLBG_def, gammaUBLinear_def, gammaUBExact_def]
  simp only [↓reduceIte]
  exact ⟨(Real.sqrt_le_one.mpr (by linarith)).trans (by linarith [Real.sqrt_nonneg αk]),
    add_le_add (Real.one_le_sqrt.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))⟩

/-- Ordering of the Perry et al. spherical and Rademacher bounds. -/
theorem gammaPerryRademacher_le_gammaPerrySpherical (p k d : ℕ) :
    gammaPerryRademacher p k d ≤ gammaPerrySpherical p k d := by
  rw [gammaPerryRademacher_def, gammaPerrySpherical_def]
  refine Real.sqrt_le_sqrt ?_
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_nonneg : 0 ≤ Real.log (d : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hd0)
    by_cases hp0 : p = 0 ∨ p = 1
    · rcases hp0 with rfl | rfl <;> simp
    · have hp2 : 2 ≤ p := by omega
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hd_nonneg (by positivity) (by linarith)) (by positivity)

/-- For `3 ≤ d` and `2 ≤ p`, `gammaRichardLB p k d ≤ gammaRichardUB p k d`. -/
theorem gammaRichardLB_le_gammaRichardUB {p k d : ℕ} (hp : 2 ≤ p) (hd : 3 ≤ d) :
    gammaRichardLB p k d ≤ gammaRichardUB p k d := by
  rw [gammaRichardLB_def, gammaRichardUB_def]
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hlog3 : 1 / 10 ≤ Real.log (d : ℝ) := by
    have hexp : Real.exp (1 / 10 : ℝ) < 3 := by
      have h1 : Real.exp (1 : ℝ) < 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.mpr (by norm_num)).trans_lt h1
    simpa [Real.log_exp] using
      Real.log_le_log (by positivity) (hexp.le.trans (by exact_mod_cast hd : (3 : ℝ) ≤ d))
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Divergence of the Richard--Montanari lower bound (and hence upper bound and Perry bounds)
for any fixed `d ≥ 1` and rate $\alpha_k < 1$ (`appendix/appendix_tensor_pca.tex:75`). -/
theorem tendsto_gammaRichardLB_atTop {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ} {αk : ℝ}
    (hk : HasRate k αk) (hα₁ : αk < 1) (hdk : ∀ᶠ p in atTop, d ≤ k p) :
    Tendsto (fun p ↦ gammaRichardLB p (k p) d) atTop atTop := by
  have hk_rate := (hasRate_def _ _).mp hk
  have hgap_pos : 0 < (1 - αk) / 2 := by linarith
  have hk_bound : ∀ᶠ p in atTop, (k p : ℝ) ≤ (p : ℝ) ^ ((1 + αk) / 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hdk,
      hk_rate.eventually (gt_mem_nhds (by linarith : αk < (1 + αk) / 2))] with p hp hdkp hlt
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast (lt_of_lt_of_le hd hdkp)
    rw [logRatio_def, div_lt_iff₀ hlog_pos] at hlt
    rw [Real.rpow_def_of_pos hp_pos]
    exact (Real.exp_log hk_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hdiv_atTop :
      Tendsto (fun p : ℕ ↦ (p : ℝ) ^ ((1 - αk) / 2) / Real.log p) atTop atTop := by
    have hlog_o : Tendsto (fun p : ℕ ↦ Real.log p / (p : ℝ) ^ ((1 - αk) / 2)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hgap_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hpos : ∀ᶠ p : ℕ in atTop, 0 < Real.log p / (p : ℝ) ^ ((1 - αk) / 2) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      exact div_pos (Real.log_pos (by exact_mod_cast hp)) (Real.rpow_pos_of_pos hp_pos _)
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlog_o, hpos⟩)).congr'
      (by filter_upwards with p; simp [inv_div])
  have hconst_pos : 0 < (1 / (d : ℝ)) ^ d * (1 / 20) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hscale_atTop := hdiv_atTop.const_mul_atTop hconst_pos
  have hrad_atTop : Tendsto
      (fun p : ℕ ↦ (p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose (k p) d : ℝ) /
        (k p : ℝ) ^ (d + 1) * (1 / (20 * Real.log p))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hscale_atTop
    filter_upwards [eventually_ge_atTop 2, hdk, hk_bound] with p hp hdkp hkp_le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast (lt_of_lt_of_le hd hdkp)
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hdesc_lb : ((1 / (d : ℝ)) ^ d) * (k p : ℝ) ^ d ≤
        (Nat.factorial d : ℝ) * (Nat.choose (k p) d : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
      push_cast
      rw [show ((1 / (d : ℝ)) ^ d) * (k p : ℝ) ^ d =
          ∏ _j ∈ Finset.range d, ((k p : ℝ) / (d : ℝ)) by
        rw [Finset.prod_const, Finset.card_range, div_pow, one_pow]; ring]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : j ≤ k p), div_le_iff₀ (by exact_mod_cast hd)]
      have hk_ge_d : (d : ℝ) ≤ k p := by exact_mod_cast hdkp
      have hj_le : (j : ℝ) ≤ (d : ℝ) - 1 := by exact_mod_cast (by omega : j ≤ d - 1)
      nlinarith
    have hp_split : (p : ℝ) ^ ((1 - αk) / 2) ≤ (p : ℝ) / (k p : ℝ) := by
      have hrpow_eq : (p : ℝ) = (p : ℝ) ^ ((1 - αk) / 2) * (p : ℝ) ^ ((1 + αk) / 2) := by
        rw [← Real.rpow_add hp_pos, show (1 - αk) / 2 + (1 + αk) / 2 = 1 by ring, Real.rpow_one]
      rw [le_div_iff₀ hk_pos]
      exact (mul_le_mul_of_nonneg_left hkp_le (Real.rpow_nonneg hp_pos.le _)).trans_eq hrpow_eq.symm
    calc ((1 / (d : ℝ)) ^ d * (1 / 20)) * ((p : ℝ) ^ ((1 - αk) / 2) / Real.log p)
        ≤ ((1 / (d : ℝ)) ^ d * (1 / 20)) * (((p : ℝ) / (k p : ℝ)) / Real.log p) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp_split hlog_pos.le) hconst_pos.le
      _ = ((1 / (d : ℝ)) ^ d * (k p : ℝ) ^ d) * (p : ℝ) / (k p : ℝ) ^ (d + 1) *
            (1 / (20 * Real.log p)) := by rw [pow_succ']; field_simp [hk_pos.ne', hlog_pos.ne']
      _ ≤ (p : ℝ) * (Nat.factorial d : ℝ) * (Nat.choose (k p) d : ℝ) / (k p : ℝ) ^ (d + 1) *
            (1 / (20 * Real.log p)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
            (by positivity)
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hrad_atTop).congr'
    (Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply]
      rw [gammaRichardLB_def, Real.sqrt_eq_rpow])

/-- Exact algebraic equivalence governing the AMP vs. SoS computational threshold crossover
(`appendix/appendix_tensor_pca.tex:87`): for `1 ≤ d`,
$\frac{1}{2} - \frac{1}{d} < \alpha_k \iff (1 - \alpha_k)(d - 1) < \frac{d}{2} + \alpha_k$. -/
theorem sos_vs_amp_exponent_iff {d : ℕ} (hd : 1 ≤ d) (αk : ℝ) :
    1 / 2 - 1 / (d : ℝ) < αk ↔ (1 - αk) * ((d : ℝ) - 1) < (d : ℝ) / 2 + αk := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_right h hd_pos
    rw [show (1 / 2 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) / 2 - 1 by field_simp [hd_pos.ne']] at hmul
    linarith
  · have hdiv := (div_lt_iff₀ hd_pos).mpr (by linarith : (d : ℝ) / 2 - 1 < αk * (d : ℝ))
    rw [show ((d : ℝ) / 2 - 1) / (d : ℝ) = 1 / 2 - 1 / (d : ℝ) by field_simp [hd_pos.ne']] at hdiv
    exact hdiv

/-- For fixed `d ≥ 2` and rate $\alpha_k > 1/2 - 1/d$, the AMP threshold is asymptotically
strictly smaller than the SoS threshold (`\gamma_{\mathrm{AMP}} / \gamma_{\mathrm{SOS}} \to 0`,
`appendix/appendix_tensor_pca.tex:87`). -/
theorem tendsto_gammaAMP_div_gammaSOS_zero {d : ℕ} (hd : 2 ≤ d) {k : ℕ → ℕ} {αk : ℝ}
    (hk : HasRate k αk) (hexp : 1 / 2 - 1 / (d : ℝ) < αk) :
    Tendsto (fun p ↦ gammaAMP p (k p) d / gammaSOS p (k p) d) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let δ : ℝ := (αk - (1 / 2 - 1 / (d : ℝ))) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hexp_pos : 0 < 1 / 2 - 1 / (d : ℝ) + δ := by
    have hd_half : (1 / (d : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd : (2 : ℝ) ≤ d)
    dsimp [δ]; linarith
  have hk_lb : ∀ᶠ p : ℕ in atTop, (p : ℝ) ^ (1 / 2 - 1 / (d : ℝ) + δ) ≤ (k p : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), ((hasRate_def _ _).mp hk).eventually
      (lt_mem_nhds (by dsimp [δ]; linarith : 1 / 2 - 1 / (d : ℝ) + δ < αk))] with p hp hgt
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    rw [logRatio_def, lt_div_iff₀ hlog_pos] at hgt
    have hk_pos : (0 : ℝ) < k p := by
      by_contra hle
      have hk0 : k p = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp hle)
      rw [hk0, Nat.cast_zero, Real.log_zero] at hgt
      linarith [mul_pos hexp_pos hlog_pos]
    rw [Real.rpow_def_of_pos hp_pos]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hk_pos)
  have hk_top : Tendsto k atTop atTop := by
    have hrpow : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (1 / 2 - 1 / (d : ℝ) + δ)) atTop atTop :=
      (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := (hk_lb.and (hrpow.eventually_ge_atTop (N : ℝ))).exists_forall_of_atTop
    exact ⟨M, fun p hp ↦ by exact_mod_cast (hM p hp).2.trans (hM p hp).1⟩
  let C₀ : ℝ := (d : ℝ) ^ d / (Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1))
  have hC₀_pos : 0 < C₀ := by positivity
  have hlim_neg : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(d : ℝ) * δ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by positivity : 0 < (d : ℝ) * δ)).comp
      tendsto_natCast_atTop_atTop).congr (fun p ↦ by simp [Function.comp_apply, neg_mul])
  have hlim_sq : Tendsto (fun p : ℕ ↦ C₀ * (p : ℝ) ^ (-(d : ℝ) * δ)) atTop (𝓝 0) := by
    simpa using hlim_neg.const_mul C₀
  have h_upper : ∀ᶠ p in atTop,
      gammaAMP p (k p) d / gammaSOS p (k p) d ≤ Real.sqrt (C₀ * (p : ℝ) ^ (-(d : ℝ) * δ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hk_top.eventually_ge_atTop d, hk_lb]
      with p hp hdk hk_ge
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
    have hlog_ge1 : 1 ≤ Real.log p := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hp : (3 : ℝ) ≤ p)
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      linarith
    have hlog_pos : 0 < Real.log p := by linarith
    have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log p) := Real.one_le_sqrt.mpr hlog_ge1
    have hlog_sqrt_le : Real.sqrt (Real.log p) / Real.log p ≤ 1 := by
      rw [div_le_one hlog_pos]
      calc Real.sqrt (Real.log p)
          ≤ Real.sqrt (Real.log p) * Real.sqrt (Real.log p) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt_log_ge1
        _ = Real.log p := Real.mul_self_sqrt hlog_pos.le
    have hchoose_lb : ((k p : ℝ) / (d : ℝ)) ^ d ≤ (Nat.choose (k p) d : ℝ) := by
      have hnat := Nat.descFactorial_eq_factorial_mul_choose (k p) d
      have hkd : ((k p).descFactorial d : ℝ) =
          ∏ j ∈ Finset.range d, ((k p : ℝ) - (j : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range]; push_cast
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega : j ≤ k p)]
      have hdd : ((Nat.factorial d : ℕ) : ℝ) =
          ∏ j ∈ Finset.range d, ((d : ℝ) - (j : ℝ)) := by
        rw [← Nat.descFactorial_self d, Nat.descFactorial_eq_prod_range]; push_cast
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
      have hfact_pos : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hchoose_eq : (Nat.choose (k p) d : ℝ) =
          ∏ j ∈ Finset.range d, (((k p : ℝ) - (j : ℝ)) / ((d : ℝ) - (j : ℝ))) := by
        rw [Finset.prod_div_distrib, ← hkd, ← hdd, eq_div_iff hfact_pos.ne']
        exact_mod_cast (Nat.mul_comm _ _).trans hnat.symm
      rw [hchoose_eq, show ((k p : ℝ) / (d : ℝ)) ^ d =
          ∏ _j ∈ Finset.range d, ((k p : ℝ) / (d : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      rw [div_le_div_iff₀ hd_pos (sub_pos.mpr (by exact_mod_cast hj_lt))]
      have hk_ge_d : (d : ℝ) ≤ k p := by exact_mod_cast hdk
      nlinarith [mul_le_mul_of_nonneg_left hk_ge_d (Nat.cast_nonneg (α := ℝ) j)]
    have hchoose_pos : (0 : ℝ) < Nat.choose (k p) d := by exact_mod_cast Nat.choose_pos hdk
    have hchoose_inv : ((Nat.choose (k p) d : ℝ))⁻¹ ≤ (d : ℝ) ^ d / (k p : ℝ) ^ d := by
      rw [div_pow] at hchoose_lb
      rw [inv_le_iff_one_le_mul₀ hchoose_pos]
      calc (1 : ℝ) = ((k p : ℝ) ^ d / (d : ℝ) ^ d) * ((d : ℝ) ^ d / (k p : ℝ) ^ d) := by
            field_simp [hk_pos.ne', hd_pos.ne']
        _ ≤ (Nat.choose (k p) d : ℝ) * ((d : ℝ) ^ d / (k p : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hchoose_lb (by positivity)
        _ = ((d : ℝ) ^ d / (k p : ℝ) ^ d) * (Nat.choose (k p) d : ℝ) := mul_comm _ _
    have hk_pow_lb : (p : ℝ) ^ ((d : ℝ) / 2 - 1 + (d : ℝ) * δ) ≤ (k p : ℝ) ^ d := by
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hk_ge d
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at hpow
      have hexp_eq : (1 / 2 - 1 / (d : ℝ) + δ) * (d : ℝ) = (d : ℝ) / 2 - 1 + (d : ℝ) * δ := by
        field_simp [hd_pos.ne']
      rwa [hexp_eq] at hpow
    have hp_pow_sub :
        (p : ℝ) ^ (d - 1) / (p : ℝ) ^ ((d : ℝ) / 2) = (p : ℝ) ^ ((d : ℝ) / 2 - 1) := by
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [← Real.rpow_natCast (p : ℝ) (d - 1), hd_sub, ← Real.rpow_sub hp_pos]
      congr 1; ring
    have hrpow_ratio : (p : ℝ) ^ ((d : ℝ) / 2 - 1) / (k p : ℝ) ^ d ≤ (p : ℝ) ^ (-(d : ℝ) * δ) := by
      rw [div_le_iff₀ (pow_pos hk_pos d)]
      calc (p : ℝ) ^ ((d : ℝ) / 2 - 1)
          = (p : ℝ) ^ (-(d : ℝ) * δ) * (p : ℝ) ^ ((d : ℝ) / 2 - 1 + (d : ℝ) * δ) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
        _ ≤ (p : ℝ) ^ (-(d : ℝ) * δ) * (k p : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hk_pow_lb (Real.rpow_nonneg hp_pos.le _)
    rw [gammaAMP_def, gammaSOS_def, ← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h_eq :
        ((1 / (2 * Real.exp 1)) * ((p : ℝ) / (k p : ℝ)) ^ (d - 1) *
            (1 / ((d : ℝ) * ((d : ℝ) - 1) * Real.log p))) /
          ((p : ℝ) ^ ((d : ℝ) / 2) * (Nat.choose (k p) d : ℝ) / (k p : ℝ) ^ (d - 1) *
            (1 / (2 * Real.sqrt (Real.log p)))) =
          (1 / (Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1))) *
            ((p : ℝ) ^ ((d : ℝ) / 2 - 1) * ((Nat.choose (k p) d : ℝ))⁻¹) *
            (Real.sqrt (Real.log p) / Real.log p) := by
      rw [div_pow, ← hp_pow_sub]
      field_simp [pow_ne_zero (d - 1) hk_pos.ne', (Real.rpow_pos_of_pos hp_pos _).ne',
        (Real.sqrt_pos.mpr hlog_pos).ne', hlog_pos.ne', hchoose_pos.ne',
        hd_pos.ne', hd1_pos.ne', Real.exp_ne_zero 1]
    rw [h_eq]
    calc (1 / (Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1))) *
            ((p : ℝ) ^ ((d : ℝ) / 2 - 1) * ((Nat.choose (k p) d : ℝ))⁻¹) *
            (Real.sqrt (Real.log p) / Real.log p)
        ≤ (1 / (Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1))) *
            ((p : ℝ) ^ ((d : ℝ) / 2 - 1) * ((d : ℝ) ^ d / (k p : ℝ) ^ d)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hchoose_inv (Real.rpow_nonneg hp_pos.le _))
            (by positivity)) hlog_sqrt_le (by positivity) (by positivity)
      _ = C₀ * ((p : ℝ) ^ ((d : ℝ) / 2 - 1) / (k p : ℝ) ^ d) := by dsimp [C₀]; ring
      _ ≤ C₀ * (p : ℝ) ^ (-(d : ℝ) * δ) := mul_le_mul_of_nonneg_left hrpow_ratio hC₀_pos.le
  refine squeeze_zero' (Eventually.of_forall fun p ↦ ?_) h_upper (by simpa using hlim_sq.sqrt)
  rw [gammaAMP_def, gammaSOS_def]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Decay of the prior lower bound $\gamma_{lb}(d) = 1/\sqrt{d} \to 0$ as $d \to \infty$
(`appendix/prior_bounds_from_us.tex:15`). -/
theorem tendsto_gammaOldLB_zero : Tendsto gammaOldLB atTop (𝓝 0) := by
  have hdiv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa using hdiv.sqrt
  exact hsqrt.congr fun d ↦ by rw [gammaOldLB_def]

/-- Dominance of the new exact recovery upper bound over the prior polynomial-regime upper bound
(`appendix/prior_bounds_from_us.tex:1,12`): whenever $\alpha_k < 1$ and
$\frac{\binom{k}{d}}{k \log p} \to +\infty$, eventually $\gamma_{\mathrm{UB}} < \gamma_{ub}$. -/
theorem tendsto_gammaUBExact_lt_gammaOldUB {k d : ℕ → ℕ} {αk : ℝ} (hα₁ : αk < 1)
    (hdiv : Tendsto (fun p ↦ (Nat.choose (k p) (d p) : ℝ) / ((k p : ℝ) * Real.log p))
      atTop atTop) :
    ∀ᶠ p in atTop, gammaUBExact αk < gammaOldUB p (k p) (d p) αk := by
  have hpos_const : 0 < (1 + Real.log 2) / (1 - αk) :=
    div_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (sub_pos.mpr hα₁)
  have hlim_sqrt : Tendsto (fun p ↦ gammaOldUB p (k p) (d p) αk) atTop atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (hdiv.atTop_mul_const hpos_const)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr
      fun p ↦ by simp [gammaOldUB_def, Real.sqrt_eq_rpow]
  exact hlim_sqrt.eventually_gt_atTop (gammaUBExact αk)

/-- Nonemptiness and boundedness of the Jagannath--Lopatto--Miolane feasible set for all `d : ℕ`. -/
theorem jagannathSet_nonempty_and_bddAbove (d : ℕ) :
    (0 : ℝ) ∈ {lam : ℝ | 0 ≤ lam ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, jagannathFun d lam t ≤ 0} ∧
      BddAbove {lam : ℝ | 0 ≤ lam ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, jagannathFun d lam t ≤ 0} := by
  refine ⟨⟨le_rfl, fun t ht ↦ ?_⟩, ?_⟩
  · simpa [jagannathFun_def] using by linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr ht.2)]
  · refine ⟨Real.sqrt ((2 : ℝ) ^ d * (-Real.log (1 / 2) - 1 / 2)), fun lam hlam ↦ ?_⟩
    have hhalf := hlam.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [jagannathFun_def] at hhalf
    have hle : lam ^ 2 * (1 / 2 : ℝ) ^ d ≤ -Real.log (1 / 2) - 1 / 2 := by
      have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      linarith
    refine Real.le_sqrt_of_sq_le ?_
    calc
      lam ^ 2 = (lam ^ 2 * (1 / 2 : ℝ) ^ d) * (2 : ℝ) ^ d := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (-Real.log (1 / 2) - 1 / 2) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (2 : ℝ) ^ d * (-Real.log (1 / 2) - 1 / 2) := mul_comm _ _

/-- Nontriviality lower bound on the Jagannath--Lopatto--Miolane threshold: for all `2 ≤ d`,
`1 / √2 ≤ lambdaJagannath d`. -/
theorem one_div_sqrt_two_le_lambdaJagannath {d : ℕ} (hd : 2 ≤ d) :
    1 / Real.sqrt 2 ≤ lambdaJagannath d := by
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 + Real.log (1 - u) + u
  have hg_cont : ContinuousOn g (Set.Ico 0 1) :=
    ((continuousOn_const.mul (continuous_pow 2).continuousOn).add
      (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun u (hu : u ∈ Set.Ico (0 : ℝ) 1) ↦ (sub_pos.mpr hu.2).ne')).add continuousOn_id
  have hg_deriv : ∀ u ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt g (-u ^ 2 / (1 - u)) (interior (Set.Ico (0 : ℝ) 1)) u := fun u hu ↦ by
    have hu' := interior_subset hu
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu'.2).ne'
    have h_quad : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) u u := by
      simpa [mul_comm, ← mul_assoc] using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
    have h_log : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) ((-1) / (1 - u)) u :=
      ((hasDerivAt_id u).const_sub 1).log h1u
    have hsum := (h_quad.add h_log).add (hasDerivAt_id u)
    rw [show u + (-1) / (1 - u) + 1 = -u ^ 2 / (1 - u) by field_simp [h1u]; ring] at hsum
    exact hsum.hasDerivWithinAt
  have hg_anti : AntitoneOn g (Set.Ico 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1) hg_cont hg_deriv fun u hu ↦ by
      have hu' := interior_subset hu
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
        (sub_pos.mpr hu'.2).le
  have hmem : (1 / Real.sqrt 2) ∈
      {lam : ℝ | 0 ≤ lam ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, jagannathFun d lam t ≤ 0} := by
    refine ⟨by positivity, fun t ht ↦ ?_⟩
    have hpow : t ^ d ≤ t ^ 2 := pow_le_pow_of_le_one ht.1 ht.2.le hd
    have hlam_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hg_le : g t ≤ 0 := by
      have h0 : g 0 = 0 := by norm_num [g, Real.log_one]
      exact (hg_anti ⟨le_rfl, zero_lt_one⟩ ht ht.1).trans_eq h0
    dsimp only [g] at hg_le
    rw [jagannathFun_def, hlam_sq]
    linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [lambdaJagannath_def]
  exact le_csSup (jagannathSet_nonempty_and_bddAbove d).2 hmem

end Papers.arxiv_2011_11500

end
