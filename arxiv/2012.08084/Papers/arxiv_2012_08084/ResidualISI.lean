module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Liu, Shuangyang Li, Yixuan Xie,
   Jinhong Yuan, "A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A
   Deep Learning Approach", arXiv:2012.08084 (v1), https://arxiv.org/abs/2012.08084. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08084.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Transforms
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Tap Residual ISI Variance Bounds and Distance-Spectrum Grouping

This module formalizes the finite-tap maximum-likelihood (ML) residual intersymbol-interference
(ISI) analysis for BPSK-modulated Faster-than-Nyquist (FTN) signaling under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08084.isProbabilityMeasure_condBPSKMeasure`,
  `Papers.arxiv_2012_08084.integral_condBPSKMeasure`,
  `Papers.arxiv_2012_08084.integral_coord_condBPSKMeasure`: probability-measure instance,
  finite-sum expectation formula, and coordinate first and second moments of `condBPSKMeasure`.
* `Papers.arxiv_2012_08084.wpRV`, `Papers.arxiv_2012_08084.integral_wpRV_uncond_eq_zero`,
  `Papers.arxiv_2012_08084.integral_wpRV_sq`: finite-tap decision variable `℘`, its zero
  unconditional mean, and its exact conditional second moment `N_0 E_b d²(e) + 2 E_b σ²_{R,e}`.
* `Papers.arxiv_2012_08084.finiteTapGaussianApproxProb`,
  `Papers.arxiv_2012_08084.finiteTapGaussianApproxProb_eq_gaussianQ`,
  `Papers.arxiv_2012_08084.finiteTapGaussianApproxProb_self_eq_gaussianQ`: Gaussian-approximated
  finite-tap pairwise error probability formula and its full-tap `F = G` reduction.
* `Papers.arxiv_2012_08084.residualISIVarLowerBound_le_residualISIVar`,
  `Papers.arxiv_2012_08084.residualISIVar_eq_lowerBound_add_compl_sum_sq`: residual ISI variance
  lower bound `σ²_{R_L,e} ≤ σ²_{R,e}` and exact off-support variance decomposition.
* `Papers.arxiv_2012_08084.residualISIVarLowerBound_eq_dist_sub_sq`,
  `Papers.arxiv_2012_08084.residualISIVarLowerBound_eq_of_dist_eq`,
  `Papers.arxiv_2012_08084.sum_finiteTapLowerBoundQ_eq_sum_representatives`: closed-form formula
  `(E_b / 2) (d²(e) - d²_{ope}(e))²`, invariance under `(d², d²_{ope})`, and distance-spectrum
  multiplicity grouping.
* `Papers.arxiv_2012_08084.benchG`, `Papers.arxiv_2012_08084.benchF`,
  `Papers.arxiv_2012_08084.benchG_posDef`: positive-definite `N = 3` FTN Toeplitz benchmark
  witnessing strict inequality in the variance bound and distinct-support distance invariance.

## Source correspondence

* `arXiv:2012.08084v1`, Section IV-B (`DLSPA_SingleColumn.tex:1121-1136`): decision variable `℘`,
  moments `E[℘] = 0` and `E[℘²] = N_0 E_b d²(e) + 2 E_b σ²_{R,e}`, and Lemma 2.
* `arXiv:2012.08084v1`, Section IV-B and Appendix A (`DLSPA_SingleColumn.tex:1158-1167,
  1474-1489`): Theorem 1 and `\label{Mtx_e}` (Eq. 17).
* `arXiv:2012.08084v1`, Section IV-B and Appendix B (`DLSPA_SingleColumn.tex:1170-1175,
  1202-1231, 1518-1534`): Corollary 1 and `\label{FiniteTaps_coded_BER}` (Eq. 16).

## Formalization Notes

See `README.md#formalization-notes` for sign-convention notes on `e = x - x'` vs `x' = x + e`.
-/

public section

namespace Papers.arxiv_2012_08084

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

/-! ### Conditional Uniform BPSK Measure Moments -/

private lemma uniformOn_finset_eq_sum_dirac {N : ℕ} (s : Finset (Fin N → ℝ)) :
    ProbabilityTheory.uniformOn (s : Set (Fin N → ℝ)) =
      ((s.card : ℝ≥0∞)⁻¹) • ∑ x ∈ s, Measure.dirac x := by
  classical
  ext t ht
  rw [← ProbabilityTheory.uniformOn_inter_self s.finite_toSet]
  let t' : Finset (Fin N → ℝ) := s.filter (· ∈ t)
  have ht' : ((s : Set (Fin N → ℝ)) ∩ t) = (t' : Set (Fin N → ℝ)) := by
    ext x
    simp [t']
  rw [ht', ProbabilityTheory.uniformOn_apply_finset]
  have hsub : s ∩ t' = t' := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hsub]
  simp only [smul_apply, sum_apply, Measure.dirac_apply' _ ht,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  have hsum : (∑ x ∈ s, if x ∈ t then (1 : ℝ≥0∞) else 0) = (t'.card : ℝ≥0∞) := by
    simp [t']
  rw [hsum, ENNReal.div_eq_inv_mul]

private lemma integrable_uniformOn_finset {N : ℕ} (s : Finset (Fin N → ℝ))
    (f : (Fin N → ℝ) → ℝ) :
    Integrable f (ProbabilityTheory.uniformOn (s : Set (Fin N → ℝ))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ProbabilityTheory.uniformOn_empty_meas, integrable_zero_measure]
  · rw [uniformOn_finset_eq_sum_dirac]
    refine Integrable.smul_measure ?_
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
    refine integrable_finsetSum_measure.mpr fun x _ ↦ ?_
    exact integrable_dirac (by simp)

private lemma integral_uniformOn_finset {N : ℕ} (s : Finset (Fin N → ℝ))
    (f : (Fin N → ℝ) → ℝ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn (s : Set (Fin N → ℝ)) =
      (∑ x ∈ s, f x) / (s.card : ℝ) := by
  rw [uniformOn_finset_eq_sum_dirac, integral_smul_measure]
  have hint : ∀ x ∈ s, Integrable f (Measure.dirac x) :=
    fun _ _ ↦ integrable_dirac (by simp)
  rw [integral_finsetSum_measure hint]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_dirac, smul_eq_mul]
  ring

/-- For any BPSK error sequence `e ∈ {0, 2, -2}^N`, the conditional uniform distribution
`condBPSKMeasure e` over compatible transmitted BPSK sequences is a probability measure. -/
theorem isProbabilityMeasure_condBPSKMeasure {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) :
    IsProbabilityMeasure (condBPSKMeasure e) := by
  rw [condBPSKMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (compatibleBPSKTxFinset_nonempty he))

/-- The unconditional uniform distribution over all BPSK sequences `{1, -1}^N` is a probability
measure for every block length `N`. -/
theorem isProbabilityMeasure_uniformOn_bpskSeqFinset (N : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (bpskSeqFinset N : Set (Fin N → ℝ))) := by
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, ← Finset.card_pos, card_bpskSeqFinset]
  positivity

/-- Expectation of any real observable `f` under `condBPSKMeasure e` equals its finite arithmetic
mean over `compatibleBPSKTxFinset e`. -/
theorem integral_condBPSKMeasure {N : ℕ} (e : Fin N → ℝ) (f : (Fin N → ℝ) → ℝ) :
    ∫ x, f x ∂condBPSKMeasure e =
      (∑ x ∈ compatibleBPSKTxFinset e, f x) / (compatibleBPSKTxFinset e).card := by
  rw [condBPSKMeasure_def, integral_uniformOn_finset]

/-- Expectation of any real observable `f` under the unconditional uniform BPSK measure equals its
average over the `2 ^ N` sequences in `bpskSeqFinset N`. -/
theorem integral_uniformOn_bpskSeqFinset {N : ℕ} (f : (Fin N → ℝ) → ℝ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn (bpskSeqFinset N : Set (Fin N → ℝ)) =
      (∑ x ∈ bpskSeqFinset N, f x) / (2 ^ N : ℝ) := by
  rw [integral_uniformOn_finset, card_bpskSeqFinset, Nat.cast_pow, Nat.cast_ofNat]

/-- Any error vector admitting a compatible BPSK transmitted sequence lies in `{0, 2, -2}^N`. -/
theorem isBPSKErrorSeq_of_isCompatibleBPSKTx {N : ℕ} {e x : Fin N → ℝ}
    (hx : IsCompatibleBPSKTx e x) :
    IsBPSKErrorSeq e := by
  rw [isCompatibleBPSKTx_iff] at hx
  have heq : e = x - (x - e) := by ext i; simp
  rw [heq]
  exact isBPSKErrorSeq_sub hx.1 hx.2

/-- Negating a BPSK error sequence preserves membership in `{0, 2, -2}^N`. -/
theorem isBPSKErrorSeq_neg {N : ℕ} {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    IsBPSKErrorSeq (-e) := by
  rw [isBPSKErrorSeq_iff] at he ⊢
  intro i
  rcases he i with h | h | h <;> simp [h]

private lemma sum_compatibleBPSKTxFinset_update_neg {N : ℕ} {e : Fin N → ℝ} {j : Fin N}
    (hj : j ∉ errorSupport e) (g : (Fin N → ℝ) → ℝ) :
    ∑ x ∈ compatibleBPSKTxFinset e, g (Function.update x j (-x j)) =
      ∑ x ∈ compatibleBPSKTxFinset e, g x := by
  classical
  have hej : e j = 0 := by simpa [mem_errorSupport_iff] using hj
  refine Finset.sum_nbij (fun x ↦ Function.update x j (-x j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    simp only [mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff, isBPSKSeq_iff] at hx ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        rcases hx.1 i with h | h <;> simp [h]
      · simpa [Function.update_of_ne hij] using hx.1 i
    · by_cases hij : i = j
      · subst hij
        rcases hx.1 i with h | h <;> simp [Pi.sub_apply, hej, h]
      · have hsub := hx.2 i
        simpa [Pi.sub_apply, Function.update_of_ne hij] using hsub
  · intro x₁ _ x₂ _ h
    funext i
    have hi := congr_fun h i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, neg_inj] at hi
      exact hi
    · simpa [Function.update_of_ne hij] using hi
  · intro y hy
    refine ⟨Function.update y j (-y j), ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff,
        isBPSKSeq_iff] at hy ⊢
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij
          rcases hy.1 i with h | h <;> simp [h]
        · simpa [Function.update_of_ne hij] using hy.1 i
      · by_cases hij : i = j
        · subst hij
          rcases hy.1 i with h | h <;> simp [Pi.sub_apply, hej, h]
        · have hsub := hy.2 i
          simpa [Pi.sub_apply, Function.update_of_ne hij] using hsub
    · funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij]

/-- On the error support `errorSupport e`, every compatible BPSK sequence has deterministic
coordinate `e j / 2`, so its conditional expectation equals `e j / 2`. -/
theorem integral_coord_condBPSKMeasure_of_mem {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) {j : Fin N} (hj : j ∈ errorSupport e) :
    ∫ x, x j ∂condBPSKMeasure e = e j / 2 := by
  rw [integral_condBPSKMeasure]
  have hej : e j ≠ 0 := mem_errorSupport_iff.mp hj
  have hsum : ∑ x ∈ compatibleBPSKTxFinset e, x j =
      (compatibleBPSKTxFinset e).card * (e j / 2) := by
    have hcongr : ∑ x ∈ compatibleBPSKTxFinset e, x j =
        ∑ _x ∈ compatibleBPSKTxFinset e, (e j / 2) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact compatibleBPSKTx_coord_eq_half (mem_compatibleBPSKTxFinset_iff.mp hx) hej
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hne : ((compatibleBPSKTxFinset e).card : ℝ) ≠ 0 := by
    exact_mod_cast (compatibleBPSKTxFinset_nonempty he).card_pos.ne'
  rw [hsum, mul_div_cancel_left₀ _ hne]

/-- Outside the error support `errorSupport e`, coordinate sign-flipping is a measure-preserving
involution on `compatibleBPSKTxFinset e`, so the conditional coordinate expectation is `0`. -/
theorem integral_coord_condBPSKMeasure_of_notMem {N : ℕ} {e : Fin N → ℝ}
    {j : Fin N} (hj : j ∉ errorSupport e) :
    ∫ x, x j ∂condBPSKMeasure e = 0 := by
  rw [integral_condBPSKMeasure]
  have hinv := sum_compatibleBPSKTxFinset_update_neg hj (fun x ↦ x j)
  simp only [Function.update_self, Finset.sum_neg_distrib] at hinv
  have hzero : ∑ x ∈ compatibleBPSKTxFinset e, x j = 0 := by linarith
  rw [hzero, zero_div]

/-- Unified conditional coordinate mean formula `E_{x | e}[x_j] = e_j / 2` for every index `j`. -/
theorem integral_coord_condBPSKMeasure {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (j : Fin N) :
    ∫ x, x j ∂condBPSKMeasure e = e j / 2 := by
  by_cases hj : j ∈ errorSupport e
  · exact integral_coord_condBPSKMeasure_of_mem he hj
  · rw [integral_coord_condBPSKMeasure_of_notMem hj]
    have hej : e j = 0 := by simpa [mem_errorSupport_iff] using hj
    simp [hej]

/-- Every coordinate has conditional second moment `E_{x | e}[x_j²] = 1` under BPSK modulation. -/
theorem integral_coord_sq_condBPSKMeasure {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (j : Fin N) :
    ∫ x, x j ^ 2 ∂condBPSKMeasure e = 1 := by
  rw [integral_condBPSKMeasure]
  have hsum : ∑ x ∈ compatibleBPSKTxFinset e, x j ^ 2 = (compatibleBPSKTxFinset e).card := by
    have hcongr : ∑ x ∈ compatibleBPSKTxFinset e, x j ^ 2 =
        ∑ _x ∈ compatibleBPSKTxFinset e, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact sq_eq_one_of_isBPSKSeq
        (isCompatibleBPSKTx_iff.mp (mem_compatibleBPSKTxFinset_iff.mp hx)).1 j
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hne : ((compatibleBPSKTxFinset e).card : ℝ) ≠ 0 := by
    exact_mod_cast (compatibleBPSKTxFinset_nonempty he).card_pos.ne'
  rw [hsum, div_self hne]

/-- Distinct coordinates `j₁ ≠ j₂` have zero conditional product moment whenever at least one lies
outside `errorSupport e`. -/
theorem integral_coord_mul_condBPSKMeasure_of_notMem {N : ℕ} {e : Fin N → ℝ}
    {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) (h : j₁ ∉ errorSupport e ∨ j₂ ∉ errorSupport e) :
    ∫ x, x j₁ * x j₂ ∂condBPSKMeasure e = 0 := by
  rw [integral_condBPSKMeasure]
  rcases h with hj₁ | hj₂
  · have hinv := sum_compatibleBPSKTxFinset_update_neg hj₁ (fun x ↦ x j₁ * x j₂)
    have hsimp : ∑ x ∈ compatibleBPSKTxFinset e,
        Function.update x j₁ (-x j₁) j₁ * Function.update x j₁ (-x j₁) j₂ =
        -(∑ x ∈ compatibleBPSKTxFinset e, x j₁ * x j₂) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Function.update_self, Function.update_of_ne hne.symm, neg_mul]
    rw [hsimp] at hinv
    have hzero : ∑ x ∈ compatibleBPSKTxFinset e, x j₁ * x j₂ = 0 := by linarith
    rw [hzero, zero_div]
  · have hinv := sum_compatibleBPSKTxFinset_update_neg hj₂ (fun x ↦ x j₁ * x j₂)
    have hsimp : ∑ x ∈ compatibleBPSKTxFinset e,
        Function.update x j₂ (-x j₂) j₁ * Function.update x j₂ (-x j₂) j₂ =
        -(∑ x ∈ compatibleBPSKTxFinset e, x j₁ * x j₂) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Function.update_of_ne hne, Function.update_self, mul_neg]
    rw [hsimp] at hinv
    have hzero : ∑ x ∈ compatibleBPSKTxFinset e, x j₁ * x j₂ = 0 := by linarith
    rw [hzero, zero_div]

/-! ### Finite-Tap Decision Variable, Moments, and Gaussian Tail Formula -/

private lemma dotProduct_mulVec_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec u := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hM.eq, dotProduct_comm]

private lemma ungerboeckMetric_add_sub_aux {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.IsSymm)
    (G : Matrix (Fin N) (Fin N) ℝ) (x e η : Fin N → ℝ) :
    ungerboeckMetric F (G.mulVec x + η) (x + e) - ungerboeckMetric F (G.mulVec x + η) x =
      e ⬝ᵥ η + e ⬝ᵥ (G - F).mulVec x - (e ⬝ᵥ F.mulVec e) / 2 := by
  simp only [ungerboeckMetric_apply, mulVec_add, sub_mulVec, add_dotProduct, dotProduct_add,
    dotProduct_sub]
  have hsymm : x ⬝ᵥ F.mulVec e = e ⬝ᵥ F.mulVec x := dotProduct_mulVec_symm hF x e
  linarith

/-- Finite-tap ML pairwise error event characterization for `x' = x + e`: the truncated Ungerboeck
metric favors `x + e` over `x` if and only if `eᵀ η + eᵀ (G - F) x > E_b d²_{ope}(e)`. -/
theorem ungerboeckMetric_add_gt_iff {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.IsSymm) (G : Matrix (Fin N) (Fin N) ℝ)
    (x e η : Fin N → ℝ) :
    ungerboeckMetric F (G.mulVec x + η) (x + e) > ungerboeckMetric F (G.mulVec x + η) x ↔
      e ⬝ᵥ η + e ⬝ᵥ (G - F).mulVec x > Eb * operativeEuclidDistSq Eb F e := by
  have hdiff := ungerboeckMetric_add_sub_aux hF G x e η
  have hope : Eb * operativeEuclidDistSq Eb F e = (e ⬝ᵥ F.mulVec e) / 2 := by
    rw [operativeEuclidDistSq_apply]
    field_simp
  constructor <;> intro h <;> linarith

/-- Finite-tap ML pairwise error event characterization under the difference convention
`x' = x - e`: the truncated Ungerboeck metric favors `x - e` over `x` if and only if
`(-e)ᵀ η + (-e)ᵀ (G - F) x > E_b d²_{ope}(e)`. -/
theorem ungerboeckMetric_sub_gt_iff {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.IsSymm) (G : Matrix (Fin N) (Fin N) ℝ)
    (x e η : Fin N → ℝ) :
    ungerboeckMetric F (G.mulVec x + η) (x - e) > ungerboeckMetric F (G.mulVec x + η) x ↔
      (-e) ⬝ᵥ η + (-e) ⬝ᵥ (G - F).mulVec x > Eb * operativeEuclidDistSq Eb F e := by
  have heq : x - e = x + (-e) := sub_eq_add_neg x e
  have hope : operativeEuclidDistSq Eb F (-e) = operativeEuclidDistSq Eb F e := by
    simp [operativeEuclidDistSq_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [heq, ungerboeckMetric_add_gt_iff hEb hF G x (-e) η, hope]

/-- Real finite-tap decision variable `℘(η, x) = eᵀ η + eᵀ (G - F) x` combining colored noise
projection `eᵀ η` with residual ISI projection `eᵀ (G - F) x`. -/
def wpRV {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ)) : ℝ :=
  e ⬝ᵥ p.1.ofLp + e ⬝ᵥ (G - F).mulVec p.2

theorem wpRV_def {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) :
    wpRV G F e = fun p ↦ e ⬝ᵥ p.1.ofLp + e ⬝ᵥ (G - F).mulVec p.2 := by
  rfl

@[simp]
theorem wpRV_apply {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ)) :
    wpRV G F e p = e ⬝ᵥ p.1.ofLp + e ⬝ᵥ (G - F).mulVec p.2 := by
  rfl

private lemma inner_toLp_eq_dotProduct {N : ℕ} (e : Fin N → ℝ) (η : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 e) η = e ⬝ᵥ η.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma map_dotProduct_multivariateGaussian {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (e : Fin N → ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S).map (fun η ↦ e ⬝ᵥ η.ofLp) =
      gaussianReal 0 (e ⬝ᵥ S.mulVec e).toNNReal := by
  have hfn : (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) =
      fun η ↦ inner ℝ (WithLp.toLp 2 e) η := by
    funext η
    exact (inner_toLp_eq_dotProduct e η).symm
  rw [hfn, TauCeti.Probability.map_inner_multivariateGaussian _ _ hS]
  congr 1
  · simp
  · congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma continuous_dotProduct_ofLp {N : ℕ} (e : Fin N → ℝ) :
    Continuous (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) := by
  have hfn : (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) =
      fun η ↦ inner ℝ (WithLp.toLp 2 e) η := by
    funext η
    exact (inner_toLp_eq_dotProduct e η).symm
  rw [hfn]
  exact continuous_const.inner continuous_id

private lemma integrable_dotProduct_multivariateGaussian {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S) := by
  by_cases hS : S.PosSemidef
  · have hmeas : AEMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp)
        (multivariateGaussian 0 S) := (continuous_dotProduct_ofLp e).measurable.aemeasurable
    have hint : Integrable (id : ℝ → ℝ) (gaussianReal 0 (e ⬝ᵥ S.mulVec e).toNNReal) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [← map_dotProduct_multivariateGaussian hS e] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hmeas).mp hint
  · rw [multivariateGaussian_of_not_posSemidef 0 hS]
    exact integrable_dirac (by simp)

private lemma integral_dotProduct_multivariateGaussian {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    ∫ η : EuclideanSpace ℝ (Fin N), e ⬝ᵥ η.ofLp ∂multivariateGaussian 0 S = 0 := by
  by_cases hS : S.PosSemidef
  · have hmeas : AEMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp)
        (multivariateGaussian 0 S) := (continuous_dotProduct_ofLp e).measurable.aemeasurable
    have hmap := integral_map hmeas (aestronglyMeasurable_id (μ :=
      (multivariateGaussian 0 S).map (fun η ↦ e ⬝ᵥ η.ofLp)))
    dsimp only [id_eq] at hmap
    rw [← hmap, map_dotProduct_multivariateGaussian hS e]
    exact integral_id_gaussianReal
  · rw [multivariateGaussian_of_not_posSemidef 0 hS, integral_dirac]
    simp

private lemma integrable_sq_dotProduct_multivariateGaussian {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (e : Fin N → ℝ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ (e ⬝ᵥ η.ofLp) ^ 2)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S) := by
  have hmeas : AEMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp)
      (multivariateGaussian 0 S) := (continuous_dotProduct_ofLp e).measurable.aemeasurable
  have hint : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 (e ⬝ᵥ S.mulVec e).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← map_dotProduct_multivariateGaussian hS e] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hmeas).mp hint

private lemma integral_sq_dotProduct_multivariateGaussian {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (e : Fin N → ℝ) :
    ∫ η : EuclideanSpace ℝ (Fin N), (e ⬝ᵥ η.ofLp) ^ 2 ∂multivariateGaussian 0 S =
      e ⬝ᵥ S.mulVec e := by
  have hmeas : AEMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp)
      (multivariateGaussian 0 S) := (continuous_dotProduct_ofLp e).measurable.aemeasurable
  have hcont : Continuous (fun u : ℝ ↦ u ^ 2) := continuous_pow 2
  have hmap := integral_map hmeas (hcont.aestronglyMeasurable (μ :=
    (multivariateGaussian 0 S).map (fun η ↦ e ⬝ᵥ η.ofLp)))
  dsimp only at hmap
  rw [← hmap, map_dotProduct_multivariateGaussian hS e]
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := (e ⬝ᵥ S.mulVec e).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  have hnonneg : 0 ≤ e ⬝ᵥ S.mulVec e := by
    simpa using hS.dotProduct_mulVec_nonneg e
  rw [hvar, Real.coe_toNNReal _ hnonneg]

/-- Under independent zero-mean colored AWGN `η ~ N(0, (N_0 / 2) G)` and unconditionally uniform
BPSK symbols `x ∈ {1, -1}^N`, the decision variable `℘` has exact mean `E[℘] = 0`. -/
theorem integral_wpRV_uncond_eq_zero {N : ℕ} (N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    ∫ p, wpRV G F e p
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)).prod
        (ProbabilityTheory.uniformOn (bpskSeqFinset N : Set (Fin N → ℝ))) = 0 := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)
  let ν := ProbabilityTheory.uniformOn (bpskSeqFinset N : Set (Fin N → ℝ))
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn_bpskSeqFinset N
  have hf : Integrable (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ e ⬝ᵥ p.1.ofLp)
      (μ.prod ν) := (integrable_dotProduct_multivariateGaussian _ e).comp_fst ν
  have hg : Integrable
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ e ⬝ᵥ (G - F).mulVec p.2)
      (μ.prod ν) := by
    dsimp only [ν]
    exact (integrable_uniformOn_finset (bpskSeqFinset N)
      (fun x ↦ e ⬝ᵥ (G - F).mulVec x)).comp_snd μ
  change ∫ p, (e ⬝ᵥ p.1.ofLp + e ⬝ᵥ (G - F).mulVec p.2) ∂μ.prod ν = 0
  rw [integral_add hf hg,
    integral_fun_fst (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp),
    integral_fun_snd (fun x : Fin N → ℝ ↦ e ⬝ᵥ (G - F).mulVec x),
    integral_dotProduct_multivariateGaussian]
  have hsum : ∑ x ∈ bpskSeqFinset N, e ⬝ᵥ (G - F).mulVec x = 0 := by
    have hinv : ∑ x ∈ bpskSeqFinset N, e ⬝ᵥ (G - F).mulVec (-x) =
        ∑ x ∈ bpskSeqFinset N, e ⬝ᵥ (G - F).mulVec x := by
      refine Finset.sum_nbij (fun x ↦ -x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        simp only [mem_bpskSeqFinset_iff, isBPSKSeq_iff] at hx ⊢
        intro i
        rcases hx i with h | h <;> simp [h]
      · intro x₁ _ x₂ _ h
        exact neg_inj.mp h
      · intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        simp only [Finset.mem_coe, mem_bpskSeqFinset_iff, isBPSKSeq_iff] at hy ⊢
        intro i
        rcases hy i with h | h <;> simp [h]
    simp only [mulVec_neg, dotProduct_neg, Finset.sum_neg_distrib] at hinv
    linarith
  have hint_x : ∫ x, e ⬝ᵥ (G - F).mulVec x ∂ν = 0 := by
    dsimp only [ν]
    rw [integral_uniformOn_bpskSeqFinset, hsum, zero_div]
  simp [hint_x]

/-- Under independent colored AWGN `η ~ N(0, (N_0 / 2) G)` and conditional uniform BPSK symbols
`x ~ condBPSKMeasure e`, the exact second moment of `℘` equals
`N_0 E_b d²(e) + 2 E_b σ²_{R,e}`. -/
theorem integral_wpRV_sq {N : ℕ} {Eb N0 : ℝ} (hEb : Eb ≠ 0) (hN0 : 0 ≤ N0)
    {G F : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hGSymm : G.IsSymm)
    (hFSymm : F.IsSymm) {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    ∫ p, (wpRV G F e p) ^ 2
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)).prod
        (condBPSKMeasure e) =
      N0 * Eb * normEuclidDistSq Eb G e + 2 * Eb * residualISIVar Eb G F e := by
  let S := (N0 / 2) • G
  have hS : S.PosSemidef := hG.smul (by positivity)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S
  let ν := condBPSKMeasure e
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_condBPSKMeasure he
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ e ⬝ᵥ η.ofLp
  let g : (Fin N → ℝ) → ℝ := fun x ↦ e ⬝ᵥ (G - F).mulVec x
  have hfg : ∀ p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ),
      (wpRV G F e p) ^ 2 = (f p.1 ^ 2 + (2 * f p.1) * g p.2) + g p.2 ^ 2 := by
    intro p
    simp only [wpRV_apply, f, g]
    ring
  simp_rw [hfg]
  have hint_g : Integrable g ν := by
    dsimp only [ν]
    rw [condBPSKMeasure_def]
    exact integrable_uniformOn_finset _ _
  have hint_g2 : Integrable (fun x ↦ g x ^ 2) ν := by
    dsimp only [ν]
    rw [condBPSKMeasure_def]
    exact integrable_uniformOn_finset _ _
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ f p.1 ^ 2)
      (μ.prod ν) := (integrable_sq_dotProduct_multivariateGaussian hS e).comp_fst ν
  have hint2 : Integrable
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ (2 * f p.1) * g p.2) (μ.prod ν) :=
    ((integrable_dotProduct_multivariateGaussian S e).const_mul 2).smul_prod hint_g
  have hint3 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ g p.2 ^ 2)
      (μ.prod ν) := hint_g2.comp_snd μ
  have hint12 : Integrable
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) ↦ f p.1 ^ 2 + 2 * f p.1 * g p.2)
      (μ.prod ν) := hint1.add hint2
  change ∫ p, (f p.1 ^ 2 + 2 * f p.1 * g p.2) + g p.2 ^ 2 ∂μ.prod ν = _
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_fun_fst (fun η ↦ f η ^ 2), integral_prod_mul (fun η ↦ 2 * f η) g,
    integral_fun_snd (fun x ↦ g x ^ 2)]
  have hf0 : ∫ η, 2 * f η ∂μ = 0 := by
    rw [integral_const_mul, integral_dotProduct_multivariateGaussian, mul_zero]
  have hf2 : ∫ η, f η ^ 2 ∂μ = N0 * Eb * normEuclidDistSq Eb G e := by
    rw [integral_sq_dotProduct_multivariateGaussian hS e]
    simp only [S, smul_mulVec, dotProduct_smul, smul_eq_mul, normEuclidDistSq_apply]
    field_simp
  have hgsq : ∀ x, g x ^ 2 = residualISITermSq G F e x := by
    intro x
    have hsubSymm : (G - F).IsSymm := hGSymm.sub hFSymm
    simp only [g, residualISITermSq_apply, dotProduct_mulVec_symm hsubSymm e x]
  have hg2 : ∫ x, g x ^ 2 ∂ν = 2 * Eb * residualISIVar Eb G F e := by
    dsimp only [ν]
    simp_rw [hgsq, residualISIVar_def]
    field_simp
  have hμ1 : μ.real Set.univ = 1 := probReal_univ
  have hν1 : ν.real Set.univ = 1 := @probReal_univ _ _ ν hν
  rw [hμ1, hν1, hf0, hf2, hg2]
  ring

/-- Second-moment parameter `N_0 E_b d²(e) + 2 E_b σ²_{R,e}` of the Gaussian-approximated
finite-tap decision variable `℘`. -/
noncomputable def wpGaussianVar {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) : ℝ :=
  N0 * Eb * normEuclidDistSq Eb G e + 2 * Eb * residualISIVar Eb G F e

theorem wpGaussianVar_def {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    wpGaussianVar Eb N0 G F e =
      N0 * Eb * normEuclidDistSq Eb G e + 2 * Eb * residualISIVar Eb G F e := by
  rfl

@[simp]
theorem wpGaussianVar_apply {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    wpGaussianVar Eb N0 G F e =
      N0 * Eb * normEuclidDistSq Eb G e + 2 * Eb * residualISIVar Eb G F e := by
  rfl

/-- Gaussian-approximated finite-tap pairwise error probability `P'_e`, defined as the upper tail
`P(℘_gauss > E_b d²_{ope}(e))` for `℘_gauss ~ N(0, N_0 E_b d²(e) + 2 E_b σ²_{R,e})`. -/
noncomputable def finiteTapGaussianApproxProb {N : ℕ} (Eb N0 : ℝ)
    (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) : ℝ :=
  (gaussianReal 0 (wpGaussianVar Eb N0 G F e).toNNReal).real
    (Set.Ioi (Eb * operativeEuclidDistSq Eb F e))

theorem finiteTapGaussianApproxProb_def {N : ℕ} (Eb N0 : ℝ)
    (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) :
    finiteTapGaussianApproxProb Eb N0 G F e =
      (gaussianReal 0 (wpGaussianVar Eb N0 G F e).toNNReal).real
        (Set.Ioi (Eb * operativeEuclidDistSq Eb F e)) := by
  rfl

@[simp]
theorem finiteTapGaussianApproxProb_apply {N : ℕ} (Eb N0 : ℝ)
    (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) :
    finiteTapGaussianApproxProb Eb N0 G F e =
      (gaussianReal 0 (wpGaussianVar Eb N0 G F e).toNNReal).real
        (Set.Ioi (Eb * operativeEuclidDistSq Eb F e)) := by
  rfl

/-- Nonnegativity of the conditional residual ISI variance `σ²_{R,e}` for `0 ≤ E_b`. -/
theorem residualISIVar_nonneg {N : ℕ} {Eb : ℝ} (hEb : 0 ≤ Eb)
    (G F : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) :
    0 ≤ residualISIVar Eb G F e := by
  rw [residualISIVar_def]
  refine div_nonneg (integral_nonneg fun x ↦ ?_) (by positivity)
  rw [residualISITermSq_apply]
  exact sq_nonneg _

/-- Closed-form `gaussianQ` expression for the Gaussian-approximated finite-tap pairwise error
probability `P'_e` in terms of `d²(e)`, `d²_{ope}(e)`, and `σ²_{R,e}`. -/
theorem finiteTapGaussianApproxProb_eq_gaussianQ {N : ℕ} {Eb N0 : ℝ}
    (hEb : 0 < Eb) (hN0 : 0 < N0) {G F : Matrix (Fin N) (Fin N) ℝ} {e : Fin N → ℝ}
    (hd_ope : 0 ≤ operativeEuclidDistSq Eb F e)
    (hden : 0 < normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0) :
    finiteTapGaussianApproxProb Eb N0 G F e =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * operativeEuclidDistSq Eb F e / N0) *
          (operativeEuclidDistSq Eb F e /
            (normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0)))) := by
  rw [finiteTapGaussianApproxProb_apply]
  have hvar_eq : wpGaussianVar Eb N0 G F e =
      N0 * Eb * (normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0) := by
    rw [wpGaussianVar_apply]
    field_simp
  have hvar_pos : 0 < wpGaussianVar Eb N0 G F e := by
    rw [hvar_eq]
    positivity
  have hv_ne : (wpGaussianVar Eb N0 G F e).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hvar_pos)
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne,
    Real.coe_toNNReal _ hvar_pos.le]
  have hneg : (0 - Eb * operativeEuclidDistSq Eb F e) / Real.sqrt (wpGaussianVar Eb N0 G F e) =
      -((Eb * operativeEuclidDistSq Eb F e) / Real.sqrt (wpGaussianVar Eb N0 G F e)) := by
    ring
  rw [hneg, ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  have hnum_nonneg : 0 ≤ Eb * operativeEuclidDistSq Eb F e := mul_nonneg hEb.le hd_ope
  conv_lhs => rw [← Real.sqrt_sq hnum_nonneg, ← Real.sqrt_div (sq_nonneg _), hvar_eq]
  congr 1
  have hden_ne : normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0 ≠ 0 := hden.ne'
  field_simp

/-- Specialization of the finite-tap `gaussianQ` formula when `G` is positive definite, `F` is
positive semidefinite, and the error sequence `e` is nonzero. -/
theorem finiteTapGaussianApproxProb_eq_gaussianQ_of_posDef {N : ℕ} {Eb N0 : ℝ}
    (hEb : 0 < Eb) (hN0 : 0 < N0) {G F : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) (hF : F.PosSemidef) {e : Fin N → ℝ} (he_ne : e ≠ 0) :
    finiteTapGaussianApproxProb Eb N0 G F e =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * operativeEuclidDistSq Eb F e / N0) *
          (operativeEuclidDistSq Eb F e /
            (normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0)))) := by
  refine finiteTapGaussianApproxProb_eq_gaussianQ hEb hN0 ?_ ?_
  · rw [operativeEuclidDistSq_apply]
    refine div_nonneg ?_ (by positivity)
    simpa using hF.dotProduct_mulVec_nonneg e
  · have hd_pos : 0 < normEuclidDistSq Eb G e := by
      rw [normEuclidDistSq_apply]
      refine div_pos ?_ (by positivity)
      simpa using hG.dotProduct_mulVec_pos he_ne
    have hσ_nonneg : 0 ≤ 2 * residualISIVar Eb G F e / N0 := by
      have h := residualISIVar_nonneg hEb.le G F e
      positivity
    linarith

theorem residualISITermSq_self {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (e x : Fin N → ℝ) :
    residualISITermSq G G e x = 0 := by
  simp [residualISITermSq_apply]

@[simp]
theorem residualISIVar_self {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ) :
    residualISIVar Eb G G e = 0 := by
  simp [residualISIVar_def]

theorem residualISIVarLowerBound_self {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    residualISIVarLowerBound Eb G G e x = 0 := by
  simp [residualISIVarLowerBound_apply]

/-- Full-tap consistency (`F = G`): when all channel taps are retained, the residual ISI variance
vanishes, `d²_{ope}(e) = d²(e)`, and the finite-tap `gaussianQ` formula reduces to
`Q(√(d²(e) E_b / N_0))`. -/
theorem finiteTapGaussianApproxProb_self_eq_gaussianQ {N : ℕ} {Eb N0 : ℝ}
    (hEb : 0 < Eb) (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} {e : Fin N → ℝ}
    (hd : 0 < normEuclidDistSq Eb G e) :
    finiteTapGaussianApproxProb Eb N0 G G e =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  have hd_ope : operativeEuclidDistSq Eb G e = normEuclidDistSq Eb G e := by
    simp [operativeEuclidDistSq_apply, normEuclidDistSq_apply]
  have hden : 0 < normEuclidDistSq Eb G e + 2 * residualISIVar Eb G G e / N0 := by
    simpa using hd
  rw [finiteTapGaussianApproxProb_eq_gaussianQ hEb hN0 (hd_ope ▸ hd.le) hden,
    residualISIVar_self, hd_ope]
  congr 1
  congr 1
  have hd_ne : normEuclidDistSq Eb G e ≠ 0 := hd.ne'
  field_simp
  ring

/-- Full-tap exactness (`F = G`): when `G` is symmetric positive Semidefinite, the Gaussian
approximation `finiteTapGaussianApproxProb Eb N0 G G e` coincides identically with the exact
colored-AWGN ML pairwise error probability `mlPairwiseErrorProb G (N0 / 2) x e`. -/
theorem finiteTapGaussianApproxProb_self_eq_mlPairwiseErrorProb {N : ℕ} {Eb N0 : ℝ}
    (hEb : Eb ≠ 0) (hN0 : 0 ≤ N0) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hGSymm : G.IsSymm) (x e : Fin N → ℝ) :
    finiteTapGaussianApproxProb Eb N0 G G e = mlPairwiseErrorProb G (N0 / 2) x e := by
  rw [mlPairwiseErrorProb_def, finiteTapGaussianApproxProb_apply]
  have hset : {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) ⁻¹'
        Set.Ioi (Eb * operativeEuclidDistSq Eb G e) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      ungerboeckMetric_add_gt_iff hEb hGSymm G x e η.ofLp, sub_self, zero_mulVec, dotProduct_zero,
      add_zero]
  have hS : ((N0 / 2) • G).PosSemidef := hG.smul (by positivity)
  have hvar : wpGaussianVar Eb N0 G G e = e ⬝ᵥ ((N0 / 2) • G).mulVec e := by
    simp only [wpGaussianVar_apply, residualISIVar_self, mul_zero, add_zero,
      normEuclidDistSq_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp
  rw [hset, hvar, ← map_dotProduct_multivariateGaussian hS e, Measure.real, Measure.real,
    Measure.map_apply (continuous_dotProduct_ofLp e).measurable measurableSet_Ioi]

/-! ### Residual ISI Variance Lower Bound and Exact Off-Support Gap -/

/-- Support/complement decomposition of the residual ISI inner product `xᵀ (G - F) e` with respect
to `errorSupport e`. -/
theorem dotProduct_sub_mulVec_eq_add_compl {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    x ⬝ᵥ (G - F).mulVec e =
      (∑ j ∈ errorSupport e, x j * (G - F).mulVec e j) +
        ∑ j ∈ (errorSupport e)ᶜ, x j * (G - F).mulVec e j := by
  classical
  simpa [dotProduct] using
    (Finset.sum_add_sum_compl (errorSupport e) (fun j ↦ x j * (G - F).mulVec e j)).symm

/-- Squared support/complement decomposition of `residualISITermSq G F e x`. -/
theorem residualISITermSq_eq_add_compl_sq {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    residualISITermSq G F e x =
      ((∑ j ∈ errorSupport e, x j * (G - F).mulVec e j) +
        ∑ j ∈ (errorSupport e)ᶜ, x j * (G - F).mulVec e j) ^ 2 := by
  rw [residualISITermSq_apply, dotProduct_sub_mulVec_eq_add_compl]

/-- Conditional expectation of the linear residual ISI term `x'ᵀ (G - F) e` under
`condBPSKMeasure e`: off-support coordinates average to `0`, leaving the deterministic support sum
`∑_{j ∈ P(e)} x_j [(G - F) e]_j` for any compatible `x`. -/
theorem integral_dotProduct_sub_mulVec_condBPSKMeasure {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ)
    {e x : Fin N → ℝ} (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx e x) :
    ∫ x', x' ⬝ᵥ (G - F).mulVec e ∂condBPSKMeasure e =
      ∑ j ∈ errorSupport e, x j * (G - F).mulVec e j := by
  classical
  have hlin : ∫ x', x' ⬝ᵥ (G - F).mulVec e ∂condBPSKMeasure e =
      ∑ j : Fin N, (∫ x', x' j ∂condBPSKMeasure e) * (G - F).mulVec e j := by
    simp only [dotProduct, integral_condBPSKMeasure]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [hlin, ← Finset.sum_add_sum_compl (errorSupport e)]
  have hon : ∑ j ∈ errorSupport e, (∫ x', x' j ∂condBPSKMeasure e) * (G - F).mulVec e j =
      ∑ j ∈ errorSupport e, x j * (G - F).mulVec e j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_coord_condBPSKMeasure_of_mem he hj,
      compatibleBPSKTx_coord_eq_half hx (mem_errorSupport_iff.mp hj)]
  have hoff : ∑ j ∈ (errorSupport e)ᶜ,
      (∫ x', x' j ∂condBPSKMeasure e) * (G - F).mulVec e j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_coord_condBPSKMeasure_of_notMem (Finset.mem_compl.mp hj), zero_mul]
  rw [hon, hoff, add_zero]

/-- Conditional Jensen inequality `(E_{x|e}[x'ᵀ (G - F) e])² ≤ E_{x|e}[(x'ᵀ (G - F) e)²]` under
`condBPSKMeasure e`. -/
theorem sq_integral_dotProduct_le_integral_residualISITermSq {N : ℕ}
    (G F : Matrix (Fin N) (Fin N) ℝ) {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    (∫ x', x' ⬝ᵥ (G - F).mulVec e ∂condBPSKMeasure e) ^ 2 ≤
      ∫ x', residualISITermSq G F e x' ∂condBPSKMeasure e := by
  let s := compatibleBPSKTxFinset e
  let f : (Fin N → ℝ) → ℝ := fun x' ↦ x' ⬝ᵥ (G - F).mulVec e
  let m : ℝ := ∫ x', f x' ∂condBPSKMeasure e
  have hcard_pos : 0 < (s.card : ℝ) := by
    exact_mod_cast (compatibleBPSKTxFinset_nonempty he).card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hnonneg : 0 ≤ (∑ x' ∈ s, (f x' - m) ^ 2) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcard_pos.le
  have hm_eq : (∑ x' ∈ s, f x') / (s.card : ℝ) = m :=
    (integral_condBPSKMeasure e f).symm
  have hexpand : (∑ x' ∈ s, (f x' - m) ^ 2) / (s.card : ℝ) =
      (∑ x' ∈ s, f x' ^ 2) / (s.card : ℝ) - m ^ 2 := by
    have hsum : ∑ x' ∈ s, (f x' - m) ^ 2 =
        (∑ x' ∈ s, f x' ^ 2) - 2 * m * (∑ x' ∈ s, f x') + (s.card : ℝ) * m ^ 2 := by
      calc
        ∑ x' ∈ s, (f x' - m) ^ 2
          = ∑ x' ∈ s, ((f x' ^ 2 - 2 * m * f x') + m ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ x' ∈ s, f x' ^ 2) - (∑ x' ∈ s, 2 * m * f x') + ∑ _x' ∈ s, m ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ x' ∈ s, f x' ^ 2) - 2 * m * (∑ x' ∈ s, f x') + (s.card : ℝ) * m ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, add_div, sub_div, mul_div_assoc (2 * m), hm_eq, mul_div_cancel_left₀ _ hcard_ne]
    ring
  have hsq : ∫ x', residualISITermSq G F e x' ∂condBPSKMeasure e =
      (∑ x' ∈ s, f x' ^ 2) / (s.card : ℝ) := by
    simp [residualISITermSq_apply, integral_condBPSKMeasure, s, f]
  linarith

/-- Conditional residual ISI variance lower bound (`σ²_{R_L,e} ≤ σ²_{R,e}`): for any BPSK error
sequence `e` and compatible transmitted BPSK sequence `x` (`IsCompatibleBPSKTx e x`), the
support-determined functional `residualISIVarLowerBound Eb G F e x` lower-bounds
`residualISIVar Eb G F e`. -/
theorem residualISIVarLowerBound_le_residualISIVar {N : ℕ} {Eb : ℝ} (hEb : 0 < Eb)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx e x) :
    residualISIVarLowerBound Eb G F e x ≤ residualISIVar Eb G F e := by
  rw [residualISIVarLowerBound_apply, residualISIVar_def,
    ← integral_dotProduct_sub_mulVec_condBPSKMeasure G F he hx]
  exact div_le_div_of_nonneg_right
    (sq_integral_dotProduct_le_integral_residualISITermSq G F he) (by positivity)

private lemma residualISIVarLowerBound_eq_of_neg_compat {N : ℕ} (Eb : ℝ)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x x₀ : Fin N → ℝ}
    (hx : IsCompatibleBPSKTx (-e) x) (hx₀ : IsCompatibleBPSKTx e x₀) :
    residualISIVarLowerBound Eb G F e x = residualISIVarLowerBound Eb G F e x₀ := by
  rw [residualISIVarLowerBound_apply, residualISIVarLowerBound_apply]
  have hsum : ∑ j ∈ errorSupport e, x j * (G - F).mulVec e j =
      -(∑ j ∈ errorSupport e, x₀ j * (G - F).mulVec e j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hej : e j ≠ 0 := mem_errorSupport_iff.mp hj
    have hnej : (-e) j ≠ 0 := neg_ne_zero.mpr hej
    have h1 := compatibleBPSKTx_coord_eq_half hx hnej
    have h2 := compatibleBPSKTx_coord_eq_half hx₀ hej
    simp only [Pi.neg_apply] at h1
    rw [h1, h2]
    ring
  rw [hsum, neg_sq]

/-- Conditional residual ISI variance lower bound under the additive error convention `x' = x + e`
(`IsCompatibleBPSKTx (-e) x`, i.e., `IsBPSKSeq x ∧ IsBPSKSeq (x + e)`). -/
theorem residualISIVarLowerBound_le_residualISIVar_of_neg {N : ℕ} {Eb : ℝ} (hEb : 0 < Eb)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx (-e) x) :
    residualISIVarLowerBound Eb G F e x ≤ residualISIVar Eb G F e := by
  obtain ⟨x₀, hx₀⟩ := compatibleBPSKTxFinset_nonempty he
  rw [mem_compatibleBPSKTxFinset_iff] at hx₀
  rw [residualISIVarLowerBound_eq_of_neg_compat Eb G F hx hx₀]
  exact residualISIVarLowerBound_le_residualISIVar hEb G F he hx₀

/-- Exact off-support variance decomposition: `σ²_{R,e}` equals `σ²_{R_L,e}(x)` plus
`(1 / (2 E_b)) ∑_{j ∉ P(e)} [(G - F) e]_j²`. -/
theorem residualISIVar_eq_lowerBound_add_compl_sum_sq {N : ℕ} {Eb : ℝ} (hEb : 0 < Eb)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx e x) :
    residualISIVar Eb G F e =
      residualISIVarLowerBound Eb G F e x +
        (∑ j ∈ (errorSupport e)ᶜ, ((G - F).mulVec e j) ^ 2) / (2 * Eb) := by
  classical
  let s := compatibleBPSKTxFinset e
  let v := (G - F).mulVec e
  let A : ℝ := ∑ j ∈ errorSupport e, x j * v j
  have hcard_ne : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (compatibleBPSKTxFinset_nonempty he).card_pos.ne'
  have hdecomp : ∀ x' ∈ s, residualISITermSq G F e x' =
      A ^ 2 + 2 * A * (∑ j ∈ (errorSupport e)ᶜ, x' j * v j) +
        (∑ j ∈ (errorSupport e)ᶜ, x' j * v j) ^ 2 := by
    intro x' hx'
    rw [residualISITermSq_eq_add_compl_sq]
    have hon : ∑ j ∈ errorSupport e, x' j * v j = A := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hej := mem_errorSupport_iff.mp hj
      rw [compatibleBPSKTx_coord_eq_half (mem_compatibleBPSKTxFinset_iff.mp hx') hej,
        compatibleBPSKTx_coord_eq_half hx hej]
    rw [hon]
    ring
  have hcross : (∑ x' ∈ s, ∑ j ∈ (errorSupport e)ᶜ, x' j * v j) / (s.card : ℝ) = 0 := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ∉ errorSupport e := Finset.mem_compl.mp hj
    have hcoord := integral_coord_condBPSKMeasure_of_notMem hj'
    rw [integral_condBPSKMeasure] at hcoord
    rw [← Finset.sum_mul, mul_div_right_comm, hcoord, zero_mul]
  have hoff_sq : (∑ x' ∈ s, (∑ j ∈ (errorSupport e)ᶜ, x' j * v j) ^ 2) / (s.card : ℝ) =
      ∑ j ∈ (errorSupport e)ᶜ, (v j) ^ 2 := by
    have hexp : ∀ x' : Fin N → ℝ, (∑ j ∈ (errorSupport e)ᶜ, x' j * v j) ^ 2 =
        ∑ j₁ ∈ (errorSupport e)ᶜ, ∑ j₂ ∈ (errorSupport e)ᶜ,
          (v j₁ * v j₂) * (x' j₁ * x' j₂) := by
      intro x'
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    have hinner : ∑ j₂ ∈ (errorSupport e)ᶜ,
        (∑ x' ∈ s, (v j₁ * v j₂) * (x' j₁ * x' j₂)) / (s.card : ℝ) =
        (v j₁) ^ 2 := by
      have hite : ∑ j₂ ∈ (errorSupport e)ᶜ,
          (if j₂ = j₁ then (v j₁) ^ 2 else 0) = (v j₁) ^ 2 := by
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hj₁).elim)]
      rw [← hite]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      by_cases h12 : j₂ = j₁
      · subst h12
        have hsq1 := integral_coord_sq_condBPSKMeasure he j₂
        rw [integral_condBPSKMeasure] at hsq1
        dsimp only [s]
        simp only [← sq, hsq1, mul_one, ↓reduceIte]
      · have h0 := integral_coord_mul_condBPSKMeasure_of_notMem (Ne.symm h12)
          (Or.inl (Finset.mem_compl.mp hj₁))
        rw [integral_condBPSKMeasure] at h0
        dsimp only [s]
        simp only [h12, ↓reduceIte, h0, mul_zero]
    rw [hinner]
  have hint_total : ∫ x', residualISITermSq G F e x' ∂condBPSKMeasure e =
      A ^ 2 + ∑ j ∈ (errorSupport e)ᶜ, (v j) ^ 2 := by
    rw [integral_condBPSKMeasure, Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib,
      Finset.sum_add_distrib, add_div, add_div, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_ne, ← Finset.mul_sum, mul_div_assoc, hcross, mul_zero,
      add_zero, hoff_sq]
  have hEb_ne : 2 * Eb ≠ 0 := by positivity
  rw [residualISIVar_def, hint_total, residualISIVarLowerBound_apply, add_div]

/-- Equality holds in `σ²_{R_L,e}(x) ≤ σ²_{R,e}` if and only if the residual ISI vector
`(G - F) e` vanishes at every off-support index `j ∉ errorSupport e`. -/
theorem residualISIVarLowerBound_eq_residualISIVar_iff {N : ℕ} {Eb : ℝ} (hEb : 0 < Eb)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx e x) :
    residualISIVarLowerBound Eb G F e x = residualISIVar Eb G F e ↔
      ∀ j ∉ errorSupport e, (G - F).mulVec e j = 0 := by
  classical
  rw [residualISIVar_eq_lowerBound_add_compl_sum_sq hEb G F he hx]
  have h2Eb : (2 * Eb) ≠ 0 := by positivity
  constructor
  · intro h
    have hdiv : (∑ j ∈ (errorSupport e)ᶜ, ((G - F).mulVec e j) ^ 2) / (2 * Eb) = 0 := by linarith
    have hsum : ∑ j ∈ (errorSupport e)ᶜ, ((G - F).mulVec e j) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp hdiv).resolve_right h2Eb
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
    intro j hj
    exact sq_eq_zero_iff.mp (hall j (Finset.mem_compl.mpr hj))
  · intro h
    have hsum : ∑ j ∈ (errorSupport e)ᶜ, ((G - F).mulVec e j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [h j (Finset.mem_compl.mp hj), zero_pow two_ne_zero]
    rw [hsum, zero_div, add_zero]

/-! ### Closed-Form Lower Bound, Distance Invariance, and Distance-Spectrum Grouping -/

/-- Support restriction identity for quadratic forms: `eᵀ M e = ∑_{j ∈ P(e)} e_j (M e)_j`. -/
theorem dotProduct_mulVec_eq_sum_errorSupport {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    e ⬝ᵥ M.mulVec e = ∑ j ∈ errorSupport e, e j * M.mulVec e j := by
  classical
  rw [dotProduct, ← Finset.sum_add_sum_compl (errorSupport e)]
  have hoff : ∑ j ∈ (errorSupport e)ᶜ, e j * M.mulVec e j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hej : e j = 0 := by simpa [mem_errorSupport_iff] using Finset.mem_compl.mp hj
    rw [hej, zero_mul]
  rw [hoff, add_zero]

/-- On `errorSupport e`, any compatible BPSK word `x` satisfies
`∑_{j ∈ P(e)} x_j [(G - F) e]_j = E_b (d²(e) - d²_{ope}(e))`. -/
theorem support_sum_mul_sub_mulVec_eq {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ} (hx : IsCompatibleBPSKTx e x) :
    ∑ j ∈ errorSupport e, x j * (G - F).mulVec e j =
      Eb * (normEuclidDistSq Eb G e - operativeEuclidDistSq Eb F e) := by
  have hon : ∑ j ∈ errorSupport e, x j * (G - F).mulVec e j =
      (1 / 2 : ℝ) * ∑ j ∈ errorSupport e, e j * (G - F).mulVec e j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [compatibleBPSKTx_coord_eq_half hx (mem_errorSupport_iff.mp hj)]
    ring
  rw [hon, ← dotProduct_mulVec_eq_sum_errorSupport, sub_mulVec, dotProduct_sub,
    normEuclidDistSq_apply, operativeEuclidDistSq_apply]
  field_simp

/-- Closed-form expression for `σ²_{R_L,e}(x)` solely in terms of `E_b`, `d²(e)`, and
`d²_{ope}(e)`: `residualISIVarLowerBound Eb G F e x = (Eb / 2) * (d²(e) - d²_{ope}(e))²`. -/
theorem residualISIVarLowerBound_eq_dist_sub_sq {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ} (hx : IsCompatibleBPSKTx e x) :
    residualISIVarLowerBound Eb G F e x =
      (Eb / 2) * (normEuclidDistSq Eb G e - operativeEuclidDistSq Eb F e) ^ 2 := by
  rw [residualISIVarLowerBound_apply, support_sum_mul_sub_mulVec_eq hEb G F hx]
  field_simp

/-- Closed-form expression for `σ²_{R_L,e}(x)` under the additive compatibility convention
`IsCompatibleBPSKTx (-e) x` (`x' = x + e`). -/
theorem residualISIVarLowerBound_eq_dist_sub_sq_of_neg {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ} (hx : IsCompatibleBPSKTx (-e) x) :
    residualISIVarLowerBound Eb G F e x =
      (Eb / 2) * (normEuclidDistSq Eb G e - operativeEuclidDistSq Eb F e) ^ 2 := by
  have he : IsBPSKErrorSeq e := by
    have hne := isBPSKErrorSeq_of_isCompatibleBPSKTx hx
    simpa using isBPSKErrorSeq_neg hne
  obtain ⟨x₀, hx₀⟩ := compatibleBPSKTxFinset_nonempty he
  rw [mem_compatibleBPSKTxFinset_iff] at hx₀
  rw [residualISIVarLowerBound_eq_of_neg_compat Eb G F hx hx₀,
    residualISIVarLowerBound_eq_dist_sub_sq hEb G F hx₀]

/-- Distance invariance of the residual ISI variance lower bound: any two error sequences `e` and
`e'` with identical normalized Euclidean distance `d²(e) = d²(e')` and identical operative
Euclidean distance `d²_{ope}(e) = d²_{ope}(e')` have identical lower bounds
`σ²_{R_L,e}(x) = σ²_{R_L,e'}(x')` for any compatible transmitted sequences `x` and `x'`. -/
theorem residualISIVarLowerBound_eq_of_dist_eq {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e e' x x' : Fin N → ℝ}
    (hx : IsCompatibleBPSKTx e x) (hx' : IsCompatibleBPSKTx e' x')
    (hd : normEuclidDistSq Eb G e = normEuclidDistSq Eb G e')
    (hd_ope : operativeEuclidDistSq Eb F e = operativeEuclidDistSq Eb F e') :
    residualISIVarLowerBound Eb G F e x = residualISIVarLowerBound Eb G F e' x' := by
  rw [residualISIVarLowerBound_eq_dist_sub_sq hEb G F hx,
    residualISIVarLowerBound_eq_dist_sub_sq hEb G F hx', hd, hd_ope]

/-- Distance invariance of `σ²_{R_L,e}` under the additive compatibility convention
`IsCompatibleBPSKTx (-e) x` and `IsCompatibleBPSKTx (-e') x'`. -/
theorem residualISIVarLowerBound_eq_of_dist_eq_of_neg {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e e' x x' : Fin N → ℝ}
    (hx : IsCompatibleBPSKTx (-e) x) (hx' : IsCompatibleBPSKTx (-e') x')
    (hd : normEuclidDistSq Eb G e = normEuclidDistSq Eb G e')
    (hd_ope : operativeEuclidDistSq Eb F e = operativeEuclidDistSq Eb F e') :
    residualISIVarLowerBound Eb G F e x = residualISIVarLowerBound Eb G F e' x' := by
  rw [residualISIVarLowerBound_eq_dist_sub_sq_of_neg hEb G F hx,
    residualISIVarLowerBound_eq_dist_sub_sq_of_neg hEb G F hx', hd, hd_ope]

/-- Finite-tap `gaussianQ` pairwise error term evaluated at the support-determined lower bound
`σ²_{R_L,e}(x)`. -/
noncomputable def finiteTapLowerBoundQ {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ
    (Real.sqrt ((Eb * operativeEuclidDistSq Eb F e / N0) *
      (operativeEuclidDistSq Eb F e /
        (normEuclidDistSq Eb G e + 2 * residualISIVarLowerBound Eb G F e x / N0))))

theorem finiteTapLowerBoundQ_def {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    finiteTapLowerBoundQ Eb N0 G F e x =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * operativeEuclidDistSq Eb F e / N0) *
          (operativeEuclidDistSq Eb F e /
            (normEuclidDistSq Eb G e + 2 * residualISIVarLowerBound Eb G F e x / N0)))) := by
  rfl

@[simp]
theorem finiteTapLowerBoundQ_apply {N : ℕ} (Eb N0 : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    finiteTapLowerBoundQ Eb N0 G F e x =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * operativeEuclidDistSq Eb F e / N0) *
          (operativeEuclidDistSq Eb F e /
            (normEuclidDistSq Eb G e + 2 * residualISIVarLowerBound Eb G F e x / N0)))) := by
  rfl

/-- Replacing `σ²_{R,e}` by its lower bound `σ²_{R_L,e}(x)` yields a lower bound on the
Gaussian-approximated pairwise error probability `finiteTapGaussianApproxProb`. -/
theorem finiteTapLowerBoundQ_le_finiteTapGaussianApproxProb {N : ℕ} {Eb N0 : ℝ}
    (hEb : 0 < Eb) (hN0 : 0 < N0) {G F : Matrix (Fin N) (Fin N) ℝ} {e x : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) (hx : IsCompatibleBPSKTx e x)
    (hd_ope : 0 ≤ operativeEuclidDistSq Eb F e)
    (hdenL : 0 < normEuclidDistSq Eb G e + 2 * residualISIVarLowerBound Eb G F e x / N0) :
    finiteTapLowerBoundQ Eb N0 G F e x ≤ finiteTapGaussianApproxProb Eb N0 G F e := by
  have hle := residualISIVarLowerBound_le_residualISIVar hEb G F he hx
  have hden_le : normEuclidDistSq Eb G e + 2 * residualISIVarLowerBound Eb G F e x / N0 ≤
      normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0 := by
    have hdiv : 2 * residualISIVarLowerBound Eb G F e x / N0 ≤
        2 * residualISIVar Eb G F e / N0 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) hN0.le
    linarith
  have hdenR : 0 < normEuclidDistSq Eb G e + 2 * residualISIVar Eb G F e / N0 :=
    lt_of_lt_of_le hdenL hden_le
  rw [finiteTapLowerBoundQ_apply, finiteTapGaussianApproxProb_eq_gaussianQ hEb hN0 hd_ope hdenR]
  refine ProbabilityTheory.antitone_gaussianQ (Real.sqrt_le_sqrt ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_left hd_ope hdenL hden_le

/-- Pure distance-spectrum `gaussianQ` kernel depending solely on a distance pair
`(d², d²_{ope}) : ℝ × ℝ`. -/
noncomputable def distSpectrumQ (Eb N0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ
    (Real.sqrt ((Eb * p.2 / N0) *
      (p.2 / (p.1 + 2 * ((Eb / 2) * (p.1 - p.2) ^ 2) / N0))))

theorem distSpectrumQ_def (Eb N0 : ℝ) (p : ℝ × ℝ) :
    distSpectrumQ Eb N0 p =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * p.2 / N0) *
          (p.2 / (p.1 + 2 * ((Eb / 2) * (p.1 - p.2) ^ 2) / N0)))) := by
  rfl

@[simp]
theorem distSpectrumQ_apply (Eb N0 : ℝ) (p : ℝ × ℝ) :
    distSpectrumQ Eb N0 p =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((Eb * p.2 / N0) *
          (p.2 / (p.1 + 2 * ((Eb / 2) * (p.1 - p.2) ^ 2) / N0)))) := by
  rfl

/-- For any compatible `(e, x)` and `E_b ≠ 0`, `finiteTapLowerBoundQ Eb N0 G F e x` factors
through `(normEuclidDistSq Eb G e, operativeEuclidDistSq Eb F e)` via `distSpectrumQ`. -/
theorem finiteTapLowerBoundQ_eq_distSpectrumQ {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0) (N0 : ℝ)
    (G F : Matrix (Fin N) (Fin N) ℝ) {e x : Fin N → ℝ} (hx : IsCompatibleBPSKTx e x) :
    finiteTapLowerBoundQ Eb N0 G F e x =
      distSpectrumQ Eb N0 (normEuclidDistSq Eb G e, operativeEuclidDistSq Eb F e) := by
  rw [finiteTapLowerBoundQ_apply, residualISIVarLowerBound_eq_dist_sub_sq hEb G F hx,
    distSpectrumQ_apply]

/-- Fiberwise distance-spectrum grouping: summing weighted `finiteTapLowerBoundQ` terms over any
finite family `s` of compatible error events equals summing over distinct distance pairs
`(d², d²_{ope})` weighted by fiber multiplicity. -/
theorem sum_finiteTapLowerBoundQ_eq_sum_distSpectrum {ι : Type*} {N : ℕ} {Eb : ℝ}
    (hEb : Eb ≠ 0) (N0 w : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (s : Finset ι) (e x : ι → Fin N → ℝ)
    (hx : ∀ i ∈ s, IsCompatibleBPSKTx (e i) (x i)) :
    let distOf : ι → ℝ × ℝ :=
      fun i ↦ (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i))
    let spec := @Finset.image _ _ (Classical.decEq _) distOf s
    let mult : ℝ × ℝ → ℕ :=
      fun p ↦ (@Finset.filter _ (fun i ↦ distOf i = p) (Classical.decPred _) s).card
    ∑ i ∈ s, w * finiteTapLowerBoundQ Eb N0 G F (e i) (x i) =
      ∑ p ∈ spec, w * (mult p : ℝ) * distSpectrumQ Eb N0 p := by
  classical
  dsimp only
  have hcongr : ∑ i ∈ s, w * finiteTapLowerBoundQ Eb N0 G F (e i) (x i) =
      ∑ i ∈ s, w * distSpectrumQ Eb N0
        (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [finiteTapLowerBoundQ_eq_distSpectrumQ hEb N0 G F (hx i hi)]
  rw [hcongr, ← @Finset.sum_fiberwise_of_maps_to ι (ℝ × ℝ) ℝ _ s
    (@Finset.image _ _ (Classical.decEq _) _ s) (Classical.decEq _)
    (fun i ↦ (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i)))
    (fun i hi ↦ @Finset.mem_image_of_mem _ _ (Classical.decEq _) _ _ _ hi)
    (fun i ↦ w * distSpectrumQ Eb N0
      (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i)))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine (Finset.sum_congr rfl (g := fun _ ↦ w * distSpectrumQ Eb N0 p)
    fun i hi ↦ ?_).trans ?_
  · simp only [Finset.mem_filter] at hi; rw [hi.2]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ (d₁ d₂ : DecidablePred (fun i ↦
        (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i)) = p)),
        (@Finset.filter _ _ d₁ s).card = (@Finset.filter _ _ d₂ s).card :=
      fun _ _ ↦ congrArg Finset.card (by ext i; simp [Finset.mem_filter])
    rw [hcard _ (Classical.decPred _)]
    ring

/-- Representative-indexed distance-spectrum grouping: when `reps : Fin M → ι` indexes pairwise
distance-distinct representative error events covering `s`, the weighted sum over `s` equals the
multiplicity-weighted sum over the `M` representatives `e (reps o)`. -/
theorem sum_finiteTapLowerBoundQ_eq_sum_representatives {ι : Type*} {N M : ℕ} {Eb : ℝ}
    (hEb : Eb ≠ 0) (N0 w : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (s : Finset ι) (e x : ι → Fin N → ℝ)
    (hx : ∀ i ∈ s, IsCompatibleBPSKTx (e i) (x i))
    (reps : Fin M → ι) (hreps_mem : ∀ o : Fin M, reps o ∈ s)
    (hreps_inj : Function.Injective (fun o : Fin M ↦
      (normEuclidDistSq Eb G (e (reps o)), operativeEuclidDistSq Eb F (e (reps o)))))
    (hcover : ∀ i ∈ s, ∃ o : Fin M,
      normEuclidDistSq Eb G (e i) = normEuclidDistSq Eb G (e (reps o)) ∧
        operativeEuclidDistSq Eb F (e i) = operativeEuclidDistSq Eb F (e (reps o))) :
    let mult : Fin M → ℕ := fun o ↦
      (@Finset.filter _
        (fun i ↦ normEuclidDistSq Eb G (e i) = normEuclidDistSq Eb G (e (reps o)) ∧
          operativeEuclidDistSq Eb F (e i) = operativeEuclidDistSq Eb F (e (reps o)))
        (Classical.decPred _) s).card
    ∑ i ∈ s, w * finiteTapLowerBoundQ Eb N0 G F (e i) (x i) =
      ∑ o : Fin M, w * (mult o : ℝ) * finiteTapLowerBoundQ Eb N0 G F (e (reps o)) (x (reps o)) := by
  classical
  dsimp only
  let distOf : ι → ℝ × ℝ :=
    fun i ↦ (normEuclidDistSq Eb G (e i), operativeEuclidDistSq Eb F (e i))
  have hspec := sum_finiteTapLowerBoundQ_eq_sum_distSpectrum hEb N0 w G F s e x hx
  dsimp only at hspec
  have himg : @Finset.image _ _ (Classical.decEq _) distOf s =
      Finset.univ.image (fun o : Fin M ↦ distOf (reps o)) := by
    ext p
    simp only [@Finset.mem_image _ _ (Classical.decEq _), Finset.mem_image, Finset.mem_univ,
      true_and, distOf]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨o, ho1, ho2⟩ := hcover i hi
      exact ⟨o, Prod.ext ho1.symm ho2.symm⟩
    · rintro ⟨o, rfl⟩
      exact ⟨reps o, hreps_mem o, rfl⟩
  rw [hspec, himg, Finset.sum_image (fun o₁ _ o₂ _ h ↦ hreps_inj h)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← finiteTapLowerBoundQ_eq_distSpectrumQ hEb N0 G F (hx (reps o) (hreps_mem o))]
  have hcard : (@Finset.filter _ (fun i ↦ distOf i = distOf (reps o))
        (Classical.decPred _) s).card =
      (@Finset.filter _
        (fun i ↦ normEuclidDistSq Eb G (e i) = normEuclidDistSq Eb G (e (reps o)) ∧
          operativeEuclidDistSq Eb F (e i) = operativeEuclidDistSq Eb F (e (reps o)))
        (Classical.decPred _) s).card := by
    apply congrArg Finset.card
    ext i
    simp [Finset.mem_filter, distOf, Prod.ext_iff]
  rw [hcard]

/-! ### Non-Degenerate Three-Symbol Positive-Definite FTN Toeplitz Benchmark -/

/-- Symmetric 5-tap FTN autocorrelation profile `g(0) = 1`, `g(±1) = 1/3`, `g(±2) = 1/9`, and
`g(k) = 0` for `|k| > 2`. -/
noncomputable def benchTapProfile (k : ℤ) : ℝ :=
  if k = 0 then 1 else if k.natAbs = 1 then 1 / 3 else if k.natAbs = 2 then 1 / 9 else 0

/-- Full `3 × 3` FTN Toeplitz channel matrix `G` associated with `benchTapProfile`. -/
noncomputable def benchG : Matrix (Fin 3) (Fin 3) ℝ :=
  ftnToeplitzMatrix 3 benchTapProfile

/-- Width-`1` truncated `3 × 3` FTN Toeplitz matrix `F` (`L_E = 1`) retaining lags `|i - j| ≤ 1`. -/
noncomputable def benchF : Matrix (Fin 3) (Fin 3) ℝ :=
  ftnTruncMatrix 3 1 benchTapProfile

/-- Width-`0` truncated `3 × 3` FTN Toeplitz matrix `F₀` (`L_E = 0`) retaining the main diagonal. -/
noncomputable def benchF0 : Matrix (Fin 3) (Fin 3) ℝ :=
  ftnTruncMatrix 3 0 benchTapProfile

private lemma benchTapProfile_neg (k : ℤ) : benchTapProfile (-k) = benchTapProfile k := by
  simp [benchTapProfile]

/-- Symmetry of the benchmark FTN Toeplitz matrix `benchG`. -/
theorem benchG_isSymm : benchG.IsSymm := by
  exact isSymm_ftnToeplitzMatrix benchTapProfile_neg

/-- Symmetry of the width-`1` truncated FTN matrix `benchF`. -/
theorem benchF_isSymm : benchF.IsSymm := by
  exact isSymm_ftnTruncMatrix benchTapProfile_neg

/-- Non-triviality of truncation: `benchF ≠ benchG` since lag-`2` taps are nonzero. -/
theorem benchF_ne_benchG : benchF ≠ benchG := by
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  simp [benchF, benchG, benchTapProfile] at h02

/-- Positive definiteness of the `3 × 3` FTN Toeplitz channel matrix `benchG`. -/
theorem benchG_posDef : benchG.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr benchG_isSymm, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hquad : v ⬝ᵥ benchG.mulVec v =
      (v 0 + v 1 / 3 + v 2 / 9) ^ 2 + (8 / 9) * (v 1 + v 2 / 3) ^ 2 + (8 / 9) * (v 2) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, benchG, ftnToeplitzMatrix_apply,
      benchTapProfile]
    norm_num
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hs0 : 0 ≤ (v 0 + v 1 / 3 + v 2 / 9) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ (v 1 + v 2 / 3) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
  have hz2 : (v 2) ^ 2 = 0 := by linarith
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp hz2
  have hz1 : (v 1 + v 2 / 3) ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := by
    have h1 := sq_eq_zero_iff.mp hz1
    linarith
  have hz0 : (v 0 + v 1 / 3 + v 2 / 9) ^ 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by
    have h0 := sq_eq_zero_iff.mp hz0
    linarith
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Positive definiteness of the width-`1` truncated FTN Toeplitz matrix `benchF`. -/
theorem benchF_posDef : benchF.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr benchF_isSymm, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hquad : v ⬝ᵥ benchF.mulVec v =
      (v 0 + v 1 / 3) ^ 2 + (v 2 + v 1 / 3) ^ 2 + (7 / 9) * (v 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, benchF, ftnTruncMatrix_apply,
      benchTapProfile]
    norm_num
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hs0 : 0 ≤ (v 0 + v 1 / 3) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v 2 + v 1 / 3) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith : (v 1) ^ 2 = 0)
  have hv0 : v 0 = 0 := by
    have h0 := sq_eq_zero_iff.mp (by linarith : (v 0 + v 1 / 3) ^ 2 = 0)
    linarith
  have hv2 : v 2 = 0 := by
    have h2 := sq_eq_zero_iff.mp (by linarith : (v 2 + v 1 / 3) ^ 2 = 0)
    linarith
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Strict inequality witness for `(benchG, benchF)` (`N = 3`, `L_E = 1`): at `e = ![2, 0, 0]` and
`x = ![1, 1, 1]`, all hypotheses hold jointly (`benchG.PosDef`, `benchF.PosDef`, `benchF ≠ benchG`)
and `residualISIVarLowerBound 1 benchG benchF e x = 0 < 2 / 81 = residualISIVar 1 benchG benchF e`.
Moreover, on `benchF0` (`L_E = 0`) at `e' = ![2, 2, 0]`, both the lower bound and the gap are
strictly positive: `0 < 8 / 9 = σ²_{R_L} < 104 / 81 = σ²_R`. -/
theorem bench_strict_lt_residualISIVar :
    let e : Fin 3 → ℝ := ![2, 0, 0]
    let e' : Fin 3 → ℝ := ![2, 2, 0]
    let x : Fin 3 → ℝ := ![1, 1, 1]
    IsBPSKErrorSeq e ∧ IsCompatibleBPSKTx e x ∧
      residualISIVarLowerBound 1 benchG benchF e x = 0 ∧
      residualISIVar 1 benchG benchF e = 2 / 81 ∧
      residualISIVarLowerBound 1 benchG benchF e x < residualISIVar 1 benchG benchF e ∧
      IsBPSKErrorSeq e' ∧ IsCompatibleBPSKTx e' x ∧
      0 < residualISIVarLowerBound 1 benchG benchF0 e' x ∧
      residualISIVarLowerBound 1 benchG benchF0 e' x < residualISIVar 1 benchG benchF0 e' := by
  classical
  dsimp only
  have he : IsBPSKErrorSeq (![2, 0, 0] : Fin 3 → ℝ) := by
    rw [isBPSKErrorSeq_iff]
    intro i; fin_cases i <;> simp
  have hx : IsCompatibleBPSKTx (![2, 0, 0] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    simp only [isCompatibleBPSKTx_iff, isBPSKSeq_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp; norm_num⟩
  have he' : IsBPSKErrorSeq (![2, 2, 0] : Fin 3 → ℝ) := by
    rw [isBPSKErrorSeq_iff]
    intro i; fin_cases i <;> simp
  have hx' : IsCompatibleBPSKTx (![2, 2, 0] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    simp only [isCompatibleBPSKTx_iff, isBPSKSeq_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp <;> norm_num⟩
  have hLB : residualISIVarLowerBound 1 benchG benchF ![2, 0, 0] ![1, 1, 1] = 0 := by
    rw [residualISIVarLowerBound_eq_dist_sub_sq one_ne_zero benchG benchF hx]
    simp [normEuclidDistSq_apply, operativeEuclidDistSq_apply, dotProduct, mulVec,
      Fin.sum_univ_three, benchG, benchF, benchTapProfile]
  have hVar : residualISIVar 1 benchG benchF ![2, 0, 0] = 2 / 81 := by
    rw [residualISIVar_eq_lowerBound_add_compl_sum_sq zero_lt_one benchG benchF he hx, hLB,
      zero_add]
    have hsupp : (errorSupport (![2, 0, 0] : Fin 3 → ℝ))ᶜ = {1, 2} := by
      ext j
      fin_cases j <;> simp [mem_errorSupport_iff]
    rw [hsupp]
    simp [mulVec, dotProduct, Fin.sum_univ_three, benchG, benchF, benchTapProfile]
    norm_num
  have hLB' : residualISIVarLowerBound 1 benchG benchF0 ![2, 2, 0] ![1, 1, 1] = 8 / 9 := by
    rw [residualISIVarLowerBound_eq_dist_sub_sq one_ne_zero benchG benchF0 hx']
    simp [normEuclidDistSq_apply, operativeEuclidDistSq_apply, dotProduct, mulVec,
      Fin.sum_univ_three, benchG, benchF0, benchTapProfile]
    norm_num
  have hVar' : residualISIVar 1 benchG benchF0 ![2, 2, 0] = 104 / 81 := by
    rw [residualISIVar_eq_lowerBound_add_compl_sum_sq zero_lt_one benchG benchF0 he' hx', hLB']
    have hsupp' : (errorSupport (![2, 2, 0] : Fin 3 → ℝ))ᶜ = {2} := by
      ext j
      fin_cases j <;> simp [mem_errorSupport_iff]
    rw [hsupp']
    simp [mulVec, dotProduct, Fin.sum_univ_three, benchG, benchF0, benchTapProfile]
    norm_num
  refine ⟨he, hx, hLB, hVar, by linarith, he', hx', by linarith, by linarith⟩

/-- Non-vacuous distance-invariance witness on `N = 3`:
1. Distinct-support error sequences `e₁ = ![2, 2, 0]` and `e₂ = ![0, 2, 2]` (`e₁ ≠ e₂`,
   `errorSupport e₁ ≠ errorSupport e₂`) share `(d², d²_{ope})` on both `(benchG, benchF)` and
   `(benchG, benchF0)`, yielding equal positive lower bounds `8 / 9` on `(benchG, benchF0)`.
2. Distinct single-error sequences `u₁ = ![2, 0, 0]` and `u₂ = ![0, 2, 0]` share `(d², d²_{ope})`
   on `(benchG, benchF)` and thus share `σ²_{R_L} = 0`, whereas their true conditional residual ISI
   variances differ (`2 / 81 ≠ 0`), showing that distance-spectrum grouping fails for `σ²_R` itself
   and genuinely requires `σ²_{R_L}`. -/
theorem bench_dist_invariance_and_residualISIVar_separation :
    let e₁ : Fin 3 → ℝ := ![2, 2, 0]
    let e₂ : Fin 3 → ℝ := ![0, 2, 2]
    let u₁ : Fin 3 → ℝ := ![2, 0, 0]
    let u₂ : Fin 3 → ℝ := ![0, 2, 0]
    let x : Fin 3 → ℝ := ![1, 1, 1]
    e₁ ≠ e₂ ∧ errorSupport e₁ ≠ errorSupport e₂ ∧
      IsCompatibleBPSKTx e₁ x ∧ IsCompatibleBPSKTx e₂ x ∧
      normEuclidDistSq 1 benchG e₁ = normEuclidDistSq 1 benchG e₂ ∧
      operativeEuclidDistSq 1 benchF e₁ = operativeEuclidDistSq 1 benchF e₂ ∧
      operativeEuclidDistSq 1 benchF0 e₁ = operativeEuclidDistSq 1 benchF0 e₂ ∧
      residualISIVarLowerBound 1 benchG benchF e₁ x =
        residualISIVarLowerBound 1 benchG benchF e₂ x ∧
      residualISIVarLowerBound 1 benchG benchF0 e₁ x =
        residualISIVarLowerBound 1 benchG benchF0 e₂ x ∧
      0 < residualISIVarLowerBound 1 benchG benchF0 e₁ x ∧
      u₁ ≠ u₂ ∧ normEuclidDistSq 1 benchG u₁ = normEuclidDistSq 1 benchG u₂ ∧
      operativeEuclidDistSq 1 benchF u₁ = operativeEuclidDistSq 1 benchF u₂ ∧
      residualISIVar 1 benchG benchF u₁ ≠ residualISIVar 1 benchG benchF u₂ := by
  classical
  dsimp only
  have he12 : (![2, 2, 0] : Fin 3 → ℝ) ≠ ![0, 2, 2] := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have hsupp12 : errorSupport (![2, 2, 0] : Fin 3 → ℝ) ≠
      errorSupport (![0, 2, 2] : Fin 3 → ℝ) := by
    intro h
    have hmem : (0 : Fin 3) ∈ errorSupport (![2, 2, 0] : Fin 3 → ℝ) := by
      simp [mem_errorSupport_iff]
    rw [h, mem_errorSupport_iff] at hmem
    simp at hmem
  have hx1 : IsCompatibleBPSKTx (![2, 2, 0] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    simp only [isCompatibleBPSKTx_iff, isBPSKSeq_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp <;> norm_num⟩
  have hx2 : IsCompatibleBPSKTx (![0, 2, 2] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    simp only [isCompatibleBPSKTx_iff, isBPSKSeq_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp <;> norm_num⟩
  have hd12 : normEuclidDistSq 1 benchG ![2, 2, 0] = normEuclidDistSq 1 benchG ![0, 2, 2] := by
    simp [normEuclidDistSq_apply, dotProduct, mulVec, Fin.sum_univ_three, benchG,
      benchTapProfile]
  have hdF12 : operativeEuclidDistSq 1 benchF ![2, 2, 0] =
      operativeEuclidDistSq 1 benchF ![0, 2, 2] := by
    simp [operativeEuclidDistSq_apply, dotProduct, mulVec, Fin.sum_univ_three, benchF,
      benchTapProfile]
  have hdF012 : operativeEuclidDistSq 1 benchF0 ![2, 2, 0] =
      operativeEuclidDistSq 1 benchF0 ![0, 2, 2] := by
    simp [operativeEuclidDistSq_apply, dotProduct, mulVec, Fin.sum_univ_three, benchF0,
      benchTapProfile]
  have hLB_F := residualISIVarLowerBound_eq_of_dist_eq one_ne_zero benchG benchF hx1 hx2 hd12 hdF12
  have hLB_F0 :=
    residualISIVarLowerBound_eq_of_dist_eq one_ne_zero benchG benchF0 hx1 hx2 hd12 hdF012
  have hLB_pos : 0 < residualISIVarLowerBound 1 benchG benchF0 ![2, 2, 0] ![1, 1, 1] :=
    bench_strict_lt_residualISIVar.2.2.2.2.2.2.2.1
  have hu12 : (![2, 0, 0] : Fin 3 → ℝ) ≠ ![0, 2, 0] := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have hdu : normEuclidDistSq 1 benchG ![2, 0, 0] = normEuclidDistSq 1 benchG ![0, 2, 0] := by
    simp [normEuclidDistSq_apply, dotProduct, mulVec, Fin.sum_univ_three, benchG,
      benchTapProfile]
  have hdFu : operativeEuclidDistSq 1 benchF ![2, 0, 0] =
      operativeEuclidDistSq 1 benchF ![0, 2, 0] := by
    simp [operativeEuclidDistSq_apply, dotProduct, mulVec, Fin.sum_univ_three, benchF,
      benchTapProfile]
  have hu2_err : IsBPSKErrorSeq (![0, 2, 0] : Fin 3 → ℝ) := by
    rw [isBPSKErrorSeq_iff]
    intro i; fin_cases i <;> simp
  have hu2_tx : IsCompatibleBPSKTx (![0, 2, 0] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    simp only [isCompatibleBPSKTx_iff, isBPSKSeq_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp; norm_num⟩
  have hVar_u1 : residualISIVar 1 benchG benchF ![2, 0, 0] = 2 / 81 :=
    bench_strict_lt_residualISIVar.2.2.2.1
  have hVar_u2 : residualISIVar 1 benchG benchF ![0, 2, 0] = 0 := by
    have hLB_u2 : residualISIVarLowerBound 1 benchG benchF ![0, 2, 0] ![1, 1, 1] = 0 := by
      rw [residualISIVarLowerBound_eq_dist_sub_sq one_ne_zero benchG benchF hu2_tx, ← hdu, ← hdFu]
      simp [normEuclidDistSq_apply, operativeEuclidDistSq_apply, dotProduct, mulVec,
        Fin.sum_univ_three, benchG, benchF, benchTapProfile]
    have heq := (residualISIVarLowerBound_eq_residualISIVar_iff zero_lt_one benchG benchF
      hu2_err hu2_tx).mpr ?_
    · linarith
    · intro j _
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three, benchG, benchF,
        benchTapProfile]
  refine ⟨he12, hsupp12, hx1, hx2, hd12, hdF12, hdF012, hLB_F, hLB_F0, hLB_pos, hu12, hdu, hdFu,
    ?_⟩
  rw [hVar_u1, hVar_u2]
  norm_num

end Papers.arxiv_2012_08084
