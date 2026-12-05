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
import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Ungerboeck Pairwise Error Probability and FTN ML Bit-Error-Rate Union Bounds

This module formalizes the Ungerboeck maximum-likelihood (ML) pairwise error probability under
colored Gaussian noise and the finite-length uncoded and convolutionally encoded bit-error-rate
(BER) union bounds for Faster-than-Nyquist (FTN) BPSK signaling under standard Lean axioms.

## Main results

* `Papers.arxiv_2012_08084.ungerboeckMetric_add_sub`,
  `Papers.arxiv_2012_08084.ungerboeckMetric_sub_sub`,
  `Papers.arxiv_2012_08084.ungerboeckMetric_gt_iff_dotProduct_gt`: algebraic expansion of
  the Ungerboeck ML metric difference and characterization of the pairwise ML error event.
* `Papers.arxiv_2012_08084.normEuclidDistSq_neg`,
  `Papers.arxiv_2012_08084.operativeEuclidDistSq_neg`,
  `Papers.arxiv_2012_08084.normEuclidDistSq_smul_one_of_isBPSKErrorSeq`: sign invariance of
  normalized and operative Euclidean distances and reduction to `2 w(e)` on orthogonal channels.
* `Papers.arxiv_2012_08084.mlPairwiseErrorProb_eq_gaussianQ`,
  `Papers.arxiv_2012_08084.mlPairwiseErrorProb_eq_gaussianQ_of_posDef`,
  `Papers.arxiv_2012_08084.mlPairwiseErrorProb_sub_eq_gaussianQ_of_posDef`: exact pairwise ML
  error probability `P_e = Q(√(d²(e) E_b / N_0))` under colored Gaussian noise
  `η ~ N(0, (N_0 / 2) G)`.
* `Papers.arxiv_2012_08084.card_bpskErrorSeqFinset`,
  `Papers.arxiv_2012_08084.card_bpskErrorSeqOfWeight`,
  `Papers.arxiv_2012_08084.card_compatibleBPSKTxFinset`: exact `3^N` error count,
  `binom(N, w) 2^w` weight-`w` BPSK error enumeration, and `2^(N - w)` compatible tx count.
* `Papers.arxiv_2012_08084.IsMLDecoder`, `Papers.arxiv_2012_08084.mlArgmaxDecoder`,
  `Papers.arxiv_2012_08084.exists_isMLDecoder`, `Papers.arxiv_2012_08084.uncodedMLBER`,
  `Papers.arxiv_2012_08084.uncodedMLUnionBound`,
  `Papers.arxiv_2012_08084.uncodedMLBER_le_unionBound`,
  `Papers.arxiv_2012_08084.uncodedMLBER_eq_unionBound_of_N_eq_one`,
  `Papers.arxiv_2012_08084.uncodedMLBER_lt_unionBound`: uncoded FTN ML BER union bound for
  `N ≥ 1`, exact equality counterexample at `N = 1`, and strict inequality `<` for `N ≥ 2`.
* `Papers.arxiv_2012_08084.codedSingleEventBER`,
  `Papers.arxiv_2012_08084.codedSingleEventUnionBound`,
  `Papers.arxiv_2012_08084.codedSingleEventUnionEventBER`,
  `Papers.arxiv_2012_08084.codedSingleEventUnionEventBER_le_codedSingleEventBER`,
  `Papers.arxiv_2012_08084.codedSingleEventBER_le_unionBound`,
  `Papers.arxiv_2012_08084.interleavedQAvg_eq_awgn_of_smul_one`: convolutionally encoded FTN
  single-error-event uniform-interleaver BER upper bound and orthogonal AWGN reduction.
* `Papers.arxiv_2012_08084.sampleFTNChannel2_posDef`,
  `Papers.arxiv_2012_08084.uncodedMLBER_sampleFTNChannel2_lt_unionBound`,
  `Papers.arxiv_2012_08084.codedSingleEventBER_sampleFTNChannel2_le_unionBound`: concrete
  `N = 2` positive-definite FTN Toeplitz non-vacuity witnesses.

## Source correspondence

* `arXiv:2012.08084v1`, Section IV, Definitions 1–3 and Lemma 1 (`DLSPA_SingleColumn.tex:745-764`).
* `arXiv:2012.08084v1`, Section IV-A, Equation (13) (`\label{Pb_FLFull_UB}`,
  `DLSPA_SingleColumn.tex:801-820`).
* `arXiv:2012.08084v1`, Section IV-A, Equation (15) (`\label{Pb_FLFullCoded_FTN}`,
  `DLSPA_SingleColumn.tex:838-865`).

## Formalization Notes

See `README.md#formalization-notes` for the `N = 1` equality boundary in Eq. 13 and
sign-convention reconciliation between `e = x - x'` and `x' = x + e`.
-/

public section

namespace Papers.arxiv_2012_08084

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace NNReal

/-! ### Ungerboeck Metric Difference and Euclidean Distance Identities -/

/-- Algebraic expansion of the Ungerboeck metric difference between `x + e` and `x` at received
vector `y = G x + η` for any symmetric detector matrix `M`. -/
theorem ungerboeckMetric_add_sub {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (G : Matrix (Fin N) (Fin N) ℝ) (x η e : Fin N → ℝ) :
    ungerboeckMetric M (G.mulVec x + η) (x + e) - ungerboeckMetric M (G.mulVec x + η) x =
      e ⬝ᵥ η + e ⬝ᵥ (G - M).mulVec x - (e ⬝ᵥ M.mulVec e) / 2 := by
  have hsym : x ⬝ᵥ M.mulVec e = e ⬝ᵥ M.mulVec x := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]
  simp only [ungerboeckMetric_apply, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
    Matrix.sub_mulVec, dotProduct_sub, hsym]
  ring

/-- Algebraic expansion of the Ungerboeck metric difference between `x - e` and `x` at received
vector `y = G x + η` for any symmetric detector matrix `M`. -/
theorem ungerboeckMetric_sub_sub {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (G : Matrix (Fin N) (Fin N) ℝ) (x η e : Fin N → ℝ) :
    ungerboeckMetric M (G.mulVec x + η) (x - e) - ungerboeckMetric M (G.mulVec x + η) x =
      -(e ⬝ᵥ η) - e ⬝ᵥ (G - M).mulVec x - (e ⬝ᵥ M.mulVec e) / 2 := by
  have h := ungerboeckMetric_add_sub hM G x η (-e)
  simp only [sub_eq_add_neg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg] at h ⊢
  linarith

/-- For a symmetric channel matrix `G` and `Eb > 0`, the full-tap Ungerboeck ML metric at `x + e`
exceeds that at `x` if and only if `e ⬝ᵥ η > Eb * normEuclidDistSq Eb G e`. -/
theorem ungerboeckMetric_gt_iff_dotProduct_gt {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {Eb : ℝ} (hEb : 0 < Eb) (x η e : Fin N → ℝ) :
    ungerboeckMetric G (G.mulVec x + η) (x + e) > ungerboeckMetric G (G.mulVec x + η) x ↔
      e ⬝ᵥ η > Eb * normEuclidDistSq Eb G e := by
  have hdiff := ungerboeckMetric_add_sub hG G x η e
  simp only [sub_self, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hdiff
  have hd : Eb * normEuclidDistSq Eb G e = (e ⬝ᵥ G.mulVec e) / 2 := by
    rw [normEuclidDistSq_apply]
    field_simp [hEb.ne']
  rw [gt_iff_lt, ← sub_pos, hdiff, hd, sub_pos, gt_iff_lt]

/-- Sign invariance `d²(-e) = d²(e)` of the normalized squared Euclidean distance. -/
theorem normEuclidDistSq_neg {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    normEuclidDistSq Eb G (-e) = normEuclidDistSq Eb G e := by
  simp [normEuclidDistSq_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

/-- Sign invariance `d²_ope(-e) = d²_ope(e)` of the operative squared Euclidean distance. -/
theorem operativeEuclidDistSq_neg {N : ℕ} (Eb : ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    operativeEuclidDistSq Eb F (-e) = operativeEuclidDistSq Eb F e := by
  simp [operativeEuclidDistSq_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

private theorem sq_eq_four_of_isBPSKErrorSeq_of_ne_zero {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) {i : Fin N} (hi : e i ≠ 0) :
    e i ^ 2 = 4 := by
  rw [isBPSKErrorSeq_iff] at he
  rcases he i with h | h | h
  · exact absurd h hi
  · rw [h]; norm_num
  · rw [h]; norm_num

private theorem dotProduct_self_eq_four_mul_weight {N : ℕ} {e : Fin N → ℝ}
    (he : IsBPSKErrorSeq e) :
    e ⬝ᵥ e = 4 * (hammingErrorWeight e : ℝ) := by
  rw [← card_errorSupport_eq_hammingErrorWeight]
  simp only [dotProduct]
  have hsplit : (∑ i : Fin N, e i * e i) = ∑ i ∈ errorSupport e, e i * e i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [mem_errorSupport_iff, not_not] at hi
    simp [hi]
  rw [hsplit]
  have hfour : ∀ i ∈ errorSupport e, e i * e i = (4 : ℝ) := by
    intro i hi
    rw [mem_errorSupport_iff] at hi
    have hsq := sq_eq_four_of_isBPSKErrorSeq_of_ne_zero he hi
    linarith [sq (e i)]
  rw [Finset.sum_congr rfl hfour, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- On an orthogonal ISI-free AWGN channel `G = Eb • 1` (`Eb ≠ 0`), every BPSK error sequence `e`
has normalized squared Euclidean distance `d²(e) = 2 w(e)`. -/
theorem normEuclidDistSq_smul_one_of_isBPSKErrorSeq {N : ℕ} {Eb : ℝ} (hEb : Eb ≠ 0)
    {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    normEuclidDistSq Eb (Eb • (1 : Matrix (Fin N) (Fin N) ℝ)) e =
      2 * (hammingErrorWeight e : ℝ) := by
  rw [normEuclidDistSq_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_self_eq_four_mul_weight he]
  field_simp [hEb]
  ring

/-! ### Lemma 1: Exact Pairwise ML Error Probability Under Colored Gaussian Noise -/

private theorem isSymm_of_posSemidef {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) : G.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, hG.isHermitian.eq]

private theorem inner_toLp_eq_dotProduct {N : ℕ} (e : Fin N → ℝ)
    (η : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 e) η = e ⬝ᵥ η.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem continuous_dotProduct_ofLp {N : ℕ} (e : Fin N → ℝ) :
    Continuous (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) := by
  have hfn : (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) =
      fun η ↦ inner ℝ (WithLp.toLp 2 e) η := by
    funext η
    exact (inner_toLp_eq_dotProduct e η).symm
  rw [hfn]
  exact continuous_const.inner continuous_id

private theorem map_dotProduct_multivariateGaussian {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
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

/-- For a symmetric channel matrix `G` and `Eb > 0`, the non-strict Ungerboeck metric comparison
`B_G(x + e) ≥ B_G(x)` holds iff `e ⬝ᵥ η ≥ Eb * normEuclidDistSq Eb G e`. -/
private theorem ungerboeckMetric_ge_iff_dotProduct_ge {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {Eb : ℝ} (hEb : 0 < Eb) (x η e : Fin N → ℝ) :
    ungerboeckMetric G (G.mulVec x + η) (x + e) ≥ ungerboeckMetric G (G.mulVec x + η) x ↔
      e ⬝ᵥ η ≥ Eb * normEuclidDistSq Eb G e := by
  have hdiff := ungerboeckMetric_add_sub hG G x η e
  simp only [sub_self, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hdiff
  have hd : Eb * normEuclidDistSq Eb G e = (e ⬝ᵥ G.mulVec e) / 2 := by
    rw [normEuclidDistSq_apply]
    field_simp [hEb.ne']
  rw [ge_iff_le, ← sub_nonneg, hdiff, hd, sub_nonneg, ge_iff_le]

private theorem measureReal_Ici_eq_measureReal_Ioi_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (c : ℝ) :
    (gaussianReal m v).real (Set.Ici c) = (gaussianReal m v).real (Set.Ioi c) := by
  have hsing : (gaussianReal m v).real ({c} : Set ℝ) = 0 := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one m hv (l := c) (r := c)
      (s := {c}) le_rfl (by simp) (by simp), sub_self]
  have hsdiff : Set.Ici c \ {c} = Set.Ioi c := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle (Ne.symm hne)
    · intro hlt
      exact ⟨hlt.le, hlt.ne'⟩
  have h := measureReal_sdiff (μ := gaussianReal m v)
    (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)) (MeasurableSet.singleton c)
  rw [hsdiff, hsing, sub_zero] at h
  exact h.symm

/-- **Lemma 1** (`arXiv:2012.08084v1`, Section IV): under colored Gaussian noise
`η ~ N(0, (N_0 / 2) G)` with positive-semidefinite covariance `G`, `Eb > 0`, `N0 > 0`, and
`d²(e) > 0`, the exact pairwise Ungerboeck ML error probability is `Q(√(d²(e) E_b / N_0))`. -/
theorem mlPairwiseErrorProb_eq_gaussianQ {N : ℕ} {Eb N0 : ℝ} (hEb : 0 < Eb) (hN0 : 0 < N0)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (x : Fin N → ℝ) {e : Fin N → ℝ}
    (hd : 0 < normEuclidDistSq Eb G e) :
    mlPairwiseErrorProb G (N0 / 2) x e =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  have hGSymm : G.IsSymm := isSymm_of_posSemidef hG
  have hS : ((N0 / 2) • G).PosSemidef := hG.smul (by positivity)
  have hvar_eq : e ⬝ᵥ ((N0 / 2) • G).mulVec e = N0 * Eb * normEuclidDistSq Eb G e := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, normEuclidDistSq_apply]
    field_simp [hEb.ne']
  have hvar_pos : 0 < e ⬝ᵥ ((N0 / 2) • G).mulVec e := by
    rw [hvar_eq]
    positivity
  have hv_ne : (e ⬝ᵥ ((N0 / 2) • G).mulVec e).toNNReal ≠ 0 := by
    simp [hvar_pos]
  have hset : {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) ⁻¹'
        Set.Ioi (Eb * normEuclidDistSq Eb G e) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact ungerboeckMetric_gt_iff_dotProduct_gt hGSymm hEb x η.ofLp e
  rw [mlPairwiseErrorProb_def, hset,
    ← map_measureReal_apply (continuous_dotProduct_ofLp e).measurable measurableSet_Ioi,
    map_dotProduct_multivariateGaussian hS e,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne,
    Real.coe_toNNReal _ hvar_pos.le, hvar_eq]
  have hneg : (0 - Eb * normEuclidDistSq Eb G e) / Real.sqrt (N0 * Eb * normEuclidDistSq Eb G e) =
      -((Eb * normEuclidDistSq Eb G e) / Real.sqrt (N0 * Eb * normEuclidDistSq Eb G e)) := by
    ring
  rw [hneg, ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  have hnum_nonneg : 0 ≤ Eb * normEuclidDistSq Eb G e := mul_nonneg hEb.le hd.le
  rw [← Real.sqrt_sq hnum_nonneg, ← Real.sqrt_div (sq_nonneg _)]
  congr 1
  have hd_ne : normEuclidDistSq Eb G e ≠ 0 := hd.ne'
  field_simp [hEb.ne', hN0.ne', hd_ne]

/-- Specialization of Lemma 1 when `G` is positive definite and `e ≠ 0`. -/
theorem mlPairwiseErrorProb_eq_gaussianQ_of_posDef {N : ℕ} {Eb N0 : ℝ} (hEb : 0 < Eb)
    (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (x : Fin N → ℝ)
    {e : Fin N → ℝ} (he : e ≠ 0) :
    mlPairwiseErrorProb G (N0 / 2) x e =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  have hd : 0 < normEuclidDistSq Eb G e := by
    rw [normEuclidDistSq_apply]
    refine div_pos ?_ (by positivity)
    simpa using hG.dotProduct_mulVec_pos he
  exact mlPairwiseErrorProb_eq_gaussianQ hEb hN0 hG.posSemidef x hd

/-- Sign-reconciled version of Lemma 1 for `x' = x - e` (`DLSPA_SingleColumn.tex:740`) vs
`x' = x + e` (`DLSPA_SingleColumn.tex:762`). -/
theorem mlPairwiseErrorProb_sub_eq_gaussianQ_of_posDef {N : ℕ} {Eb N0 : ℝ} (hEb : 0 < Eb)
    (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (x : Fin N → ℝ)
    {e : Fin N → ℝ} (he : e ≠ 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)).real
      {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x - e) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  have hsub : {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x - e) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + (-e)) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} := by
    simp_rw [sub_eq_add_neg]
  rw [hsub, ← mlPairwiseErrorProb_def,
    mlPairwiseErrorProb_eq_gaussianQ_of_posDef hEb hN0 hG x (neg_ne_zero.mpr he),
    normEuclidDistSq_neg]

private theorem measureReal_ungerboeckMetric_ge_eq_gaussianQ {N : ℕ} {Eb N0 : ℝ} (hEb : 0 < Eb)
    (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (x : Fin N → ℝ)
    {e : Fin N → ℝ} (he : e ≠ 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)).real
      {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) ≥
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  have hGSymm : G.IsSymm := isSymm_of_posSemidef hG.posSemidef
  have hS : ((N0 / 2) • G).PosSemidef := hG.posSemidef.smul (by positivity)
  have hvar_pos : 0 < e ⬝ᵥ ((N0 / 2) • G).mulVec e := by
    have hg : 0 < e ⬝ᵥ G.mulVec e := by simpa using hG.dotProduct_mulVec_pos he
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    positivity
  have hv_ne : (e ⬝ᵥ ((N0 / 2) • G).mulVec e).toNNReal ≠ 0 := by simp [hvar_pos]
  have hset_ge : {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) ≥
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) ⁻¹'
        Set.Ici (Eb * normEuclidDistSq Eb G e) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    exact ungerboeckMetric_ge_iff_dotProduct_ge hGSymm hEb x η.ofLp e
  have hset_gt : {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} =
      (fun η : EuclideanSpace ℝ (Fin N) ↦ e ⬝ᵥ η.ofLp) ⁻¹'
        Set.Ioi (Eb * normEuclidDistSq Eb G e) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact ungerboeckMetric_gt_iff_dotProduct_gt hGSymm hEb x η.ofLp e
  rw [hset_ge,
    ← map_measureReal_apply (continuous_dotProduct_ofLp e).measurable measurableSet_Ici,
    map_dotProduct_multivariateGaussian hS e,
    measureReal_Ici_eq_measureReal_Ioi_gaussianReal 0 hv_ne,
    ← map_dotProduct_multivariateGaussian hS e,
    map_measureReal_apply (continuous_dotProduct_ofLp e).measurable measurableSet_Ioi,
    ← hset_gt, ← mlPairwiseErrorProb_def]
  exact mlPairwiseErrorProb_eq_gaussianQ_of_posDef hEb hN0 hG x he

/-! ### BPSK Error Weight Enumeration and Compatible Transmitted Counts -/

private def bpskErrorFromFin3 (k : Fin 3) : ℝ :=
  if k = 0 then 0 else if k = 1 then 2 else -2

private theorem bpskErrorFromFin3_injective : Function.Injective bpskErrorFromFin3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [bpskErrorFromFin3] at h ⊢ <;> norm_num at h

private theorem bpskErrorSeqMap_injective {N : ℕ} :
    Function.Injective (fun f : Fin N → Fin 3 ↦ fun i ↦ bpskErrorFromFin3 (f i)) := by
  intro f g h
  funext i
  exact bpskErrorFromFin3_injective (congr_fun h i)

/-- Finite set of all BPSK error sequences `S^N = {0, 2, -2}^N`. -/
def bpskErrorSeqFinset (N : ℕ) : Finset (Fin N → ℝ) :=
  Finset.univ.map ⟨fun (f : Fin N → Fin 3) i ↦ bpskErrorFromFin3 (f i), bpskErrorSeqMap_injective⟩

@[simp]
theorem card_bpskErrorSeqFinset (N : ℕ) : (bpskErrorSeqFinset N).card = 3 ^ N := by
  simp [bpskErrorSeqFinset]

@[simp]
theorem mem_bpskErrorSeqFinset_iff {N : ℕ} {e : Fin N → ℝ} :
    e ∈ bpskErrorSeqFinset N ↔ IsBPSKErrorSeq e := by
  simp only [bpskErrorSeqFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, isBPSKErrorSeq_iff]
  constructor
  · rintro ⟨f, rfl⟩ i
    rcases (show f i = 0 ∨ f i = 1 ∨ f i = 2 by omega) with h | h | h <;>
      simp [bpskErrorFromFin3, h]
  · intro he
    refine ⟨fun i ↦ if e i = 0 then 0 else if e i = 2 then 1 else 2, ?_⟩
    funext i
    rcases he i with h | h | h
    · simp [bpskErrorFromFin3, h]
    · simp [bpskErrorFromFin3, h]
    · have h1 : (-2 : ℝ) ≠ 0 := by norm_num
      have h2 : (-2 : ℝ) ≠ 2 := by norm_num
      simp [bpskErrorFromFin3, h, h1, h2]

/-- Finite set of BPSK error sequences `e ∈ {0, 2, -2}^N` of exact Hamming error weight `w`. -/
noncomputable def bpskErrorSeqOfWeight (N w : ℕ) : Finset (Fin N → ℝ) :=
  @Finset.filter _ (fun e ↦ hammingErrorWeight e = w) (Classical.decPred _)
    (bpskErrorSeqFinset N)

theorem bpskErrorSeqOfWeight_def (N w : ℕ) :
    bpskErrorSeqOfWeight N w =
      @Finset.filter _ (fun e ↦ hammingErrorWeight e = w) (Classical.decPred _)
        (bpskErrorSeqFinset N) := by
  rfl

@[simp]
theorem mem_bpskErrorSeqOfWeight_iff {N w : ℕ} {e : Fin N → ℝ} :
    e ∈ bpskErrorSeqOfWeight N w ↔ IsBPSKErrorSeq e ∧ hammingErrorWeight e = w := by
  rw [bpskErrorSeqOfWeight_def, @Finset.mem_filter _ _ (Classical.decPred _),
    mem_bpskErrorSeqFinset_iff]

private theorem bpskSymbol_eq_one_or_neg_one (b : Fin 2) :
    bpskSymbol b = 1 ∨ bpskSymbol b = -1 := by
  fin_cases b <;> simp

private noncomputable def bpskErrorOnSupport {N : ℕ} (S : Finset (Fin N))
    (g : ↥S → Fin 2) (i : Fin N) : ℝ :=
  if hi : i ∈ S then 2 * bpskSymbol (g ⟨i, hi⟩) else 0

private theorem bpskErrorOnSupport_injective {N : ℕ} (S : Finset (Fin N)) :
    Function.Injective (bpskErrorOnSupport S) := by
  intro g₁ g₂ h
  funext ⟨i, hi⟩
  have hval := congr_fun h i
  simp only [bpskErrorOnSupport, hi, dite_true] at hval
  have hsym : bpskSymbol (g₁ ⟨i, hi⟩) = bpskSymbol (g₂ ⟨i, hi⟩) := by linarith
  have h01 : ∀ a b : Fin 2, bpskSymbol a = bpskSymbol b → a = b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [bpskSymbol_def] at hab ⊢ <;> norm_num at hab
  exact h01 _ _ hsym

private theorem errorSupport_bpskErrorOnSupport {N : ℕ} (S : Finset (Fin N))
    (g : ↥S → Fin 2) :
    errorSupport (bpskErrorOnSupport S g) = S := by
  ext i
  rw [mem_errorSupport_iff]
  by_cases hi : i ∈ S
  · simp only [bpskErrorOnSupport, hi, dite_true, iff_true, ne_eq]
    rcases bpskSymbol_eq_one_or_neg_one (g ⟨i, hi⟩) with hg | hg <;> simp [hg]
  · simp [bpskErrorOnSupport, hi]

private theorem isBPSKErrorSeq_bpskErrorOnSupport {N : ℕ} (S : Finset (Fin N))
    (g : ↥S → Fin 2) :
    IsBPSKErrorSeq (bpskErrorOnSupport S g) := by
  rw [isBPSKErrorSeq_iff]
  intro i
  by_cases hi : i ∈ S
  · simp only [bpskErrorOnSupport, hi, dite_true]
    rcases bpskSymbol_eq_one_or_neg_one (g ⟨i, hi⟩) with hg | hg <;> simp [hg]
  · simp [bpskErrorOnSupport, hi]

/-- Exact enumeration of BPSK error sequences of length `N` and Hamming weight `w`: there are
`Nat.choose N w * 2 ^ w` such sequences (`arXiv:2012.08084v1`, Section IV-A). -/
theorem card_bpskErrorSeqOfWeight (N w : ℕ) :
    (bpskErrorSeqOfWeight N w).card = Nat.choose N w * 2 ^ w := by
  classical
  let block : Finset (Fin N) → Finset (Fin N → ℝ) := fun S ↦
    (Finset.univ : Finset (↥S → Fin 2)).map
      ⟨bpskErrorOnSupport S, bpskErrorOnSupport_injective S⟩
  have hpart : bpskErrorSeqOfWeight N w =
      ((Finset.univ : Finset (Fin N)).powersetCard w).biUnion block := by
    ext e
    rw [mem_bpskErrorSeqOfWeight_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hw⟩
      rw [isBPSKErrorSeq_iff] at he
      refine ⟨errorSupport e, ?_, ?_⟩
      · rw [Finset.mem_powersetCard, card_errorSupport_eq_hammingErrorWeight]
        exact ⟨Finset.subset_univ _, hw⟩
      · simp only [block, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and]
        refine ⟨fun ⟨i, _⟩ ↦ if e i = 2 then 0 else 1, ?_⟩
        funext i
        by_cases hi : i ∈ errorSupport e
        · have hne : e i ≠ 0 := mem_errorSupport_iff.mp hi
          rcases he i with h | h | h
          · exact absurd h hne
          · simp [bpskErrorOnSupport, hi, h]
          · have hne2 : (-2 : ℝ) ≠ 2 := by norm_num
            simp [bpskErrorOnSupport, hi, h, hne2]
        · have hz : e i = 0 := by simpa [mem_errorSupport_iff] using hi
          simp [bpskErrorOnSupport, hi, hz]
    · rintro ⟨S, hS, he⟩
      rw [Finset.mem_powersetCard] at hS
      simp only [block, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at he
      rcases he with ⟨g, rfl⟩
      refine ⟨isBPSKErrorSeq_bpskErrorOnSupport S g, ?_⟩
      rw [← card_errorSupport_eq_hammingErrorWeight, errorSupport_bpskErrorOnSupport, hS.2]
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin N)).powersetCard w) : Set (Finset (Fin N))) block := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [block, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at he₁ he₂
    rcases he₁ with ⟨g₁, rfl⟩
    rcases he₂ with ⟨g₂, hg₂⟩
    apply hne
    calc
      S₁ = errorSupport (bpskErrorOnSupport S₁ g₁) := (errorSupport_bpskErrorOnSupport S₁ g₁).symm
      _ = errorSupport (bpskErrorOnSupport S₂ g₂) := by rw [hg₂]
      _ = S₂ := errorSupport_bpskErrorOnSupport S₂ g₂
  rw [hpart, Finset.card_biUnion hdisj]
  have hblock : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard w, (block S).card = 2 ^ w := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    simp [block, hS.2]
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact count of BPSK transmitted sequences `x ∈ {1, -1}^N` compatible with a BPSK error
sequence `e` of weight `w`: `2 ^ (N - w(e))` (`arXiv:2012.08084v1`, Section IV-A). -/
theorem card_compatibleBPSKTxFinset {N : ℕ} {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    (compatibleBPSKTxFinset e).card = 2 ^ (N - hammingErrorWeight e) := by
  classical
  rw [isBPSKErrorSeq_iff] at he
  let S : Finset (Fin N) := (errorSupport e)ᶜ
  have hS : S.card = N - hammingErrorWeight e := by
    simp [S, Finset.card_compl, Fintype.card_fin, card_errorSupport_eq_hammingErrorWeight]
  let f : (↥S → Fin 2) → (Fin N → ℝ) := fun g i ↦
    if hi : i ∈ S then bpskSymbol (g ⟨i, hi⟩) else e i / 2
  have hcard : (compatibleBPSKTxFinset e).card = (Finset.univ : Finset (↥S → Fin 2)).card := by
    symm
    refine Finset.card_bij (fun g _ ↦ f g) ?_ ?_ ?_
    · intro g _
      rw [mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff, isBPSKSeq_iff, isBPSKSeq_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ S
        · simp only [f, hi, dite_true]
          exact bpskSymbol_eq_one_or_neg_one (g ⟨i, hi⟩)
        · have hsupp : i ∈ errorSupport e := by simpa [S] using hi
          have hne : e i ≠ 0 := mem_errorSupport_iff.mp hsupp
          rcases he i with h | h | h
          · exact absurd h hne
          · left; simp [f, hi, h]
          · right; simp [f, hi, h]
      · by_cases hi : i ∈ S
        · have hez : e i = 0 := by simpa [S, mem_errorSupport_iff] using hi
          simp only [f, Pi.sub_apply, hi, dite_true, hez, sub_zero]
          exact bpskSymbol_eq_one_or_neg_one (g ⟨i, hi⟩)
        · have hsupp : i ∈ errorSupport e := by simpa [S] using hi
          have hne : e i ≠ 0 := mem_errorSupport_iff.mp hsupp
          rcases he i with h | h | h
          · exact absurd h hne
          · right; simp [f, hi, h]; norm_num
          · left; simp [f, hi, h]; norm_num
    · intro g₁ _ g₂ _ h
      funext ⟨i, hi⟩
      have hval := congr_fun h i
      simp only [f, hi, dite_true] at hval
      have h01 : ∀ a b : Fin 2, bpskSymbol a = bpskSymbol b → a = b := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [bpskSymbol_def] at hab ⊢ <;> norm_num at hab
      exact h01 _ _ hval
    · intro x hx
      rw [mem_compatibleBPSKTxFinset_iff] at hx
      have hx1 : ∀ i, x i = 1 ∨ x i = -1 := isBPSKSeq_iff.mp (isCompatibleBPSKTx_iff.mp hx).1
      refine ⟨fun ⟨i, _⟩ ↦ if x i = 1 then 0 else 1, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp only [f, hi, dite_true]
        rcases hx1 i with h | h
        · simp [h]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [h, hne]
      · have hsupp : i ∈ errorSupport e := by simpa [S] using hi
        have hne : e i ≠ 0 := mem_errorSupport_iff.mp hsupp
        simp only [f, hi, dite_false]
        exact (compatibleBPSKTx_coord_eq_half hx hne).symm
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hS]

/-! ### Uncoded FTN ML Bit-Error-Rate Union Bound (Equation 13) -/

/-- Predicate characterizing a measurable maximum-likelihood (ML) BPSK sequence detector for
channel matrix `G` using the Ungerboeck detection metric `B_G`. -/
def IsMLDecoder {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (dec : (Fin N → ℝ) → Fin N → ℝ) : Prop :=
  Measurable dec ∧
    ∀ y : Fin N → ℝ, dec y ∈ bpskSeqFinset N ∧
      ∀ x' ∈ bpskSeqFinset N, ungerboeckMetric G y x' ≤ ungerboeckMetric G y (dec y)

theorem isMLDecoder_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (dec : (Fin N → ℝ) → Fin N → ℝ) :
    IsMLDecoder G dec = (Measurable dec ∧
      ∀ y : Fin N → ℝ, dec y ∈ bpskSeqFinset N ∧
        ∀ x' ∈ bpskSeqFinset N, ungerboeckMetric G y x' ≤ ungerboeckMetric G y (dec y)) := by
  rfl

@[simp]
theorem isMLDecoder_iff {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    {dec : (Fin N → ℝ) → Fin N → ℝ} :
    IsMLDecoder G dec ↔ Measurable dec ∧
      ∀ y : Fin N → ℝ, dec y ∈ bpskSeqFinset N ∧
        ∀ x' ∈ bpskSeqFinset N, ungerboeckMetric G y x' ≤ ungerboeckMetric G y (dec y) := by
  rfl

private theorem measurable_ungerboeckMetric_comp {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {f : (Fin N → ℝ) → Fin N → ℝ} (hf : Measurable f) :
    Measurable (fun y ↦ ungerboeckMetric G y (f y)) := by
  simp only [ungerboeckMetric_apply, dotProduct, mulVec]
  refine Measurable.sub (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul (measurable_pi_apply i))
    ((Finset.measurable_sum Finset.univ fun i _ ↦ ((measurable_pi_apply i).comp hf).mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hf))).div_const 2)

private noncomputable def mlSelectAux {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : List (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ
  | [], _ => x
  | x' :: xs, y =>
      let best := mlSelectAux G x' xs y
      if ungerboeckMetric G y best < ungerboeckMetric G y x then x else best

private theorem measurable_mlSelectAux {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (xs : List (Fin N → ℝ)) (x : Fin N → ℝ) :
    Measurable (mlSelectAux G x xs) := by
  induction xs generalizing x with
  | nil => exact measurable_const
  | cons x' xs ih =>
      exact Measurable.ite (measurableSet_lt (measurable_ungerboeckMetric_comp G (ih x'))
        (measurable_ungerboeckMetric_comp G measurable_const)) measurable_const (ih x')

private theorem mlSelectAux_mem {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (xs : List (Fin N → ℝ)) (x : Fin N → ℝ)
    (hx : x ∈ bpskSeqFinset N) (hxs : ∀ z ∈ xs, z ∈ bpskSeqFinset N) (y : Fin N → ℝ) :
    mlSelectAux G x xs y ∈ bpskSeqFinset N := by
  induction xs generalizing x with
  | nil => exact hx
  | cons x' xs ih =>
      dsimp only [mlSelectAux]
      split_ifs
      · exact hx
      · exact ih x' (hxs x' (by simp)) (fun z hz ↦ hxs z (by simp [hz]))

private theorem le_ungerboeckMetric_mlSelectAux {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (xs : List (Fin N → ℝ)) (x : Fin N → ℝ) (y : Fin N → ℝ) :
    ∀ z ∈ x :: xs, ungerboeckMetric G y z ≤ ungerboeckMetric G y (mlSelectAux G x xs y) := by
  induction xs generalizing x with
  | nil => intro z hz; simp only [List.mem_singleton] at hz; subst hz; rfl
  | cons x' xs ih =>
      intro z hz
      dsimp only [mlSelectAux]
      have ih_max := ih x'
      split_ifs with hlt
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact (ih_max z hz').trans hlt.le
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact not_lt.mp hlt
        · exact ih_max z hz'

/-- Deterministic measurable maximum-likelihood (ML) BPSK decoder breaking ties via the finite
list order of `bpskSeqFinset N`. -/
noncomputable def mlArgmaxDecoder {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) → Fin N → ℝ :=
  match (bpskSeqFinset N).toList with
  | [] => fun _ _ ↦ 1
  | x :: xs => mlSelectAux G x xs

/-- For every block length `N` and channel matrix `G`, `mlArgmaxDecoder G` is a valid measurable
ML BPSK sequence detector. -/
theorem isMLDecoder_mlArgmaxDecoder {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    IsMLDecoder G (mlArgmaxDecoder G) := by
  have hne : (bpskSeqFinset N).toList ≠ [] := fun hnil ↦ by
    have hcard : (bpskSeqFinset N).card = 0 := by
      rw [← Finset.length_toList, hnil, List.length_nil]
    rw [card_bpskSeqFinset] at hcard
    exact pow_ne_zero N (by norm_num) hcard
  cases hlist : (bpskSeqFinset N).toList with
  | nil => exact absurd hlist hne
  | cons x xs =>
      have hmem_list : ∀ z ∈ x :: xs, z ∈ bpskSeqFinset N := fun z hz ↦
        Finset.mem_toList.mp (hlist ▸ hz)
      rw [show mlArgmaxDecoder G = mlSelectAux G x xs by simp [mlArgmaxDecoder, hlist],
        isMLDecoder_iff]
      refine ⟨measurable_mlSelectAux G xs x, fun y ↦ ⟨?_, fun x' hx' ↦ ?_⟩⟩
      · exact mlSelectAux_mem G xs x (hmem_list x (by simp))
          (fun z hz ↦ hmem_list z (by simp [hz])) y
      · exact le_ungerboeckMetric_mlSelectAux G xs x y x' (hlist ▸ Finset.mem_toList.mpr hx')

/-- Existence of a measurable maximum-likelihood (ML) BPSK detector for any `N` and `G`. -/
theorem exists_isMLDecoder {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    ∃ dec : (Fin N → ℝ) → Fin N → ℝ, IsMLDecoder G dec :=
  ⟨mlArgmaxDecoder G, isMLDecoder_mlArgmaxDecoder G⟩

/-- Exact bit error rate (BER) `P_b` of an uncoded BPSK FTN system with block length `N`, channel
matrix `G`, colored Gaussian noise `η ~ N(0, σ² G)` (`σ² = N_0 / 2`), and detector `dec`. -/
noncomputable def uncodedMLBER (N : ℕ) (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (dec : (Fin N → ℝ) → Fin N → ℝ) : ℝ :=
  (2 ^ N : ℝ)⁻¹ * ∑ x ∈ bpskSeqFinset N,
    ∫ η : EuclideanSpace ℝ (Fin N),
      (hammingErrorWeight (x - dec (G.mulVec x + η.ofLp)) : ℝ) / (N : ℝ)
        ∂multivariateGaussian 0 (σSq • G)

theorem uncodedMLBER_def (N : ℕ) (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (dec : (Fin N → ℝ) → Fin N → ℝ) :
    uncodedMLBER N G σSq dec = (2 ^ N : ℝ)⁻¹ * ∑ x ∈ bpskSeqFinset N,
      ∫ η : EuclideanSpace ℝ (Fin N),
        (hammingErrorWeight (x - dec (G.mulVec x + η.ofLp)) : ℝ) / (N : ℝ)
          ∂multivariateGaussian 0 (σSq • G) := by
  rfl

/-- Uncoded FTN ML bit-error-rate union bound (`arXiv:2012.08084v1`, Section IV-A, Eq. 13). -/
noncomputable def uncodedMLUnionBound (N : ℕ) (Eb N0 : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc 1 N, ∑ e ∈ bpskErrorSeqOfWeight N w,
    ((w : ℝ) / (2 ^ w * (N : ℝ))) *
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0))

theorem uncodedMLUnionBound_def (N : ℕ) (Eb N0 : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) :
    uncodedMLUnionBound N Eb N0 G =
      ∑ w ∈ Finset.Icc 1 N, ∑ e ∈ bpskErrorSeqOfWeight N w,
        ((w : ℝ) / (2 ^ w * (N : ℝ))) *
          ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)) := by
  rfl

private theorem hammingErrorWeight_zero {N : ℕ} :
    hammingErrorWeight (0 : Fin N → ℝ) = 0 := by
  rw [← card_errorSupport_eq_hammingErrorWeight, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro j hj; exact (mem_errorSupport_iff.mp hj) rfl

private theorem hammingErrorWeight_pos_of_ne {N : ℕ} {x x' : Fin N → ℝ} (hne : x' ≠ x) :
    0 < hammingErrorWeight (x - x') := by
  rw [← card_errorSupport_eq_hammingErrorWeight, Finset.card_pos]
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hne (funext fun i ↦ by_contra fun hi ↦
    Finset.notMem_empty i (hempty ▸ mem_errorSupport_iff.mpr (sub_ne_zero.mpr (Ne.symm hi))))

private theorem hammingErrorWeight_le {N : ℕ} (e : Fin N → ℝ) : hammingErrorWeight e ≤ N := by
  rw [← card_errorSupport_eq_hammingErrorWeight]
  simpa using Finset.card_le_univ (errorSupport e)

private theorem measurableSet_dec_eq {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {dec : (Fin N → ℝ) → Fin N → ℝ} (hm : Measurable dec) (x x' : Fin N → ℝ) :
    MeasurableSet {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'} :=
  (MeasurableSet.singleton x').preimage (hm.comp
    (continuous_const.add (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ)).measurable)

private theorem uncodedMLBER_eq_sum_pairs {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    {dec : (Fin N → ℝ) → Fin N → ℝ} (hdec : IsMLDecoder G dec) :
    uncodedMLBER N G σSq dec =
      (2 ^ N : ℝ)⁻¹ * ∑ x ∈ bpskSeqFinset N, ∑ x' ∈ (bpskSeqFinset N).erase x,
        ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) *
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)).real
            {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'} := by
  classical
  rw [uncodedMLBER_def]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)
  let D : (Fin N → ℝ) → Set (EuclideanSpace ℝ (Fin N)) :=
    fun x' ↦ {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'}
  let c : (Fin N → ℝ) → ℝ := fun x' ↦ (hammingErrorWeight (x - x') : ℝ) / (N : ℝ)
  have hpt : ∀ η : EuclideanSpace ℝ (Fin N),
      (hammingErrorWeight (x - dec (G.mulVec x + η.ofLp)) : ℝ) / (N : ℝ) =
        ∑ x' ∈ bpskSeqFinset N, (D x').indicator (fun _ ↦ c x') η := fun η ↦ by
    have hsum : ∑ x' ∈ bpskSeqFinset N, (D x').indicator (fun _ ↦ c x') η =
        (D (dec (G.mulVec x + η.ofLp))).indicator (fun _ ↦ c (dec (G.mulVec x + η.ofLp))) η :=
      Finset.sum_eq_single_of_mem _ (hdec.2 (G.mulVec x + η.ofLp)).1
        fun _ _ hne ↦ Set.indicator_of_notMem (fun hmem ↦ hne (Eq.symm hmem)) _
    rw [hsum, Set.indicator_of_mem (rfl : η ∈ D _)]
  simp_rw [hpt]
  have hint : ∀ x' ∈ bpskSeqFinset N, Integrable ((D x').indicator (fun _ ↦ c x')) μ :=
    fun x' _ ↦ (integrable_const (c x')).indicator (measurableSet_dec_eq G hdec.1 x x')
  rw [MeasureTheory.integral_finsetSum (bpskSeqFinset N) hint]
  have hterm : ∀ x' ∈ bpskSeqFinset N,
      ∫ η, (D x').indicator (fun _ ↦ c x') η ∂μ = c x' * μ.real (D x') := fun x' _ ↦ by
    rw [MeasureTheory.integral_indicator_const (c x') (measurableSet_dec_eq G hdec.1 x x'),
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase (bpskSeqFinset N) _ hx,
    show c x * μ.real (D x) = 0 by simp [c, hammingErrorWeight_zero], zero_add]

private theorem uncodedMLUnionBound_eq_sum_pairs (N : ℕ) (Eb N0 : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    uncodedMLUnionBound N Eb N0 G =
      (2 ^ N : ℝ)⁻¹ * ∑ x ∈ bpskSeqFinset N, ∑ x' ∈ (bpskSeqFinset N).erase x,
        ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (x - x') * Eb / N0)) := by
  classical
  let LHS_set := (bpskSeqFinset N).sigma fun x ↦ (bpskSeqFinset N).erase x
  let RHS_mid := (Finset.Icc 1 N).sigma fun w ↦ bpskErrorSeqOfWeight N w
  let RHS_set := RHS_mid.sigma fun we ↦ compatibleBPSKTxFinset we.2
  have hbij :
      ∑ p ∈ LHS_set,
          ((hammingErrorWeight (p.1 - p.2) : ℝ) / (N : ℝ)) *
            ProbabilityTheory.gaussianQ
              (Real.sqrt (normEuclidDistSq Eb G (p.1 - p.2) * Eb / N0)) =
        ∑ q ∈ RHS_set,
          ((q.1.1 : ℝ) / (N : ℝ)) *
            ProbabilityTheory.gaussianQ
              (Real.sqrt (normEuclidDistSq Eb G q.1.2 * Eb / N0)) := by
    refine Finset.sum_nbij'
      (fun p ↦ ⟨⟨hammingErrorWeight (p.1 - p.2), p.1 - p.2⟩, p.1⟩)
      (fun q ↦ ⟨q.2, q.2 - q.1.2⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨x, x'⟩ hp
      simp only [LHS_set, Finset.mem_sigma, Finset.mem_erase, mem_bpskSeqFinset_iff] at hp
      rcases hp with ⟨hx, hne, hx'⟩
      simp only [RHS_set, RHS_mid, Finset.mem_sigma, Finset.mem_Icc, mem_bpskErrorSeqOfWeight_iff,
        mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff]
      refine ⟨⟨⟨hammingErrorWeight_pos_of_ne hne, hammingErrorWeight_le _⟩,
        isBPSKErrorSeq_sub hx hx', trivial⟩, hx, ?_⟩
      simpa using hx'
    · rintro ⟨⟨w, e⟩, x⟩ hq
      simp only [RHS_set, RHS_mid, Finset.mem_sigma, Finset.mem_Icc, mem_bpskErrorSeqOfWeight_iff,
        mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff] at hq
      rcases hq with ⟨⟨hw, _, hw_eq⟩, hx, hxsub⟩
      have hne : x - e ≠ x := fun heq ↦ by
        have he0 : e = 0 := funext fun i ↦ by
          have hi := congr_fun heq i
          simp only [Pi.sub_apply] at hi
          simp only [Pi.zero_apply]
          linarith
        rw [he0, hammingErrorWeight_zero] at hw_eq
        omega
      simp only [LHS_set, Finset.mem_sigma, Finset.mem_erase, mem_bpskSeqFinset_iff]
      exact ⟨hx, hne, hxsub⟩
    · rintro ⟨x, x'⟩ _; ext <;> simp [sub_sub_cancel]
    · rintro ⟨⟨w, e⟩, x⟩ hq
      simp only [RHS_set, RHS_mid, Finset.mem_sigma, Finset.mem_Icc,
        mem_bpskErrorSeqOfWeight_iff] at hq
      rcases hq with ⟨⟨_, _, hw_eq⟩, _⟩
      have hsub : x - (x - e) = e := by ext i; simp
      ext <;> simp [hsub, hw_eq]
  have hL := Finset.sum_sigma' (bpskSeqFinset N) (fun x ↦ (bpskSeqFinset N).erase x)
    (fun x x' ↦ ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) *
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G (x - x') * Eb / N0)))
  have hR1 := Finset.sum_sigma' RHS_mid (fun we ↦ compatibleBPSKTxFinset we.2)
    (fun we _ ↦ ((we.1 : ℝ) / (N : ℝ)) *
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G we.2 * Eb / N0)))
  have hR2 := Finset.sum_sigma' (Finset.Icc 1 N) (fun w ↦ bpskErrorSeqOfWeight N w)
    (fun w e ↦ ∑ _ ∈ compatibleBPSKTxFinset e, ((w : ℝ) / (N : ℝ)) *
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0)))
  dsimp only [LHS_set] at hbij
  rw [← hL] at hbij
  have hRHS :
      ∑ q ∈ RHS_set,
          ((q.1.1 : ℝ) / (N : ℝ)) *
            ProbabilityTheory.gaussianQ
              (Real.sqrt (normEuclidDistSq Eb G q.1.2 * Eb / N0)) =
        ∑ w ∈ Finset.Icc 1 N, ∑ e ∈ bpskErrorSeqOfWeight N w,
          (2 ^ (N - w) : ℝ) * (((w : ℝ) / (N : ℝ)) *
            ProbabilityTheory.gaussianQ
              (Real.sqrt (normEuclidDistSq Eb G e * Eb / N0))) := by
    rw [← hR1, ← hR2]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [mem_bpskErrorSeqOfWeight_iff] at he
    rw [Finset.sum_const, nsmul_eq_mul, card_compatibleBPSKTxFinset he.1, he.2]
    norm_cast
  rw [hbij, hRHS, Finset.mul_sum, uncodedMLUnionBound_def]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mem_Icc] at hw
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ w * (2 : ℝ) ^ (N - w) := by
    rw [← pow_add, Nat.add_sub_of_le hw.2]
  rw [hpow]
  field_simp [pow_ne_zero w (by norm_num : (2 : ℝ) ≠ 0),
    pow_ne_zero (N - w) (by norm_num : (2 : ℝ) ≠ 0)]

private theorem pair_region_le_gaussianQ {N : ℕ} {Eb N0 : ℝ} (hEb : 0 < Eb) (hN0 : 0 < N0)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) {dec : (Fin N → ℝ) → Fin N → ℝ}
    (hdec : IsMLDecoder G dec) {x x' : Fin N → ℝ} (hx : x ∈ bpskSeqFinset N)
    (hne : x' ≠ x) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)).real
        {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'} ≤
      ProbabilityTheory.gaussianQ
        (Real.sqrt (normEuclidDistSq Eb G (x - x') * Eb / N0)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)
  have hsub : {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'} ⊆
      {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + (x' - x)) ≥
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} := fun η hη ↦ by
    simp only [Set.mem_ofPred_eq, add_sub_cancel] at hη ⊢
    rw [← hη]
    exact (hdec.2 (G.mulVec x + η.ofLp)).2 x hx
  have hmono : μ.real {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'} ≤
      μ.real {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + (x' - x)) ≥
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} :=
    measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)
  rw [measureReal_ungerboeckMetric_ge_eq_gaussianQ hEb hN0 hG x (sub_ne_zero.mpr hne),
    ← neg_sub x x', normEuclidDistSq_neg] at hmono
  exact hmono

/-- **Uncoded FTN ML BER Union Bound** (`arXiv:2012.08084v1`, Section IV-A, Eq. 13): for block
length `N ≥ 1`, `Eb > 0`, `N0 > 0`, positive-definite channel `G`, and any measurable ML BPSK
detector `dec`, `uncodedMLBER N G (N0 / 2) dec ≤ uncodedMLUnionBound N Eb N0 G`. -/
theorem uncodedMLBER_le_unionBound {N : ℕ} (hN : 1 ≤ N) {Eb N0 : ℝ} (hEb : 0 < Eb)
    (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    {dec : (Fin N → ℝ) → Fin N → ℝ} (hdec : IsMLDecoder G dec) :
    uncodedMLBER N G (N0 / 2) dec ≤ uncodedMLUnionBound N Eb N0 G := by
  rw [uncodedMLBER_eq_sum_pairs G (N0 / 2) hdec, uncodedMLUnionBound_eq_sum_pairs N Eb N0 G]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun x' hx' ↦ ?_
  rw [Finset.mem_erase] at hx'
  exact mul_le_mul_of_nonneg_left
    (pair_region_le_gaussianQ hEb hN0 hG hdec hx hx'.1) (by positivity)

/-- Boundary equality at block length `N = 1` (`README.md#formalization-notes` §1): at `N = 1`, each
transmitted
symbol has a unique competing BPSK codeword, so `uncodedMLBER` equals `uncodedMLUnionBound`
identically (showing the strict `<` written in Eq. 13 fails at `N = 1`). -/
theorem uncodedMLBER_eq_unionBound_of_N_eq_one {Eb N0 : ℝ} (hEb : 0 < Eb) (hN0 : 0 < N0)
    {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.PosDef) {dec : (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hdec : IsMLDecoder G dec) :
    uncodedMLBER 1 G (N0 / 2) dec = uncodedMLUnionBound 1 Eb N0 G := by
  rw [uncodedMLBER_eq_sum_pairs G (N0 / 2) hdec, uncodedMLUnionBound_eq_sum_pairs 1 Eb N0 G]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun x' hx' ↦ ?_
  rw [Finset.mem_erase] at hx'
  congr 1
  refine le_antisymm (pair_region_le_gaussianQ hEb hN0 hG hdec hx hx'.1) ?_
  have hcard1 : ((bpskSeqFinset 1).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx, card_bpskSeqFinset 1]
    norm_num
  rcases Finset.card_eq_one.mp hcard1 with ⟨z, hz⟩
  have herase_eq : (bpskSeqFinset 1).erase x = {x'} := by
    have hx'z : x' = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_erase.mpr hx')
    rwa [← hx'z] at hz
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) ((N0 / 2) • G)
  have hsup : {η : EuclideanSpace ℝ (Fin 1) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + (x' - x)) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} ⊆
      {η : EuclideanSpace ℝ (Fin 1) | dec (G.mulVec x + η.ofLp) = x'} := fun η hη ↦ by
    simp only [Set.mem_ofPred_eq, add_sub_cancel] at hη ⊢
    have hlt : ungerboeckMetric G (G.mulVec x + η.ofLp) x <
        ungerboeckMetric G (G.mulVec x + η.ofLp) (dec (G.mulVec x + η.ofLp)) :=
      lt_of_lt_of_le hη ((hdec.2 (G.mulVec x + η.ofLp)).2 x' hx'.2)
    have hne_dec : dec (G.mulVec x + η.ofLp) ≠ x := fun heq ↦ by
      rw [heq] at hlt; exact lt_irrefl _ hlt
    have hmem : dec (G.mulVec x + η.ofLp) ∈ (bpskSeqFinset 1).erase x :=
      Finset.mem_erase.mpr ⟨hne_dec, (hdec.2 (G.mulVec x + η.ofLp)).1⟩
    rwa [herase_eq, Finset.mem_singleton] at hmem
  have hmono : μ.real {η : EuclideanSpace ℝ (Fin 1) |
        ungerboeckMetric G (G.mulVec x + η.ofLp) (x + (x' - x)) >
          ungerboeckMetric G (G.mulVec x + η.ofLp) x} ≤
      μ.real {η : EuclideanSpace ℝ (Fin 1) | dec (G.mulVec x + η.ofLp) = x'} :=
    measureReal_mono hsup (MeasureTheory.measure_ne_top μ _)
  rw [← mlPairwiseErrorProb_def,
    mlPairwiseErrorProb_eq_gaussianQ_of_posDef hEb hN0 hG x (sub_ne_zero.mpr hx'.1),
    ← neg_sub x x', normEuclidDistSq_neg] at hmono
  exact hmono

/-- **Strict Uncoded FTN ML BER Union Bound** (`arXiv:2012.08084v1`, Section IV-A, Eq. 13):
for every block length `N ≥ 2`, `Eb > 0`, `N0 > 0`, positive-definite channel `G`, and any
measurable ML BPSK detector `dec`, strict inequality `<` holds. -/
theorem uncodedMLBER_lt_unionBound {N : ℕ} (hN : 2 ≤ N) {Eb N0 : ℝ} (hEb : 0 < Eb)
    (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    {dec : (Fin N → ℝ) → Fin N → ℝ} (hdec : IsMLDecoder G dec) :
    uncodedMLBER N G (N0 / 2) dec < uncodedMLUnionBound N Eb N0 G := by
  classical
  rw [uncodedMLBER_eq_sum_pairs G (N0 / 2) hdec, uncodedMLUnionBound_eq_sum_pairs N Eb N0 G]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) ((N0 / 2) • G)
  let D : (Fin N → ℝ) → (Fin N → ℝ) → Set (EuclideanSpace ℝ (Fin N)) :=
    fun x x' ↦ {η : EuclideanSpace ℝ (Fin N) | dec (G.mulVec x + η.ofLp) = x'}
  have hle_pair : ∀ x ∈ bpskSeqFinset N, ∀ x' ∈ (bpskSeqFinset N).erase x,
      ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) * μ.real (D x x') ≤
        ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (x - x') * Eb / N0)) := fun x hx x' hx' ↦
    mul_le_mul_of_nonneg_left
      (pair_region_le_gaussianQ hEb hN0 hG hdec hx (Finset.mem_erase.mp hx').1) (by positivity)
  have hle_row : ∀ x ∈ bpskSeqFinset N,
      (∑ x' ∈ (bpskSeqFinset N).erase x,
        ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) * μ.real (D x x')) ≤
      (∑ x' ∈ (bpskSeqFinset N).erase x,
        ((hammingErrorWeight (x - x') : ℝ) / (N : ℝ)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (x - x') * Eb / N0))) :=
    fun x hx ↦ Finset.sum_le_sum (hle_pair x hx)
  let x₀ : Fin N → ℝ := fun _ ↦ 1
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let x₁ : Fin N → ℝ := Function.update x₀ i₀ (-1)
  let x₂ : Fin N → ℝ := Function.update x₀ i₁ (-1)
  have hx₀ : x₀ ∈ bpskSeqFinset N :=
    mem_bpskSeqFinset_iff.mpr (isBPSKSeq_iff.mpr fun _ ↦ Or.inl rfl)
  have hupd_mem : ∀ k : Fin N, Function.update x₀ k (-1) ∈ bpskSeqFinset N := fun k ↦ by
    rw [mem_bpskSeqFinset_iff, isBPSKSeq_iff]
    intro i
    by_cases hi : i = k
    · subst hi; right; simp
    · left; simp [x₀, hi]
  have hx₁ : x₁ ∈ bpskSeqFinset N := hupd_mem i₀
  have hx₂ : x₂ ∈ bpskSeqFinset N := hupd_mem i₁
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hupd_ne : ∀ k : Fin N, Function.update x₀ k (-1) ≠ x₀ := fun k h ↦ by
    have hv := congr_fun h k; simp [x₀] at hv; norm_num at hv
  have hx₁₀ : x₁ ≠ x₀ := hupd_ne i₀
  have hx₂₀ : x₂ ≠ x₀ := hupd_ne i₁
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
    have hv := congr_fun h i₀; simp [x₁, x₂, hi₀₁, x₀] at hv; norm_num at hv
  let e₁ : Fin N → ℝ := x₁ - x₀
  let e₂ : Fin N → ℝ := x₂ - x₀
  let M₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    {η | ungerboeckMetric G (G.mulVec x₀ + η.ofLp) (x₀ + e₁) ≥
      ungerboeckMetric G (G.mulVec x₀ + η.ofLp) x₀}
  let M₂ : Set (EuclideanSpace ℝ (Fin N)) :=
    {η | ungerboeckMetric G (G.mulVec x₀ + η.ofLp) (x₀ + e₂) ≥
      ungerboeckMetric G (G.mulVec x₀ + η.ofLp) x₀}
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    {η | e₁ ⬝ᵥ η.ofLp > Eb * normEuclidDistSq Eb G e₁} ∩
      {η | e₂ ⬝ᵥ η.ofLp > Eb * normEuclidDistSq Eb G e₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_dotProduct_ofLp e₁)).inter
      (isOpen_lt continuous_const (continuous_dotProduct_ofLp e₂))
  have hU_ne : U.Nonempty := by
    let C : ℝ := |Eb * normEuclidDistSq Eb G e₁| + |Eb * normEuclidDistSq Eb G e₂| + 1
    let η₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ -C)
    have hdot_upd : ∀ k : Fin N,
        (Function.update x₀ k (-1) - x₀) ⬝ᵥ η₀.ofLp = 2 * C := fun k ↦ by
      have hek : ∀ i : Fin N,
          (Function.update x₀ k (-1) - x₀) i = if i = k then (-2 : ℝ) else 0 := fun i ↦ by
        by_cases hi : i = k
        · subst hi; simp [x₀]; norm_num
        · simp [x₀, hi]
      simp only [dotProduct, hek, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      change (-2 : ℝ) * (WithLp.toLp 2 (fun _ : Fin N ↦ -C)).ofLp k = 2 * C
      rw [WithLp.ofLp_toLp]; ring
    have hC1 : Eb * normEuclidDistSq Eb G e₁ < 2 * C := by
      have := le_abs_self (Eb * normEuclidDistSq Eb G e₁)
      have := abs_nonneg (Eb * normEuclidDistSq Eb G e₁)
      have := abs_nonneg (Eb * normEuclidDistSq Eb G e₂)
      dsimp only [C]; linarith
    have hC2 : Eb * normEuclidDistSq Eb G e₂ < 2 * C := by
      have := le_abs_self (Eb * normEuclidDistSq Eb G e₂)
      have := abs_nonneg (Eb * normEuclidDistSq Eb G e₁)
      have := abs_nonneg (Eb * normEuclidDistSq Eb G e₂)
      dsimp only [C]; linarith
    refine ⟨η₀, ⟨?_, ?_⟩⟩
    · change e₁ ⬝ᵥ η₀.ofLp > _
      rw [show e₁ ⬝ᵥ η₀.ofLp = 2 * C from hdot_upd i₀]; exact hC1
    · change e₂ ⬝ᵥ η₀.ofLp > _
      rw [show e₂ ⬝ᵥ η₀.ofLp = 2 * C from hdot_upd i₁]; exact hC2
  have hU_pos : 0 < μ.real U := by
    let S : Matrix (Fin N) (Fin N) ℝ := (N0 / 2) • G
    have hS : S.PosDef := hG.smul (by positivity)
    have hsupp : Function.support (TauCeti.Probability.multivariateGaussianPDF 0 S) = Set.univ := by
      ext η; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos 0 η).ne'
    have hmeas_pos : 0 < μ U := by
      dsimp only [μ]
      change 0 < multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S U
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
        MeasureTheory.withDensity_apply _ hU_open.measurableSet,
        MeasureTheory.setLIntegral_pos_iff
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S), hsupp, Set.univ_inter]
      exact IsOpen.measure_pos volume hU_open hU_ne
    exact ENNReal.toReal_pos hmeas_pos.ne' (MeasureTheory.measure_ne_top μ U)
  have hGSymm : G.IsSymm := isSymm_of_posSemidef hG.posSemidef
  have hUM₁ : U ⊆ M₁ := fun _ hη ↦
    ((ungerboeckMetric_gt_iff_dotProduct_gt hGSymm hEb x₀ _ e₁).mpr hη.1).le
  have hUM₂ : U ⊆ M₂ := fun _ hη ↦
    ((ungerboeckMetric_gt_iff_dotProduct_gt hGSymm hEb x₀ _ e₂).mpr hη.2).le
  have hU_cov : U ⊆ (M₁ \ D x₀ x₁) ∪ (M₂ \ D x₀ x₂) := fun η hη ↦ by
    by_cases h1 : η ∈ D x₀ x₁
    · right; refine ⟨hUM₂ hη, fun h2 ↦ hx₁₂ ?_⟩
      simp only [D, Set.mem_ofPred_eq] at h1 h2; rw [← h1, ← h2]
    · left; exact ⟨hUM₁ hη, h1⟩
  have hDM : ∀ x', D x₀ x' ⊆ {η | ungerboeckMetric G (G.mulVec x₀ + η.ofLp) (x₀ + (x' - x₀)) ≥
      ungerboeckMetric G (G.mulVec x₀ + η.ofLp) x₀} := fun x' η hη ↦ by
    simp only [Set.mem_ofPred_eq, add_sub_cancel]
    rw [← show dec (G.mulVec x₀ + η.ofLp) = x' from hη]
    exact (hdec.2 (G.mulVec x₀ + η.ofLp)).2 x₀ hx₀
  have hsum_diff : 0 < (μ.real M₁ - μ.real (D x₀ x₁)) + (μ.real M₂ - μ.real (D x₀ x₂)) := by
    have h1 := measureReal_mono hU_cov (MeasureTheory.measure_ne_top μ _)
    have h2 := measureReal_union_le (μ := μ) (M₁ \ D x₀ x₁) (M₂ \ D x₀ x₂)
    have hd1 := MeasureTheory.measureReal_sdiff (hDM x₁) (measurableSet_dec_eq G hdec.1 x₀ x₁)
      (MeasureTheory.measure_ne_top μ M₁)
    have hd2 := MeasureTheory.measureReal_sdiff (hDM x₂) (measurableSet_dec_eq G hdec.1 x₀ x₂)
      (MeasureTheory.measure_ne_top μ M₂)
    linarith
  have hM_eq : ∀ {x'} (_hx' : x' ≠ x₀), μ.real {η : EuclideanSpace ℝ (Fin N) |
        ungerboeckMetric G (G.mulVec x₀ + η.ofLp) (x₀ + (x' - x₀)) ≥
          ungerboeckMetric G (G.mulVec x₀ + η.ofLp) x₀} =
      ProbabilityTheory.gaussianQ (Real.sqrt (normEuclidDistSq Eb G (x₀ - x') * Eb / N0)) :=
    fun {x'} hx' ↦ by
      rw [measureReal_ungerboeckMetric_ge_eq_gaussianQ hEb hN0 hG x₀ (sub_ne_zero.mpr hx'),
        ← normEuclidDistSq_neg Eb G (x₀ - x'), neg_sub]
  have hstrict_row :
      (∑ x' ∈ (bpskSeqFinset N).erase x₀,
        ((hammingErrorWeight (x₀ - x') : ℝ) / (N : ℝ)) * μ.real (D x₀ x')) <
      (∑ x' ∈ (bpskSeqFinset N).erase x₀,
        ((hammingErrorWeight (x₀ - x') : ℝ) / (N : ℝ)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (x₀ - x') * Eb / N0))) := by
    refine Finset.sum_lt_sum (hle_pair x₀ hx₀) ?_
    have hor : μ.real (D x₀ x₁) < μ.real M₁ ∨ μ.real (D x₀ x₂) < μ.real M₂ := by
      by_contra hnot; push Not at hnot; linarith
    have hstep : ∀ x' (_hne : x' ≠ x₀), μ.real (D x₀ x') < μ.real
        {η | ungerboeckMetric G (G.mulVec x₀ + η.ofLp) (x₀ + (x' - x₀)) ≥
          ungerboeckMetric G (G.mulVec x₀ + η.ofLp) x₀} →
        ((hammingErrorWeight (x₀ - x') : ℝ) / (N : ℝ)) * μ.real (D x₀ x') <
          ((hammingErrorWeight (x₀ - x') : ℝ) / (N : ℝ)) * ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (x₀ - x') * Eb / N0)) := by
      intro x' hne hlt
      rw [← hM_eq hne]
      have h1 : 0 < hammingErrorWeight (x₀ - x') := hammingErrorWeight_pos_of_ne hne
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact mul_lt_mul_of_pos_left hlt (by positivity)
    rcases hor with hlt | hlt
    · exact ⟨x₁, Finset.mem_erase.mpr ⟨hx₁₀, hx₁⟩, hstep x₁ hx₁₀ hlt⟩
    · exact ⟨x₂, Finset.mem_erase.mpr ⟨hx₂₀, hx₂⟩, hstep x₂ hx₂₀ hlt⟩
  exact Finset.sum_lt_sum hle_row ⟨x₀, hx₀, hstrict_row⟩

/-! ### Coded FTN Single-Error-Event Uniform-Interleaver BER Union Bound (Equation 15) -/

/-- Single-error-event uniform-interleaver BER union bound for a rate-`R = K_b / N_b`
convolutionally encoded FTN system (`arXiv:2012.08084v1`, Section IV-A, Eq. 15). -/
noncomputable def codedSingleEventUnionBound {Cw Ev : Type*} (N dmin K' Kb : ℕ)
    (R Eb N0 : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight eventLen numErrSeqs : ℕ → Cw → Ev → ℕ)
    (errSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
    ∑ o : Fin (numErrSeqs w c ε),
      ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
        ((N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1) *
        ProbabilityTheory.gaussianQ
          (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0)) /
        ((numErrSeqs w c ε : ℝ) * (2 ^ K' : ℝ))

theorem codedSingleEventUnionBound_def {Cw Ev : Type*} (N dmin K' Kb : ℕ)
    (R Eb N0 : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight eventLen numErrSeqs : ℕ → Cw → Ev → ℕ)
    (errSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ) :
    codedSingleEventUnionBound N dmin K' Kb R Eb N0 G codewords events
        infoErrWeight eventLen numErrSeqs errSeq =
      ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
        ∑ o : Fin (numErrSeqs w c ε),
          ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
            ((N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1) *
            ProbabilityTheory.gaussianQ
              (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0)) /
            ((numErrSeqs w c ε : ℝ) * (2 ^ K' : ℝ)) := by
  rfl

/-- Uniform-codeword, uniform-interleaver, shift-union-bound bit error rate for single trellis
error events over colored Gaussian noise `η ~ N(0, σ² G)`. -/
noncomputable def codedSingleEventBER {Cw Ev : Type*} (N dmin : ℕ) (R : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
    ∑ o : Fin (numErrSeqs w c ε),
      ((codewords.card : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹) *
        ∑ s : Fin (numPos w c ε),
          ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
            mlPairwiseErrorProb G σSq (txSeq w c ε o) (shiftErrSeq w c ε o s)

theorem codedSingleEventBER_def {Cw Ev : Type*} (N dmin : ℕ) (R : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ) :
    codedSingleEventBER N dmin R G σSq codewords events infoErrWeight numErrSeqs numPos
        txSeq shiftErrSeq =
      ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
        ∑ o : Fin (numErrSeqs w c ε),
          ((codewords.card : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹) *
            ∑ s : Fin (numPos w c ε),
              ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
                mlPairwiseErrorProb G σSq (txSeq w c ε o) (shiftErrSeq w c ε o s) := by
  rfl

/-- True union-over-shifts single-error-event BER obtained from the measure of the union
`⋃ s, {η | B_G(x + e_s) > B_G(x)}` across all `numPos` shift positions along the trellis. -/
noncomputable def codedSingleEventUnionEventBER {Cw Ev : Type*} (N dmin : ℕ) (R : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
    ∑ o : Fin (numErrSeqs w c ε),
      ((codewords.card : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹) *
        ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)).real
            (⋃ s : Fin (numPos w c ε),
              {η : EuclideanSpace ℝ (Fin N) |
                ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp)
                    (txSeq w c ε o + shiftErrSeq w c ε o s) >
                  ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp)
                    (txSeq w c ε o)})

theorem codedSingleEventUnionEventBER_def {Cw Ev : Type*} (N dmin : ℕ) (R : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ) :
    codedSingleEventUnionEventBER N dmin R G σSq codewords events infoErrWeight numErrSeqs numPos
        txSeq shiftErrSeq =
      ∑ w ∈ Finset.Icc dmin N, ∑ c ∈ codewords, ∑ ε ∈ events w c,
        ∑ o : Fin (numErrSeqs w c ε),
          ((codewords.card : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹) *
            ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
              (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)).real
                (⋃ s : Fin (numPos w c ε),
                  {η : EuclideanSpace ℝ (Fin N) |
                    ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp)
                        (txSeq w c ε o + shiftErrSeq w c ε o s) >
                      ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp)
                        (txSeq w c ε o)}) := by
  rfl

/-- Union bound over trellis shift positions `s : Fin (numPos w c ε)`: the true union-event BER
is upper-bounded by the shift-summed pairwise BER `codedSingleEventBER`. -/
theorem codedSingleEventUnionEventBER_le_codedSingleEventBER {Cw Ev : Type*}
    {N dmin : ℕ} {R : ℝ} (hR : 0 ≤ R) (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ) :
    codedSingleEventUnionEventBER N dmin R G σSq codewords events infoErrWeight numErrSeqs
        numPos txSeq shiftErrSeq ≤
      codedSingleEventBER N dmin R G σSq codewords events infoErrWeight numErrSeqs
        numPos txSeq shiftErrSeq := by
  rw [codedSingleEventUnionEventBER_def, codedSingleEventBER_def]
  refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun ε _ ↦ Finset.sum_le_sum fun o _ ↦ ?_
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)
  let A : Fin (numPos w c ε) → Set (EuclideanSpace ℝ (Fin N)) := fun s ↦
    {η | ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp)
        (txSeq w c ε o + shiftErrSeq w c ε o s) >
      ungerboeckMetric G (G.mulVec (txSeq w c ε o) + η.ofLp) (txSeq w c ε o)}
  have hbi : μ.real (⋃ s : Fin (numPos w c ε), A s) ≤
      ∑ s : Fin (numPos w c ε),
        mlPairwiseErrorProb G σSq (txSeq w c ε o) (shiftErrSeq w c ε o s) := by
    rw [show (⋃ s : Fin (numPos w c ε), A s) = ⋃ s ∈ Finset.univ, A s by simp]
    simpa only [mlPairwiseErrorProb_def] using
      MeasureTheory.measureReal_biUnion_finset_le (μ := μ) Finset.univ A
  have hmul : ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) * μ.real (⋃ s, A s) ≤
      ∑ s : Fin (numPos w c ε), ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
        mlPairwiseErrorProb G σSq (txSeq w c ε o) (shiftErrSeq w c ε o s) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hbi (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- **Coded FTN Single-Error-Event Uniform-Interleaver BER Union Bound** (`arXiv:2012.08084v1`,
Section IV-A, Eq. 15): under positive-definite channel `G`, uniform codeword average over
`2^{K'}` codewords, uniform interleaver over `numErrSeqs w c ε` realizations, and shift-position
bound `numPos w c ε ≤ N * R / Kb - eventLen w c ε + 1`, Lemma 1 bounds `codedSingleEventBER`
by `codedSingleEventUnionBound`. -/
theorem codedSingleEventBER_le_unionBound {Cw Ev : Type*}
    {N dmin K' Kb : ℕ} (hN : 1 ≤ N) (hKb : 1 ≤ Kb) {R Eb N0 : ℝ}
    (hR : 0 < R) (hEb : 0 < Eb) (hN0 : 0 < N0) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (codewords : Finset Cw) (events : ℕ → Cw → Finset Ev)
    (infoErrWeight eventLen numErrSeqs numPos : ℕ → Cw → Ev → ℕ)
    (errSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (txSeq : (w : ℕ) → (c : Cw) → (ε : Ev) → Fin (numErrSeqs w c ε) → Fin N → ℝ)
    (shiftErrSeq : (w : ℕ) → (c : Cw) → (ε : Ev) →
      Fin (numErrSeqs w c ε) → Fin (numPos w c ε) → Fin N → ℝ)
    (hcard : codewords.card = 2 ^ K')
    (hnum_pos : ∀ w ∈ Finset.Icc dmin N, ∀ c ∈ codewords, ∀ ε ∈ events w c,
      0 < numErrSeqs w c ε)
    (hpos_le : ∀ w ∈ Finset.Icc dmin N, ∀ c ∈ codewords, ∀ ε ∈ events w c,
      (numPos w c ε : ℝ) ≤ (N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1)
    (hshift_ne : ∀ w ∈ Finset.Icc dmin N, ∀ c ∈ codewords, ∀ ε ∈ events w c,
      ∀ o : Fin (numErrSeqs w c ε), ∀ s : Fin (numPos w c ε), shiftErrSeq w c ε o s ≠ 0)
    (hshift_dist : ∀ w ∈ Finset.Icc dmin N, ∀ c ∈ codewords, ∀ ε ∈ events w c,
      ∀ o : Fin (numErrSeqs w c ε), ∀ s : Fin (numPos w c ε),
      normEuclidDistSq Eb G (shiftErrSeq w c ε o s) =
        normEuclidDistSq Eb G (errSeq w c ε o)) :
    codedSingleEventBER N dmin R G (N0 / 2) codewords events infoErrWeight numErrSeqs
        numPos txSeq shiftErrSeq ≤
      codedSingleEventUnionBound N dmin K' Kb R Eb N0 G codewords events
        infoErrWeight eventLen numErrSeqs errSeq := by
  rw [codedSingleEventBER_def, codedSingleEventUnionBound_def]
  refine Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun c hc ↦
    Finset.sum_le_sum fun ε hε ↦ Finset.sum_le_sum fun o _ ↦ ?_
  have hQ : ∀ s : Fin (numPos w c ε),
      mlPairwiseErrorProb G (N0 / 2) (txSeq w c ε o) (shiftErrSeq w c ε o s) =
        ProbabilityTheory.gaussianQ
          (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0)) := fun s ↦ by
    rw [mlPairwiseErrorProb_eq_gaussianQ_of_posDef hEb hN0 hG _ (hshift_ne w hw c hc ε hε o s),
      hshift_dist w hw c hc ε hε o s]
  have hsum_s :
      (∑ s : Fin (numPos w c ε), ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
        mlPairwiseErrorProb G (N0 / 2) (txSeq w c ε o) (shiftErrSeq w c ε o s)) =
      (numPos w c ε : ℝ) * (((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
        ProbabilityTheory.gaussianQ
          (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0))) := by
    simp_rw [hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_s, hcard]
  have hbound : (numPos w c ε : ℝ) * (((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
      ProbabilityTheory.gaussianQ
        (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0))) ≤
      ((N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1) *
        (((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0))) :=
    mul_le_mul_of_nonneg_right (hpos_le w hw c hc ε hε)
      (mul_nonneg (by positivity) (ProbabilityTheory.gaussianQ_nonneg _))
  have hscaled := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ ((2 ^ K' : ℕ) : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹ by positivity)
  have hnum_ne : (numErrSeqs w c ε : ℝ) ≠ 0 := by exact_mod_cast (hnum_pos w hw c hc ε hε).ne'
  have hpow_ne : (2 : ℝ) ^ K' ≠ 0 := pow_ne_zero K' (by norm_num)
  calc
    ((2 ^ K' : ℕ) : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹ *
        ((numPos w c ε : ℝ) * (((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0))))
      ≤ ((2 ^ K' : ℕ) : ℝ)⁻¹ * (numErrSeqs w c ε : ℝ)⁻¹ *
          (((N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1) *
            (((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
              ProbabilityTheory.gaussianQ
                (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0)))) := hscaled
    _ = ((infoErrWeight w c ε : ℝ) / ((N : ℝ) * R)) *
          ((N : ℝ) * R / (Kb : ℝ) - (eventLen w c ε : ℝ) + 1) *
          ProbabilityTheory.gaussianQ
            (Real.sqrt (normEuclidDistSq Eb G (errSeq w c ε o) * Eb / N0)) /
          ((numErrSeqs w c ε : ℝ) * (2 ^ K' : ℝ)) := by
        push_cast
        field_simp [hnum_ne, hpow_ne]

/-- Orthogonal ISI-free AWGN limit (`G = E_b • 1`): when every interleaved FTN error sequence
`e o` has BPSK Hamming error weight `w`, the uniform-interleaver `Q`-average reduces identically
to `Q(√(2 w E_b / N_0))` (`arXiv:2012.08084v1`, Section IV-A). -/
theorem interleavedQAvg_eq_awgn_of_smul_one {N w numErrSeqs : ℕ} {Eb N0 : ℝ}
    (hEb : 0 < Eb) (hN0 : 0 < N0) (hnum : 0 < numErrSeqs)
    {e : Fin numErrSeqs → Fin N → ℝ} (he : ∀ o, IsBPSKErrorSeq (e o))
    (hw : ∀ o, hammingErrorWeight (e o) = w) :
    (numErrSeqs : ℝ)⁻¹ * ∑ o : Fin numErrSeqs,
        ProbabilityTheory.gaussianQ
          (Real.sqrt (normEuclidDistSq Eb (Eb • (1 : Matrix (Fin N) (Fin N) ℝ)) (e o) *
            Eb / N0)) =
      ProbabilityTheory.gaussianQ (Real.sqrt (2 * (w : ℝ) * Eb / N0)) := by
  have hterm : ∀ o : Fin numErrSeqs,
      ProbabilityTheory.gaussianQ
        (Real.sqrt (normEuclidDistSq Eb (Eb • (1 : Matrix (Fin N) (Fin N) ℝ)) (e o) *
          Eb / N0)) =
        ProbabilityTheory.gaussianQ (Real.sqrt (2 * (w : ℝ) * Eb / N0)) := fun o ↦ by
    congr 2
    rw [div_eq_div_iff hN0.ne' hN0.ne',
      normEuclidDistSq_smul_one_of_isBPSKErrorSeq hEb.ne' (he o), hw o]
  rw [Finset.sum_congr rfl (fun o _ ↦ hterm o), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast hnum.ne')]

/-! ### Concrete Positive-Definite Non-Vacuity Witnesses -/

private noncomputable def sampleTap2 (k : ℤ) : ℝ :=
  if k = 0 then 1 else if k.natAbs = 1 then 1 / 3 else 0

/-- Concrete `2 × 2` FTN Toeplitz channel matrix with main tap `1` and adjacent ISI tap `1 / 3`. -/
noncomputable def sampleFTNChannel2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ftnToeplitzMatrix 2 sampleTap2

/-- Positive definiteness of `sampleFTNChannel2`. -/
theorem sampleFTNChannel2_posDef : sampleFTNChannel2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hsym : sampleFTNChannel2.IsSymm :=
      isSymm_ftnToeplitzMatrix fun k ↦ by simp [sampleTap2, Int.natAbs_neg]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
  · simp only [star_trivial]
    have hquad : v ⬝ᵥ sampleFTNChannel2.mulVec v =
        (v 0 + v 1 / 3) ^ 2 + (8 / 9) * (v 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, sampleFTNChannel2,
        ftnToeplitzMatrix_apply, sampleTap2]
      norm_num; ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hs0 : 0 ≤ (v 0 + v 1 / 3) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith : (v 1) ^ 2 = 0)
    have hv0 : v 0 = 0 := by
      have h0 := sq_eq_zero_iff.mp (by linarith : (v 0 + v 1 / 3) ^ 2 = 0)
      linarith
    apply hv; ext i; fin_cases i <;> assumption

/-- Concrete `N = 2` non-vacuity witness showing all hypotheses of `uncodedMLBER_lt_unionBound`
hold jointly on the positive-definite FTN Toeplitz channel `sampleFTNChannel2`. -/
theorem uncodedMLBER_sampleFTNChannel2_lt_unionBound :
    uncodedMLBER 2 sampleFTNChannel2 (2 / 2) (mlArgmaxDecoder sampleFTNChannel2) <
      uncodedMLUnionBound 2 1 2 sampleFTNChannel2 :=
  uncodedMLBER_lt_unionBound le_rfl zero_lt_one (by norm_num) sampleFTNChannel2_posDef
    (isMLDecoder_mlArgmaxDecoder sampleFTNChannel2)

/-- Concrete `N = 1` non-vacuity witness showing exact equality at `N = 1` on the positive-definite
channel `1 : Matrix (Fin 1) (Fin 1) ℝ`. -/
theorem uncodedMLBER_one_eq_unionBound :
    uncodedMLBER 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (2 / 2)
        (mlArgmaxDecoder (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      uncodedMLUnionBound 1 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  uncodedMLBER_eq_unionBound_of_N_eq_one zero_lt_one (by norm_num) Matrix.PosDef.one
    (isMLDecoder_mlArgmaxDecoder _)

/-- Concrete `N = 2` non-vacuity witness for `codedSingleEventBER_le_unionBound` on
`sampleFTNChannel2`. -/
theorem codedSingleEventBER_sampleFTNChannel2_le_unionBound :
    codedSingleEventBER 2 1 (1 / 2) sampleFTNChannel2 (2 / 2)
        (Finset.univ : Finset Bool) (fun _ _ ↦ {()})
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
        (fun _ _ _ _ ↦ ![1, 1]) (fun _ _ _ _ _ ↦ ![2, 0]) ≤
      codedSingleEventUnionBound 2 1 1 1 (1 / 2) 1 2 sampleFTNChannel2
        (Finset.univ : Finset Bool) (fun _ _ ↦ {()})
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
        (fun _ _ _ _ ↦ ![2, 0]) := by
  refine codedSingleEventBER_le_unionBound (N := 2) (dmin := 1) (K' := 1) (Kb := 1)
    (R := 1 / 2) (Eb := 1) (N0 := 2) (by decide) (by decide) (by norm_num) zero_lt_one
    (by norm_num) sampleFTNChannel2_posDef _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · simp
  · intro _ _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _ _ _ h
    have h0 := congr_fun h 0; norm_num at h0
  · intro _ _ _ _ _ _ _ _; rfl

end Papers.arxiv_2012_08084
