module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Proximal Saddle Residual Upper Bound

Formalization of Proposition 4.1 (`\label{prop:RE}`, `\label{eq:REs}`, `\label{eq:c1}`) of
`arXiv:2012.11502v1` (`Majorized-spADM-minmax-Dec22.tex`) under
standard Lean axioms: the quadratic upper bound on the squared unit-step proximal saddle residual
`‖saddleResidual f g K zn‖^2` along iterates of the majorized semi-proximal alternating
coordinate method (`mspACMIter`), its unit-step specialization (`σ = 1`), and an explicit
counterexample showing that the unscaled `Θ` bound fails when `σ ≠ 1`.

## Main declarations

* `norm_saddleResidual_mspACMIter_succ_sq_le`: exact Proposition 4.1 upper bound on
  `‖saddleResidual f g K zn‖^2` with proximal-weight scaling `σ⁻¹ • Θ`.
* `norm_saddleResidual_mspACMIter_succ_sq_le_one`: unit-step (`σ = 1`) specialization matching
  `\label{eq:REs}` verbatim.
* `not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`: counterexample on `ℝ ×_2 ℝ` showing
  that the unscaled `Θ` bound fails for `σ = 1 / 10`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{prop:RE}`, `\label{eq:REs}`, `\label{eq:c1}`:
  `norm_saddleResidual_mspACMIter_succ_sq_le`, `norm_saddleResidual_mspACMIter_succ_sq_le_one`,
  `not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`.

## Formalization notes

* Dividing the `\sigma`-weighted subproblem optimality conditions of `\label{key-o}` by
  `\sigma > 0` produces `\sigma^{-1} \mathcal{S}(x^{k+1} - x^k)` and
  `\sigma^{-1} \mathcal{T}(y^{k+1} - y^k)` rather than `\mathcal{S}(x^{k+1} - x^k)` and
  `\mathcal{T}(y^{k+1} - y^k)` in `\label{eq:c1}`, so Proposition 4.1 (`\label{prop:RE}`,
  `\label{eq:REs}`) carries `\sigma^{-1} \Theta` in place of `\Theta` whenever `\sigma \ne 1`
  (`not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled`).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Proximal Saddle Residual Upper Bound (Proposition 4.1, `\label{prop:RE}`) -/

section ResidualErrorBound
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

private lemma norm_sub_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_sub_le (a - b) c, norm_sub_le a b]
  have hsq : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  nlinarith [norm_nonneg (a - b - c)]

/-- Upper bound on the squared proximal saddle residual `‖R(z^{k+1})‖^2` (Proposition 4.1,
`\label{prop:RE}`, `\label{eq:REs}`, with exact `σ⁻¹ • Θ` scaling). -/
theorem norm_saddleResidual_mspACMIter_succ_sq_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hLip : HasLipschitzFDerivOn f g O K η₀) (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hST : IsSemiProximalPair Sf Sg S T) (hσ : 0 < σ)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) (k : ℕ) :
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    let zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    let Sigma_hat := MonotoneOperator.prodMetricOp Sf Sg
    let Θ := MonotoneOperator.prodMetricOp S T
    ‖saddleResidual f g K zn‖ ^ 2 ≤
      opQuadForm ((6 * η₀ ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) +
        (3 : ℝ) • ((Sigma_hat + σ⁻¹ • Θ).adjoint.comp (Sigma_hat + σ⁻¹ • Θ))) (zn - zh) +
      opQuadForm ((3 : ℝ) • ((σ⁻¹ • Θ).adjoint.comp (σ⁻¹ • Θ))) (zh - zk) := by
  intro zk zh zn Sigma_hat Θ
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  have hsub_x := mspACM_nextStep_subdiff_left (g := g) (K := K) hf hSf hST hσ zk
  have hsub_y := mspACM_nextStep_subdiff_right (f := f) (K := K) hg hSg hST hσ zk
  change -(pgradX K zh + Sf (zn.ofLp.1 - zh.ofLp.1) + σ⁻¹ • S (zn.ofLp.1 - zk.ofLp.1)) ∈
    TauCeti.subdifferential (innerₗ X) f zn.ofLp.1 at hsub_x
  change -(-pgradY K zh + Sg (zn.ofLp.2 - zh.ofLp.2) + σ⁻¹ • T (zn.ofLp.2 - zk.ofLp.2)) ∈
    TauCeti.subdifferential (innerₗ Y) g zn.ofLp.2 at hsub_y
  have hprox_x : zn.ofLp.1 = TauCeti.proximalMap f 1
      (zn.ofLp.1 - pgradX K zh - Sf (zn.ofLp.1 - zh.ofLp.1) - σ⁻¹ • S (zn.ofLp.1 - zk.ofLp.1)) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hfp hf.convex_epigraph
      hf.lowerSemicontinuous zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hfp hf.convex_epigraph zero_lt_one]
    simp only [NNReal.coe_one, inv_one, one_smul]
    convert hsub_x using 1
    abel
  have hprox_y : zn.ofLp.2 = TauCeti.proximalMap g 1
      (zn.ofLp.2 + pgradY K zh - Sg (zn.ofLp.2 - zh.ofLp.2) - σ⁻¹ • T (zn.ofLp.2 - zk.ofLp.2)) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hgp hg.convex_epigraph
      hg.lowerSemicontinuous zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgp hg.convex_epigraph zero_lt_one]
    simp only [NNReal.coe_one, inv_one, one_smul]
    convert hsub_y using 1
    abel
  have hlip_f := TauCeti.lipschitzWith_proximalMap hfp hf.convex_epigraph
    hf.lowerSemicontinuous zero_lt_one
  have hlip_g := TauCeti.lipschitzWith_proximalMap hgp hg.convex_epigraph
    hg.lowerSemicontinuous zero_lt_one
  have hx_bound : ‖zn.ofLp.1 - TauCeti.proximalMap f 1 (zn.ofLp.1 - pgradX K zn)‖ ≤
      ‖(pgradX K zn - pgradX K zh) - (Sf + σ⁻¹ • S) (zn.ofLp.1 - zh.ofLp.1) -
        (σ⁻¹ • S) (zh.ofLp.1 - zk.ofLp.1)‖ := by
    nth_rw 1 [hprox_x]
    have h1 := hlip_f.norm_sub_le
      (zn.ofLp.1 - pgradX K zh - Sf (zn.ofLp.1 - zh.ofLp.1) - σ⁻¹ • S (zn.ofLp.1 - zk.ofLp.1))
      (zn.ofLp.1 - pgradX K zn)
    simp only [NNReal.coe_one, one_mul] at h1
    refine h1.trans_eq (congrArg norm ?_)
    have hsplit : zn.ofLp.1 - zk.ofLp.1 = (zn.ofLp.1 - zh.ofLp.1) + (zh.ofLp.1 - zk.ofLp.1) := by
      abel
    rw [hsplit, map_add]
    simp only [add_apply, smul_apply, smul_add]
    abel
  have hy_bound : ‖zn.ofLp.2 - TauCeti.proximalMap g 1 (zn.ofLp.2 + pgradY K zn)‖ ≤
      ‖(pgradY K zh - pgradY K zn) - (Sg + σ⁻¹ • T) (zn.ofLp.2 - zh.ofLp.2) -
        (σ⁻¹ • T) (zh.ofLp.2 - zk.ofLp.2)‖ := by
    nth_rw 1 [hprox_y]
    have h1 := hlip_g.norm_sub_le
      (zn.ofLp.2 + pgradY K zh - Sg (zn.ofLp.2 - zh.ofLp.2) - σ⁻¹ • T (zn.ofLp.2 - zk.ofLp.2))
      (zn.ofLp.2 + pgradY K zn)
    simp only [NNReal.coe_one, one_mul] at h1
    refine h1.trans_eq (congrArg norm ?_)
    have hsplit : zn.ofLp.2 - zk.ofLp.2 = (zn.ofLp.2 - zh.ofLp.2) + (zh.ofLp.2 - zk.ofLp.2) := by
      abel
    rw [hsplit, map_add]
    simp only [add_apply, smul_apply, smul_add]
    abel
  have hx_sq : ‖zn.ofLp.1 - TauCeti.proximalMap f 1 (zn.ofLp.1 - pgradX K zn)‖ ^ 2 ≤
      3 * ‖pgradX K zn - pgradX K zh‖ ^ 2 +
        3 * ‖(Sf + σ⁻¹ • S) (zn.ofLp.1 - zh.ofLp.1)‖ ^ 2 +
        3 * ‖(σ⁻¹ • S) (zh.ofLp.1 - zk.ofLp.1)‖ ^ 2 := by
    have htri := norm_sub_sub_sq_le (pgradX K zn - pgradX K zh)
      ((Sf + σ⁻¹ • S) (zn.ofLp.1 - zh.ofLp.1)) ((σ⁻¹ • S) (zh.ofLp.1 - zk.ofLp.1))
    nlinarith [norm_nonneg (zn.ofLp.1 - TauCeti.proximalMap f 1 (zn.ofLp.1 - pgradX K zn))]
  have hy_sq : ‖zn.ofLp.2 - TauCeti.proximalMap g 1 (zn.ofLp.2 + pgradY K zn)‖ ^ 2 ≤
      3 * ‖pgradY K zh - pgradY K zn‖ ^ 2 +
        3 * ‖(Sg + σ⁻¹ • T) (zn.ofLp.2 - zh.ofLp.2)‖ ^ 2 +
        3 * ‖(σ⁻¹ • T) (zh.ofLp.2 - zk.ofLp.2)‖ ^ 2 := by
    have htri := norm_sub_sub_sq_le (pgradY K zh - pgradY K zn)
      ((Sg + σ⁻¹ • T) (zn.ofLp.2 - zh.ofLp.2)) ((σ⁻¹ • T) (zh.ofLp.2 - zk.ofLp.2))
    nlinarith [norm_nonneg (zn.ofLp.2 - TauCeti.proximalMap g 1 (zn.ofLp.2 + pgradY K zn))]
  have hzn_O : zn ∈ O := hLip.effDomProd_subset
    (mspACMIter_mem_effDomProd hf hg hSf hSg hST hσ hz0 (k + 1))
  have hzh_O : zh ∈ O := hLip.effDomProd_subset
    (mspACMHalfIter_mem_effDomProd hf hg hSf hSg hST hσ z0 k)
  have hgrad_sq : ‖pgradX K zn - pgradX K zh‖ ^ 2 + ‖pgradY K zh - pgradY K zn‖ ^ 2 ≤
      η₀ ^ 2 * ‖zn - zh‖ ^ 2 := by
    have hsg_eq : ‖pgradX K zn - pgradX K zh‖ ^ 2 + ‖pgradY K zh - pgradY K zn‖ ^ 2 =
        ‖saddleGrad K zn - saddleGrad K zh‖ ^ 2 := by
      have hp := (WithLp.prod_norm_sq_eq_of_L2 (saddleGrad K zn - saddleGrad K zh)).symm
      rw [← hp]
      change ‖pgradX K zn - pgradX K zh‖ ^ 2 + ‖pgradY K zh - pgradY K zn‖ ^ 2 =
        ‖pgradX K zn - pgradX K zh‖ ^ 2 + ‖-pgradY K zn - -pgradY K zh‖ ^ 2
      rw [neg_sub_neg]
    rw [hsg_eq, norm_saddleGrad_sub_eq]
    have hle := hLip.norm_fderiv_sub_le hzn_O hzh_O
    nlinarith [norm_nonneg (fderiv ℝ K zn - fderiv ℝ K zh),
      mul_nonneg hLip.pos.le (norm_nonneg (zn - zh))]
  have hop1_sq : ‖(Sf + σ⁻¹ • S) (zn.ofLp.1 - zh.ofLp.1)‖ ^ 2 +
      ‖(Sg + σ⁻¹ • T) (zn.ofLp.2 - zh.ofLp.2)‖ ^ 2 =
      opQuadForm ((Sigma_hat + σ⁻¹ • Θ).adjoint.comp (Sigma_hat + σ⁻¹ • Θ)) (zn - zh) := by
    rw [opQuadForm_adjoint_comp_self, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hop2_sq : ‖(σ⁻¹ • S) (zh.ofLp.1 - zk.ofLp.1)‖ ^ 2 +
      ‖(σ⁻¹ • T) (zh.ofLp.2 - zk.ofLp.2)‖ ^ 2 =
      opQuadForm ((σ⁻¹ • Θ).adjoint.comp (σ⁻¹ • Θ)) (zh - zk) := by
    rw [opQuadForm_adjoint_comp_self, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [norm_saddleResidual_sq, opQuadForm_add_left, opQuadForm_smul_left, opQuadForm_smul_left,
    opQuadForm_smul_left, opQuadForm_id]
  nlinarith [sq_nonneg η₀, sq_nonneg ‖zn - zh‖]

/-- Unit-step (`σ = 1`) specialization of Proposition 4.1 matching `\label{eq:REs}` verbatim. -/
theorem norm_saddleResidual_mspACMIter_succ_sq_le_one {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hLip : HasLipschitzFDerivOn f g O K η₀) (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hST : IsSemiProximalPair Sf Sg S T) {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g)
    (k : ℕ) :
    let zk := mspACMIter f g K Sf Sg 1 S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg 1 S T z0 k
    let zn := mspACMIter f g K Sf Sg 1 S T z0 (k + 1)
    let Sigma_hat := MonotoneOperator.prodMetricOp Sf Sg
    let Θ := MonotoneOperator.prodMetricOp S T
    ‖saddleResidual f g K zn‖ ^ 2 ≤
      opQuadForm ((6 * η₀ ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) +
        (3 : ℝ) • ((Sigma_hat + Θ).adjoint.comp (Sigma_hat + Θ))) (zn - zh) +
      opQuadForm ((3 : ℝ) • (Θ.adjoint.comp Θ)) (zh - zk) := by
  simpa only [inv_one, one_smul] using
    norm_saddleResidual_mspACMIter_succ_sq_le hf hg hLip hSf hSg hST zero_lt_one hz0 k

/-- Counterexample to the unscaled `Θ` bound in `\label{eq:REs}` when `σ ≠ 1`: on `ℝ ×_2 ℝ` with
`f = 0`, `g = 0`, `K(x, y) = x y` (`η₀ = 1`), `Sf = Sg = 0`, `S = T = id`, `σ = 1 / 10`, and
`z0 = (1, 0)`, the unscaled inequality fails at `k = 0`. -/
theorem not_norm_saddleResidual_mspACMIter_succ_sq_le_unscaled :
    ∃ (K : WithLp 2 (ℝ × ℝ) → ℝ) (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (z0 : WithLp 2 (ℝ × ℝ)),
      IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K Sf Sg ∧
      HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K η₀ ∧
      Sf.IsPositive ∧ Sg.IsPositive ∧ IsSemiProximalPair Sf Sg S T ∧ 0 < σ ∧
      z0 ∈ effDomProd (0 : ℝ → EReal) (0 : ℝ → EReal) ∧
      (let zh := mspACMHalfIter (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T z0 0
       let zn := mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) K Sf Sg σ S T z0 1
       let Sigma_hat := MonotoneOperator.prodMetricOp Sf Sg
       let Θ := MonotoneOperator.prodMetricOp S T
       ¬ (‖saddleResidual (0 : ℝ → EReal) (0 : ℝ → EReal) K zn‖ ^ 2 ≤
         opQuadForm ((6 * η₀ ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) +
           (3 : ℝ) • ((Sigma_hat + Θ).adjoint.comp (Sigma_hat + Θ))) (zn - zh) +
         opQuadForm ((3 : ℝ) • (Θ.adjoint.comp Θ)) (zh - z0))) := by
  let idR : ℝ →L[ℝ] ℝ := .id ℝ ℝ
  let K : WithLp 2 (ℝ × ℝ) → ℝ := quadBilinearCoupling 0 0 idR 0 0
  let z0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have hz0_pos : (0 : ℝ →L[ℝ] ℝ).IsPositive := ContinuousLinearMap.isPositive_zero
  have hid_pd : IsPosDefOp idR := isPosDefOp_id
  have hid_pos : idR.IsPositive := hid_pd.isPositive
  have hK_bil : K = bilinearCoupling idR :=
    funext fun w ↦ by simp [K, idR, quadBilinearCoupling_apply, bilinearCoupling_apply]
  have hK : IsMajorizedConvexConcaveOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K 0 0 :=
    hK_bil ▸ isMajorizedConvexConcaveOn_bilinearCoupling 0 0 idR
  have hLip : HasLipschitzFDerivOn (0 : ℝ → EReal) (0 : ℝ → EReal) Set.univ K 1 :=
    hK_bil ▸ hasLipschitzFDerivOn_bilinearCoupling 0 0 idR zero_lt_one
      ContinuousLinearMap.norm_id_le
  have hST : IsSemiProximalPair (0 : ℝ →L[ℝ] ℝ) 0 idR idR :=
    ⟨hid_pos, hid_pos, (zero_add idR).symm ▸ hid_pd, (zero_add idR).symm ▸ hid_pd⟩
  refine ⟨K, 0, 0, idR, idR, 1, (1 / 10 : ℝ), z0, hK, hLip, hz0_pos, hz0_pos, hST, by norm_num,
    ⟨EReal.zero_ne_top, EReal.zero_ne_top⟩, ?_⟩
  let hM : IsPosDefOp ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0 +
      MonotoneOperator.prodMetricOp idR idR) :=
    add_comm (MonotoneOperator.prodMetricOp idR idR)
      ((1 / 10 : ℝ) • MonotoneOperator.prodMetricOp (0 : ℝ →L[ℝ] ℝ) 0) ▸
      hST.isPosDefOp_prodMetricOp_add_smul hz0_pos hz0_pos (by norm_num)
  have hzh : mspACMHalfIter (0 : ℝ → EReal) (0 : ℝ → EReal) K 0 0 (1 / 10) idR idR z0 0 =
      WithLp.toLp 2 ((1 : ℝ), (1 / 10 : ℝ)) := by
    rw [mspACMHalfIter_def, mspACMIter_zero, mspACMHalfStep_zero_eq hz0_pos hz0_pos hST
      (by norm_num)]
    apply hM.toContinuousLinearEquiv.injective
    rw [map_add, map_neg, map_smul, hM.toContinuousLinearEquiv.apply_symm_apply,
      IsPosDefOp.toContinuousLinearEquiv_apply, IsPosDefOp.toContinuousLinearEquiv_apply,
      saddleGrad_def]
    apply WithLp.ofLp_injective 2
    simp only [K, idR, z0, pgradX_quadBilinearCoupling hz0_pos.isSymmetric hz0_pos.isSymmetric,
      pgradY_quadBilinearCoupling hz0_pos.isSymmetric hz0_pos.isSymmetric,
      ContinuousLinearMap.adjoint_id, MonotoneOperator.prodMetricOp_apply,
      add_apply, smul_apply, zero_apply,
      ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]
    ext <;> norm_num
  have hzn : mspACMIter (0 : ℝ → EReal) (0 : ℝ → EReal) K 0 0 (1 / 10) idR idR z0 1 =
      WithLp.toLp 2 ((99 / 100 : ℝ), (1 / 10 : ℝ)) := by
    rw [mspACMIter_succ, mspACMIter_zero, mspACMNextStep_zero_eq hz0_pos hz0_pos hST (by norm_num)]
    apply hM.toContinuousLinearEquiv.injective
    rw [hM.toContinuousLinearEquiv.apply_symm_apply, IsPosDefOp.toContinuousLinearEquiv_apply]
    have hzh' : mspACMHalfStep (0 : ℝ → EReal) (0 : ℝ → EReal) K 0 0 (1 / 10) idR idR z0 =
        WithLp.toLp 2 ((1 : ℝ), (1 / 10 : ℝ)) := hzh
    rw [hzh', saddleGrad_def]
    apply WithLp.ofLp_injective 2
    simp only [K, idR, z0, pgradX_quadBilinearCoupling hz0_pos.isSymmetric hz0_pos.isSymmetric,
      pgradY_quadBilinearCoupling hz0_pos.isSymmetric hz0_pos.isSymmetric,
      ContinuousLinearMap.adjoint_id, MonotoneOperator.prodMetricOp_apply,
      add_apply, smul_apply, zero_apply,
      ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]
    ext <;> norm_num
  dsimp only
  intro hbad
  rw [hzh, hzn] at hbad
  have hres : ‖saddleResidual (0 : ℝ → EReal) (0 : ℝ → EReal) K
      (WithLp.toLp 2 ((99 / 100 : ℝ), (1 / 10 : ℝ)))‖ ^ 2 =
      (1 / 10 : ℝ) ^ 2 + (99 / 100 : ℝ) ^ 2 := by
    have hK_bil : K = bilinearCoupling idR :=
      funext fun w ↦ by simp [K, idR, quadBilinearCoupling_apply, bilinearCoupling_apply]
    rw [hK_bil, norm_saddleResidual_zero_bilinearCoupling_id, WithLp.prod_norm_sq_eq_of_L2]
    norm_num
  rw [hres, opQuadForm_add_left, opQuadForm_smul_left, opQuadForm_smul_left, opQuadForm_smul_left,
    opQuadForm_id, opQuadForm_adjoint_comp_self, opQuadForm_adjoint_comp_self,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    at hbad
  simp only [idR, z0, MonotoneOperator.prodMetricOp_apply, add_apply,
    zero_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_sub,
    Prod.fst_sub, Prod.snd_sub] at hbad
  norm_num at hbad
end ResidualErrorBound

end Papers.arxiv_2012_11502

end
