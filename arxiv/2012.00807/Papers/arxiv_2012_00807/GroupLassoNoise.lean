module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.GroupLassoDefs

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Group Lasso Noise Interpolation Bound and Subdifferential Estimates

Proves the uniform dual-norm lower bound on the unit sphere (Lemma 5.4) and the lower and upper
subdifferential constant estimates (`Δ` and `Δ̄`) for the group sparse linear model of Chinot,
Löffler, and van de Geer (`arXiv:2012.00807`) under standard Lean axioms:

- Gaussian block decomposition and marginal pushforward identities for isotropic Gaussian design
  matrices restricted to group coordinate blocks.
- Uniform dual-norm lower bound on the sphere (`groupLasso_dual_inf_lower_bound`) via `χ²` lower
  tails across independent blocks, Gaussian operator-norm tails, and an `ε`-net union bound.
- Lower and upper subdifferential bounds (`groupLasso_subdiffLower_ge_half`,
  `groupLasso_subdiffUpper_le`) for `s`-group sparse targets.

## Main declarations

- `Papers.arxiv_2012_00807.groupLasso_dual_inf_lower_bound`
- `Papers.arxiv_2012_00807.groupLasso_subdiffLower_ge_half`
- `Papers.arxiv_2012_00807.groupLasso_subdiffUpper_le`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 5.5 (`lines 1000–1058`): Step 4 (`groupLasso_dual_inf_lower_bound`,
  ) and Step 5 (`groupLasso_subdiffLower_ge_half`,
  `groupLasso_subdiffUpper_le`).
- Appendix B (`lines 1148–1186`): proof of Lemma 5.4.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Step 4: Lemma 5.4 — Uniform Dual-Norm Lower Bound on the Sphere -/
section DualInfLowerBound

private lemma map_sum_smul_stdGaussian {n p : ℕ} {v : Fin n → ℝ}
    (hv : ∑ k : Fin n, v k ^ 2 = 1) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (fun X ↦ ∑ k : Fin n, v k • X k) =
      stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  let μ := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  have hmeas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ k : Fin n, v k • X k) := by
    fun_prop
  have : IsProbabilityMeasure (μ.map fun X ↦ ∑ k : Fin n, v k • X k) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp (X : Fin n → EuclideanSpace ℝ (Fin p)) :
      Complex.exp ((⟪∑ k : Fin n, v k • X k, t⟫_ℝ : ℝ) * Complex.I) =
        ∏ k : Fin n, Complex.exp ((⟪X k, v k • t⟫_ℝ : ℝ) * Complex.I) := by
    simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  change (∫ X : Fin n → EuclideanSpace ℝ (Fin p),
      Complex.exp ((⟪∑ k : Fin n, v k • X k, t⟫_ℝ : ℝ) * Complex.I) ∂μ) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin p))) t
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod
    (f := fun k (y : EuclideanSpace ℝ (Fin p)) ↦
      Complex.exp ((⟪y, v k • t⟫_ℝ : ℝ) * Complex.I))]
  have hfac (k : Fin n) :
      (∫ y : EuclideanSpace ℝ (Fin p), Complex.exp ((⟪y, v k • t⟫_ℝ : ℝ) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin p))) =
        Complex.exp (-((v k : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2) := by
    rw [← multivariateGaussian_zero_one (ι := Fin p)]
    have hcf := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin p)))
      (S := (1 : Matrix (Fin p) (Fin p) ℝ)) Matrix.PosSemidef.one (v k • t)
    rw [charFun_apply] at hcf
    rw [hcf]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hquad : (v k • t).ofLp ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (v k • t).ofLp =
        v k ^ 2 * ‖t‖ ^ 2 := by
      rw [Matrix.one_mulVec, WithLp.ofLp_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq]
      have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
      rw [hdot]
    rw [hquad, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    congr 1; ring
  simp_rw [hfac, ← Complex.exp_sum]
  have hsum_exp : (∑ k : Fin n, -((v k : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2) =
      -((‖t‖ : ℂ) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hhv : (∑ k : Fin n, (v k : ℂ) ^ 2) = 1 := by exact_mod_cast hv
    rw [hhv, one_mul]
  rw [hsum_exp, ← multivariateGaussian_zero_one (ι := Fin p),
    charFun_multivariateGaussian Matrix.PosSemidef.one t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
  have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hdot, Complex.ofReal_pow, neg_div]

private lemma map_blocks_stdGaussian {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    let emb : ∀ i : Fin M, Fin (G i).card ↪o Fin p := fun i ↦ (G i).orderEmbOfFin rfl
    let ψ : (∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) → EuclideanSpace ℝ (Fin p) :=
      fun y ↦ ∑ i : Fin M, ∑ r : Fin (G i).card, (y i r) • EuclideanSpace.single (emb i r) 1
    (Measure.pi fun i : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin (G i).card))).map ψ =
      stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  intro emb ψ
  let μb := Measure.pi fun i : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin (G i).card))
  have hmeas : Measurable ψ := by fun_prop
  have : IsProbabilityMeasure (μb.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  let tBlock : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) :=
    fun i ↦ WithLp.toLp 2 fun r ↦ t (emb i r)
  have hinner : ∀ y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card),
      ⟪ψ y, t⟫_ℝ = ∑ i : Fin M, ⟪y i, tBlock i⟫_ℝ := by
    intro y
    simp only [ψ, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsingle : ⟪EuclideanSpace.single (emb i r) (1 : ℝ), t⟫_ℝ = t (emb i r) := by
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.single, RCLike.inner_apply]
    rw [hsingle]
    simp only [RCLike.inner_apply, conj_trivial, tBlock]
    ring
  have hexp (y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) :
      Complex.exp ((⟪ψ y, t⟫_ℝ : ℝ) * Complex.I) =
        ∏ i : Fin M, Complex.exp ((⟪y i, tBlock i⟫_ℝ : ℝ) * Complex.I) := by
    rw [hinner y, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  change (∫ y, Complex.exp ((⟪ψ y, t⟫_ℝ : ℝ) * Complex.I) ∂μb) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin p))) t
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (yi : EuclideanSpace ℝ (Fin (G i).card)) ↦
      Complex.exp ((⟪yi, tBlock i⟫_ℝ : ℝ) * Complex.I))]
  have hfac (i : Fin M) :
      (∫ yi, Complex.exp ((⟪yi, tBlock i⟫_ℝ : ℝ) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (G i).card))) =
        Complex.exp (-((‖tBlock i‖ : ℂ) ^ 2) / 2) := by
    rw [← multivariateGaussian_zero_one (ι := Fin (G i).card),
      ← charFun_apply, charFun_multivariateGaussian Matrix.PosSemidef.one (tBlock i)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
    have hdot : (tBlock i).ofLp ⬝ᵥ (tBlock i).ofLp = ‖tBlock i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
    rw [hdot, Complex.ofReal_pow, neg_div]
  simp_rw [hfac, ← Complex.exp_sum]
  have hsum_r : ∑ i : Fin M, ‖tBlock i‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← sum_groupBlockNorm_sq_eq_norm_sq hG t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [groupBlockNorm_sq, EuclideanSpace.norm_sq_eq]
    have himg : Finset.univ.image (fun r : Fin (G i).card ↦ emb i r) = G i := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact (G i).orderEmbOfFin_mem rfl r
      · intro hj
        have hrange := Finset.range_orderEmbOfFin (G i) rfl
        have hj' : j ∈ Set.range (emb i) := by rw [hrange]; exact hj
        exact hj'
    calc ∑ r : Fin (G i).card, ‖(tBlock i) r‖ ^ 2
        = ∑ r : Fin (G i).card, (t (emb i r)) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ by simp [tBlock, Real.norm_eq_abs, sq_abs]
      _ = ∑ j ∈ Finset.univ.image (fun r : Fin (G i).card ↦ emb i r), (t j) ^ 2 :=
          (Finset.sum_image (f := fun j ↦ (t j) ^ 2)
            (fun a _ b _ hab ↦ (emb i).injective hab)).symm
      _ = ∑ j ∈ G i, (t j) ^ 2 := by rw [himg]
  have hsum_exp : (∑ i : Fin M, -((‖tBlock i‖ : ℂ) ^ 2) / 2) = -((‖t‖ : ℂ) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have hsum_c : (∑ i : Fin M, (‖tBlock i‖ : ℂ) ^ 2) = (‖t‖ : ℂ) ^ 2 := by exact_mod_cast hsum_r
    rw [hsum_c]
  rw [hsum_exp, ← multivariateGaussian_zero_one (ι := Fin p),
    charFun_multivariateGaussian Matrix.PosSemidef.one t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
  have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hdot, Complex.ofReal_pow, neg_div]

private lemma psi_apply_emb {p M : ℕ} {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) (i : Fin M) (r : Fin (G i).card) :
    (∑ i' : Fin M, ∑ r' : Fin (G i').card,
      (y i' r') • EuclideanSpace.single ((G i').orderEmbOfFin rfl r') (1 : ℝ))
      ((G i).orderEmbOfFin rfl r) = y i r := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have hne : ((G i).orderEmbOfFin rfl r) ≠ ((G i).orderEmbOfFin rfl r') :=
        fun h ↦ hr' ((G i).orderEmbOfFin rfl |>.injective h).symm
      simp [hne]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    have hne : ((G i).orderEmbOfFin rfl r) ≠ ((G i').orderEmbOfFin rfl r') := by
      intro heq
      have h1 : (G i).orderEmbOfFin rfl r ∈ G i := (G i).orderEmbOfFin_mem rfl r
      have h2 : (G i').orderEmbOfFin rfl r' ∈ G i' := (G i').orderEmbOfFin_mem rfl r'
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (hG.pairwise_disjoint hi'.symm) h1 h2
    simp [hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma map_pi_stdGaussian_to_stdGaussianMatrix (d n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun Y : Fin n → EuclideanSpace ℝ (Fin d) ↦ Matrix.of fun r k ↦ Y k r) =
      TauCeti.Probability.stdGaussianMatrix d n := by
  let μ0 : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦
    gaussianReal 0 1
  have h1 : (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      μ0.map (fun x k ↦ WithLp.toLp 2 (x k)) := by
    have hpi := (Measure.pi_map_pi (μ := fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦
      gaussianReal 0 1) (f := fun _ : Fin n ↦ (WithLp.toLp 2 : (Fin d → ℝ) →
        EuclideanSpace ℝ (Fin d))) (fun _ ↦ (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable))
    rw [hpi]
    congr 1; funext _
    exact (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  have h2 : μ0.map (fun x (q : Fin d × Fin n) ↦ x q.2 q.1) =
      Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hmeas_f : Measurable (fun (x : Fin n → Fin d → ℝ) (q : Fin d × Fin n) ↦ x q.2 q.1) := by
      fun_prop
    rw [Measure.map_apply hmeas_f (.univ_pi hs)]
    have hpre : (fun (x : Fin n → Fin d → ℝ) (q : Fin d × Fin n) ↦ x q.2 q.1) ⁻¹'
        Set.univ.pi s =
        Set.univ.pi fun k : Fin n ↦ Set.univ.pi fun r : Fin d ↦ s (r, k) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
      exact ⟨fun h k r ↦ h r k, fun h r k ↦ h k r⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  have h3 := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix d n).map_eq
  rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun Y : Fin n → EuclideanSpace ℝ (Fin d) ↦ Matrix.of fun r k ↦ Y k r) ∘
      (fun (x : Fin n → Fin d → ℝ) k ↦ WithLp.toLp 2 (x k)) =
      (fun z : Fin d × Fin n → ℝ ↦ Matrix.of fun r k ↦ z (r, k)) ∘
        (fun x (q : Fin d × Fin n) ↦ x q.2 q.1) := by
    funext x; ext r k; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h2]
  exact h3

private lemma map_blockMat_stdGaussian {n p M : ℕ} {G : Fin M → Finset (Fin p)} (i : Fin M) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
          Matrix.of fun r : Fin (G i).card ↦ fun k : Fin n ↦ X k ((G i).orderEmbOfFin rfl r)) =
      TauCeti.Probability.stdGaussianMatrix (G i).card n := by
  let emb : Fin (G i).card → Fin p := (G i).orderEmbOfFin rfl
  have hemb_inj : Function.Injective emb := ((G i).orderEmbOfFin rfl).injective
  have hmarg : (stdGaussian (EuclideanSpace ℝ (Fin p))).map
      (fun x ↦ WithLp.toLp 2 fun r : Fin (G i).card ↦ x (emb r)) =
      stdGaussian (EuclideanSpace ℝ (Fin (G i).card)) := by
    rw [← multivariateGaussian_zero_one (ι := Fin p),
      TauCeti.Probability.map_comp_multivariateGaussian 0 Matrix.PosSemidef.one emb]
    have h0 : WithLp.toLp 2 (fun r ↦ (0 : EuclideanSpace ℝ (Fin p)) (emb r)) =
        (0 : EuclideanSpace ℝ (Fin (G i).card)) := by ext r; rfl
    have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).submatrix emb emb = 1 := by
      ext a b; simp [Matrix.one_apply, hemb_inj.eq_iff]
    rw [h0, h1, multivariateGaussian_zero_one]
  have hpi : (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map
      (fun X k ↦ WithLp.toLp 2 fun r : Fin (G i).card ↦ X k (emb r)) =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin (G i).card)) := by
    have hmp := (Measure.pi_map_pi (μ := fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
      (f := fun _ : Fin n ↦ fun x : EuclideanSpace ℝ (Fin p) ↦
        WithLp.toLp 2 fun r : Fin (G i).card ↦ x (emb r))
      (fun _ ↦ by fun_prop)).symm
    rw [← hmp]
    congr 1; funext _; exact hmarg
  have hmat := map_pi_stdGaussian_to_stdGaussianMatrix (G i).card n
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop)] at hmat
  exact hmat

/-- **Lemma 5.4** (`L1Interpolation.tex`, `Lemma \ref{lemma noise interpol group Lasso}`):
uniform lower bound on `inf_{v ∈ S^{n-1}} ‖∑ k, v k • X k‖_{GL}*` under isotropic Gaussian
design. -/
theorem groupLasso_dual_inf_lower_bound {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G)
    (hp : 32 * (n : ℝ) * Real.log (6 * Real.sqrt 2 *
      (2 * Real.sqrt n + Real.sqrt (groupImbalance hM G))) ≤ p) :
    1 - Real.exp (-(p : ℝ) / 32) - Real.exp (-(n : ℝ) / 2 + Real.log M) ≤
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).real
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt (groupMinSize hM G : ℝ) / (2 * Real.sqrt 2) ≤
              dualNorm (groupLassoSeminorm G) (∑ i : Fin n, v i • X i)} := by
  let P := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  let dMin := groupMinSize hM G
  let dMax := groupMaxSize hM G
  let W := groupImbalance hM G
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (groupMinSize_pos hM hG)
  have hdMin_ge1 : (1 : ℝ) ≤ (dMin : ℝ) := by exact_mod_cast one_le_groupMinSize hM hG
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := Nat.cast_pos.mpr (groupMaxSize_pos hM hG)
  have hdMin_le_dMax : (dMin : ℝ) ≤ (dMax : ℝ) := by
    exact_mod_cast (groupMinSize_le_card hM G ⟨0, hM⟩).trans (card_le_groupMaxSize hM G ⟨0, hM⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ε : ℝ := Real.sqrt dMin / (2 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt dMax))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsqrt_le : Real.sqrt dMin ≤ 2 * Real.sqrt n + Real.sqrt dMax := by
      have h1 : Real.sqrt dMin ≤ Real.sqrt dMax := Real.sqrt_le_sqrt hdMin_le_dMax
      linarith [Real.sqrt_nonneg n]
    have h2 : 1 ≤ 2 * Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    calc Real.sqrt dMin ≤ 1 * (2 * Real.sqrt n + Real.sqrt dMax) := by linarith
      _ ≤ (2 * Real.sqrt 2) * (2 * Real.sqrt n + Real.sqrt dMax) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  obtain ⟨Nnet, hN_sub, hN_cov, hN_card⟩ := exists_sphere_eps_net_three_div n hε0 hε1
  have hsingle_v : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      P.real {X : Fin n → EuclideanSpace ℝ (Fin p) |
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
          Real.sqrt ((dMin : ℝ) / 2)} ≤
      Real.exp (-(p : ℝ) / 16) := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hv_sq : ∑ k : Fin n, v k ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    let B : Set (EuclideanSpace ℝ (Fin p)) :=
      {g | dualNorm (groupLassoSeminorm G) g ≤ Real.sqrt ((dMin : ℝ) / 2)}
    have hB_meas : MeasurableSet B :=
      (isClosed_le (continuous_dualNorm_groupLassoSeminorm hM hG) continuous_const).measurableSet
    have hpre : {X : Fin n → EuclideanSpace ℝ (Fin p) |
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
          Real.sqrt ((dMin : ℝ) / 2)} =
        (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ k : Fin n, v k • X k) ⁻¹' B := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) hB_meas, map_sum_smul_stdGaussian hv_sq]
    let μb := Measure.pi fun i : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin (G i).card))
    let ψ : (∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) → EuclideanSpace ℝ (Fin p) :=
      fun y ↦ ∑ i : Fin M, ∑ r : Fin (G i).card,
        (y i r) • EuclideanSpace.single ((G i).orderEmbOfFin rfl r) 1
    rw [← map_blocks_stdGaussian hG, map_measureReal_apply (by fun_prop) hB_meas]
    have hpre_ψ : ψ ⁻¹' B =
        ⋂ i : Fin M, (fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦ ‖y i‖ ^ 2) ⁻¹'
          Set.Iic ((dMin : ℝ) / 2) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_Iic, B, Set.mem_ofPred_eq,
        dualNorm_groupLassoSeminorm hM hG]
      have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have hblock_eq : ∀ i : Fin M, groupBlockNorm (G i) (ψ y) = ‖y i‖ := by
        intro i
        rw [← Real.sqrt_sq (groupBlockNorm_nonneg _ _), ← Real.sqrt_sq (norm_nonneg _),
          groupBlockNorm_sq, EuclideanSpace.norm_sq_eq]
        congr 1
        have himg : Finset.univ.image (fun r : Fin (G i).card ↦
            (G i).orderEmbOfFin rfl r) = G i := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩; exact (G i).orderEmbOfFin_mem rfl r
          · intro hj
            have hrange := Finset.range_orderEmbOfFin (G i) rfl
            have hj' : j ∈ Set.range ((G i).orderEmbOfFin rfl) := by rw [hrange]; exact hj
            exact hj'
        calc ∑ j ∈ G i, (ψ y j) ^ 2
            = ∑ j ∈ Finset.univ.image (fun r : Fin (G i).card ↦ (G i).orderEmbOfFin rfl r),
                (ψ y j) ^ 2 := by rw [himg]
          _ = ∑ r : Fin (G i).card, (ψ y ((G i).orderEmbOfFin rfl r)) ^ 2 :=
              Finset.sum_image (fun a _ b _ hab ↦ ((G i).orderEmbOfFin rfl).injective hab)
          _ = ∑ r : Fin (G i).card, ‖(y i) r‖ ^ 2 :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [psi_apply_emb hG y i r]; simp [Real.norm_eq_abs, sq_abs]
      refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sup'_le hM_ne _ fun i _ ↦ ?_⟩
      · have hi : groupBlockNorm (G i) (ψ y) ≤ Real.sqrt ((dMin : ℝ) / 2) :=
          (Finset.le_sup' (fun k ↦ groupBlockNorm (G k) (ψ y)) (Finset.mem_univ i)).trans h
        rw [← hblock_eq i]
        have hpow := pow_le_pow_left₀ (groupBlockNorm_nonneg _ _) hi 2
        rwa [Real.sq_sqrt (by positivity)] at hpow
      · rw [hblock_eq i, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (h i)
    rw [hpre_ψ]
    have hindep_coord : iIndepFun (fun i (y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) ↦
        y i) μb :=
      iIndepFun_pi (fun i ↦ aemeasurable_id)
    have hindep_sq : iIndepFun (fun i (y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card)) ↦
        ‖y i‖ ^ 2) μb :=
      hindep_coord.comp (fun i (z : EuclideanSpace ℝ (Fin (G i).card)) ↦ ‖z‖ ^ 2)
        (fun i ↦ by fun_prop)
    have hprod_enn : μb (⋂ i : Fin M,
        (fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦ ‖y i‖ ^ 2) ⁻¹'
          Set.Iic ((dMin : ℝ) / 2)) =
        ∏ i : Fin M, μb ((fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦
          ‖y i‖ ^ 2) ⁻¹' Set.Iic ((dMin : ℝ) / 2)) :=
      hindep_sq.meas_iInter fun i ↦ ⟨Set.Iic ((dMin : ℝ) / 2), measurableSet_Iic, rfl⟩
    rw [measureReal_def, hprod_enn, ENNReal.toReal_prod]
    have hfac_le : ∀ i : Fin M, (μb ((fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦
        ‖y i‖ ^ 2) ⁻¹' Set.Iic ((dMin : ℝ) / 2))).toReal ≤
        Real.exp (-((G i).card : ℝ) / 16) := by
      intro i
      have hmp := measurePreserving_eval
        (fun i : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin (G i).card))) i
      have hmeas_sq : MeasurableSet {z : EuclideanSpace ℝ (Fin (G i).card) |
          ‖z‖ ^ 2 ≤ (dMin : ℝ) / 2} :=
        (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
      have hpre_eval : (fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦
          ‖y i‖ ^ 2) ⁻¹' Set.Iic ((dMin : ℝ) / 2) =
          Function.eval i ⁻¹' {z : EuclideanSpace ℝ (Fin (G i).card) |
            ‖z‖ ^ 2 ≤ (dMin : ℝ) / 2} := rfl
      rw [hpre_eval, hmp.measure_preimage hmeas_sq.nullMeasurableSet, ← measureReal_def]
      have hcard_pos : 0 < (G i).card := Finset.card_pos.mpr (hG.nonempty i)
      have hchi := measureReal_chiSquared_le_sub_le hcard_pos
        (t := ((G i).card : ℝ) / 16) (by positivity)
      have hval : ((G i).card : ℝ) - 2 * Real.sqrt (((G i).card : ℝ) * (((G i).card : ℝ) / 16)) =
          ((G i).card : ℝ) / 2 := by
        have h1 : ((G i).card : ℝ) * (((G i).card : ℝ) / 16) = (((G i).card : ℝ) / 4) ^ 2 := by
          ring
        rw [h1, Real.sqrt_sq (by positivity)]; ring
      rw [hval, ← neg_div] at hchi
      have hsub : {z : EuclideanSpace ℝ (Fin (G i).card) | ‖z‖ ^ 2 ≤ (dMin : ℝ) / 2} ⊆
          {z : EuclideanSpace ℝ (Fin (G i).card) | ‖z‖ ^ 2 ≤ ((G i).card : ℝ) / 2} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        have hcard_ge : (dMin : ℝ) ≤ ((G i).card : ℝ) := by
          exact_mod_cast groupMinSize_le_card hM G i
        linarith
      exact (measureReal_mono hsub).trans hchi
    calc ∏ i : Fin M, (μb ((fun y : ∀ i : Fin M, EuclideanSpace ℝ (Fin (G i).card) ↦
            ‖y i‖ ^ 2) ⁻¹' Set.Iic ((dMin : ℝ) / 2))).toReal
        ≤ ∏ i : Fin M, Real.exp (-((G i).card : ℝ) / 16) := by
          gcongr with i _
          exact hfac_le i
      _ = Real.exp (∑ i : Fin M, -((G i).card : ℝ) / 16) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(p : ℝ) / 16) := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
          have hsum_c : (∑ i : Fin M, ((G i).card : ℝ)) = (p : ℝ) := by
            exact_mod_cast sum_card_eq_of_isGroupPartition hG
          rw [hsum_c]
  let E_net : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    ⋃ v ∈ Nnet, {X | dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
      Real.sqrt ((dMin : ℝ) / 2)}
  have hE_net_prob : P.real E_net ≤ Real.exp (-(p : ℝ) / 32) := by
    have hunion : P.real E_net ≤ ∑ v ∈ Nnet, P.real {X |
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
          Real.sqrt ((dMin : ℝ) / 2)} :=
      measureReal_biUnion_finset_le _ _
    have hsum : ∑ v ∈ Nnet, P.real {X |
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
          Real.sqrt ((dMin : ℝ) / 2)} ≤
        (Nnet.card : ℝ) * Real.exp (-(p : ℝ) / 16) := by
      calc ∑ v ∈ Nnet, P.real {X |
              dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) ≤
                Real.sqrt ((dMin : ℝ) / 2)}
          ≤ ∑ _v ∈ Nnet, Real.exp (-(p : ℝ) / 16) :=
            Finset.sum_le_sum fun v hv ↦ hsingle_v v (hN_sub hv)
        _ = (Nnet.card : ℝ) * Real.exp (-(p : ℝ) / 16) := by simp
    have hratio : 3 / ε ≤ 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W) := by
      have hdMin_sqrt_ge : 1 ≤ Real.sqrt dMin := Real.one_le_sqrt.mpr hdMin_ge1
      have hdiv_n : Real.sqrt n / Real.sqrt dMin ≤ Real.sqrt n :=
        div_le_self (Real.sqrt_nonneg n) hdMin_sqrt_ge
      have hdiv_W : Real.sqrt dMax / Real.sqrt dMin = Real.sqrt W := by
        dsimp only [W]
        rw [groupImbalance_def, Real.sqrt_div hdMax_pos.le]
      calc 3 / ε
          = 6 * Real.sqrt 2 * (2 * (Real.sqrt n / Real.sqrt dMin) +
              Real.sqrt dMax / Real.sqrt dMin) := by
            dsimp [ε]
            field_simp [(Real.sqrt_pos.mpr hdMin_pos).ne']
            ring
        _ ≤ 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W) := by
            rw [hdiv_W]
            have hsq2 : 0 ≤ 6 * Real.sqrt 2 := by positivity
            linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * (Real.sqrt n / Real.sqrt dMin) +
              Real.sqrt W ≤ 2 * Real.sqrt n + Real.sqrt W) hsq2]
    let A : ℝ := 6 * Real.sqrt 2 * (2 * Real.sqrt n + Real.sqrt W)
    have hA_gt1 : 1 < A := by
      have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have h2 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
      have h3 : 0 ≤ Real.sqrt W := Real.sqrt_nonneg W
      dsimp [A]; nlinarith
    have hpow : (Nnet.card : ℝ) ≤ Real.exp ((n : ℝ) * Real.log A) := by
      calc (Nnet.card : ℝ) ≤ (3 / ε) ^ n := hN_card
        _ ≤ A ^ n := pow_le_pow_left₀ (by positivity) hratio n
        _ = Real.exp ((n : ℝ) * Real.log A) := by
            rw [← Real.rpow_natCast A n, Real.rpow_def_of_pos (by linarith)]
            ring_nf
    calc P.real E_net
        ≤ (Nnet.card : ℝ) * Real.exp (-(p : ℝ) / 16) := hunion.trans hsum
      _ ≤ Real.exp ((n : ℝ) * Real.log A) * Real.exp (-(p : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log A - (p : ℝ) / 16) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(p : ℝ) / 32) := by
          refine Real.exp_le_exp.mpr ?_
          have hp' : 32 * (n : ℝ) * Real.log A ≤ (p : ℝ) := hp
          linarith
  let blockMat : ∀ i : Fin M, (Fin n → EuclideanSpace ℝ (Fin p)) →
      Matrix (Fin (G i).card) (Fin n) ℝ :=
    fun i X ↦ Matrix.of fun r k ↦ X k ((G i).orderEmbOfFin rfl r)
  let E_op : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    ⋃ i : Fin M, {X | 2 * Real.sqrt n + Real.sqrt dMax <
      ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖}
  have hE_op_prob : P.real E_op ≤ Real.exp (-(n : ℝ) / 2 + Real.log M) := by
    have hunion : P.real E_op ≤ ∑ i : Fin M, P.real {X |
        2 * Real.sqrt n + Real.sqrt dMax <
          ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖} :=
      measureReal_iUnion_fintype_le _
    have hsingle_i : ∀ i : Fin M, P.real {X |
        2 * Real.sqrt n + Real.sqrt dMax <
          ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖} ≤
        Real.exp (-(n : ℝ) / 2) := by
      intro i
      let T : Set (Matrix (Fin (G i).card) (Fin n) ℝ) :=
        {Z | 2 * Real.sqrt n + Real.sqrt dMax < ‖Z.toEuclideanLin.toContinuousLinearMap‖}
      have hT_meas : MeasurableSet T := by
        let φ : (Fin (G i).card × Fin n → ℝ) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (G i).card)) :=
          { toFun := fun x ↦ (Matrix.of fun r k ↦ x (r, k)).toEuclideanLin.toContinuousLinearMap
            map_add' := fun x y ↦ by ext v r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x ↦ by ext v r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
        have hcont_φ : Continuous (fun x ↦ ‖φ x‖) :=
          continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
        let invMap : Matrix (Fin (G i).card) (Fin n) ℝ → (Fin (G i).card × Fin n → ℝ) :=
          fun Z q ↦ Z q.1 q.2
        have hmeas_inv : Measurable invMap := by fun_prop
        have hT_eq : T = invMap ⁻¹' {x | 2 * Real.sqrt n + Real.sqrt dMax < ‖φ x‖} := by
          ext Z
          have hof : (Matrix.of fun r k ↦ Z r k) = Z := by ext r k; rfl
          simp [T, invMap, φ, hof]
        rw [hT_eq]
        exact (isOpen_lt continuous_const hcont_φ).measurableSet.preimage hmeas_inv
      have hpre : {X : Fin n → EuclideanSpace ℝ (Fin p) |
          2 * Real.sqrt n + Real.sqrt dMax <
            ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖} =
          blockMat i ⁻¹' T := rfl
      have hmeas_b : Measurable (blockMat i) := by fun_prop
      rw [hpre, ← map_measureReal_apply hmeas_b hT_meas, map_blockMat_stdGaussian i]
      have htail := measureReal_opNorm_stdGaussianMatrix_gt_le (G i).card n
        (u := Real.sqrt n) (Real.sqrt_nonneg n)
      have hsub : T ⊆ {Z : Matrix (Fin (G i).card) (Fin n) ℝ |
          Real.sqrt (G i).card + Real.sqrt n + Real.sqrt n <
            ‖Z.toEuclideanLin.toContinuousLinearMap‖} := by
        intro Z hZ
        simp only [T, Set.mem_ofPred_eq] at hZ ⊢
        have hle : Real.sqrt (G i).card ≤ Real.sqrt dMax :=
          Real.sqrt_le_sqrt (by exact_mod_cast card_le_groupMaxSize hM G i)
        linarith
      calc (TauCeti.Probability.stdGaussianMatrix (G i).card n).real T
          ≤ (TauCeti.Probability.stdGaussianMatrix (G i).card n).real
              {Z | Real.sqrt (G i).card + Real.sqrt n + Real.sqrt n <
                ‖Z.toEuclideanLin.toContinuousLinearMap‖} := measureReal_mono hsub
        _ ≤ Real.exp (-(Real.sqrt n) ^ 2 / 2) := htail
        _ = Real.exp (-(n : ℝ) / 2) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    calc P.real E_op
        ≤ ∑ i : Fin M, P.real {X | 2 * Real.sqrt n + Real.sqrt dMax <
            ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖} := hunion
      _ ≤ ∑ _i : Fin M, Real.exp (-(n : ℝ) / 2) := Finset.sum_le_sum fun i _ ↦ hsingle_i i
      _ = (M : ℝ) * Real.exp (-(n : ℝ) / 2) := by simp
      _ = Real.exp (-(n : ℝ) / 2 + Real.log M) := by
          rw [add_comm, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hM)]
  let E_good : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) ≤
        dualNorm (groupLassoSeminorm G) (∑ i : Fin n, v i • X i)}
  have hcover : Set.univ ⊆ E_good ∪ (E_net ∪ E_op) := by
    intro X _
    by_cases hnet : X ∈ E_net
    · exact Or.inr (Or.inl hnet)
    by_cases hop : X ∈ E_op
    · exact Or.inr (Or.inr hop)
    refine Or.inl fun v hv ↦ ?_
    have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    obtain ⟨w, hw_mem, hvw⟩ := hN_cov v hv_mem
    have hw_gt : Real.sqrt ((dMin : ℝ) / 2) <
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, w k • X k) := by
      by_contra hle; push Not at hle
      exact hnet (Set.mem_iUnion₂.mpr ⟨w, hw_mem, hle⟩)
    have hop_le : ∀ i : Fin M,
        ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖ ≤
          2 * Real.sqrt n + Real.sqrt dMax := by
      intro i
      by_contra hlt; push Not at hlt
      exact hop (Set.mem_iUnion.mpr ⟨i, hlt⟩)
    have hbdd_fn : ∀ u : Fin n → ℝ, BddAbove {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin p),
        groupLassoSeminorm G x ≤ 1 ∧ t = ⟪∑ k : Fin n, u k • X k, x⟫_ℝ} := fun u ↦
      dualNorm_bddAbove_of_coercive
        ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩ _
    have hsplit : ∑ k : Fin n, w k • X k =
        (∑ k : Fin n, v k • X k) + ∑ k : Fin n, (w k - v k) • X k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, add_sub_cancel]
    have htri : dualNorm (groupLassoSeminorm G) (∑ k : Fin n, w k • X k) ≤
        dualNorm (groupLassoSeminorm G) (∑ k : Fin n, v k • X k) +
          dualNorm (groupLassoSeminorm G) (∑ k : Fin n, (w k - v k) • X k) := by
      rw [hsplit]
      exact dualNorm_add_le (hbdd_fn v) (hbdd_fn (fun k ↦ w k - v k))
    have hdiff_le : dualNorm (groupLassoSeminorm G) (∑ k : Fin n, (w k - v k) • X k) ≤
        ε * (2 * Real.sqrt n + Real.sqrt dMax) := by
      rw [dualNorm_groupLassoSeminorm hM hG]
      have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      refine Finset.sup'_le hM_ne _ fun i _ ↦ ?_
      have hblock_norm : groupBlockNorm (G i) (∑ k : Fin n, (w k - v k) • X k) =
          ‖(blockMat i X).toEuclideanLin (w - v)‖ := by
        rw [← Real.sqrt_sq (groupBlockNorm_nonneg _ _), ← Real.sqrt_sq (norm_nonneg _),
          groupBlockNorm_sq, EuclideanSpace.norm_sq_eq]
        congr 1
        have himg : Finset.univ.image (fun r : Fin (G i).card ↦
            (G i).orderEmbOfFin rfl r) = G i := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩; exact (G i).orderEmbOfFin_mem rfl r
          · intro hj
            have hrange := Finset.range_orderEmbOfFin (G i) rfl
            have hj' : j ∈ Set.range ((G i).orderEmbOfFin rfl) := by rw [hrange]; exact hj
            exact hj'
        have hcoord : ∀ r : Fin (G i).card,
            (∑ k : Fin n, (w k - v k) • X k) ((G i).orderEmbOfFin rfl r) =
            ((blockMat i X).toEuclideanLin (w - v)) r := fun r ↦ by
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            blockMat, Matrix.of_apply, PiLp.sub_apply]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        calc ∑ j ∈ G i, (∑ k : Fin n, (w k - v k) • X k) j ^ 2
            = ∑ j ∈ Finset.univ.image (fun r : Fin (G i).card ↦ (G i).orderEmbOfFin rfl r),
                (∑ k : Fin n, (w k - v k) • X k) j ^ 2 := by rw [himg]
          _ = ∑ r : Fin (G i).card,
                (∑ k : Fin n, (w k - v k) • X k) ((G i).orderEmbOfFin rfl r) ^ 2 :=
              Finset.sum_image (fun a _ b _ hab ↦ ((G i).orderEmbOfFin rfl).injective hab)
          _ = ∑ r : Fin (G i).card, ‖((blockMat i X).toEuclideanLin (w - v)) r‖ ^ 2 :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [hcoord r]; simp [Real.norm_eq_abs, sq_abs]
      rw [hblock_norm]
      calc ‖(blockMat i X).toEuclideanLin (w - v)‖
          ≤ ‖(blockMat i X).toEuclideanLin.toContinuousLinearMap‖ * ‖w - v‖ :=
            (blockMat i X).toEuclideanLin.toContinuousLinearMap.le_opNorm (w - v)
        _ ≤ (2 * Real.sqrt n + Real.sqrt dMax) * ε := by
            rw [norm_sub_rev]
            exact mul_le_mul (hop_le i) hvw (norm_nonneg _) (by positivity)
        _ = ε * (2 * Real.sqrt n + Real.sqrt dMax) := mul_comm _ _
    have hε_prod : ε * (2 * Real.sqrt n + Real.sqrt dMax) =
        Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2) := by
      dsimp [ε]
      field_simp [(by positivity : 2 * Real.sqrt n + Real.sqrt dMax ≠ 0)]
    have hsqrt_half : Real.sqrt ((dMin : ℝ) / 2) =
        2 * (Real.sqrt (dMin : ℝ) / (2 * Real.sqrt 2)) := by
      rw [Real.sqrt_div hdMin_pos.le 2]; ring
    linarith [hw_gt, htri, hdiff_le, hε_prod, hsqrt_half]
  have huniv : 1 ≤ P.real E_good + P.real E_net + P.real E_op := by
    have h1 : (1 : ℝ) = P.real Set.univ := probReal_univ.symm
    have h2 : P.real Set.univ ≤ P.real (E_good ∪ (E_net ∪ E_op)) := measureReal_mono hcover
    have h3 : P.real (E_good ∪ (E_net ∪ E_op)) ≤ P.real E_good + P.real (E_net ∪ E_op) :=
      measureReal_union_le _ _
    have h4 : P.real (E_net ∪ E_op) ≤ P.real E_net + P.real E_op := measureReal_union_le _ _
    linarith
  linarith [hE_net_prob, hE_op_prob]

end DualInfLowerBound

/-! ### 2. Step 5: Subdifferential Bounds `Δ` and `Δ̄` -/
section SubdifferentialBounds

private lemma exists_mem_subdiffLowerSet {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) {r : ℝ} (hr : 1 / Real.sqrt M ≤ r) :
    (subdiffLowerSet (groupLassoSeminorm G)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) r).Nonempty := by
  choose j₀ hj₀ using fun i ↦ hG.nonempty i
  let h : EuclideanSpace ℝ (Fin p) :=
    ∑ i : Fin M, ((1 : ℝ) / (M : ℝ)) • EuclideanSpace.single (j₀ i) 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh_apply : ∀ i : Fin M, ∀ j ∈ G i, h j = if j = j₀ i then 1 / (M : ℝ) else 0 := by
    intro i j hj
    simp only [h, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.single]
    rw [Finset.sum_eq_single i]
    · by_cases hjj : j = j₀ i
      · subst hjj; simp
      · simp [hjj]
    · intro i' _ hi'
      have hne : j ≠ j₀ i' := fun heq ↦ by
        rw [heq] at hj
        exact Finset.disjoint_left.mp (hG.pairwise_disjoint hi'.symm) hj (hj₀ i')
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hblock : ∀ i : Fin M, groupBlockNorm (G i) h = 1 / (M : ℝ) := by
    intro i
    rw [groupBlockNorm_def]
    have hsum : ∑ j ∈ G i, (h j) ^ 2 = (1 / (M : ℝ)) ^ 2 := by
      rw [Finset.sum_eq_single (j₀ i)]
      · rw [hh_apply i (j₀ i) (hj₀ i)]; simp
      · intro j hj hne
        rw [hh_apply i j hj]; simp [hne]
      · intro hnot; exact (hnot (hj₀ i)).elim
    rw [hsum, Real.sqrt_sq (by positivity)]
  refine ⟨h, (mem_subdiffLowerSet_iff ..).mpr ⟨?_, ?_⟩⟩
  · rw [predNorm_stdGaussian, ← Real.sqrt_sq (norm_nonneg h),
      ← sum_groupBlockNorm_sq_eq_norm_sq hG h]
    simp_rw [hblock]
    have hsum : ∑ _i : Fin M, (1 / (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hsum, Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact hr
  · rw [groupLassoSeminorm_apply]
    simp_rw [hblock]
    simp [hM_pos.ne']

/-- Lower subdifferential constant bound (`Δ(r, h*) ≥ 1 / 2`) for `s`-group sparse `hStar`
whenever `1 / √M ≤ r` and `2 √s r ≤ 1 / 2`. -/
theorem groupLasso_subdiffLower_ge_half {p M s : ℕ} (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {r : ℝ} (hr_lb : 1 / Real.sqrt M ≤ r)
    {hStar : EuclideanSpace ℝ (Fin p)} (hsp : IsGroupSparse G s hStar)
    (hsr : 2 * Real.sqrt s * r ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ subdiffLower (groupLassoSeminorm G)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) r hStar := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let N := groupLassoSeminorm G
  let I : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0
  have hI_card : I.card ≤ s := (isGroupSparse_iff G s hStar).mp hsp
  have hne := exists_mem_subdiffLowerSet hM hG hr_lb
  have hbdd_dual : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin p), N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} :=
    fun g _ ↦ dualNorm_bddAbove_of_coercive
      ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩ g
  refine le_subdiffLower_of_forall_exists hne hbdd_dual fun h hh ↦ ?_
  rw [mem_subdiffLowerSet_iff, predNorm_stdGaussian] at hh
  let blockDir : Fin M → EuclideanSpace ℝ (Fin p) := fun i ↦
    if groupBlockNorm (G i) hStar ≠ 0 then
      (groupBlockNorm (G i) hStar)⁻¹ • groupProj (G i) hStar
    else if groupBlockNorm (G i) h ≠ 0 then
      (groupBlockNorm (G i) h)⁻¹ • groupProj (G i) h
    else 0
  let g : EuclideanSpace ℝ (Fin p) := ∑ i : Fin M, blockDir i
  have hdisj : ∀ i k : Fin M, k ≠ i → groupBlockNorm (G i) (blockDir k) = 0 := by
    intro i k hk
    dsimp [blockDir]
    by_cases h1 : groupBlockNorm (G k) hStar ≠ 0
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      rw [groupBlockNorm_smul, groupBlockNorm_groupProj_of_disjoint (hG.pairwise_disjoint hk.symm),
        mul_zero]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : groupBlockNorm (G k) h ≠ 0
      · simp only [h2, not_false_eq_true, ↓reduceIte]
        rw [groupBlockNorm_smul,
          groupBlockNorm_groupProj_of_disjoint (hG.pairwise_disjoint hk.symm), mul_zero]
      · simp only [h2, ↓reduceIte, groupBlockNorm_zero]
  have hg_j : ∀ i : Fin M, ∀ j ∈ G i, g j = blockDir i j := fun i j hj ↦ by
    simp only [g, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · intro k _ hk
      exact (groupBlockNorm_eq_zero_iff (G i) (blockDir k)).mp (hdisj i k hk) j hj
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hblock_g : ∀ i : Fin M, groupBlockNorm (G i) g =
      if groupBlockNorm (G i) hStar ≠ 0 ∨ groupBlockNorm (G i) h ≠ 0 then 1 else 0 := by
    intro i
    have hg_eq : ∑ j ∈ G i, (g j) ^ 2 = ∑ j ∈ G i, (blockDir i j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hg_j i j hj]
    rw [groupBlockNorm_def, hg_eq, ← groupBlockNorm_def]
    dsimp [blockDir]
    by_cases h1 : groupBlockNorm (G i) hStar ≠ 0
    · simp only [h1, not_false_eq_true, true_or, ↓reduceIte]
      rw [groupBlockNorm_smul, abs_of_pos (inv_pos.mpr
          (lt_of_le_of_ne (groupBlockNorm_nonneg _ _) h1.symm)),
        groupBlockNorm_groupProj_eq, inv_mul_cancel₀ h1]
    · simp only [h1, false_or, ↓reduceIte]
      by_cases h2 : groupBlockNorm (G i) h ≠ 0
      · simp only [h2, not_false_eq_true, ↓reduceIte]
        rw [groupBlockNorm_smul, abs_of_pos (inv_pos.mpr
            (lt_of_le_of_ne (groupBlockNorm_nonneg _ _) h2.symm)),
          groupBlockNorm_groupProj_eq, inv_mul_cancel₀ h2]
      · simp only [h2, ↓reduceIte, groupBlockNorm_zero]
  have hg_mem : g ∈ normSubdiff N hStar := by
    refine (mem_normSubdiff_iff N hStar g).mpr ⟨?_, ?_⟩
    · rw [dualNorm_groupLassoSeminorm hM hG]
      exact Finset.sup'_le ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _ fun i _ ↦ by
        rw [hblock_g i]; split_ifs <;> norm_num
    · rw [← sum_group_inner_eq_inner hG g hStar, groupLassoSeminorm_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hg_j i j hj]]
      by_cases h1 : groupBlockNorm (G i) hStar = 0
      · have hj0 := (groupBlockNorm_eq_zero_iff (G i) hStar).mp h1
        rw [h1]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j hj, mul_zero]
      · have hdir : ∀ j ∈ G i, blockDir i j = (groupBlockNorm (G i) hStar)⁻¹ * hStar j := by
          intro j hj
          simp [blockDir, h1, hj]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hdir j hj]]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← sq, ← groupBlockNorm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ h1, one_mul]
  refine ⟨g, hg_mem, ?_⟩
  rw [← sum_group_inner_eq_inner hG g h]
  have hcompl_eq : ∑ i ∈ Finset.univ \ I, ∑ j ∈ G i, g j * h j =
      ∑ i ∈ Finset.univ \ I, groupBlockNorm (G i) h := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : groupBlockNorm (G i) hStar = 0 := by
      have hi' : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi'
      exact hi'
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hg_j i j hj]]
    by_cases h2 : groupBlockNorm (G i) h = 0
    · have hj0 := (groupBlockNorm_eq_zero_iff (G i) h).mp h2
      rw [h2]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j hj, mul_zero]
    · have hdir : ∀ j ∈ G i, blockDir i j = (groupBlockNorm (G i) h)⁻¹ * h j := by
        intro j hj
        simp [blockDir, hi_not, h2, hj]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hdir j hj]]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← sq, ← groupBlockNorm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ h2, one_mul]
  have hI_bound : ∑ i ∈ I, ∑ j ∈ G i, g j * h j ≥ -∑ i ∈ I, groupBlockNorm (G i) h := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs := abs_sum_mul_le_groupBlockNorm (G i) g h
    have hle1 : groupBlockNorm (G i) g ≤ 1 := by rw [hblock_g i]; split_ifs <;> norm_num
    have hmul : groupBlockNorm (G i) g * groupBlockNorm (G i) h ≤ 1 * groupBlockNorm (G i) h :=
      mul_le_mul_of_nonneg_right hle1 (groupBlockNorm_nonneg (G i) h)
    linarith [(abs_le.mp (habs.trans hmul)).1]
  have hsplit_sum : ∑ i : Fin M, ∑ j ∈ G i, g j * h j =
      (∑ i ∈ Finset.univ \ I, ∑ j ∈ G i, g j * h j) + ∑ i ∈ I, ∑ j ∈ G i, g j * h j :=
    (Finset.sum_sdiff (Finset.subset_univ I)).symm
  have hnorm_split : ∑ i : Fin M, groupBlockNorm (G i) h =
      (∑ i ∈ Finset.univ \ I, groupBlockNorm (G i) h) + ∑ i ∈ I, groupBlockNorm (G i) h :=
    (Finset.sum_sdiff (Finset.subset_univ I)).symm
  have hcs : ∑ i ∈ I, groupBlockNorm (G i) h ≤ Real.sqrt s * r := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ ↦ (1 : ℝ)) (fun i ↦ groupBlockNorm (G i) h)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : Real.sqrt I.card ≤ Real.sqrt s := Real.sqrt_le_sqrt (by exact_mod_cast hI_card)
    have h3 : Real.sqrt (∑ i ∈ I, groupBlockNorm (G i) h ^ 2) ≤ r := by
      have hsum_le : ∑ i ∈ I, groupBlockNorm (G i) h ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← sum_groupBlockNorm_sq_eq_norm_sq hG h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          fun _ _ _ ↦ sq_nonneg _
      exact (Real.sqrt_le_sqrt hsum_le).trans ((Real.sqrt_sq (norm_nonneg h)).le.trans hh.1)
    calc ∑ i ∈ I, groupBlockNorm (G i) h
        ≤ Real.sqrt I.card * Real.sqrt (∑ i ∈ I, groupBlockNorm (G i) h ^ 2) := h1
      _ ≤ Real.sqrt s * r :=
          mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg s)
  have hN1 : ∑ i : Fin M, groupBlockNorm (G i) h = 1 := by
    rw [← groupLassoSeminorm_apply]; exact hh.2
  linarith [hsplit_sum, hcompl_eq, hI_bound, hnorm_split, hN1, hcs, hsr]

/-- Upper subdifferential constant bound (`Δ̄(r, h*) ≤ √s r`) for `s`-group sparse `hStar`. -/
theorem groupLasso_subdiffUpper_le {p M s : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) {r : ℝ} (hr : 0 ≤ r)
    {hStar : EuclideanSpace ℝ (Fin p)} (hsp : IsGroupSparse G s hStar) :
    subdiffUpper (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) r hStar ≤
      Real.sqrt s * r := by
  let N := groupLassoSeminorm G
  have hbdd_dual : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin p), N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} :=
    fun g _ ↦ dualNorm_bddAbove_of_coercive
      ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩ g
  refine subdiffUpper_le_of_forall_exists (mul_nonneg (Real.sqrt_nonneg s) hr) hbdd_dual ?_
  intro h hh
  rw [mem_subdiffUpperSet_iff, predNorm_stdGaussian] at hh
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨0, (mem_normSubdiff_iff N hStar 0).mpr ⟨by simp, ?_⟩,
      by simp only [inner_zero_left]; positivity⟩
    have hp0 : p = 0 := by simpa using (sum_card_eq_of_isGroupPartition hG).symm
    subst hp0
    simp [Subsingleton.elim hStar 0]
  let I : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0
  have hI_card : I.card ≤ s := (isGroupSparse_iff G s hStar).mp hsp
  let blockDir : Fin M → EuclideanSpace ℝ (Fin p) := fun i ↦
    if groupBlockNorm (G i) hStar ≠ 0 then
      (groupBlockNorm (G i) hStar)⁻¹ • groupProj (G i) hStar
    else 0
  let g : EuclideanSpace ℝ (Fin p) := ∑ i : Fin M, blockDir i
  have hdisj : ∀ i k : Fin M, k ≠ i → groupBlockNorm (G i) (blockDir k) = 0 := by
    intro i k hk
    dsimp [blockDir]
    by_cases h1 : groupBlockNorm (G k) hStar ≠ 0
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      rw [groupBlockNorm_smul, groupBlockNorm_groupProj_of_disjoint (hG.pairwise_disjoint hk.symm),
        mul_zero]
    · simp only [h1, ↓reduceIte, groupBlockNorm_zero]
  have hg_j : ∀ i : Fin M, ∀ j ∈ G i, g j = blockDir i j := fun i j hj ↦ by
    simp only [g, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · intro k _ hk
      exact (groupBlockNorm_eq_zero_iff (G i) (blockDir k)).mp (hdisj i k hk) j hj
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hblock_g : ∀ i : Fin M, groupBlockNorm (G i) g =
      if groupBlockNorm (G i) hStar ≠ 0 then 1 else 0 := by
    intro i
    have hg_eq : ∑ j ∈ G i, (g j) ^ 2 = ∑ j ∈ G i, (blockDir i j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hg_j i j hj]
    rw [groupBlockNorm_def, hg_eq, ← groupBlockNorm_def]
    dsimp [blockDir]
    by_cases h1 : groupBlockNorm (G i) hStar ≠ 0
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      rw [groupBlockNorm_smul, abs_of_pos (inv_pos.mpr
          (lt_of_le_of_ne (groupBlockNorm_nonneg _ _) h1.symm)),
        groupBlockNorm_groupProj_eq, inv_mul_cancel₀ h1]
    · simp only [h1, ↓reduceIte, groupBlockNorm_zero]
  have hg_mem : g ∈ normSubdiff N hStar := by
    refine (mem_normSubdiff_iff N hStar g).mpr ⟨?_, ?_⟩
    · rw [dualNorm_groupLassoSeminorm hM hG]
      exact Finset.sup'_le ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _ fun i _ ↦ by
        rw [hblock_g i]; split_ifs <;> norm_num
    · rw [← sum_group_inner_eq_inner hG g hStar, groupLassoSeminorm_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hg_j i j hj]]
      by_cases h1 : groupBlockNorm (G i) hStar = 0
      · have hj0 := (groupBlockNorm_eq_zero_iff (G i) hStar).mp h1
        rw [h1]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j hj, mul_zero]
      · have hdir : ∀ j ∈ G i, blockDir i j = (groupBlockNorm (G i) hStar)⁻¹ * hStar j := by
          intro j hj; simp [blockDir, h1, hj]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hdir j hj]]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← sq, ← groupBlockNorm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ h1, one_mul]
  refine ⟨g, hg_mem, ?_⟩
  rw [← sum_group_inner_eq_inner hG g h]
  have hzero_out : ∀ i ∉ I, ∑ j ∈ G i, g j * h j = 0 := by
    intro i hi
    have hi0 : groupBlockNorm (G i) hStar = 0 := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    have hbg0 : groupBlockNorm (G i) g = 0 := by
      simp [hblock_g i, hi0]
    have hj0 := (groupBlockNorm_eq_zero_iff (G i) g).mp hbg0
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j hj, zero_mul]
  have hsum_I : ∑ i : Fin M, ∑ j ∈ G i, g j * h j = ∑ i ∈ I, ∑ j ∈ G i, g j * h j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have h0 : ∑ i ∈ Finset.univ \ I, ∑ j ∈ G i, g j * h j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero_out i (Finset.mem_sdiff.mp hi).2
    rw [h0, zero_add]
  have hcs_I : ∑ i ∈ I, ∑ j ∈ G i, g j * h j ≤ ∑ i ∈ I, groupBlockNorm (G i) h := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := sum_mul_le_groupBlockNorm (G i) g h
    have hbg1 : groupBlockNorm (G i) g ≤ 1 := by rw [hblock_g i]; split_ifs <;> norm_num
    exact h1.trans (mul_le_of_le_one_left (groupBlockNorm_nonneg (G i) h) hbg1)
  have hcs : ∑ i ∈ I, groupBlockNorm (G i) h ≤ Real.sqrt s * r := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ ↦ (1 : ℝ)) (fun i ↦ groupBlockNorm (G i) h)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : Real.sqrt I.card ≤ Real.sqrt s := Real.sqrt_le_sqrt (by exact_mod_cast hI_card)
    have h3 : Real.sqrt (∑ i ∈ I, groupBlockNorm (G i) h ^ 2) ≤ r := by
      have hsum_le : ∑ i ∈ I, groupBlockNorm (G i) h ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← sum_groupBlockNorm_sq_eq_norm_sq hG h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          fun _ _ _ ↦ sq_nonneg _
      exact (Real.sqrt_le_sqrt hsum_le).trans ((Real.sqrt_sq (norm_nonneg h)).le.trans hh.1.le)
    calc ∑ i ∈ I, groupBlockNorm (G i) h
        ≤ Real.sqrt I.card * Real.sqrt (∑ i ∈ I, groupBlockNorm (G i) h ^ 2) := h1
      _ ≤ Real.sqrt s * r := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg s)
  linarith [hsum_I, hcs_I, hcs]

end SubdifferentialBounds

end Papers.arxiv_2012_00807
