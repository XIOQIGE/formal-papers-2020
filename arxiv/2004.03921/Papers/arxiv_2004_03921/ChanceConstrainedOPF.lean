module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour, "Differentially Private Optimal Power
   Flow for Distribution Grids", arXiv:2004.03921, https://arxiv.org/abs/2004.03921v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.GaussianConic
public import Papers.arxiv_2004_03921.RadialGrid
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Chance-Constrained OPF Second-Order Cone Reformulation and Release Laws

Gaussian moments of randomized OPF variables, inner polygon branch-flow approximations,
second-order cone `CC-OPF` reformulation, convexity and `D-OPF` feasibility guarantees, and
randomized active-flow and full-dispatch release laws from `arXiv:2004.03921v2`.

## Main declarations
- **Moments & polygon**: `integral_dopfCost_randGenP`, `map_randFlowP_diagonalGaussianMeasure`,
  `FlowPolygon`, `IsPolygonFlowFeasible`, `IsInnerDiskPolygon`, `diamondFlowPolygon`.
- **Conic `CC-OPF`**: `zQuantile`, `zQuantile_le_inv_sqrt`, `IsProbCCOPFFeasible`,
  `IsCCOPFFeasible`, `IsCCOPFOptimal`, `isProbCCOPFFeasible_iff_isCCOPFFeasible`,
  `convex_isCCOPFFeasible`, `isCCOPFFeasible_iff_mem_secondOrderCone`,
  `IsCCOPFFeasible.isDOPFFeasible`.
- **Release laws**: `privacyNoiseScale`, `randActiveFlowLaw`, `randActiveFlowLaw_localPolicy_eq_pi`,
  `randLineFlowLaw`, `randLineFlowLaw_eq_gaussianReal`, `randOPFTupleLaw`, `ccopfFeasible_witness`.

## Source correspondence (`root.tex`, `arXiv:2004.03921v2`)
- : `IsProbCCOPFFeasible`,
  `integral_dopfCost_randGenP`, `map_randFlowP_diagonalGaussianMeasure`.
- : `FlowPolygon`, `IsInnerDiskPolygon`, `diamondFlowPolygon`.
- : `IsCCOPFFeasible`, `isProbCCOPFFeasible_iff_isCCOPFFeasible`,
  `convex_isCCOPFFeasible`, `IsCCOPFFeasible.isDOPFFeasible`.
- : `privacyNoiseScale`, `randActiveFlowLaw`, `randLineFlowLaw`, `randOPFTupleLaw`.

## Formalization Notes
None in –; joint (`randActiveFlowLaw`) and
marginal (`randLineFlowLaw`) release laws in  are distinguished explicitly.
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal RealInnerProductSpace
namespace Papers.arxiv_2004_03921

/-! ### 1. Expected Operational Cost and Gaussian Moments of Randomized OPF Variables -/
section GaussianMoments
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (F : DistributionFeeder n)
  (σ : Fin n → ℝ) (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ)
/-- Expected operational cost under diagonal Gaussian noise equals nominal `dopfCost F s.gP`. -/
theorem integral_dopfCost_randGenP : ∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
      ∂(ChanceConstrained.diagonalGaussianMeasure σ) = dopfCost F s.gP := by
  simp_rw [dopfCost_randGenP]; exact ChanceConstrained.integral_affine_diagonalGaussianMeasure _ _ _
/-- Pushforward scalar Gaussian law of randomized active generation `randGenP` at bus `i`. -/
theorem map_randGenP_diagonalGaussianMeasure (i : Fin (n + 1)) :
    (ChanceConstrained.diagonalGaussianMeasure σ).map (fun ξ ↦ randGenP hG s α ξ.ofLp i) =
      gaussianReal (s.gP i)
        (NNReal.mk (‖WithLp.toLp 2 (fun k ↦ rhoP hG α i k * σ k)‖ ^ 2) (sq_nonneg _)) := by
  simp_rw [randGenP_apply]; exact ChanceConstrained.map_affine_diagonalGaussianMeasure σ _ _
/-- Standard deviation of randomized active generation `randGenP` at bus `i`. -/
theorem sqrt_variance_randGenP_diagonalGaussianMeasure (i : Fin (n + 1)) :
    √(Var[fun ξ ↦ randGenP hG s α ξ.ofLp i; ChanceConstrained.diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun k ↦ rhoP hG α i k * σ k)‖ := by
  simp_rw [randGenP_apply]; exact ChanceConstrained.sqrt_variance_affine_diagonalGaussianMeasure ..
/-- Pushforward scalar Gaussian law of randomized reactive generation `randGenQ` at bus `i`. -/
theorem map_randGenQ_diagonalGaussianMeasure (i : Fin (n + 1)) :
    (ChanceConstrained.diagonalGaussianMeasure σ).map (fun ξ ↦ randGenQ F s α ξ.ofLp i) =
      gaussianReal (s.gQ i)
        (NNReal.mk (‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ^ 2) (sq_nonneg _)) := by
  simp_rw [randGenQ_apply]; exact ChanceConstrained.map_affine_diagonalGaussianMeasure σ _ _
/-- Standard deviation of randomized reactive generation `randGenQ` at bus `i`. -/
theorem sqrt_variance_randGenQ_diagonalGaussianMeasure (i : Fin (n + 1)) :
    √(Var[fun ξ ↦ randGenQ F s α ξ.ofLp i; ChanceConstrained.diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ := by
  simp_rw [randGenQ_apply]; exact ChanceConstrained.sqrt_variance_affine_diagonalGaussianMeasure ..
/-- Pushforward scalar Gaussian law of randomized active branch flow `randFlowP` on line `ℓ`. -/
theorem map_randFlowP_diagonalGaussianMeasure (ℓ : Fin n) :
    (ChanceConstrained.diagonalGaussianMeasure σ).map (fun ξ ↦ randFlowP hG s α ξ.ofLp ℓ) =
      gaussianReal (s.fP ℓ) (NNReal.mk
        (‖WithLp.toLp 2 (fun k ↦ flowResponseVec hG (rhoP hG α) ℓ k * σ k)‖ ^ 2) (sq_nonneg _)) :=
  by simp_rw [randFlowP_apply]; exact ChanceConstrained.map_sub_sum_diagonalGaussianMeasure σ _ _
/-- Expectation of randomized active branch flow `randFlowP` on line `ℓ` equals `s.fP ℓ`. -/
theorem integral_randFlowP_diagonalGaussianMeasure (ℓ : Fin n) :
    ∫ ξ, randFlowP hG s α ξ.ofLp ℓ ∂(ChanceConstrained.diagonalGaussianMeasure σ) = s.fP ℓ := by
  simp_rw [randFlowP_apply]; exact ChanceConstrained.integral_sub_sum_diagonalGaussianMeasure σ _ _
/-- Variance of randomized active branch flow `randFlowP` on line `ℓ`. -/
theorem variance_randFlowP_diagonalGaussianMeasure (ℓ : Fin n) :
    Var[fun ξ ↦ randFlowP hG s α ξ.ofLp ℓ; ChanceConstrained.diagonalGaussianMeasure σ] =
      ‖WithLp.toLp 2 (fun k ↦ flowResponseVec hG (rhoP hG α) ℓ k * σ k)‖ ^ 2 := by
  simp_rw [randFlowP_apply]; exact ChanceConstrained.variance_sub_sum_diagonalGaussianMeasure σ _ _
/-- Standard deviation of randomized active branch flow `randFlowP` on line `ℓ`. -/
theorem sqrt_variance_randFlowP_diagonalGaussianMeasure (ℓ : Fin n) :
    √(Var[fun ξ ↦ randFlowP hG s α ξ.ofLp ℓ; ChanceConstrained.diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun k ↦ flowResponseVec hG (rhoP hG α) ℓ k * σ k)‖ := by
  simp_rw [randFlowP_apply]
  exact ChanceConstrained.sqrt_variance_sub_sum_diagonalGaussianMeasure σ _ _
/-- Pushforward scalar Gaussian law of randomized reactive branch flow `randFlowQ` on line `ℓ`. -/
theorem map_randFlowQ_diagonalGaussianMeasure (ℓ : Fin n) :
    (ChanceConstrained.diagonalGaussianMeasure σ).map (fun ξ ↦ randFlowQ F s α ξ.ofLp ℓ) =
      gaussianReal (s.fQ ℓ) (NNReal.mk
        (‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoQ F α) ℓ k * σ k)‖ ^ 2)
        (sq_nonneg _)) := by
  simp_rw [randFlowQ_apply]; exact ChanceConstrained.map_sub_sum_diagonalGaussianMeasure σ _ _
/-- Standard deviation of randomized reactive branch flow `randFlowQ` on line `ℓ`. -/
theorem sqrt_variance_randFlowQ_diagonalGaussianMeasure (ℓ : Fin n) :
    √(Var[fun ξ ↦ randFlowQ F s α ξ.ofLp ℓ; ChanceConstrained.diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoQ F α) ℓ k * σ k)‖ := by
  simp_rw [randFlowQ_apply]
  exact ChanceConstrained.sqrt_variance_sub_sum_diagonalGaussianMeasure σ _ _
private lemma norm_two_mul_toLp (a : Fin n → ℝ) :
    ‖WithLp.toLp 2 (fun k ↦ (2 * a k) * σ k)‖ = 2 * ‖WithLp.toLp 2 (fun k ↦ a k * σ k)‖ := by
  rw [show WithLp.toLp 2 (fun k ↦ (2 * a k) * σ k) = (2 : ℝ) • WithLp.toLp 2 (fun k ↦ a k * σ k)
    by ext k; simp [mul_assoc], norm_smul, Real.norm_of_nonneg zero_le_two]
private lemma randVoltSq_succ_eq_affine (ξ : Fin n → ℝ) (i : Fin n) :
    randVoltSq F s α ξ i.succ = s.u i.succ + ∑ k, (2 * voltResponseVec F α i k) * ξ k := by
  rw [randVoltSq_succ, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pushforward scalar Gaussian law of randomized squared voltage `randVoltSq` at bus `i.succ`. -/
theorem map_randVoltSq_succ_diagonalGaussianMeasure (i : Fin n) :
    (ChanceConstrained.diagonalGaussianMeasure σ).map (fun ξ ↦ randVoltSq F s α ξ.ofLp i.succ) =
      gaussianReal (s.u i.succ) (NNReal.mk
        ((2 * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖) ^ 2) (sq_nonneg _)) := by
  simp_rw [randVoltSq_succ_eq_affine]; rw [ChanceConstrained.map_affine_diagonalGaussianMeasure]
  congr 1; exact NNReal.coe_injective (by simp [norm_two_mul_toLp])
/-- Standard deviation of randomized squared voltage `randVoltSq` at bus `i.succ`. -/
theorem sqrt_variance_randVoltSq_succ_diagonalGaussianMeasure (i : Fin n) :
    √(Var[fun ξ ↦ randVoltSq F s α ξ.ofLp i.succ; ChanceConstrained.diagonalGaussianMeasure σ]) =
      2 * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ := by
  simp_rw [randVoltSq_succ_eq_affine]
  rw [ChanceConstrained.variance_affine_diagonalGaussianMeasure, norm_two_mul_toLp,
    Real.sqrt_sq (by positivity)]
end GaussianMoments
/-! ### 2. Inner Polygon Branch-Flow Approximation -/
section InnerPolygon
/-- Polyhedral branch-flow approximation with `m` linear sides parameterized by `(γP, γQ, γS)`. -/
@[ext] structure FlowPolygon (m : ℕ) where
  /-- Active power slope coefficients across polygon sides. -/ γP : Fin m → ℝ
  /-- Reactive power slope coefficients across polygon sides. -/ γQ : Fin m → ℝ
  /-- Apparent power rating offset coefficients across polygon sides. -/ γS : Fin m → ℝ
/-- Polyhedral branch-flow feasibility `∀ c, γP c * fP + γQ c * fQ + γS c * fMax ≤ 0`. -/
def IsPolygonFlowFeasible {m : ℕ} (P : FlowPolygon m) (fMax fP fQ : ℝ) : Prop :=
  ∀ c : Fin m, P.γP c * fP + P.γQ c * fQ + P.γS c * fMax ≤ 0
theorem isPolygonFlowFeasible_def {m} (P : FlowPolygon m) (fM fP fQ) :
    IsPolygonFlowFeasible P fM fP fQ ↔ ∀ c, P.γP c * fP + P.γQ c * fQ + P.γS c * fM ≤ 0 := by rfl
@[simp] theorem isPolygonFlowFeasible_iff {m} (P : FlowPolygon m) (fM fP fQ) :
    IsPolygonFlowFeasible P fM fP fQ ↔ ∀ c, P.γP c * fP + P.γQ c * fQ + P.γS c * fM ≤ 0 := by rfl
/-- Convexity of the polyhedral branch-flow feasible set in `(fP, fQ)`. -/
theorem convex_isPolygonFlowFeasible {m : ℕ} (P : FlowPolygon m) (fMax : ℝ) :
    Convex ℝ {pq : ℝ × ℝ | IsPolygonFlowFeasible P fMax pq.1 pq.2} := by
  intro x hx y hy a b ha hb hab c; simp only [Set.mem_ofPred_eq, isPolygonFlowFeasible_iff] at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show P.γP c * (a * x.1 + b * y.1) + P.γQ c * (a * x.2 + b * y.2) + P.γS c * fMax =
      a * (P.γP c * x.1 + P.γQ c * x.2 + P.γS c * fMax) +
        b * (P.γP c * y.1 + P.γQ c * y.2 + P.γS c * fMax) by
    linear_combination P.γS c * fMax * hab.symm]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx c))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy c))
/-- Inner disk property: polygon feasibility implies `fP ^ 2 + fQ ^ 2 ≤ fMax ^ 2` for `0 ≤ fMax`. -/
def IsInnerDiskPolygon {m : ℕ} (P : FlowPolygon m) : Prop :=
  ∀ fMax fP fQ : ℝ, 0 ≤ fMax → IsPolygonFlowFeasible P fMax fP fQ → fP ^ 2 + fQ ^ 2 ≤ fMax ^ 2
theorem isInnerDiskPolygon_def {m : ℕ} (P : FlowPolygon m) : IsInnerDiskPolygon P ↔
    ∀ fMax fP fQ, 0 ≤ fMax → IsPolygonFlowFeasible P fMax fP fQ → fP ^ 2 + fQ ^ 2 ≤ fMax ^ 2 := by
  rfl
@[simp] theorem isInnerDiskPolygon_iff {m : ℕ} (P : FlowPolygon m) : IsInnerDiskPolygon P ↔
    ∀ fMax fP fQ, 0 ≤ fMax → IsPolygonFlowFeasible P fMax fP fQ → fP ^ 2 + fQ ^ 2 ≤ fMax ^ 2 := by
  rfl
/-- Inscribed four-sided `ℓ₁` diamond polygon `(±1) * fP + (±1) * fQ - fMax ≤ 0`. -/
def diamondFlowPolygon : FlowPolygon 4 := ⟨![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, -1, -1, -1]⟩
theorem diamondFlowPolygon_def :
    diamondFlowPolygon = ⟨![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, -1, -1, -1]⟩ := by rfl
/-- Equivalence between `diamondFlowPolygon` feasibility and `|fP| + |fQ| ≤ fMax`. -/
theorem isPolygonFlowFeasible_diamondFlowPolygon_iff (fMax fP fQ : ℝ) :
    IsPolygonFlowFeasible diamondFlowPolygon fMax fP fQ ↔ |fP| + |fQ| ≤ fMax := by
  refine ⟨fun h ↦ ?_, fun h c ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [diamondFlowPolygon, cons_val_zero, cons_val_one, cons_val] at h0 h1 h2 h3
    rcases le_total 0 fP with hp | hp <;> rcases le_total 0 fQ with hq | hq <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
  · have := le_abs_self fP; have := neg_le_abs fP; have := le_abs_self fQ; have := neg_le_abs fQ
    fin_cases c <;> simp [diamondFlowPolygon] <;> linarith
/-- `diamondFlowPolygon` is a valid inner polygon approximation of `fP ^ 2 + fQ ^ 2 ≤ fMax ^ 2`. -/
theorem isInnerDiskPolygon_diamondFlowPolygon : IsInnerDiskPolygon diamondFlowPolygon := by
  intro fMax fP fQ _ h; rw [isPolygonFlowFeasible_diamondFlowPolygon_iff] at h
  have : fP ^ 2 + fQ ^ 2 ≤ (|fP| + |fQ|) ^ 2 := by
    nlinarith [sq_abs fP, sq_abs fQ, mul_nonneg (abs_nonneg fP) (abs_nonneg fQ)]
  nlinarith [abs_nonneg fP, abs_nonneg fQ]
/-- Sensitivity vector of polygon side `c` on line `ℓ` with respect to noise coordinate `k`. -/
noncomputable def polyFlowResponseVec {n m : ℕ} (F : DistributionFeeder n) (P : FlowPolygon m)
    (α : Fin (n + 1) → Fin n → ℝ) (ℓ : Fin n) (c : Fin m) (k : Fin n) : ℝ :=
  P.γP c * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
    P.γQ c * flowResponseVec F.isTree (rhoQ F α) ℓ k
theorem polyFlowResponseVec_def {n m : ℕ} (F : DistributionFeeder n) (P : FlowPolygon m) (α) :
    polyFlowResponseVec F P α = fun ℓ c k ↦
      P.γP c * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
        P.γQ c * flowResponseVec F.isTree (rhoQ F α) ℓ k := by rfl
@[simp] theorem polyFlowResponseVec_apply {n m : ℕ} (F : DistributionFeeder n) (P : FlowPolygon m)
    (α ℓ c k) : polyFlowResponseVec F P α ℓ c k =
      P.γP c * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
        P.γQ c * flowResponseVec F.isTree (rhoQ F α) ℓ k := by rfl
/-- Affine decomposition of polygon side `c` evaluated on `(randFlowP, randFlowQ)`. -/
theorem polyFlow_randDispatch {n m : ℕ} (F : DistributionFeeder n) (P : FlowPolygon m)
    (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin n) (c : Fin m) :
    P.γP c * randFlowP F.isTree s α ξ ℓ + P.γQ c * randFlowQ F s α ξ ℓ + P.γS c * F.fMax ℓ =
      (P.γP c * s.fP ℓ + P.γQ c * s.fQ ℓ + P.γS c * F.fMax ℓ) -
        ∑ k, polyFlowResponseVec F P α ℓ c k * ξ k := by
  rw [randFlowP_apply, randFlowQ_apply, show (∑ k, polyFlowResponseVec F P α ℓ c k * ξ k) =
      P.γP c * (∑ k, flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * ξ k) +
        P.γQ c * (∑ k, flowResponseVec F.isTree (rhoQ F α) ℓ k * ξ k) by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, polyFlowResponseVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
end InnerPolygon
/-! ### 3. Deterministic Second-Order Cone Reformulation of `CC-OPF` -/
section ConicReformulation
/-- Upper standard normal critical value `z_η = Φ⁻¹(1 - η)`. -/
noncomputable def zQuantile (η : ℝ) : ℝ := ProbabilityTheory.stdNormalQuantile (1 - η)
theorem zQuantile_def : zQuantile = fun η ↦ ProbabilityTheory.stdNormalQuantile (1 - η) := by rfl
theorem zQuantile_apply (η) : zQuantile η = ProbabilityTheory.stdNormalQuantile (1 - η) := by rfl
theorem zQuantile_one_half : zQuantile (1 / 2) = 0 := by
  rw [zQuantile_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalQuantile_one_half]
@[simp] theorem zQuantile_inv_two : zQuantile 2⁻¹ = 0 := by simpa using zQuantile_one_half
theorem zQuantile_pos_of_mem_Ioo {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < zQuantile η :=
  ChanceConstrained.stdNormalQuantile_pos_of_mem_Ioo hη
theorem zQuantile_nonneg_of_mem_Ioc {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) : 0 ≤ zQuantile η :=
  ChanceConstrained.stdNormalQuantile_nonneg_of_mem_Ioc hη
/-- Chebyshev upper bound `zQuantile η ≤ 1 / √η` valid for every `η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem zQuantile_le_inv_sqrt {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) : zQuantile η ≤ 1 / √η := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2) (div_pos one_pos (Real.sqrt_pos.mpr hη.1))
  simp only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal, NNReal.coe_one, div_pow,
    one_pow, Real.sq_sqrt hη.1.le, one_div_one_div, sub_zero] at hcheb
  have hsub : Set.Ioi (1 / √η) ⊆ {x : ℝ | 1 / √η ≤ |x|} := fun x hx ↦
    le_trans (le_of_lt hx) (le_abs_self x)
  have htail : (gaussianReal 0 1).real (Set.Ioi (1 / √η)) ≤ η := by
    rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hsub).trans hcheb)).trans_eq (ENNReal.toReal_ofReal hη.1.le)
  have hcompl : (gaussianReal 0 1).real (Set.Iic (1 / √η)) =
      1 - (gaussianReal 0 1).real (Set.Ioi (1 / √η)) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]; ring
  simpa [zQuantile_apply] using (ChanceConstrained.gaussianReal_Iic_ge_iff 0 (1 / √η) 1 hη).mp
    (by linarith : 1 - η ≤ (gaussianReal 0 1).real (Set.Iic (1 / √η)))
variable {n m : ℕ}
section CCOPFDefs
variable (F : DistributionFeeder n) (P : FlowPolygon m) (dP dQ σ : Fin n → ℝ) (ηG ηU ηF : ℝ)
  (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ)
/-- Probabilistic `CC-OPF` feasibility under `ChanceConstrained.diagonalGaussianMeasure σ`. -/
def IsProbCCOPFFeasible : Prop := let μ := ChanceConstrained.diagonalGaussianMeasure σ
  IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
    (∀ i, 1 - ηG ≤ μ.real {ξ | randGenP F.isTree s α ξ.ofLp i ≤ F.gMaxP i} ∧
      1 - ηG ≤ μ.real {ξ | F.gMinP i ≤ randGenP F.isTree s α ξ.ofLp i} ∧
      1 - ηG ≤ μ.real {ξ | randGenQ F s α ξ.ofLp i ≤ F.gMaxQ i} ∧
      1 - ηG ≤ μ.real {ξ | F.gMinQ i ≤ randGenQ F s α ξ.ofLp i}) ∧
    (∀ i : Fin n, 1 - ηU ≤ μ.real {ξ | randVoltSq F s α ξ.ofLp i.succ ≤ (F.vMax i.succ) ^ 2} ∧
      1 - ηU ≤ μ.real {ξ | (F.vMin i.succ) ^ 2 ≤ randVoltSq F s α ξ.ofLp i.succ}) ∧
    ∀ ℓ c, 1 - ηF ≤ μ.real {ξ | P.γP c * randFlowP F.isTree s α ξ.ofLp ℓ +
      P.γQ c * randFlowQ F s α ξ.ofLp ℓ + P.γS c * F.fMax ℓ ≤ 0}
theorem isProbCCOPFFeasible_def : IsProbCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔
    let μ := ChanceConstrained.diagonalGaussianMeasure σ
    IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
      (∀ i, 1 - ηG ≤ μ.real {ξ | randGenP F.isTree s α ξ.ofLp i ≤ F.gMaxP i} ∧
        1 - ηG ≤ μ.real {ξ | F.gMinP i ≤ randGenP F.isTree s α ξ.ofLp i} ∧
        1 - ηG ≤ μ.real {ξ | randGenQ F s α ξ.ofLp i ≤ F.gMaxQ i} ∧
        1 - ηG ≤ μ.real {ξ | F.gMinQ i ≤ randGenQ F s α ξ.ofLp i}) ∧
      (∀ i : Fin n, 1 - ηU ≤ μ.real {ξ | randVoltSq F s α ξ.ofLp i.succ ≤ (F.vMax i.succ) ^ 2} ∧
        1 - ηU ≤ μ.real {ξ | (F.vMin i.succ) ^ 2 ≤ randVoltSq F s α ξ.ofLp i.succ}) ∧
      ∀ ℓ c, 1 - ηF ≤ μ.real {ξ | P.γP c * randFlowP F.isTree s α ξ.ofLp ℓ +
        P.γQ c * randFlowQ F s α ξ.ofLp ℓ + P.γS c * F.fMax ℓ ≤ 0} := by rfl
@[simp] theorem isProbCCOPFFeasible_iff : IsProbCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔
    let μ := ChanceConstrained.diagonalGaussianMeasure σ
    IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
      (∀ i, 1 - ηG ≤ μ.real {ξ | randGenP F.isTree s α ξ.ofLp i ≤ F.gMaxP i} ∧
        1 - ηG ≤ μ.real {ξ | F.gMinP i ≤ randGenP F.isTree s α ξ.ofLp i} ∧
        1 - ηG ≤ μ.real {ξ | randGenQ F s α ξ.ofLp i ≤ F.gMaxQ i} ∧
        1 - ηG ≤ μ.real {ξ | F.gMinQ i ≤ randGenQ F s α ξ.ofLp i}) ∧
      (∀ i : Fin n, 1 - ηU ≤ μ.real {ξ | randVoltSq F s α ξ.ofLp i.succ ≤ (F.vMax i.succ) ^ 2} ∧
        1 - ηU ≤ μ.real {ξ | (F.vMin i.succ) ^ 2 ≤ randVoltSq F s α ξ.ofLp i.succ}) ∧
      ∀ ℓ c, 1 - ηF ≤ μ.real {ξ | P.γP c * randFlowP F.isTree s α ξ.ofLp ℓ +
        P.γQ c * randFlowQ F s α ξ.ofLp ℓ + P.γS c * F.fMax ℓ ≤ 0} := by rfl
/-- Deterministic second-order cone `CC-OPF` feasibility of dispatch `s` and policy `α`. -/
def IsCCOPFFeasible : Prop := IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
  (∀ i, zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ F.gMaxP i - s.gP i ∧
    zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ s.gP i - F.gMinP i ∧
    zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ F.gMaxQ i - s.gQ i ∧
    zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ s.gQ i - F.gMinQ i) ∧
  (∀ i, zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
      ((F.vMax i.succ) ^ 2 - s.u i.succ) / 2 ∧
    zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
      (s.u i.succ - (F.vMin i.succ) ^ 2) / 2) ∧
  ∀ ℓ c, zQuantile ηF * ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F P α ℓ c k * σ k)‖ ≤
    -P.γP c * s.fP ℓ - P.γQ c * s.fQ ℓ - P.γS c * F.fMax ℓ
theorem isCCOPFFeasible_def : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔
    IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧ (∀ i,
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ F.gMaxP i - s.gP i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ s.gP i - F.gMinP i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ F.gMaxQ i - s.gQ i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ s.gQ i - F.gMinQ i) ∧
    (∀ i, zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
        ((F.vMax i.succ) ^ 2 - s.u i.succ) / 2 ∧
      zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
        (s.u i.succ - (F.vMin i.succ) ^ 2) / 2) ∧
    ∀ ℓ c, zQuantile ηF * ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F P α ℓ c k * σ k)‖ ≤
      -P.γP c * s.fP ℓ - P.γQ c * s.fQ ℓ - P.γS c * F.fMax ℓ := by rfl
@[simp] theorem isCCOPFFeasible_iff : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔
    IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧ (∀ i,
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ F.gMaxP i - s.gP i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)‖ ≤ s.gP i - F.gMinP i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ F.gMaxQ i - s.gQ i ∧
      zQuantile ηG * ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)‖ ≤ s.gQ i - F.gMinQ i) ∧
    (∀ i, zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
        ((F.vMax i.succ) ^ 2 - s.u i.succ) / 2 ∧
      zQuantile ηU * ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)‖ ≤
        (s.u i.succ - (F.vMin i.succ) ^ 2) / 2) ∧
    ∀ ℓ c, zQuantile ηF * ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F P α ℓ c k * σ k)‖ ≤
      -P.γP c * s.fP ℓ - P.γQ c * s.fQ ℓ - P.γS c * F.fMax ℓ := by rfl
/-- Global optimality of `(s, α)` for the deterministic conic `CC-OPF` problem. -/
def IsCCOPFOptimal : Prop := IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
  ∀ s' α', IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' → dopfCost F s.gP ≤ dopfCost F s'.gP
theorem isCCOPFOptimal_def : IsCCOPFOptimal F P dP dQ σ ηG ηU ηF s α ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧ ∀ s' α',
      IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' → dopfCost F s.gP ≤ dopfCost F s'.gP := by rfl
@[simp] theorem isCCOPFOptimal_iff : IsCCOPFOptimal F P dP dQ σ ηG ηU ηF s α ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧ ∀ s' α',
      IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' → dopfCost F s.gP ≤ dopfCost F s'.gP := by rfl
end CCOPFDefs
/-- Exact equivalence between probabilistic `IsProbCCOPFFeasible` and deterministic conic
`IsCCOPFFeasible` for all violation tolerances `ηG, ηU, ηF ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isProbCCOPFFeasible_iff_isCCOPFFeasible (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioo (0 : ℝ) 1)
    (hηU : ηU ∈ Set.Ioo (0 : ℝ) 1) (hηF : ηF ∈ Set.Ioo (0 : ℝ) 1) (s : OPFDispatch n)
    (α : Fin (n + 1) → Fin n → ℝ) :
    IsProbCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔ IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α := by
  rw [isProbCCOPFFeasible_def, isCCOPFFeasible_def]; dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ?_)
    (and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun ℓ ↦ forall_congr' fun c ↦ ?_))
  · simp only [randGenP_apply, randGenQ_apply, zQuantile_apply]
    rw [ChanceConstrained.diagonalGaussianMeasure_affine_le_iff σ _ _ _ hηG,
      ChanceConstrained.diagonalGaussianMeasure_le_affine_iff σ _ _ _ hηG,
      ChanceConstrained.diagonalGaussianMeasure_affine_le_iff σ _ _ _ hηG,
      ChanceConstrained.diagonalGaussianMeasure_le_affine_iff σ _ _ _ hηG]
  · simp_rw [randVoltSq_succ_eq_affine, zQuantile_apply]
    rw [ChanceConstrained.diagonalGaussianMeasure_affine_le_iff σ _ _ _ hηU,
      ChanceConstrained.diagonalGaussianMeasure_le_affine_iff σ _ _ _ hηU, norm_two_mul_toLp]
    exact and_congr ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · simp_rw [polyFlow_randDispatch, zQuantile_apply,
      ChanceConstrained.diagonalGaussianMeasure_sub_sum_le_iff σ _ _ 0 hηF]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
/-- Equivalence of `IsCCOPFOptimal` with minimizing expected cost over `IsProbCCOPFFeasible`. -/
theorem isCCOPFOptimal_iff_min_expected_cost (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioo (0 : ℝ) 1)
    (hηU : ηU ∈ Set.Ioo (0 : ℝ) 1) (hηF : ηF ∈ Set.Ioo (0 : ℝ) 1) (s : OPFDispatch n)
    (α : Fin (n + 1) → Fin n → ℝ) : IsCCOPFOptimal F P dP dQ σ ηG ηU ηF s α ↔
      IsProbCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧ ∀ s' α',
        IsProbCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' →
          ∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
            ∂(ChanceConstrained.diagonalGaussianMeasure σ) ≤
          ∫ ξ, dopfCost F (randGenP F.isTree s' α' ξ.ofLp)
            ∂(ChanceConstrained.diagonalGaussianMeasure σ) := by
  simp_rw [isCCOPFOptimal_def, isProbCCOPFFeasible_iff_isCCOPFFeasible F P dP dQ σ hηG hηU hηF,
    integral_dopfCost_randGenP]
theorem zQuantile_mul_norm_le_iff_mem_secondOrderCone (σ a : Fin n → ℝ) (b : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) : zQuantile η * ‖WithLp.toLp 2 (fun k ↦ a k * σ k)‖ ≤ b ↔
      WithLp.toLp 2 (b, zQuantile η • WithLp.toLp 2 (fun k ↦ a k * σ k)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
    Real.norm_of_nonneg (zQuantile_nonneg_of_mem_Ioc hη)]
/-- Explicit Lorentz `ProperCone.secondOrderCone` characterization of `IsCCOPFFeasible`. -/
theorem isCCOPFFeasible_iff_mem_secondOrderCone (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) (s : OPFDispatch n)
    (α : Fin (n + 1) → Fin n → ℝ) : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ↔
      let soc := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))
      IsDOPFBalanced F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
        (∀ i, WithLp.toLp 2 (F.gMaxP i - s.gP i,
            zQuantile ηG • WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)) ∈ soc ∧
          WithLp.toLp 2 (s.gP i - F.gMinP i,
            zQuantile ηG • WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)) ∈ soc ∧
          WithLp.toLp 2 (F.gMaxQ i - s.gQ i,
            zQuantile ηG • WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)) ∈ soc ∧
          WithLp.toLp 2 (s.gQ i - F.gMinQ i,
            zQuantile ηG • WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)) ∈ soc) ∧
        (∀ i : Fin n, WithLp.toLp 2 (((F.vMax i.succ) ^ 2 - s.u i.succ) / 2,
            zQuantile ηU • WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)) ∈ soc ∧
          WithLp.toLp 2 ((s.u i.succ - (F.vMin i.succ) ^ 2) / 2,
            zQuantile ηU • WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)) ∈ soc) ∧
        ∀ ℓ c, WithLp.toLp 2 (-P.γP c * s.fP ℓ - P.γQ c * s.fQ ℓ - P.γS c * F.fMax ℓ,
            zQuantile ηF • WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F P α ℓ c k * σ k)) ∈ soc :=
  by dsimp only; simp_rw [isCCOPFFeasible_def,
    zQuantile_mul_norm_le_iff_mem_secondOrderCone σ _ _ hηG,
    zQuantile_mul_norm_le_iff_mem_secondOrderCone σ _ _ hηU,
    zQuantile_mul_norm_le_iff_mem_secondOrderCone σ _ _ hηF]
/-- Convex-combination triangle bound for weighted Euclidean norms of linear sensitivity maps. -/
theorem norm_weighted_combo_le {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : Fin n → ℝ)
    (f : E → Fin n → ℝ) (hf_add : ∀ x y k, f (x + y) k = f x k + f y k)
    (hf_smul : ∀ (r : ℝ) x k, f (r • x) k = r * f x k) (x y : E) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ‖WithLp.toLp 2 (fun k ↦ f (a • x + b • y) k * σ k)‖ ≤
      a * ‖WithLp.toLp 2 (fun k ↦ f x k * σ k)‖ + b * ‖WithLp.toLp 2 (fun k ↦ f y k * σ k)‖ := by
  rw [show WithLp.toLp 2 (fun k ↦ f (a • x + b • y) k * σ k) =
      a • WithLp.toLp 2 (fun k ↦ f x k * σ k) + b • WithLp.toLp 2 (fun k ↦ f y k * σ k) by
    ext k; simp [hf_add, hf_smul, add_mul, mul_assoc]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
theorem flowResponseVec_add {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree)
    (ρ₁ ρ₂ : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) :
    flowResponseVec hG (ρ₁ + ρ₂) ℓ k = flowResponseVec hG ρ₁ ℓ k + flowResponseVec hG ρ₂ ℓ k := by
  simp only [flowResponseVec_apply, Pi.add_apply, Finset.sum_add_distrib]; ring
theorem flowResponseVec_smul {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (r : ℝ)
    (ρ : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) :
    flowResponseVec hG (r • ρ) ℓ k = r * flowResponseVec hG ρ ℓ k := by
  simp only [flowResponseVec_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
private lemma rhoP_add {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (α₁ α₂) :
    rhoP hG (α₁ + α₂) = rhoP hG α₁ + rhoP hG α₂ := by ext i k; simp [mul_add]
private lemma rhoP_smul {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (r : ℝ) (α) :
    rhoP hG (r • α) = r • rhoP hG α := by ext i k; simp [mul_left_comm]
private lemma rhoQ_add (F : DistributionFeeder n) (α₁ α₂ : Fin (n + 1) → Fin n → ℝ) :
    rhoQ F (α₁ + α₂) = rhoQ F α₁ + rhoQ F α₂ := by ext i k; simp [mul_add, add_mul]
private lemma rhoQ_smul (F : DistributionFeeder n) (r : ℝ) (α : Fin (n + 1) → Fin n → ℝ) :
    rhoQ F (r • α) = r • rhoQ F α := by ext i k; simp [mul_left_comm, mul_assoc]
private lemma voltResponseVec_add (F : DistributionFeeder n) (α₁ α₂) (i k : Fin n) :
    voltResponseVec F (α₁ + α₂) i k = voltResponseVec F α₁ i k + voltResponseVec F α₂ i k := by
  simp only [voltResponseVec_apply, rhoP_add, rhoQ_add, flowResponseVec_add, mul_add,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma voltResponseVec_smul (F : DistributionFeeder n) (r : ℝ) (α) (i k : Fin n) :
    voltResponseVec F (r • α) i k = r * voltResponseVec F α i k := by
  simp only [voltResponseVec_apply, rhoP_smul, rhoQ_smul, flowResponseVec_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma polyFlowResponseVec_add (F : DistributionFeeder n) (P : FlowPolygon m) (α₁ α₂ ℓ c k) :
    polyFlowResponseVec F P (α₁ + α₂) ℓ c k =
      polyFlowResponseVec F P α₁ ℓ c k + polyFlowResponseVec F P α₂ ℓ c k := by
  simp only [polyFlowResponseVec_apply, rhoP_add, rhoQ_add, flowResponseVec_add]; ring
private lemma polyFlowResponseVec_smul (F : DistributionFeeder n) (P : FlowPolygon m) (r : ℝ)
    (α ℓ c k) : polyFlowResponseVec F P (r • α) ℓ c k = r * polyFlowResponseVec F P α ℓ c k := by
  simp only [polyFlowResponseVec_apply, rhoP_smul, rhoQ_smul, flowResponseVec_smul]; ring
/-- Convexity of the `CC-OPF` second-order cone feasible set over `(gP, gQ, u, fP, fQ, α)`. -/
theorem convex_isCCOPFFeasible (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {v : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → Fin n → ℝ) |
      IsCCOPFFeasible F P dP dQ σ ηG ηU ηF
        ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩ v.2.2.2.2.2} := by
  have hzG := zQuantile_nonneg_of_mem_Ioc hηG; have hzU := zQuantile_nonneg_of_mem_Ioc hηU
  have hzF := zQuantile_nonneg_of_mem_Ioc hηF; intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isCCOPFFeasible_iff] at hv₁ hv₂ ⊢
  obtain ⟨hb₁, hp₁, hg₁, hu₁, hf₁⟩ := hv₁; obtain ⟨hb₂, hp₂, hg₂, hu₂, hf₂⟩ := hv₂
  have hpol : (a • v₁ + b • v₂).2.2.2.2.2 = a • v₁.2.2.2.2.2 + b • v₂.2.2.2.2.2 := rfl
  have hab_mul (x : ℝ) : a * x + b * x = x := by linear_combination x * hab
  refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
  · rw [isDOPFBalanced_iff] at hb₁ hb₂ ⊢; dsimp only at hb₁ hb₂ ⊢
    obtain ⟨hgP₁, hgQ₁, hu0₁, hfP₁, hfQ₁, hud₁⟩ := hb₁
    obtain ⟨hgP₂, hgQ₂, hu0₂, hfP₂, hfQ₂, hud₂⟩ := hb₂
    have hsum (S : Finset (Fin n)) (d : Fin n → ℝ) (g₁ g₂ : Fin (n + 1) → ℝ) :
        (∑ m ∈ S, (d m - (a * g₁ m.succ + b * g₂ m.succ))) =
          a * (∑ m ∈ S, (d m - g₁ m.succ)) + b * (∑ m ∈ S, (d m - g₂ m.succ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by linear_combination d m * hab.symm
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨by rw [hsum, ← hgP₁, ← hgP₂], by rw [hsum, ← hgQ₁, ← hgQ₂],
      by rw [hu0₁, hu0₂, mul_one, mul_one, hab],
      fun ℓ ↦ by rw [hsum, hfP₁ ℓ, hfP₂ ℓ]; linear_combination dP ℓ * hab,
      fun ℓ ↦ by rw [hsum, hfQ₁ ℓ, hfQ₂ ℓ]; linear_combination dQ ℓ * hab, fun i ↦ ?_⟩
    rw [show (∑ ℓ ∈ rootPathLines F.isTree i.succ,
          ((a * v₁.2.2.2.1 ℓ + b * v₂.2.2.2.1 ℓ) * F.r ℓ +
            (a * v₁.2.2.2.2.1 ℓ + b * v₂.2.2.2.2.1 ℓ) * F.x ℓ)) =
        a * (∑ ℓ ∈ rootPathLines F.isTree i.succ, (v₁.2.2.2.1 ℓ * F.r ℓ + v₁.2.2.2.2.1 ℓ * F.x ℓ)) +
        b * (∑ ℓ ∈ rootPathLines F.isTree i.succ, (v₂.2.2.2.1 ℓ * F.r ℓ + v₂.2.2.2.2.1 ℓ * F.x ℓ))
      by simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring, hud₁ i, hud₂ i]; ring
  · rw [isBalancedPolicy_iff] at hp₁ hp₂ ⊢; intro ℓ
    simp only [hpol, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (hp₁ ℓ).1, (hp₂ ℓ).1, (hp₁ ℓ).2, (hp₂ ℓ).2, mul_one, hab, and_self]
  · rw [hpol]; obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := hg₁ i; obtain ⟨h1₂, h2₂, h3₂, h4₂⟩ := hg₂ i
    have hP := mul_le_mul_of_nonneg_left (norm_weighted_combo_le σ (fun α ↦ rhoP F.isTree α i)
      (fun x y k ↦ congrFun₂ (rhoP_add F.isTree x y) i k)
      (fun r x k ↦ congrFun₂ (rhoP_smul F.isTree r x) i k) v₁.2.2.2.2.2 v₂.2.2.2.2.2 ha hb) hzG
    have hQ := mul_le_mul_of_nonneg_left (norm_weighted_combo_le σ (fun α ↦ rhoQ F α i)
      (fun x y k ↦ congrFun₂ (rhoQ_add F x y) i k)
      (fun r x k ↦ congrFun₂ (rhoQ_smul F r x) i k) v₁.2.2.2.2.2 v₂.2.2.2.2.2 ha hb) hzG
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith [hab_mul (F.gMaxP i)],
      by nlinarith [hab_mul (F.gMinP i)], by nlinarith [hab_mul (F.gMaxQ i)],
      by nlinarith [hab_mul (F.gMinQ i)]⟩
  · rw [hpol]; obtain ⟨h1₁, h2₁⟩ := hu₁ i; obtain ⟨h1₂, h2₂⟩ := hu₂ i
    have hU := mul_le_mul_of_nonneg_left (norm_weighted_combo_le σ (fun α ↦ voltResponseVec F α i)
      (fun x y k ↦ voltResponseVec_add F x y i k) (fun r x k ↦ voltResponseVec_smul F r x i k)
      v₁.2.2.2.2.2 v₂.2.2.2.2.2 ha hb) hzU
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith [hab_mul ((F.vMax i.succ) ^ 2)],
      by nlinarith [hab_mul ((F.vMin i.succ) ^ 2)]⟩
  · rw [hpol]; have hF := mul_le_mul_of_nonneg_left (norm_weighted_combo_le σ
      (fun α ↦ polyFlowResponseVec F P α ℓ c) (fun x y k ↦ polyFlowResponseVec_add F P x y ℓ c k)
      (fun r x k ↦ polyFlowResponseVec_smul F P r x ℓ c k) v₁.2.2.2.2.2 v₂.2.2.2.2.2 ha hb) hzF
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; nlinarith [hf₁ ℓ c, hf₂ ℓ c, hab_mul (P.γS c * F.fMax ℓ)]
/-- Every `IsCCOPFFeasible` nominal dispatch `s` is feasible for deterministic `D-OPF` whenever
`ηG, ηU, ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)`, `0 ≤ F.fMax`, and `P` is an `IsInnerDiskPolygon`. -/
theorem IsCCOPFFeasible.isDOPFFeasible {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (h : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α) (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hfMax : ∀ ℓ, 0 ≤ F.fMax ℓ) (hP : IsInnerDiskPolygon P) : IsDOPFFeasible F dP dQ s := by
  obtain ⟨hbal, _, hgen, hvolt, hflow⟩ := h
  have hzG := zQuantile_nonneg_of_mem_Ioc hηG; have hzU := zQuantile_nonneg_of_mem_Ioc hηU
  have hzF := zQuantile_nonneg_of_mem_Ioc hηF; rw [isDOPFFeasible_iff, isGenBounded_iff]
  refine ⟨hbal, fun ℓ ↦ hP (F.fMax ℓ) (s.fP ℓ) (s.fQ ℓ) (hfMax ℓ) ((isPolygonFlowFeasible_iff ..
    ).mpr fun c ↦ ?_), fun i ↦ ?_, fun i ↦ ?_⟩
  · linarith [hflow ℓ c, mul_nonneg hzF (norm_nonneg (WithLp.toLp 2
      (fun k ↦ polyFlowResponseVec F P α ℓ c k * σ k)))]
  · obtain ⟨h1, h2, h3, h4⟩ := hgen i
    have := mul_nonneg hzG (norm_nonneg (WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σ k)))
    have := mul_nonneg hzG (norm_nonneg (WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σ k)))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hvolt i
    have := mul_nonneg hzU (norm_nonneg (WithLp.toLp 2 (fun k ↦ voltResponseVec F α i k * σ k)))
    exact ⟨by linarith, by linarith⟩
/-- Expected generation cost of any `IsCCOPFFeasible` solution is bounded below by `D-OPF` cost. -/
theorem dopfCost_le_of_isCCOPFFeasible {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {sOpt s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hOpt : IsDOPFOptimal F dP dQ sOpt) (h : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α)
    (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hfMax : ∀ ℓ, 0 ≤ F.fMax ℓ)
    (hP : IsInnerDiskPolygon P) : dopfCost F sOpt.gP ≤ dopfCost F s.gP :=
  ((isDOPFOptimal_iff F dP dQ sOpt).mp hOpt).2 s (h.isDOPFFeasible hηG hηU hηF hfMax hP)
/-- Sample-wise `D-OPF` feasibility of `randDispatch F s α ξ` under realized polygon bounds. -/
theorem isDOPFFeasible_randDispatch_of_sample {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ : Fin n → ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hs : IsDOPFBalanced F dP dQ s) (hbal : IsBalancedPolicy F.isTree α)
    (htan : ∀ i : Fin (n + 1), F.tanPhi i = F.tanPhi 0) (hfMax : ∀ ℓ, 0 ≤ F.fMax ℓ)
    (hP : IsInnerDiskPolygon P) (ξ : Fin n → ℝ)
    (hgen : IsGenBounded F (randGenP F.isTree s α ξ) (randGenQ F s α ξ))
    (hvolt : ∀ i : Fin n, (F.vMin i.succ) ^ 2 ≤ randVoltSq F s α ξ i.succ ∧
      randVoltSq F s α ξ i.succ ≤ (F.vMax i.succ) ^ 2)
    (hpoly : ∀ ℓ, IsPolygonFlowFeasible P (F.fMax ℓ) (randFlowP F.isTree s α ξ ℓ)
      (randFlowQ F s α ξ ℓ)) : IsDOPFFeasible F dP dQ (randDispatch F s α ξ) := by
  rw [isDOPFFeasible_iff]; simp only [randDispatch_gP, randDispatch_gQ, randDispatch_u,
    randDispatch_fP, randDispatch_fQ]; exact ⟨isDOPFBalanced_randDispatch hs hbal htan ξ,
    fun ℓ ↦ hP (F.fMax ℓ) _ _ (hfMax ℓ) (hpoly ℓ), hgen, hvolt⟩
end ConicReformulation

/-! ### 4. Privacy Noise Calibration and Randomized OPF Release Laws -/
section ReleaseMechanism
variable {n : ℕ}
/-- Calibrated per-line Gaussian noise scale `β ℓ * √(2 * log(1.25 / δ)) / ε`. -/
noncomputable def privacyNoiseScale (ε δ : ℝ) (β : Fin n → ℝ) (ℓ : Fin n) : ℝ :=
  β ℓ * √(2 * Real.log (1.25 / δ)) / ε
theorem privacyNoiseScale_def (ε δ : ℝ) (β : Fin n → ℝ) :
    privacyNoiseScale ε δ β = fun ℓ ↦ β ℓ * √(2 * Real.log (1.25 / δ)) / ε := by rfl
@[simp] theorem privacyNoiseScale_apply (ε δ : ℝ) (β : Fin n → ℝ) (ℓ : Fin n) :
    privacyNoiseScale ε δ β ℓ = β ℓ * √(2 * Real.log (1.25 / δ)) / ε := by rfl
theorem privacyNoiseScale_nonneg {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) {β : Fin n → ℝ} {ℓ : Fin n}
    (hβ : 0 ≤ β ℓ) : 0 ≤ privacyNoiseScale ε δ β ℓ :=
  div_nonneg (mul_nonneg hβ (Real.sqrt_nonneg _)) hε
theorem privacyNoiseScale_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1.25)
    {β : Fin n → ℝ} {ℓ : Fin n} (hβ : 0 < β ℓ) : 0 < privacyNoiseScale ε δ β ℓ := by
  have hlog : 0 < Real.log (1.25 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  exact div_pos (mul_pos hβ (Real.sqrt_pos.mpr (by positivity))) hε
theorem privacyNoiseScale_le_of_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {β : Fin n → ℝ} {ℓ : Fin n}
    (hβ : 0 ≤ β ℓ) : privacyNoiseScale ε δ β ℓ ≤ β ℓ * √(2 * (1.25 / δ - 1)) / ε := by
  rw [privacyNoiseScale_apply]; refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hβ) hε.le
  linarith [Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1.25) hδ)]
section Laws
variable (F : DistributionFeeder n) (σ : Fin n → ℝ) (s : OPFDispatch n)
  (α : Fin (n + 1) → Fin n → ℝ)
/-- Joint probability law on `Fin n → ℝ` of the released active branch-flow vector `randFlowP`. -/
noncomputable def randActiveFlowLaw : Measure (Fin n → ℝ) :=
  (ChanceConstrained.diagonalGaussianMeasure σ).map fun ξ ↦ randFlowP F.isTree s α ξ.ofLp
theorem randActiveFlowLaw_def : randActiveFlowLaw F σ s α =
    (ChanceConstrained.diagonalGaussianMeasure σ).map fun ξ ↦ randFlowP F.isTree s α ξ.ofLp := by
  rfl
private lemma measurable_randFlowP_ofLp :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ randFlowP F.isTree s α ξ.ofLp :=
  measurable_pi_iff.mpr fun ℓ ↦ by simp only [randFlowP_apply]; fun_prop
instance instIsProbabilityMeasureRandActiveFlowLaw :
    IsProbabilityMeasure (randActiveFlowLaw F σ s α) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_randFlowP_ofLp F s α).aemeasurable).mpr
    inferInstance
/-- Pushing `randActiveFlowLaw` to `EuclideanSpace ℝ (Fin n)` yields `multivariateGaussian`. -/
theorem randActiveFlowLaw_map_toLp_eq_multivariateGaussian :
    let W : Matrix (Fin n) (Fin n) ℝ := of fun ℓ k ↦ -flowResponseVec F.isTree (rhoP F.isTree α) ℓ k
    (randActiveFlowLaw F σ s α).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 s.fP)
      (W * ChanceConstrained.diagonalCovMatrix σ * W.transpose) := by
  intro W; rw [randActiveFlowLaw_def, Measure.map_map (WithLp.measurable_toLp 2 _)
    (measurable_randFlowP_ofLp F s α), ChanceConstrained.diagonalGaussianMeasure_def]
  have hcomp : (WithLp.toLp 2 ∘ fun ξ : EuclideanSpace ℝ (Fin n) ↦ randFlowP F.isTree s α ξ.ofLp) =
      fun ξ ↦ W.toEuclideanLin ξ + WithLp.toLp 2 s.fP := by
    ext ξ ℓ; have happly : (W.toEuclideanLin ξ).ofLp = W *ᵥ ξ.ofLp := by
      simpa only [toLin'_apply] using ofLp_toLpLin 2 2 W ξ
    change randFlowP F.isTree s α ξ.ofLp ℓ = (W.toEuclideanLin ξ).ofLp ℓ + s.fP ℓ
    rw [happly, randFlowP_apply, mulVec, dotProduct]
    simp only [W, of_apply, neg_mul, Finset.sum_neg_distrib]; ring
  rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian 0
    (ChanceConstrained.posSemidef_diagonalCovMatrix σ) W (WithLp.toLp 2 s.fP), map_zero, zero_add]
/-- Under `localPolicy F.isTree`, active branch-flow recourse decouples coordinatewise. -/
theorem randFlowP_localPolicy (ξ : Fin n → ℝ) (ℓ : Fin n) :
    randFlowP F.isTree s (localPolicy F.isTree) ξ ℓ = s.fP ℓ + ξ ℓ := by
  rw [randFlowP_apply]; simp only [flowResponseVec_rhoP_localPolicy, ite_mul, neg_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_neg_eq_add]
/-- Under `localPolicy F.isTree`, `randActiveFlowLaw` is the product Gaussian measure across `ℓ`. -/
theorem randActiveFlowLaw_localPolicy_eq_pi : randActiveFlowLaw F σ s (localPolicy F.isTree) =
    Measure.pi fun ℓ ↦ gaussianReal (s.fP ℓ) (NNReal.mk ((σ ℓ) ^ 2) (sq_nonneg (σ ℓ))) := by
  let L : Matrix (Fin n) (Fin n) ℝ := diagonal σ
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) PosSemidef.one L 0
  have hcov : L * (1 : Matrix (Fin n) (Fin n) ℝ) * L.transpose =
      ChanceConstrained.diagonalCovMatrix σ := by
    simp only [L, Matrix.mul_one, diagonal_transpose, diagonal_mul_diagonal,
      ChanceConstrained.diagonalCovMatrix_def]; congr 1 with i; ring
  simp only [map_zero, add_zero] at hmap; rw [hcov, multivariateGaussian_zero_one,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rw [randActiveFlowLaw_def, ChanceConstrained.diagonalGaussianMeasure_def, ← hmap,
    Measure.map_map (measurable_randFlowP_ofLp F s _) (by fun_prop)]
  rw [← show (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun z ℓ ↦ s.fP ℓ + σ ℓ * z ℓ) =
      Measure.pi fun ℓ ↦ gaussianReal (s.fP ℓ) (NNReal.mk ((σ ℓ) ^ 2) (sq_nonneg (σ ℓ))) by
    rw [Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (f := fun ℓ (z : ℝ) ↦ s.fP ℓ + σ ℓ * z) (fun _ ↦ by fun_prop)]
    exact congrArg Measure.pi (funext fun ℓ ↦ by simp)]
  apply congrArg (fun f ↦ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map f); funext z; ext ℓ
  have happly : (L.toEuclideanLin (WithLp.toLp 2 z)).ofLp = L *ᵥ z := by
    simpa only [toLin'_apply] using ofLp_toLpLin 2 2 L (WithLp.toLp 2 z)
  simp only [Function.comp_apply]; rw [randFlowP_localPolicy, happly]; simp [L, mulVec_diagonal]
/-- Marginal probability law on `ℝ` of the released active power flow on branch `ℓ`. -/
noncomputable def randLineFlowLaw (ℓ : Fin n) : Measure ℝ :=
  (ChanceConstrained.diagonalGaussianMeasure σ).map fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ
theorem randLineFlowLaw_def (ℓ : Fin n) : randLineFlowLaw F σ s α ℓ =
    (ChanceConstrained.diagonalGaussianMeasure σ).map
      fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ := by rfl
instance instIsProbabilityMeasureRandLineFlowLaw (ℓ : Fin n) :
    IsProbabilityMeasure (randLineFlowLaw F σ s α ℓ) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_apply ℓ).comp (measurable_randFlowP_ofLp F s α)).aemeasurable).mpr inferInstance
theorem randLineFlowLaw_eq_map_eval (ℓ : Fin n) :
    (randActiveFlowLaw F σ s α).map (Function.eval ℓ) = randLineFlowLaw F σ s α ℓ := by
  rw [randActiveFlowLaw_def, randLineFlowLaw_def,
    Measure.map_map (measurable_pi_apply ℓ) (measurable_randFlowP_ofLp F s α)]; rfl
/-- Explicit scalar Gaussian characterization of `randLineFlowLaw F σ s α ℓ`. -/
theorem randLineFlowLaw_eq_gaussianReal (ℓ : Fin n) : randLineFlowLaw F σ s α ℓ =
    gaussianReal (s.fP ℓ) (NNReal.mk
      (‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖ ^ 2)
      (sq_nonneg _)) := map_randFlowP_diagonalGaussianMeasure F.isTree σ s α ℓ
/-- Joint probability law releasing `(randGenP, randGenQ, randVoltSq, randFlowP, randFlowQ)`. -/
noncomputable def randOPFTupleLaw : Measure ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
    (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (ChanceConstrained.diagonalGaussianMeasure σ).map fun ξ ↦
    (randGenP F.isTree s α ξ.ofLp, randGenQ F s α ξ.ofLp, randVoltSq F s α ξ.ofLp,
      randFlowP F.isTree s α ξ.ofLp, randFlowQ F s α ξ.ofLp)
theorem randOPFTupleLaw_def : randOPFTupleLaw F σ s α =
    (ChanceConstrained.diagonalGaussianMeasure σ).map fun ξ ↦
      (randGenP F.isTree s α ξ.ofLp, randGenQ F s α ξ.ofLp, randVoltSq F s α ξ.ofLp,
        randFlowP F.isTree s α ξ.ofLp, randFlowQ F s α ξ.ofLp) := by rfl
private lemma measurable_randOPFTuple : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
    (randGenP F.isTree s α ξ.ofLp, randGenQ F s α ξ.ofLp, randVoltSq F s α ξ.ofLp,
      randFlowP F.isTree s α ξ.ofLp, randFlowQ F s α ξ.ofLp) :=
  (measurable_pi_iff.mpr fun i ↦ by simp only [randGenP_apply]; fun_prop).prodMk
    ((measurable_pi_iff.mpr fun i ↦ by simp only [randGenQ_apply]; fun_prop).prodMk
    ((measurable_pi_iff.mpr <| Fin.cases (by simp only [randVoltSq_zero]; fun_prop)
      fun i ↦ by simp only [randVoltSq_succ]; fun_prop).prodMk
    ((measurable_randFlowP_ofLp F s α).prodMk
      (measurable_pi_iff.mpr fun ℓ ↦ by simp only [randFlowQ_apply]; fun_prop))))
instance instIsProbabilityMeasureRandOPFTupleLaw :
    IsProbabilityMeasure (randOPFTupleLaw F σ s α) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_randOPFTuple F s α).aemeasurable).mpr
    inferInstance
theorem randOPFTupleLaw_map_activeFlow :
    (randOPFTupleLaw F σ s α).map (fun v ↦ v.2.2.2.1) = randActiveFlowLaw F σ s α := by
  rw [randOPFTupleLaw_def, randActiveFlowLaw_def,
    Measure.map_map (by fun_prop) (measurable_randOPFTuple F s α)]; rfl
/-- Under `localPolicy F.isTree`, `randOPFTupleLaw` is a measurable post-processing of
`randActiveFlowLaw` via `ξ = f̃P - s.fP`. -/
theorem randOPFTupleLaw_localPolicy_eq_map_randActiveFlowLaw :
    randOPFTupleLaw F σ s (localPolicy F.isTree) =
      (randActiveFlowLaw F σ s (localPolicy F.isTree)).map fun fTil ↦
        (randGenP F.isTree s (localPolicy F.isTree) (fTil - s.fP),
          randGenQ F s (localPolicy F.isTree) (fTil - s.fP),
          randVoltSq F s (localPolicy F.isTree) (fTil - s.fP), fTil,
          randFlowQ F s (localPolicy F.isTree) (fTil - s.fP)) := by
  have hc := (measurable_randOPFTuple F s (localPolicy F.isTree)).comp
    ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_id.sub_const s.fP))
  have hmeas : Measurable fun fTil : Fin n → ℝ ↦
      (randGenP F.isTree s (localPolicy F.isTree) (fTil - s.fP),
        randGenQ F s (localPolicy F.isTree) (fTil - s.fP),
        randVoltSq F s (localPolicy F.isTree) (fTil - s.fP), fTil,
        randFlowQ F s (localPolicy F.isTree) (fTil - s.fP)) :=
    hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.fst.prodMk (measurable_id.prodMk
      hc.snd.snd.snd.snd)))
  rw [randActiveFlowLaw_def, Measure.map_map hmeas (measurable_randFlowP_ofLp F s _),
    randOPFTupleLaw_def]
  apply congrArg (fun g ↦ (ChanceConstrained.diagonalGaussianMeasure σ).map g); funext ξ
  have hsub : randFlowP F.isTree s (localPolicy F.isTree) ξ.ofLp - s.fP = ξ.ofLp := by
    ext ℓ; rw [Pi.sub_apply, randFlowP_localPolicy]; ring
  simp [Function.comp_apply, hsub]
end Laws
/-- Non-vacuity witness on a loaded 2-bus radial feeder satisfying `IsProbCCOPFFeasible`,
`IsCCOPFFeasible`, and `IsDOPFFeasible` under calibrated `privacyNoiseScale`. -/
theorem ccopfFeasible_witness :
    ∃ (F : DistributionFeeder 1) (dP dQ β : Fin 1 → ℝ) (s : OPFDispatch 1),
      let σ := privacyNoiseScale (1 / 2) (1 / 10) β
      (∀ ℓ, 0 < σ ℓ) ∧ IsProbCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s
        (localPolicy F.isTree) ∧ IsCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20)
        (1 / 10) s (localPolicy F.isTree) ∧ IsDOPFFeasible F dP dQ s := by
  let F : DistributionFeeder 1 := pathFeeder ![1 / 100] ![1 / 100] ![20] ![-20, -20] ![20, 20]
    ![-20, -20] ![20, 20] ![4 / 5, 4 / 5] ![6 / 5, 6 / 5] ![1, 2] (fun _ ↦ 1 / 2)
  let dP : Fin 1 → ℝ := ![1]; let dQ : Fin 1 → ℝ := ![0]
  let β : Fin 1 → ℝ := ![1 / 1000]; let σ : Fin 1 → ℝ := privacyNoiseScale (1 / 2) (1 / 10) β
  let s : OPFDispatch 1 := ⟨![1, 0], ![0, 0], ![1, 49 / 50], ![1], ![0]⟩
  have htan (j : Fin 2) : F.tanPhi j = 1 / 2 := by dsimp only [F]; rw [pathFeeder_def]
  have hr0 : F.r 0 = 1 / 100 := by dsimp only [F]; rw [pathFeeder_def]; simp
  have hx0 : F.x 0 = 1 / 100 := by dsimp only [F]; rw [pathFeeder_def]; simp
  have hfMax0 : F.fMax 0 = 20 := by dsimp only [F]; rw [pathFeeder_def]; simp
  have hσ_pos (ℓ : Fin 1) : 0 < σ ℓ :=
    privacyNoiseScale_pos (by norm_num) ⟨by norm_num, by norm_num⟩ (by fin_cases ℓ; norm_num [β])
  have hσ_le : σ 0 ≤ 1 / 100 := by
    refine (privacyNoiseScale_le_of_pos (by norm_num) (by norm_num) (by norm_num [β])).trans ?_
    have := (Real.sqrt_le_sqrt (by norm_num : 2 * (1.25 / (1 / 10 : ℝ) - 1) ≤ 5 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5))
    simp only [β, cons_val_zero]; linarith
  have hzQ_bd {η B : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) (hsq : (1 / B) ^ 2 ≤ η) :
      zQuantile η ≤ B := by
    refine (zQuantile_le_inv_sqrt hη).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hη.1)).mpr ?_)
    have h1 := (Real.sqrt_sq (div_nonneg zero_le_one hB.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    simpa [mul_inv_cancel₀ hB.ne'] using mul_le_mul_of_nonneg_left h1 hB.le
  have hzG_le : zQuantile (1 / 20) ≤ 5 := hzQ_bd ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num)
  have hzF_le : zQuantile (1 / 10) ≤ 4 := hzQ_bd ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num)
  have hbd {η B M : ℝ} (hη0 : 0 ≤ zQuantile η) (hηB : zQuantile η ≤ B) (hM : 0 ≤ M)
      (a : Fin 1 → ℝ) (ha : |a 0| ≤ M) :
      zQuantile η * ‖WithLp.toLp 2 (fun k ↦ a k * σ k)‖ ≤ B * M / 100 := by
    have hn : ‖WithLp.toLp 2 (fun k ↦ a k * σ k)‖ ≤ M / 100 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _),
        abs_mul, abs_of_pos (hσ_pos 0)]; linarith [mul_le_mul ha hσ_le (hσ_pos 0).le hM]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ a k * σ k))]
  have hl0 : lineParent F.isTree 0 = 0 := lineParent_pathFeeder _ _ _ _ _ _ _ _ _ _ _ 0
  have hup : lineUpstreamNodes F.isTree 0 = {0} := by ext j; fin_cases j <;> simp
  have hdn : lineDownstreamNodes F.isTree 0 = {1} := by ext j; fin_cases j <;> simp
  have hrp : rootPathLines F.isTree 1 = {0} := by ext ℓ; fin_cases ℓ; simp
  have hdl : downstreamLines F.isTree 0 = ∅ := by ext ℓ; fin_cases ℓ; simp
  have hdn1 : downstreamNodes F.isTree (0 : Fin 1).succ = ∅ := by ext j; fin_cases j <;> simp
  have hfp0 : flowResponseVec F.isTree (rhoP F.isTree (localPolicy F.isTree)) 0 0 = -1 := by
    rw [flowResponseVec_rhoP_localPolicy]; simp
  have hfq0 : flowResponseVec F.isTree (rhoQ F (localPolicy F.isTree)) 0 0 = -1 / 2 := by
    rw [flowResponseVec_apply, hdn1, Finset.sum_empty, add_zero, show (0 : Fin 1).succ = 1 from rfl,
      rhoQ_apply, htan 1, rhoP_apply, topologyMatrix_apply, localPolicy_apply, hl0, hup, hdn]
    norm_num
  have hbal : IsDOPFBalanced F dP dQ s := by
    rw [isDOPFBalanced_iff]; refine ⟨by norm_num [Fin.sum_univ_one, s, dP],
      by norm_num [Fin.sum_univ_one, s, dQ], rfl, fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dP],
      fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dQ], fun i ↦ ?_⟩
    fin_cases i; change (49 / 50 : ℝ) = 1 - 2 * ∑ ℓ ∈ rootPathLines F.isTree 1, _
    rw [hrp, Finset.sum_singleton, hr0, hx0]; norm_num [s]
  have hzG0 := zQuantile_nonneg_of_mem_Ioc (η := 1 / 20) ⟨by norm_num, by norm_num⟩
  have hzF0 := zQuantile_nonneg_of_mem_Ioc (η := 1 / 10) ⟨by norm_num, by norm_num⟩
  have hcc : IsCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s
      (localPolicy F.isTree) := by
    refine ⟨hbal, isBalancedPolicy_localPolicy F.isTree, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
    · have hp : |rhoP F.isTree (localPolicy F.isTree) i 0| ≤ 1 := by
        rw [rhoP_apply, topologyMatrix_apply, localPolicy_apply]; split_ifs <;> norm_num
      have hq : |rhoQ F (localPolicy F.isTree) i 0| ≤ 1 := by
        rw [rhoQ_apply, htan i, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
      have hmP := hbd hzG0 hzG_le zero_le_one _ hp; have hmQ := hbd hzG0 hzG_le zero_le_one _ hq
      have hr : 1 / 20 ≤ F.gMaxP i - s.gP i ∧ 1 / 20 ≤ s.gP i - F.gMinP i ∧
          1 / 20 ≤ F.gMaxQ i - s.gQ i ∧ 1 / 20 ≤ s.gQ i - F.gMinQ i := by
        fin_cases i <;> dsimp only [F, s] <;> rw [pathFeeder_def] <;> norm_num
      exact ⟨by linarith [hr.1], by linarith [hr.2.1], by linarith [hr.2.2.1],
        by linarith [hr.2.2.2]⟩
    · obtain rfl := Fin.eq_zero i
      have hv : |voltResponseVec F (localPolicy F.isTree) 0 0| ≤ 1 := by
        rw [voltResponseVec_apply, show (0 : Fin 1).succ = 1 from rfl, hrp, Finset.sum_singleton,
          hfp0, hfq0, hr0, hx0]; norm_num
      have hmV := (hbd hzG0 hzG_le zero_le_one _ hv).trans_eq (by norm_num : _ = (1 / 20 : ℝ))
      have hr : 1 / 20 ≤ ((F.vMax 1) ^ 2 - s.u 1) / 2 ∧
          1 / 20 ≤ (s.u 1 - (F.vMin 1) ^ 2) / 2 := by
        dsimp only [F, s]; rw [pathFeeder_def]; norm_num
      exact ⟨hmV.trans hr.1, hmV.trans hr.2⟩
    · obtain rfl := Fin.eq_zero ℓ
      have hpf : |polyFlowResponseVec F diamondFlowPolygon (localPolicy F.isTree) 0 c 0| ≤ 2 := by
        rw [polyFlowResponseVec_apply, hfp0, hfq0]
        fin_cases c <;> simp [diamondFlowPolygon] <;> norm_num
      have hmF := hbd hzF0 hzF_le zero_le_two _ hpf
      have hr : 1 ≤ -diamondFlowPolygon.γP c * s.fP 0 - diamondFlowPolygon.γQ c * s.fQ 0 -
          diamondFlowPolygon.γS c * F.fMax 0 := by
        rw [hfMax0]; fin_cases c <;> simp [diamondFlowPolygon, s] <;> norm_num
      linarith
  exact ⟨F, dP, dQ, β, s, hσ_pos, (isProbCCOPFFeasible_iff_isCCOPFFeasible F diamondFlowPolygon
    dP dQ σ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    _ _).mpr hcc, hcc, hcc.isDOPFFeasible ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (fun ℓ ↦ by obtain rfl := Fin.eq_zero ℓ; rw [hfMax0]; norm_num)
    isInnerDiskPolygon_diamondFlowPolygon⟩
end ReleaseMechanism
end Papers.arxiv_2004_03921
end
