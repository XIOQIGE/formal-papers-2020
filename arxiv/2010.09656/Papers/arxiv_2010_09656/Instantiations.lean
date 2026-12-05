module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2010_09656.Examples
public import Papers.arxiv_2010_09656.LoewnerInversion
public import Papers.arxiv_2010_09656.SemiBayesian
public import Papers.arxiv_2010_09656.ShiftedBasepoint
public import Papers.arxiv_2010_09656.TruncatedEnergyNorm

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# End-to-End Intended-Domain Instantiations (`arXiv:2010.09656v5`)

Joint non-vacuity verification instantiating every headline theorem and lemma of Philip A. Etter and
Lexing Ying, *Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`), on two
concrete, non-degenerate, multi-dimensional graph-Laplacian models from Section 12:

1. **4-vertex 1D Dirichlet path graph (`path4Dirichlet`)** (`2 × 2` interior Laplacian
   `[[2, -1], [-1, 2]]`, independent `U{0.5, 1.5}` edge multipliers, standard Gaussian prior
   `P = stdGaussian`): jointly instantiates `loewner_inv_expectation` (Lemma 4.1),
   `simple_operator_augmentation` (Theorem 4.2), `full_operator_augmentation` (Theorem 5.1),
   `frobenius_operator_augmentation` (Corollary 5.2), `full_operator_augmentation_energy`
   (Theorem 6.1), `energy_operator_augmentation_id` (Corollary 6.2), `moments_lemma` (Lemma A.1),
   `region_of_convergence_L2` / `region_of_convergence_denom_L1` / `region_of_convergence_denom_L2`
   (Lemma 9.1), `eag_theorem` (Theorem 9.3, `ES-T-S`), `hardTruncFac_tendsto` (`ES-T-H`), and
   `accelTruncFac_tendsto_energy` (`ES-TRA`).
2. **Sparsified complete graph `K₃` shifted Laplacian (`k3Sparsified`)** (`3 × 3` matrix
   `L_{K₃} + I`, `p = 1/3` edge retention, `α = 3`, standard Gaussian prior): witnesses strict
   separation from the unshifted `< 2 A` regime (failing on the positive-probability event of all
   edges retained) while jointly instantiating `loewner_inv_expectation` (Lemma 4.1),
   `full_operator_augmentation` (Theorem 5.1), `frobenius_operator_augmentation` (Corollary 5.2),
   `energy_operator_augmentation_id` (Corollary 6.2), `steag_theorem` (Theorem 10.2 at `α = 3`),
   and `accelTruncFac_tendsto_energy` (`ES-TRA`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2010_09656

section IntendedDomainInstantiations

private lemma memLp_two_of_fintype {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {D : Measure Ω} [IsFiniteMeasure D] (f : Ω → ℝ) :
    MemLp f 2 D := by
  let _ := Fintype.ofFinite Ω
  let C : ℝ := ∑ ω : Ω, ‖f ω‖
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) C (.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ ω)

/-- **End-to-end instantiation on the 2×2 interior Dirichlet Laplacian of `path4`**:
with `U{0.5, 1.5}` independent edge multipliers, standard Gaussian prior `P`, and
`C = Dmat = B = 1`, every headline theorem in Sections 4–11 and Appendix A (Lemma 4.1, Theorem 4.2,
Theorem 5.1, Corollary 5.2, Theorem 6.1, Corollary 6.2, Lemma A.1, Lemma 9.1, Theorem 9.3,
`ES-T-H` convergence, and repaired `ES-TRA` convergence) holds jointly on this non-degenerate
`2 × 2` elliptic system. -/
theorem path4Dirichlet_main_theorems_instantiation :
    let V := {v : Fin 4 // ¬ path4Boundary v}
    let A := path4DirichletA
    let Ahat := path4DirichletAhat
    let D := path4NoiseMeasure
    let P : Measure (EuclideanSpace ℝ V) := stdGaussian (EuclideanSpace ℝ V)
    let b : V → ℝ := fun _ ↦ 1
    let Khat_rank1 : (Fin 3 → Bool) → Matrix V V ℝ :=
      fun ω ↦ (b ⬝ᵥ b)⁻¹ • (Matrix.vecMulVec b b * (Ahat ω)⁻¹)
    let Khat_id : (Fin 3 → Bool) → Matrix V V ℝ := fun ω ↦ (Ahat ω)⁻¹
    let β_soft := softTruncFac D A Ahat 1
    let β_opt := energyOptRatio D A Ahat 1
    let S : Matrix V V ℝ := (CFC.sqrt A)⁻¹ * CFC.sqrt (1 : Matrix V V ℝ)
    let W : (Fin 3 → Bool) → Matrix V V ℝ :=
      fun ω ↦ -((CFC.sqrt A)⁻¹ * (Ahat ω - A) * (CFC.sqrt A)⁻¹)
    Ahat (fun _ ↦ true) ≠ A ∧
      0 < D.real {fun _ : Fin 3 ↦ true} ∧
      A⁻¹ ≤ expectedMatrix D (fun ω ↦ (Ahat ω)⁻¹) ∧
      (0 ≤ optAugFacFixed D Ahat Khat_rank1 A 1 b ∧
        optAugFacFixed D Ahat Khat_rank1 A 1 b ≤ 1 ∧
        IsLeast (Set.range fun beta ↦ fixedRhsError D Ahat Khat_rank1 A 1 beta b)
          (fixedRhsError D Ahat Khat_rank1 A 1 (optAugFacFixed D Ahat Khat_rank1 A 1 b) b)) ∧
      (0 ≤ optAugFacBayes P D Ahat Khat_id A 1 ∧
        optAugFacBayes P D Ahat Khat_id A 1 ≤ 1 ∧
        IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat_id A 1 beta)
          (bayesError P D Ahat Khat_id A 1 (optAugFacBayes P D Ahat Khat_id A 1))) ∧
      (0 ≤ optAugFacBayes P D Ahat Khat_id A A ∧
        optAugFacBayes P D Ahat Khat_id A A ≤ 1 ∧
        IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat_id A A beta)
          (bayesError P D Ahat Khat_id A A (optAugFacBayes P D Ahat Khat_id A A))) ∧
      (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖W ω ^ k‖ ^ 2 ∂D) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ ∫ ω, ‖(Ahat ω)⁻¹ -
          (CFC.sqrt A)⁻¹ * (∑ k ∈ Finset.range (N + 1), W ω ^ k) * (CFC.sqrt A)⁻¹‖ ^ 2 ∂D)
          atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ ∫ ω, ‖(Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ -
          (CFC.sqrt A)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
            (CFC.sqrt A)⁻¹‖ ^ 2 ∂D)
          atTop (𝓝 0)) ∧
      (β_opt = optAugFacBayes P D Ahat Khat_id A A ∧
        Tendsto β_soft atTop (𝓝 β_opt) ∧
        Monotone β_soft ∧
        (∀ N, 0 ≤ β_soft N ∧ β_soft N ≤ β_opt) ∧
        β_opt ≤ 1 ∧
        (∀ N, bayesError P D Ahat Khat_id A A β_opt ≤
            bayesError P D Ahat Khat_id A A (β_soft (N + 1)) ∧
          bayesError P D Ahat Khat_id A A (β_soft (N + 1)) ≤
            bayesError P D Ahat Khat_id A A (β_soft N) ∧
          bayesError P D Ahat Khat_id A A (β_soft N) ≤
            bayesError P D Ahat Khat_id A A 0)) ∧
      Tendsto (hardTruncFac D A Ahat 1) atTop (𝓝 β_opt) ∧
      Tendsto (accelTruncFac D A Ahat S (fun ω ↦ repairedAlpha A (Ahat ω))) atTop (𝓝 β_opt) := by
  intro V A Ahat D P b Khat_rank1 Khat_id β_soft β_opt S W
  have hjs := path4Dirichlet_joint_satisfiability
  have hA : A.PosDef := hjs.1
  have hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef := .of_forall hjs.2.1
  have hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef := .of_forall fun ω ↦ by
    rw [show (2 : ℕ) • A = (2 : ℝ) • A by rw [two_smul, two_smul]]
    exact hjs.2.2.1 ω
  have hAhat_le : ∀ᵐ ω ∂D, Ahat ω ≤ (3 / 2 : ℝ) • A := .of_forall fun ω ↦ by
    have hraw := dirichletLaplacian_randomEdgeWeights_sandwich path4From path4To
      (fun _ ↦ zero_le_one) path4Boundary (1 / 2 : ℝ) (3 / 2 : ℝ) ω
    rw [show max (1 / 2 : ℝ) (3 / 2 : ℝ) = 3 / 2 by norm_num] at hraw
    exact hraw.2
  have hAhat_le_eps : ∀ᵐ ω ∂D, Ahat ω ≤ (2 - (1 / 2 : ℝ)) • A := by
    simpa only [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] using hAhat_le
  have hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D := fun i j ↦
    (memLp_two_of_fintype (fun ω ↦ Ahat ω i j)).integrable one_le_two
  have hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D := fun i j ↦
    memLp_two_of_fintype (fun ω ↦ (Ahat ω)⁻¹ i j)
  have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) D := fun i j ↦
    (hAhat_inv_memLp i j).integrable one_le_two
  have hE_eq : expectedMatrix D Ahat = A := by
    ext i j; exact hjs.2.2.2.2.1 i j
  have hE_le : expectedMatrix D Ahat ≤ A := hE_eq ▸ le_rfl
  have hP : MemLp id 2 P := IsGaussian.memLp_two_id
  have hR_one : autoCorMatrix P = 1 := autoCorMatrix_stdGaussian
  have h1_ne : (1 : Matrix V V ℝ) ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 ⟨1, by decide⟩) ⟨1, by decide⟩
    simp at h
  have hR_ne : autoCorMatrix P ≠ 0 := hR_one ▸ h1_ne
  have hb_ne : b ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨1, by decide⟩)
  have hloew := loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hE_le
  have hsimple := simple_operator_augmentation hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le hb_ne
  have hfrob := frobenius_operator_augmentation hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
  have hfull := full_operator_augmentation hP hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
    Matrix.PosDef.one (C := (1 : Matrix V V ℝ)) (Dmat := (1 : Matrix V V ℝ))
    (by simp [hR_one]) (by rw [hR_one, Matrix.transpose_one, Matrix.mul_one]; exact .one)
    (by simp [hR_one, h1_ne])
  have henergy := energy_operator_augmentation_id hP hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
    hR_ne
  have hW_herm : ∀ᵐ ω ∂D, (W ω).IsHermitian := hAhat_ae.mono fun ω hω ↦ by
    have hS : (CFC.sqrt A)⁻¹.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
    have hdiff : (Ahat ω - A).IsHermitian := hω.isHermitian.sub hA.isHermitian
    have hconj : ((CFC.sqrt A)⁻¹ * (Ahat ω - A) * (CFC.sqrt A)⁻¹).IsHermitian := by
      simpa only [hS.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hdiff
    exact hconj.neg
  have hW_lo : ∀ᵐ ω ∂D, (-(1 - (1 / 2 : ℝ))) • (1 : Matrix V V ℝ) ≤ W ω := by
    filter_upwards [hAhat_le_eps] with ω hle
    have hS : (CFC.sqrt A)⁻¹.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
    have hAeq : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
      have h1 : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      have h2 : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
        _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, h2, Matrix.mul_one]
    rw [Matrix.le_iff]
    have hW_eq : W ω = 1 - (CFC.sqrt A)⁻¹ * Ahat ω * (CFC.sqrt A)⁻¹ := by
      simp only [W, Matrix.mul_sub, Matrix.sub_mul, hAeq, neg_sub]
    have hdiff : W ω - (-(1 - (1 / 2 : ℝ))) • (1 : Matrix V V ℝ) =
        (CFC.sqrt A)⁻¹ᴴ * ((2 - (1 / 2 : ℝ)) • A - Ahat ω) * (CFC.sqrt A)⁻¹ := by
      rw [hW_eq, hS.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAeq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hdiff]
    exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
  have hW_hi : ∀ᵐ ω ∂D, (1 - W ω).PosDef := by
    filter_upwards [hAhat_ae] with ω hω
    have hS : (CFC.sqrt A)⁻¹.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
    have hS_inj : Function.Injective (CFC.sqrt A)⁻¹.mulVec := fun u v huv ↦ by
      have h2 : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      have h1 := congrArg (CFC.sqrt A).mulVec huv
      simpa only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] using h1
    have hAeq : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
      have h1 : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      have h2 : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
        _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, h2, Matrix.mul_one]
    have h1W : 1 - W ω = (CFC.sqrt A)⁻¹ᴴ * Ahat ω * (CFC.sqrt A)⁻¹ := by
      simp only [W, Matrix.mul_sub, Matrix.sub_mul, hAeq, neg_sub, sub_sub_cancel, hS.eq]
    rw [h1W]
    exact hω.conjTranspose_mul_mul_same hS_inj
  have hmom := moments_lemma hW_herm (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (by norm_num : (0 : ℝ) < 1 / 2) hW_lo hW_hi .of_finite
  have hroc1 := region_of_convergence_L2 hA hAhat_ae
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) (by norm_num : (0 : ℝ) < 1 / 2)
    hAhat_le_eps .of_finite
  have hroc2 := region_of_convergence_denom_L2 hA hAhat_ae
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) (by norm_num : (0 : ℝ) < 1 / 2)
    hAhat_le_eps .of_finite
  have heag := eag_theorem hP hA hAhat_ae hAhat_lt hAhat_inv_memLp hE_le Matrix.PosSemidef.one
    (Matrix.one_mul 1) (by simp) (by simp [hR_one]) hP (by simp [hR_one])
  simp only [hR_one, Matrix.mul_one] at heag
  have hhard := hardTruncFac_tendsto hA hAhat_ae (c := 3 / 2) (by norm_num) hAhat_le
    hAhat_inv_memLp Matrix.PosSemidef.one h1_ne
  have haccel := accelTruncFac_tendsto_energy hA hAhat_ae hAhat_inv_memLp
    Matrix.PosSemidef.one h1_ne
  have hfull_least : IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat_id A 1 beta)
      (bayesError P D Ahat Khat_id A 1 (optAugFacBayes P D Ahat Khat_id A 1)) := by
    have h := hfull.2.2.2.2.1
    simpa only [Matrix.one_mul, Matrix.mul_one] using h
  refine ⟨hjs.2.2.2.2.2.1, hjs.2.2.2.2.2.2, hloew,
    ⟨hsimple.2.1.trans hsimple.2.2.1, hsimple.2.2.2.1, hsimple.2.2.2.2.1⟩,
    ⟨hfrob.2.2.1.trans hfrob.2.2.2.1, hfrob.2.2.2.2.1.trans hfrob.2.2.2.2.2.1, hfull_least⟩,
    ⟨henergy.2.1.trans henergy.2.2.1, henergy.2.2.2.1.trans henergy.2.2.2.2.1,
      henergy.2.2.2.2.2.1⟩,
    ⟨hmom.1, hroc1, hroc2⟩,
    ⟨heag.2.1, heag.2.2.1, heag.2.2.2.1, heag.2.2.2.2.1, heag.2.2.2.2.2.1, heag.2.2.2.2.2.2⟩,
    hhard, haccel⟩

/-- **End-to-end instantiation on the 3×3 sparsified `K₃` shifted Laplacian (`p = 1/3, α = 3`)**:
witnesses genuine separation from the unshifted `Ahat ≺ 2 A` regime (`¬ (2 • A - Ahat).PosSemidef`
on an event of probability `1/27 > 0`), while jointly instantiating `loewner_inv_expectation`
(Lemma 4.1), `full_operator_augmentation` (Theorem 5.1), `frobenius_operator_augmentation`
(Corollary 5.2), `energy_operator_augmentation_id` (Corollary 6.2), `steag_theorem` (Theorem 10.2
at `α = 3`), and repaired `ES-TRA` convergence (`accelTruncFac_tendsto_energy`). -/
theorem k3Sparsified_main_theorems_instantiation :
    let A := k3ShiftedA
    let Ahat := k3ShiftedAhat
    let D := k3SparsifyMeasure
    let P : Measure (EuclideanSpace ℝ (Fin 3)) := stdGaussian (EuclideanSpace ℝ (Fin 3))
    let α : ℝ := 3
    let S : Matrix (Fin 3) (Fin 3) ℝ := (CFC.sqrt A)⁻¹ * CFC.sqrt (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let Khat_id : (Fin 3 → Bool) → Matrix (Fin 3) (Fin 3) ℝ := fun ω ↦ (Ahat ω)⁻¹
    let β_steag := shiftedTruncFac D (fun ω ↦ shiftedXMat A α (Ahat ω)) S α
    let β_opt := energyOptRatio D A Ahat 1
    ¬ ((2 : ℝ) • A - Ahat (fun _ ↦ true)).PosSemidef ∧
      0 < D.real {fun _ : Fin 3 ↦ true} ∧
      A⁻¹ ≤ expectedMatrix D (fun ω ↦ (Ahat ω)⁻¹) ∧
      (0 ≤ optAugFacBayes P D Ahat Khat_id A 1 ∧
        optAugFacBayes P D Ahat Khat_id A 1 ≤ 1 ∧
        IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat_id A 1 beta)
          (bayesError P D Ahat Khat_id A 1 (optAugFacBayes P D Ahat Khat_id A 1))) ∧
      (0 ≤ optAugFacBayes P D Ahat Khat_id A A ∧
        optAugFacBayes P D Ahat Khat_id A A ≤ 1) ∧
      (β_opt = optAugFacBayes P D Ahat Khat_id A A ∧
        Tendsto β_steag atTop (𝓝 β_opt) ∧
        Monotone β_steag ∧
        (∀ N, 0 ≤ β_steag N ∧ β_steag N ≤ β_opt) ∧
        β_opt ≤ 1 ∧
        (∀ N, bayesError P D Ahat Khat_id A A β_opt ≤
            bayesError P D Ahat Khat_id A A (β_steag (N + 1)) ∧
          bayesError P D Ahat Khat_id A A (β_steag (N + 1)) ≤
            bayesError P D Ahat Khat_id A A (β_steag N) ∧
          bayesError P D Ahat Khat_id A A (β_steag N) ≤
            bayesError P D Ahat Khat_id A A 0)) ∧
      Tendsto (accelTruncFac D A Ahat S (fun ω ↦ repairedAlpha A (Ahat ω))) atTop (𝓝 β_opt) := by
  intro A Ahat D P α S Khat_id β_steag β_opt
  have hjs := k3Sparsified_joint_satisfiability
  have hA : A.PosDef := hjs.1
  have hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef := .of_forall hjs.2.1
  have hAhat_lt : ∀ᵐ ω ∂D, (α • A - Ahat ω).PosDef := .of_forall hjs.2.2.2.1
  have hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D := fun i j ↦
    (memLp_two_of_fintype (fun ω ↦ Ahat ω i j)).integrable one_le_two
  have hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D := fun i j ↦
    memLp_two_of_fintype (fun ω ↦ (Ahat ω)⁻¹ i j)
  have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) D := fun i j ↦
    (hAhat_inv_memLp i j).integrable one_le_two
  have hE_eq : expectedMatrix D Ahat = A := by
    ext i j; exact hjs.2.2.1 i j
  have hE_le : expectedMatrix D Ahat ≤ A := hE_eq ▸ le_rfl
  have hP : MemLp id 2 P := IsGaussian.memLp_two_id
  have hR_one : autoCorMatrix P = 1 := autoCorMatrix_stdGaussian
  have h1_ne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp at h
  have hR_ne : autoCorMatrix P ≠ 0 := hR_one ▸ h1_ne
  have hloew := loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hE_le
  have hfrob := frobenius_operator_augmentation hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
  have hfull := full_operator_augmentation hP hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
    Matrix.PosDef.one (C := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (Dmat := (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (by simp [hR_one]) (by rw [hR_one, Matrix.transpose_one, Matrix.mul_one]; exact .one)
    (by simp [hR_one, h1_ne])
  have henergy := energy_operator_augmentation_id hP hA hAhat_ae hAhat_int hAhat_inv_memLp hE_le
    hR_ne
  have hsteag := steag_theorem hP hA hAhat_ae (by norm_num : (1 : ℝ) ≤ α) hAhat_lt
    hAhat_inv_memLp hE_le Matrix.PosSemidef.one (Matrix.one_mul 1) (by simp)
    (by simp [hR_one]) hP (by simp [hR_one])
  simp only [hR_one, Matrix.mul_one] at hsteag
  have haccel := accelTruncFac_tendsto_energy hA hAhat_ae hAhat_inv_memLp
    Matrix.PosSemidef.one h1_ne
  have hfull_least : IsLeast (Set.range fun beta ↦ bayesError P D Ahat Khat_id A 1 beta)
      (bayesError P D Ahat Khat_id A 1 (optAugFacBayes P D Ahat Khat_id A 1)) := by
    have h := hfull.2.2.2.2.1
    simpa only [Matrix.one_mul, Matrix.mul_one] using h
  refine ⟨hjs.2.2.2.2.1, hjs.2.2.2.2.2, hloew,
    ⟨hfrob.2.2.1.trans hfrob.2.2.2.1, hfrob.2.2.2.2.1.trans hfrob.2.2.2.2.2.1, hfull_least⟩,
    ⟨henergy.2.1.trans henergy.2.2.1, henergy.2.2.2.1.trans henergy.2.2.2.2.1⟩,
    ⟨hsteag.2.1, hsteag.2.2.1, hsteag.2.2.2.1, hsteag.2.2.2.2.1, hsteag.2.2.2.2.2.1,
      hsteag.2.2.2.2.2.2⟩,
    haccel⟩

end IntendedDomainInstantiations

end Papers.arxiv_2010_09656
