module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, Lamberto Rondoni,
   "Necessary and sufficient conditions for time reversal symmetry in presence of magnetic
   fields", arXiv:2008.05193 (v1), https://arxiv.org/abs/2008.05193, DOI:
   https://doi.org/10.3390/sym12081336. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05193.MinimalCouplingAndGauge

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Magnetic-Field Pseudovector Conditions and Scalar Potential Invariance

This module formalizes Section 2.4 of Carbone and Rondoni (`arXiv:2008.05193v1`), establishing
the gauge-free characterization of time-reversal invariance in terms of the magnetic field
$\boldsymbol{B} = \nabla \times \boldsymbol{A}$, the explicit component matching conditions for
all $20$ generalized time-reversal operators, and invariance in the presence of scalar and
phase-space potentials.

## Main declarations

* `Papers.arxiv_2008_05193.TimeReversalOp.pseudoVecAct`:
  pseudovector transformation $(\mathcal{M}' \boldsymbol{B})(\boldsymbol{x}) =
  \det(\mathcal{M}_M)\,\mathcal{M}_M \boldsymbol{B}(\mathcal{M}_M \boldsymbol{x})$ (Eq. (2.40)).
* `Papers.arxiv_2008_05193.curlReal_vecFieldAct`:
  covariance identity $\nabla \times (\mathcal{M}' \boldsymbol{A}) =
  \mathcal{M}' (\nabla \times \boldsymbol{A})$.
* `Papers.arxiv_2008_05193.exists_gradReal_eq_of_curlReal_eq_zero`:
  three-dimensional Poincaré lemma on $\mathbb{R}^3$: any $C^2$ curl-free vector field is the
  gradient of a $C^2$ scalar potential.
* `Papers.arxiv_2008_05193.prop_2_2_magnetic_tri_iff`:
  gauge-free characterization $\mathcal{M}' \boldsymbol{A} \in [-\boldsymbol{A}] \iff
  \mathcal{M}' \boldsymbol{B} = -\boldsymbol{B}$ (Proposition 2.5, Eq. (2.40)).
* `Papers.arxiv_2008_05193.diag_magnetic_tri_iff`,
  `Papers.arxiv_2008_05193.swapXY_magnetic_tri_iff`,
  `Papers.arxiv_2008_05193.swapYZ_magnetic_tri_iff`,
  `Papers.arxiv_2008_05193.swapXZ_magnetic_tri_iff`:
  explicit component conditions for the $8$ diagonal (Eq. (2.43)) and $12$ non-diagonal
  (Eqs. (2.47)–(2.49)) generalized time-reversal operators.
* `Papers.arxiv_2008_05193.hamiltonian_gauge_tri_of_magnetic_and_pot`,
  `Papers.arxiv_2008_05193.scalarPotHamiltonian_gauge_tri`:
  invariance of Hamiltonians with general potentials (Eq. (2.50)) and scalar potentials
  (Eqs. (2.51)–(2.52)).

## Source correspondence

Corresponds to `template.tex` (`arXiv:2008.05193v1`), Section 2.4:
* Proposition 2.5, Eq. (2.40): `TimeReversalOp.pseudoVecAct`, `prop_2_2_magnetic_tri_iff`,
  `prop_2_2_minimalCoupling_tri_iff`.
* Eqs. (2.41)–(2.43): `diag_pseudoVecAct_apply`, `diag_magnetic_tri_iff`.
* Eqs. (2.44)–(2.49): `swapXY_pseudoVecAct_apply`, `swapYZ_pseudoVecAct_apply`,
  `swapXZ_pseudoVecAct_apply`, `swapXY_magnetic_tri_iff`, `swapYZ_magnetic_tri_iff`,
  `swapXZ_magnetic_tri_iff`.
* Eqs. (2.50)–(2.52): `hamiltonian_gauge_tri_of_magnetic_and_pot`, `scalarPotHamiltonian`,
  `scalarPotHamiltonian_gauge_tri`.
-/

public section

namespace Papers.arxiv_2008_05193

open MeasureTheory

/-- Pseudovector transformation of a 3D magnetic field under a generalized time-reversal
operation (Eq. (2.40)):
$(\mathcal{M}' \boldsymbol{B})(\boldsymbol{x}) =
\det(\mathcal{M}_M)\,\mathcal{M}_M \boldsymbol{B}(\mathcal{M}_M \boldsymbol{x})$. -/
noncomputable def TimeReversalOp.pseudoVecAct (op : TimeReversalOp)
    (B : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  op.matrix.det • op.vecFieldAct B x

@[simp] lemma TimeReversalOp.pseudoVecAct_apply (op : TimeReversalOp)
    (B : Euclid3 → Euclid3) (x : Euclid3) :
    op.pseudoVecAct B x =
      op.matrix.det • matMulEuclid3 op.matrix (B (matMulEuclid3 op.matrix x)) := by
  simp [TimeReversalOp.pseudoVecAct, TimeReversalOp.vecFieldAct_apply]

private lemma partialDerivReal_comp_matMul (M : Matrix (Fin 3) (Fin 3) ℝ)
    {f : Euclid3 → ℝ} (hf : Differentiable ℝ f) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ f (matMulEuclid3 M y)) x =
      fderiv ℝ f (matMulEuclid3 M x) (matMulEuclid3 M (EuclideanSpace.single k 1)) := by
  rw [partialDerivReal_apply]
  let L : Euclid3 →L[ℝ] Euclid3 := (matMulEuclid3Linear M).toContinuousLinearMap
  have hcomp :
      HasFDerivAt (fun y ↦ f (L y)) ((fderiv ℝ f (L x)).comp L) x :=
    (hf (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have hfun : (fun y ↦ f (matMulEuclid3 M y)) = fun y ↦ f (L y) := by
    funext y
    simp [L]
  rw [hfun, hcomp.fderiv]
  simp [L]

private lemma partialDerivReal_linear_comp_matMul (op : TimeReversalOp)
    {A : Euclid3 → Euclid3} (hA : ContDiff ℝ 1 A) (k j : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ op.vecFieldAct A y j) x =
      ∑ r : Fin 3, op.matrix j r *
        fderiv ℝ (fun y ↦ A y r) (matMulEuclid3 op.matrix x)
          (matMulEuclid3 op.matrix (EuclideanSpace.single k 1)) := by
  let L : Euclid3 →L[ℝ] Euclid3 := (matMulEuclid3Linear op.matrix).toContinuousLinearMap
  have hdA : ∀ r : Fin 3, Differentiable ℝ (fun y ↦ A y r) :=
    fun r ↦ (contDiff_coord hA r).differentiable one_ne_zero
  have hdComp : ∀ r : Fin 3, DifferentiableAt ℝ (fun y ↦ A (matMulEuclid3 op.matrix y) r) x := by
    intro r
    have hfun : (fun y ↦ A (matMulEuclid3 op.matrix y) r) = fun y ↦ A (L y) r := by
      funext y
      simp [L]
    rw [hfun]
    exact ((hdA r) (L x)).comp x L.differentiableAt
  have hvec : (fun y ↦ op.vecFieldAct A y j) =
      fun y ↦ ∑ r : Fin 3, op.matrix j r * A (matMulEuclid3 op.matrix y) r := by
    funext y
    simp [TimeReversalOp.vecFieldAct_apply, matMulEuclid3_apply]
  rw [partialDerivReal_apply, hvec, fderiv_fun_sum (fun r _ ↦ (hdComp r).const_mul _)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fderiv_const_mul (hdComp r)]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  rw [← partialDerivReal_apply, partialDerivReal_comp_matMul op.matrix (hdA r) k x]

private lemma fderiv_coord_single_eq (f : Euclid3 → ℝ) (k : Fin 3) (y : Euclid3) :
    fderiv ℝ f y (EuclideanSpace.single k 1) = partialDerivReal k f y :=
  (partialDerivReal_apply k f y).symm

private lemma matrix_entry_eq_matMul_single (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    M i j = matMulEuclid3 M (EuclideanSpace.single j 1) i := by
  simp [matMulEuclid3_apply, PiLp.single_apply]

/-- Curl transforms as a pseudovector under every generalized time-reversal operation:
$\nabla \times (\mathcal{M}' \boldsymbol{A}) = \mathcal{M}' (\nabla \times \boldsymbol{A})$. -/
theorem curlReal_vecFieldAct (op : TimeReversalOp) {A : Euclid3 → Euclid3}
    (hA : ContDiff ℝ 1 A) (x : Euclid3) :
    curlReal (op.vecFieldAct A) x = op.pseudoVecAct (curlReal A) x := by
  have hsingle : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3),
      matMulEuclid3 M (EuclideanSpace.single k 1) =
        ∑ m : Fin 3, M m k • EuclideanSpace.single m 1 := by
    intro M k
    ext m
    fin_cases k <;> fin_cases m <;>
      simp [matMulEuclid3_apply, Fin.sum_univ_three, PiLp.single_apply]
  have hstep : ∀ k j : Fin 3,
      partialDerivReal k (fun y ↦ op.vecFieldAct A y j) x =
        ∑ r : Fin 3, ∑ m : Fin 3,
          op.matrix j r * op.matrix m k * partialDerivReal m (fun y ↦ A y r)
            (matMulEuclid3 op.matrix x) := by
    intro k j
    rw [partialDerivReal_linear_comp_matMul op hA k j x]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsingle, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_coord_single_eq]
    ring
  cases op with
  | diag s₁ s₂ s₃ =>
    ext j
    fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlReal_apply_zero,
        curlReal_apply_one, curlReal_apply_two, hstep, Fin.sum_univ_three,
        matrix_entry_eq_matMul_single, TimeReversalOp.pseudoVecAct_apply,
        TimeReversalOp.det_matrix, TimeReversalOp.matMul_diag, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Matrix.cons_val_zero, partialDerivReal_apply]
      norm_num
      cases s₁ <;> cases s₂ <;> cases s₃ <;> simp <;> ring
  | swapXY sP s₃ =>
    ext j
    fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlReal_apply_zero,
        curlReal_apply_one, curlReal_apply_two, hstep, Fin.sum_univ_three,
        matrix_entry_eq_matMul_single, TimeReversalOp.pseudoVecAct_apply,
        TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapXY, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Matrix.cons_val_zero, partialDerivReal_apply]
      norm_num
      cases sP <;> cases s₃ <;> simp <;> ring
  | swapYZ s₁ sP =>
    ext j
    fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlReal_apply_zero,
        curlReal_apply_one, curlReal_apply_two, hstep, Fin.sum_univ_three,
        matrix_entry_eq_matMul_single, TimeReversalOp.pseudoVecAct_apply,
        TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapYZ, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Matrix.cons_val_zero, partialDerivReal_apply]
      norm_num
      cases s₁ <;> cases sP <;> simp <;> ring
  | swapXZ sP s₂ =>
    ext j
    fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlReal_apply_zero,
        curlReal_apply_one, curlReal_apply_two, hstep, Fin.sum_univ_three,
        matrix_entry_eq_matMul_single, TimeReversalOp.pseudoVecAct_apply,
        TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapXZ, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Matrix.cons_val_zero, partialDerivReal_apply]
      norm_num
      cases sP <;> cases s₂ <;> simp <;> ring

private lemma partialDerivReal_symm_of_curlReal_eq_zero {F : Euclid3 → Euclid3}
    (hcurl : ∀ x : Euclid3, curlReal F x = 0) (i j : Fin 3) (x : Euclid3) :
    partialDerivReal i (fun y ↦ F y j) x = partialDerivReal j (fun y ↦ F y i) x := by
  have h0 := congr_fun (congrArg WithLp.ofLp (hcurl x)) 0
  have h1 := congr_fun (congrArg WithLp.ofLp (hcurl x)) 1
  have h2 := congr_fun (congrArg WithLp.ofLp (hcurl x)) 2
  simp only [curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two, PiLp.zero_apply,
    partialDerivReal_apply, sub_eq_zero] at h0 h1 h2 ⊢
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

/-- Three-dimensional Poincaré lemma on $\mathbb{R}^3$: any $C^2$ curl-free vector field
$\boldsymbol{F}$ is the gradient $\nabla G$ of a $C^2$ scalar function $G$. -/
theorem exists_gradReal_eq_of_curlReal_eq_zero {F : Euclid3 → Euclid3}
    (hF : ContDiff ℝ 2 F) (hcurl : ∀ x : Euclid3, curlReal F x = 0) :
    ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧ ∀ x : Euclid3, gradReal G x = F x := by
  let ω : Euclid3 → (Euclid3 →L[ℝ] ℝ) := fun x ↦
    ∑ j : Fin 3, F x j • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)
  have hω_cd : ContDiff ℝ 2 ω := by
    refine ContDiff.sum fun j _ ↦ ?_
    exact (contDiff_coord hF j).smul contDiff_const
  have hω_single : ∀ (x : Euclid3) (k : Fin 3), ω x (EuclideanSpace.single k 1) = F x k := by
    intro x k
    simp [ω, PiLp.proj_apply, PiLp.single_apply]
  have hdω_single : ∀ (a : Euclid3) (i j : Fin 3),
      fderiv ℝ ω a (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        partialDerivReal i (fun y ↦ F y j) a := by
    intro a i j
    have hd : DifferentiableAt ℝ ω a := hω_cd.differentiable (by norm_num) a
    have h1 : fderiv ℝ (fun y ↦ ω y (EuclideanSpace.single j 1)) a (EuclideanSpace.single i 1) =
        fderiv ℝ ω a (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have h2 : (fun y ↦ ω y (EuclideanSpace.single j 1)) = fun y ↦ F y j :=
      funext fun y ↦ hω_single y j
    rw [← h1, h2, ← partialDerivReal_apply]
  have hdω : ∀ a ∈ (Set.univ : Set Euclid3), ∀ v w : Euclid3,
      fderiv ℝ ω a v w = fderiv ℝ ω a w v := by
    intro a _ v w
    have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ j : Fin 3, w j • EuclideanSpace.single j 1 := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, hw]
    conv_rhs => rw [hw, hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hdω_single, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDerivReal_symm_of_curlReal_eq_zero hcurl i j a]
    ring
  obtain ⟨G, hG⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    convex_univ isOpen_univ (hω_cd.differentiable (by norm_num)).differentiableOn hdω
  have hfderivG : fderiv ℝ G = ω := funext fun x ↦ (hG x trivial).fderiv
  have hG_cd : ContDiff ℝ 2 G := by
    have h1 : ContDiff ℝ ((1 : ℕ) + 1) G :=
      contDiff_succ_iff_fderiv.mpr
        ⟨fun x ↦ (hG x trivial).differentiableAt, by simp, hfderivG ▸ hω_cd.of_le (by norm_num)⟩
    have h2 : (((1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) = 2 := by norm_num
    exact h2 ▸ h1
  refine ⟨G, hG_cd, fun x ↦ ?_⟩
  ext j
  simp [gradReal_apply, partialDerivReal_apply, hfderivG, hω_single]

/-- Proposition 2.5 (Eq. (2.40)): for a $C^2$ vector potential $\boldsymbol{A}$ with
magnetic field $\boldsymbol{B} = \nabla \times \boldsymbol{A}$, a generalized time-reversal
operation $\mathcal{M}$ satisfies $\mathcal{M}' \boldsymbol{A} \in [-\boldsymbol{A}]$ if and
only if $\mathcal{M}' \boldsymbol{B} = -\boldsymbol{B}$. -/
theorem prop_2_2_magnetic_tri_iff (op : TimeReversalOp) {A : Euclid3 → Euclid3}
    (hA : ContDiff ℝ 2 A) :
    GaugeEquivalent (op.vecFieldAct A) (fun x ↦ -A x) ↔
      ∀ x : Euclid3, op.pseudoVecAct (curlReal A) x = -curlReal A x := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  constructor
  · intro hgauge x
    have hnegA : ContDiff ℝ 1 (fun y ↦ -A y) := hA1.neg
    have hcurl_eq := curlReal_eq_of_gaugeEquivalent hnegA hgauge x
    rw [curlReal_vecFieldAct op hA1 x] at hcurl_eq
    have hcurl_neg : curlReal (fun y ↦ -A y) x = -curlReal A x := by
      have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y j) x :=
        fun j ↦ (contDiff_coord hA1 j).differentiable one_ne_zero x
      ext j
      fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlReal_apply_zero,
          curlReal_apply_one, curlReal_apply_two, PiLp.neg_apply, partialDerivReal_apply,
          fderiv_fun_neg, neg_apply]
        ring
    exact hcurl_eq.trans hcurl_neg
  · intro hB
    let F : Euclid3 → Euclid3 := fun x ↦ op.vecFieldAct A x + A x
    have hlin : ContDiff ℝ 2 (matMulEuclid3Linear op.matrix).toContinuousLinearMap :=
      (matMulEuclid3Linear op.matrix).toContinuousLinearMap.contDiff
    have hcomp : ContDiff ℝ 2 (op.vecFieldAct A) := by
      have heq : op.vecFieldAct A =
          (matMulEuclid3Linear op.matrix).toContinuousLinearMap ∘
            A ∘ (matMulEuclid3Linear op.matrix).toContinuousLinearMap := by
        funext x
        simp [TimeReversalOp.vecFieldAct_apply]
      rw [heq]
      exact hlin.comp (hA.comp hlin)
    have hF : ContDiff ℝ 2 F := hcomp.add hA
    have hcurlF : ∀ x : Euclid3, curlReal F x = 0 := by
      intro x
      have hd1 : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ op.vecFieldAct A y j) x :=
        fun j ↦ (contDiff_coord (hcomp.of_le (by norm_num)) j).differentiable one_ne_zero x
      have hd2 : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y j) x :=
        fun j ↦ (contDiff_coord hA1 j).differentiable one_ne_zero x
      have hadd : curlReal F x = curlReal (op.vecFieldAct A) x + curlReal A x := by
        ext j
        fin_cases j <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F, curlReal_apply_zero,
            curlReal_apply_one, curlReal_apply_two, PiLp.add_apply, partialDerivReal_apply,
            fderiv_fun_add (hd1 _) (hd2 _), add_apply]
          ring
      rw [hadd, curlReal_vecFieldAct op hA1 x, hB x, neg_add_cancel]
    obtain ⟨G, hG, hgrad⟩ := exists_gradReal_eq_of_curlReal_eq_zero hF hcurlF
    rw [gaugeEquivalent_iff]
    refine ⟨G, hG, fun x ↦ ?_⟩
    have hgx := hgrad x
    ext j
    have hcj := congr_fun (congrArg WithLp.ofLp hgx) j
    simp only [F, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply] at hcj ⊢
    linarith

/-- Full equivalence of Propositions 2.4 and 2.5 for $q \neq 0$: minimal-coupling
kinetic invariance up to a $C^2$ gauge transformation holds iff
$\mathcal{M}' \boldsymbol{B} = -\boldsymbol{B}$. -/
theorem prop_2_2_minimalCoupling_tri_iff (op : TimeReversalOp) {q : ℝ} (hq : q ≠ 0)
    {A : Euclid3 → Euclid3} (hA : ContDiff ℝ 2 A) :
    (∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧
      ∀ x p : Euclid3, ‖(op.phaseMap (x, p)).2 - q • A (op.phaseMap (x, p)).1‖ ^ 2 =
        ‖p - q • (A x + gradReal G x)‖ ^ 2) ↔
      ∀ x : Euclid3, op.pseudoVecAct (curlReal A) x = -curlReal A x :=
  (prop_2_1_gauge_tri_iff op hq A).trans (prop_2_2_magnetic_tri_iff op hA)

/-- Diagonal pseudovector action (Eq. (2.42)). -/
lemma diag_pseudoVecAct_apply (s₁ s₂ s₃ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.diag s₁ s₂ s₃).pseudoVecAct B x =
      let xT := matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x
      (signVal s₁ * signVal s₂ * signVal s₃) •
        WithLp.toLp 2 ![signVal s₁ * B xT 0, signVal s₂ * B xT 1, signVal s₃ * B xT 2] := by
  simp [TimeReversalOp.pseudoVecAct_apply, TimeReversalOp.det_matrix, TimeReversalOp.matMul_diag]

/-- Diagonal magnetic-field matching conditions (Eq. (2.43)):
$B_1 = -s_2 s_3 B_1^T$, $B_2 = -s_1 s_3 B_2^T$, $B_3 = -s_1 s_2 B_3^T$. -/
theorem diag_magnetic_tri_iff (s₁ s₂ s₃ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.diag s₁ s₂ s₃).pseudoVecAct B x = -B x ↔
      let xT := matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x
      B x 0 = -signVal s₂ * signVal s₃ * B xT 0 ∧
        B x 1 = -signVal s₁ * signVal s₃ * B xT 1 ∧
        B x 2 = -signVal s₁ * signVal s₂ * B xT 2 := by
  rw [diag_pseudoVecAct_apply, WithLp.ext_iff, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs1 := signVal_mul_self s₁
  have hs2 := signVal_mul_self s₂
  have hs3 := signVal_mul_self s₃
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 - (signVal s₂ * signVal s₃ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 0) * hs1
    · linear_combination h1 - (signVal s₁ * signVal s₃ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 1) * hs2
    · linear_combination h2 - (signVal s₁ * signVal s₂ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 2) * hs3
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 + (signVal s₂ * signVal s₃ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 0) * hs1
    · linear_combination h1 + (signVal s₁ * signVal s₃ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 1) * hs2
    · linear_combination h2 + (signVal s₁ * signVal s₂ *
        B (matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x) 2) * hs3

/-- Non-diagonal $xy$-swap pseudovector action (Eq. (2.44)). -/
lemma swapXY_pseudoVecAct_apply (sP s₃ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapXY sP s₃).pseudoVecAct B x =
      let xT := matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x
      (-signVal s₃) •
        WithLp.toLp 2 ![signVal sP * B xT 1, signVal sP * B xT 0, signVal s₃ * B xT 2] := by
  simp [TimeReversalOp.pseudoVecAct_apply, TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapXY]

/-- Non-diagonal $xy$-swap magnetic-field matching conditions (Eq. (2.47)):
$B_1 = s_3 s_P B_2^T$, $B_2 = s_3 s_P B_1^T$, $B_3 = B_3^T$. -/
theorem swapXY_magnetic_tri_iff (sP s₃ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapXY sP s₃).pseudoVecAct B x = -B x ↔
      let xT := matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x
      B x 0 = signVal s₃ * signVal sP * B xT 1 ∧
        B x 1 = signVal s₃ * signVal sP * B xT 0 ∧
        B x 2 = B xT 2 := by
  rw [swapXY_pseudoVecAct_apply, WithLp.ext_iff, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs3 := signVal_mul_self s₃
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2 +
        (B (matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x) 2) * hs3
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2 -
        (B (matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x) 2) * hs3

/-- Non-diagonal $yz$-swap pseudovector action (Eq. (2.45)). -/
lemma swapYZ_pseudoVecAct_apply (s₁ sP : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapYZ s₁ sP).pseudoVecAct B x =
      let xT := matMulEuclid3 (TimeReversalOp.swapYZ s₁ sP).matrix x
      (-signVal s₁) •
        WithLp.toLp 2 ![signVal s₁ * B xT 0, signVal sP * B xT 2, signVal sP * B xT 1] := by
  simp [TimeReversalOp.pseudoVecAct_apply, TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapYZ]

/-- Non-diagonal $yz$-swap magnetic-field matching conditions (Eq. (2.48)):
$B_1 = B_1^T$, $B_2 = s_1 s_P B_3^T$, $B_3 = s_1 s_P B_2^T$. -/
theorem swapYZ_magnetic_tri_iff (s₁ sP : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapYZ s₁ sP).pseudoVecAct B x = -B x ↔
      let xT := matMulEuclid3 (TimeReversalOp.swapYZ s₁ sP).matrix x
      B x 0 = B xT 0 ∧
        B x 1 = signVal s₁ * signVal sP * B xT 2 ∧
        B x 2 = signVal s₁ * signVal sP * B xT 1 := by
  rw [swapYZ_pseudoVecAct_apply, WithLp.ext_iff, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs1 := signVal_mul_self s₁
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 +
        (B (matMulEuclid3 (TimeReversalOp.swapYZ s₁ sP).matrix x) 0) * hs1
    · linear_combination h1
    · linear_combination h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 -
        (B (matMulEuclid3 (TimeReversalOp.swapYZ s₁ sP).matrix x) 0) * hs1
    · linear_combination h1
    · linear_combination h2

/-- Non-diagonal $xz$-swap pseudovector action (Eq. (2.46)). -/
lemma swapXZ_pseudoVecAct_apply (sP s₂ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapXZ sP s₂).pseudoVecAct B x =
      let xT := matMulEuclid3 (TimeReversalOp.swapXZ sP s₂).matrix x
      (-signVal s₂) •
        WithLp.toLp 2 ![signVal sP * B xT 2, signVal s₂ * B xT 1, signVal sP * B xT 0] := by
  simp [TimeReversalOp.pseudoVecAct_apply, TimeReversalOp.det_matrix, TimeReversalOp.matMul_swapXZ]

/-- Non-diagonal $xz$-swap magnetic-field matching conditions (Eq. (2.49)):
$B_1 = s_2 s_P B_3^T$, $B_2 = B_2^T$, $B_3 = s_2 s_P B_1^T$. -/
theorem swapXZ_magnetic_tri_iff (sP s₂ : Bool) (B : Euclid3 → Euclid3) (x : Euclid3) :
    (TimeReversalOp.swapXZ sP s₂).pseudoVecAct B x = -B x ↔
      let xT := matMulEuclid3 (TimeReversalOp.swapXZ sP s₂).matrix x
      B x 0 = signVal s₂ * signVal sP * B xT 2 ∧
        B x 1 = B xT 1 ∧
        B x 2 = signVal s₂ * signVal sP * B xT 0 := by
  rw [swapXZ_pseudoVecAct_apply, WithLp.ext_iff, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hs2 := signVal_mul_self s₂
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1 +
        (B (matMulEuclid3 (TimeReversalOp.swapXZ sP s₂).matrix x) 1) * hs2
    · linear_combination h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1 -
        (B (matMulEuclid3 (TimeReversalOp.swapXZ sP s₂).matrix x) 1) * hs2
    · linear_combination h2

/-- Full $N$-particle Hamiltonian invariance up to a $C^2$ gauge transformation (Eqs. (2.40),
(2.50)): if $\mathcal{M}' (\nabla \times \boldsymbol{A}) = -\nabla \times \boldsymbol{A}$
and $U(\mathcal{M}_C \boldsymbol{X}, -\mathcal{M}_C \boldsymbol{P}, \boldsymbol{C}) =
U(\boldsymbol{X}, \boldsymbol{P}, \boldsymbol{C})$, then there exists $G \in C^2$ such that
$H(\mathcal{M}\Gamma; \boldsymbol{A}) = H(\Gamma; \boldsymbol{A} + \nabla G)$. -/
theorem hamiltonian_gauge_tri_of_magnetic_and_pot {N : ℕ} {Param : Type*} (op : TimeReversalOp)
    (q m : Fin N → ℝ) {A : Euclid3 → Euclid3} (hA : ContDiff ℝ 2 A)
    (U : PhaseSpace N → Param → ℝ) (C : Param)
    (hB : ∀ x : Euclid3, op.pseudoVecAct (curlReal A) x = -curlReal A x)
    (hU : ∀ Γ : PhaseSpace N, U (multiPhaseMap (fun _ ↦ op) Γ) C = U Γ C) :
    ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧
      ∀ Γ : PhaseSpace N,
        hamiltonian q m A (fun Γ' ↦ U Γ' C) (multiPhaseMap (fun _ ↦ op) Γ) =
          hamiltonian q m (fun x ↦ A x + gradReal G x) (fun Γ' ↦ U Γ' C) Γ := by
  have hgauge := (prop_2_2_magnetic_tri_iff op hA).mpr hB
  obtain ⟨G, hG, hkin⟩ := multi_kinetic_gauge_tri op q m A hgauge
  refine ⟨G, hG, fun Γ ↦ ?_⟩
  simp only [hamiltonian_apply, hkin Γ, hU Γ]

/-- $N$-particle Hamiltonian with a scalar potential $\Phi(\boldsymbol{X})$ (Eq. (2.51)). -/
noncomputable def scalarPotHamiltonian {N : ℕ} (q m : Fin N → ℝ) (A : Euclid3 → Euclid3)
    (Φ : (Fin N → Euclid3) → ℝ) (Γ : PhaseSpace N) : ℝ :=
  (∑ i : Fin N, minimalCouplingKinetic (q i) (m i) A (Γ i)) + Φ (fun i ↦ (Γ i).1)

@[simp] lemma scalarPotHamiltonian_apply {N : ℕ} (q m : Fin N → ℝ) (A : Euclid3 → Euclid3)
    (Φ : (Fin N → Euclid3) → ℝ) (Γ : PhaseSpace N) :
    scalarPotHamiltonian q m A Φ Γ =
      (∑ i : Fin N, minimalCouplingKinetic (q i) (m i) A (Γ i)) + Φ (fun i ↦ (Γ i).1) := by
  simp [scalarPotHamiltonian]

/-- Scalar-potential Hamiltonian invariance (Eqs. (2.51)–(2.52)): if
$\mathcal{M}' (\nabla \times \boldsymbol{A}) = -\nabla \times \boldsymbol{A}$ and
$\Phi(\mathcal{M}_C \boldsymbol{X}) = \Phi(\boldsymbol{X})$, then
$H(\mathcal{M}\Gamma; \boldsymbol{A}) = H(\Gamma; \boldsymbol{A} + \nabla G)$ for a $C^2$
gauge function $G$. -/
theorem scalarPotHamiltonian_gauge_tri {N : ℕ} (op : TimeReversalOp) (q m : Fin N → ℝ)
    {A : Euclid3 → Euclid3} (hA : ContDiff ℝ 2 A) (Φ : (Fin N → Euclid3) → ℝ)
    (hB : ∀ x : Euclid3, op.pseudoVecAct (curlReal A) x = -curlReal A x)
    (hΦ : ∀ X : Fin N → Euclid3, Φ (fun i ↦ matMulEuclid3 op.matrix (X i)) = Φ X) :
    ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧
      ∀ Γ : PhaseSpace N,
        scalarPotHamiltonian q m A Φ (multiPhaseMap (fun _ ↦ op) Γ) =
          scalarPotHamiltonian q m (fun x ↦ A x + gradReal G x) Φ Γ := by
  have hgauge := (prop_2_2_magnetic_tri_iff op hA).mpr hB
  obtain ⟨G, hG, hkin⟩ := multi_kinetic_gauge_tri op q m A hgauge
  refine ⟨G, hG, fun Γ ↦ ?_⟩
  rw [scalarPotHamiltonian_apply, scalarPotHamiltonian_apply, hkin Γ]
  simp only [multiPhaseMap_apply, TimeReversalOp.phaseMap_fst]
  congr 1
  exact hΦ (fun i ↦ (Γ i).1)

end Papers.arxiv_2008_05193
