module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.MarchenkoPasturShannon
public import PaperLib.Probability.SpikedSampleCovariance.AsymptoticLimits
public import Papers.arxiv_2006_10189.LinearComplexity

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.Covariance

/-!
# High-Dimensional Random Design Asymptotics for Optimal Redundancy

This module formalizes the random-matrix asymptotic analysis of optimal redundancy (Theorem 4,
Eq. `(43)`, and Appendix C.4 Eq. `(71)`) from Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J.
Wainwright, *Revisiting minimum description length complexity in overparameterized models*
(`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.IsRotationallyInvariant`,
  `Papers.arxiv_2006_10189.IsRotationallyInvariant.integral_rotatedParam_sq`:
  rotational invariance of a random parameter vector `\theta_\star` and exact coordinatewise
  second-moment identity `\mathbb{E}[(U^\top \theta_\star)_i^2] = \mathbb{E}[\Vert \theta_\star
  \Vert^2] / d`.
- `Papers.arxiv_2006_10189.expected_linearRedundancyPerSample_le`,
  `Papers.arxiv_2006_10189.expected_linearRedundancyPerSample_sorted_le`:
  Jensen upper bound on expected per-sample optimal redundancy expressed as a scaled logarithmic
  integral against the empirical spectral measure of `X^\top X`.
- `Papers.arxiv_2006_10189.tendsto_ae_spectral_shannonTransform`,
  `Papers.arxiv_2006_10189.tendsto_ae_spectral_shannonTransform_of_tendsto`:
  almost-sure Portmanteau and Bai–Yin upper-edge cutoff convergence of the empirical spectral
  logarithmic transform to the Marchenko–Pastur Shannon transform.
- `Papers.arxiv_2006_10189.limsup_expected_linearRedundancyPerSample_le`,
  `Papers.arxiv_2006_10189.limsup_expected_linearRedundancyPerSample_le_paper_rhs`:
  sharp high-dimensional `\limsup` bound (with factor `1 / 2`) and the paper's un-halved bound.
- `Papers.arxiv_2006_10189.isRotationallyInvariant_stdGaussian_smul`,
  `Papers.arxiv_2006_10189.rademacher_stdGaussian_witness`:
  non-vacuous joint Rademacher + standard Gaussian witness satisfying all hypotheses simultaneously.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Appendix A.3: Theorem 4, Eq. `(43)`.
  - Appendix C.4: proof of Theorem 4, Eqs. `(69)`–`(72)`.

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for the dropped factor of
`1 / 2` in Appendix C.4 (Eq. `(71)` and surrounding displays) and `\limsup` vs. `\lim` in
Theorem 4. Here `tendsto_ae_spectral_shannonTransform` and
`limsup_expected_linearRedundancyPerSample_le` prove the sharp `1 / 2`-scaled limit and `\limsup`
bound, and `limsup_expected_linearRedundancyPerSample_le_paper_rhs` deduces the paper's bound as
a corollary.
-/

public section

namespace Papers.arxiv_2006_10189

open BoundedContinuousFunction Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Rotational Invariance and Coordinate Second Moments -/

section RotationalInvariance

/-- A random parameter vector `\theta_\star : \Omega_\Theta \to \mathbb{R}^d` is *rotationally
invariant* under `P_\Theta` if `V \theta_\star \stackrel{d}{=} \theta_\star` for every orthogonal
matrix `V \in O(d)`. -/
def IsRotationallyInvariant {d : ℕ} {ΩΘ : Type*} [MeasurableSpace ΩΘ]
    (PΘ : Measure ΩΘ) (θstar : ΩΘ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ V ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    IdentDistrib (fun ω ↦ V.toEuclideanLin (θstar ω)) θstar PΘ PΘ

@[simp, grind =]
theorem isRotationallyInvariant_iff {d : ℕ} {ΩΘ : Type*} [MeasurableSpace ΩΘ]
    (PΘ : Measure ΩΘ) (θstar : ΩΘ → EuclideanSpace ℝ (Fin d)) :
    IsRotationallyInvariant PΘ θstar ↔
      ∀ V ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        IdentDistrib (fun ω ↦ V.toEuclideanLin (θstar ω)) θstar PΘ PΘ := Iff.rfl

private lemma transpose_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (A := U)).mp hU

private lemma permMatrix_mem_orthogonalGroup {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.permMatrix ℝ σ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Any rotationally invariant random parameter vector is a.e.-measurable. -/
theorem IsRotationallyInvariant.aemeasurable {d : ℕ} {ΩΘ : Type*} [MeasurableSpace ΩΘ]
    {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    (hrot : IsRotationallyInvariant PΘ θstar) :
    AEMeasurable θstar PΘ :=
  (hrot 1 (Submonoid.one_mem _)).aemeasurable_snd

/-- Rotating `\theta_\star` by `U^\top` for any orthogonal matrix `U` preserves its distribution. -/
theorem IsRotationallyInvariant.identDistrib_rotatedParam {d : ℕ} {ΩΘ : Type*}
    [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    (hrot : IsRotationallyInvariant PΘ θstar) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω ↦ rotatedParam U (θstar ω)) θstar PΘ PΘ := by
  simpa only [rotatedParam_apply] using hrot Uᵀ (transpose_mem_orthogonalGroup hU)

/-- Every coordinate `(U^\top \theta_\star)_i` of a rotated rotationally invariant vector is
identically distributed with the `0`-th (and any `j`-th) coordinate of `\theta_\star`. -/
theorem IsRotationallyInvariant.identDistrib_rotatedParam_coord {d : ℕ} {ΩΘ : Type*}
    [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    (hrot : IsRotationallyInvariant PΘ θstar) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i j : Fin d) :
    IdentDistrib (fun ω ↦ rotatedParam U (θstar ω) i) (fun ω ↦ θstar ω j) PΘ PΘ := by
  let P_swap := Equiv.Perm.permMatrix ℝ (Equiv.swap i j)
  have hcoord_j : (fun ω ↦ (P_swap.toEuclideanLin (θstar ω)).ofLp i) =
      fun ω ↦ θstar ω j := by
    ext ω
    change (P_swap *ᵥ (θstar ω).ofLp) i = θstar ω j
    rw [Matrix.permMatrix_mulVec]
    simp
  have h1 : IdentDistrib (fun ω ↦ rotatedParam U (θstar ω) i)
      (fun ω ↦ θstar ω i) PΘ PΘ :=
    (hrot.identDistrib_rotatedParam hU).comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable
  have h2 : IdentDistrib (fun ω ↦ θstar ω j) (fun ω ↦ θstar ω i) PΘ PΘ := by
    have hsw := (hrot P_swap (permMatrix_mem_orthogonalGroup (Equiv.swap i j))).comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable
    change IdentDistrib (fun ω ↦ (P_swap.toEuclideanLin (θstar ω)).ofLp i)
      (fun ω ↦ (θstar ω).ofLp i) PΘ PΘ at hsw
    rwa [hcoord_j] at hsw
  exact h1.trans h2.symm

private lemma integrable_coord_sq_of_norm_sq {d : ℕ} {ΩΘ : Type*} [MeasurableSpace ΩΘ]
    {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    (hm : AEMeasurable θstar PΘ) (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ) (j : Fin d) :
    Integrable (fun ω ↦ (θstar ω j) ^ 2) PΘ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (θstar ω j) ^ 2) PΘ :=
    ((continuous_pow 2).comp
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).measurable
      |>.comp_aemeasurable hm |>.aestronglyMeasurable
  refine hint.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |θstar ω j| ≤ ‖θstar ω‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (θstar ω) j
  calc
    (θstar ω j) ^ 2 = |θstar ω j| ^ 2 := (sq_abs _).symm
    _ ≤ ‖θstar ω‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (θstar ω j), norm_nonneg (θstar ω)]) hle

/-- **Second-moment equipartition under rotational invariance**:
if `\theta_\star` is rotationally invariant with finite second moment `\mathbb{E}[\Vert \theta_\star
\Vert^2]`, then for every orthogonal matrix `U` and coordinate `i`, `(U^\top \theta_\star)_i^2`
is integrable and `\mathbb{E}[(U^\top \theta_\star)_i^2] = \mathbb{E}[\Vert \theta_\star \Vert^2] /
d` whenever `0 < d`. -/
theorem IsRotationallyInvariant.integral_rotatedParam_sq {d : ℕ} (hd : 0 < d) {ΩΘ : Type*}
    [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    (hrot : IsRotationallyInvariant PΘ θstar) (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) :
    Integrable (fun ω ↦ (rotatedParam U (θstar ω) i) ^ 2) PΘ ∧
      ∫ ω, (rotatedParam U (θstar ω) i) ^ 2 ∂PΘ =
        (∫ ω, ‖θstar ω‖ ^ 2 ∂PΘ) / (d : ℝ) := by
  have hsq_id : ∀ j : Fin d,
      IdentDistrib (fun ω ↦ (rotatedParam U (θstar ω) i) ^ 2) (fun ω ↦ (θstar ω j) ^ 2) PΘ PΘ :=
    fun j ↦ (hrot.identDistrib_rotatedParam_coord hU i j).comp (continuous_pow 2).measurable
  have hj_int : ∀ j : Fin d, Integrable (fun ω ↦ (θstar ω j) ^ 2) PΘ :=
    integrable_coord_sq_of_norm_sq hrot.aemeasurable hint
  have hi_int : Integrable (fun ω ↦ (rotatedParam U (θstar ω) i) ^ 2) PΘ :=
    (hsq_id ⟨0, hd⟩).integrable_iff.mpr (hj_int ⟨0, hd⟩)
  refine ⟨hi_int, ?_⟩
  have hnorm_sum : (fun ω ↦ ‖θstar ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d, (θstar ω j) ^ 2 := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hsum_int : ∫ ω, ‖θstar ω‖ ^ 2 ∂PΘ = ∑ j : Fin d, ∫ ω, (θstar ω j) ^ 2 ∂PΘ := by
    rw [hnorm_sum]
    exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hj_int j
  have hconst : ∑ j : Fin d, ∫ ω, (θstar ω j) ^ 2 ∂PΘ =
      (d : ℝ) * ∫ ω, (rotatedParam U (θstar ω) i) ^ 2 ∂PΘ := by
    have heq : ∀ j : Fin d,
        ∫ ω, (θstar ω j) ^ 2 ∂PΘ = ∫ ω, (rotatedParam U (θstar ω) i) ^ 2 ∂PΘ :=
      fun j ↦ (hsq_id j).integral_eq.symm
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hsum_int, hconst, mul_div_cancel_left₀ _ hd_ne]

end RotationalInvariance

/-! ### 2. Finite-Sample Jensen Bound and Spectral Measure Representation -/

section FiniteSampleJensen

private lemma sum_diagConj_eq_sum_eigenvalues {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    (g : ℝ → ℝ) (hXX : (Xᵀ * X).IsHermitian) :
    ∑ i : Fin d, g (ρ i) = ∑ i : Fin d, g (hXX.eigenvalues i) := by
  have hchar : (Xᵀ * X).charpoly = (Matrix.diagonal ρ).charpoly := by
    rw [hX, diagConjMatrix_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (A := U)).mp hU, Matrix.one_mul]
  have hroots₁ : (Matrix.diagonal ρ).charpoly.roots = Multiset.map ρ Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots₂ := hXX.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots₂
  have hms : Multiset.map ρ Finset.univ.val =
      Multiset.map hXX.eigenvalues Finset.univ.val := by
    rw [← hroots₁, ← hchar]
    exact hroots₂
  calc
    ∑ i : Fin d, g (ρ i)
      = (Multiset.map g (Multiset.map ρ Finset.univ.val)).sum := by
          rw [Multiset.map_map]; rfl
    _ = (Multiset.map g (Multiset.map hXX.eigenvalues Finset.univ.val)).sum := by rw [hms]
    _ = ∑ i : Fin d, g (hXX.eigenvalues i) := by
          rw [Multiset.map_map]; rfl

private lemma log_one_add_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

private lemma log_one_add_term_integrable {n d : ℕ} {ΩΘ : Type*} [MeasurableSpace ΩΘ]
    {PΘ : Measure ΩΘ} {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)}
    {X : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    (hrot : IsRotationallyInvariant PΘ θstar) (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ)
    (hd : 0 < d) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin d) :
    Integrable (fun ω ↦ Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq)) PΘ := by
  have hi_int := (hrot.integral_rotatedParam_sq hd hint hU i).1
  have hρ := eigenval_nonneg_of_diag hU hX i
  have hmeas_w : AEMeasurable (fun ω ↦ rotatedParam U (θstar ω) i) PΘ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable
      |>.comp_aemeasurable (hrot.identDistrib_rotatedParam hU).aemeasurable_fst
  have hmeas_log : AEStronglyMeasurable
      (fun ω ↦ Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq)) PΘ := by
    have hcont : Continuous (fun w : ℝ ↦ Real.log (1 + ρ i * w ^ 2 / σSq)) :=
      (by continuity : Continuous (fun w : ℝ ↦ 1 + ρ i * w ^ 2 / σSq)).log fun w ↦ by
        have : 0 ≤ ρ i * w ^ 2 / σSq := by positivity
        linarith
    exact (hcont.measurable.comp_aemeasurable hmeas_w).aestronglyMeasurable
  refine (hi_int.const_mul (ρ i / σSq)).mono' hmeas_log (.of_forall fun ω ↦ ?_)
  have hnonneg : 0 ≤ ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    show ρ i / σSq * (rotatedParam U (θstar ω) i) ^ 2 =
      ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq by ring]
  exact log_one_add_le_self_of_nonneg hnonneg

private lemma expected_linearRedundancyPerSample_le_aux {n d : ℕ} [Nonempty (Fin d)]
    (_hn : 0 < n) (hd : 0 < d)
    (X : Matrix (Fin n) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    {ΩΘ : Type*} [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} [IsProbabilityMeasure PΘ]
    {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)} (hrot : IsRotationallyInvariant PΘ θstar)
    (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ) {σSq : ℝ} (hσ : 0 < σSq) :
    let snr := (∫ ω, ‖θstar ω‖ ^ 2 ∂PΘ) / (σSq * (d : ℝ))
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    ∫ ω, linearRedundancyPerSample X U (θstar ω) σSq ∂PΘ ≤
      2⁻¹ * ((d : ℝ) / (n : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) := by
  intro snr hXX
  have hpt : (fun ω ↦ linearRedundancyPerSample X U (θstar ω) σSq) =
      fun ω ↦ (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq) :=
    funext fun ω ↦ linearRedundancyPerSample_eq hU hX (θstar ω) hσ
  have hterm_int : ∀ i : Fin d,
      Integrable (fun ω ↦ Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq)) PΘ :=
    log_one_add_term_integrable hU hX hrot hint hd hσ
  rw [hpt, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hjensen : ∀ i : Fin d,
      ∫ ω, Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq) ∂PΘ ≤
        Real.log (1 + ρ i * snr) := by
    intro i
    have hρ := eigenval_nonneg_of_diag hU hX i
    obtain ⟨hi_int, hi_eq⟩ := hrot.integral_rotatedParam_sq hd hint hU i
    let f : ΩΘ → ℝ := fun ω ↦ 1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq
    have hf_int : Integrable f PΘ :=
      (integrable_const (1 : ℝ)).add ((hi_int.const_mul (ρ i / σSq)).congr
        (.of_forall fun ω ↦ by ring))
    have hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) Real.log :=
      strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr zero_lt_one)
        (convex_Ici 1)
    have hcont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun x hx ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    have hf_mem : ∀ᵐ ω ∂PΘ, f ω ∈ Set.Ici (1 : ℝ) := .of_forall fun ω ↦ by
      have : 0 ≤ ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq := by positivity
      change 1 ≤ 1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq
      linarith
    have hle := hconc.le_map_integral hcont isClosed_Ici hf_mem hf_int (hterm_int i)
    have hf_val : ∫ ω, f ω ∂PΘ = 1 + ρ i * snr := by
      have hmul_int : Integrable (fun ω ↦ ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq) PΘ :=
        (hi_int.const_mul (ρ i / σSq)).congr (.of_forall fun ω ↦ by ring)
      calc
        ∫ ω, f ω ∂PΘ
          = (∫ _ω, (1 : ℝ) ∂PΘ) +
              ∫ ω, ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq ∂PΘ :=
              integral_add (integrable_const (1 : ℝ)) hmul_int
        _ = 1 + (ρ i / σSq) * ∫ ω, (rotatedParam U (θstar ω) i) ^ 2 ∂PΘ := by
              rw [integral_const, probReal_univ, one_smul]
              congr 1
              rw [← integral_const_mul]
              exact integral_congr_ae (.of_forall fun ω ↦ by ring)
        _ = 1 + ρ i * snr := by
              rw [hi_eq]
              dsimp only [snr]
              ring
    rwa [hf_val] at hle
  have hsum_le :
      (2 * (n : ℝ))⁻¹ *
          ∑ i : Fin d, ∫ ω, Real.log (1 + ρ i * (rotatedParam U (θstar ω) i) ^ 2 / σSq) ∂PΘ ≤
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * snr) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hjensen i) (by positivity)
  have hspec_eq :
      2⁻¹ * ((d : ℝ) / (n : ℝ)) *
          ∫ x, Real.log (1 + snr * x) ∂((Xᵀ * X).spectralMeasure hXX : Measure ℝ) =
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * snr) := by
    have hXX' : (Xᵀ * X).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hXX
    have hsm : ((Xᵀ * X).spectralMeasure hXX : Measure ℝ) =
        ((Xᵀ * X).spectralMeasure hXX' : Measure ℝ) := rfl
    rw [hsm, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul,
      ← sum_diagConj_eq_sum_eigenvalues hU hX (fun t ↦ Real.log (1 + snr * t)) hXX']
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hcomm : ∑ i : Fin d, Real.log (1 + snr * ρ i) = ∑ i : Fin d, Real.log (1 + ρ i * snr) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [← hcomm]
    field_simp
  linarith

/-- **Finite-sample Jensen & spectral-measure bound**:
for any linear design `X` with orthogonal eigenbasis `(U, \rho)` of `X^\top X` and any
rotationally invariant `\theta_\star` with `\mathrm{SNR} = \mathbb{E}[\Vert \theta_\star \Vert^2]
/ (\sigma^2 d)`,
`\mathbb{E}[\frac{1}{n} \mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star},
  \mathcal{Q}_{\mathrm{Ridge}}^X)] \le \frac{d}{2 n} \int \log(1 + \mathrm{SNR} \cdot x)\,
  d\widehat{F}_d(x)`. -/
theorem expected_linearRedundancyPerSample_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (X : Matrix (Fin n) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    {ΩΘ : Type*} [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} [IsProbabilityMeasure PΘ]
    {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)} (hrot : IsRotationallyInvariant PΘ θstar)
    (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ) {σSq : ℝ} (hσ : 0 < σSq) :
    let snr := (∫ ω, ‖θstar ω‖ ^ 2 ∂PΘ) / (σSq * (d : ℝ))
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    ∫ ω, linearRedundancyPerSample X U (θstar ω) σSq ∂PΘ ≤
      2⁻¹ * ((d : ℝ) / (n : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(@Matrix.spectralMeasure (Fin d) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hd) (Xᵀ * X) hXX : Measure ℝ) :=
  @expected_linearRedundancyPerSample_le_aux n d (Fin.pos_iff_nonempty.mp hd)
    hn hd X U ρ hU hX ΩΘ _ PΘ _ θstar hrot hint σSq hσ

/-- Sorted-eigenbasis specialization of `expected_linearRedundancyPerSample_le` using
`sortedRightEigenbasis X`. -/
theorem expected_linearRedundancyPerSample_sorted_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (X : Matrix (Fin n) (Fin d) ℝ)
    {ΩΘ : Type*} [MeasurableSpace ΩΘ] {PΘ : Measure ΩΘ} [IsProbabilityMeasure PΘ]
    {θstar : ΩΘ → EuclideanSpace ℝ (Fin d)} (hrot : IsRotationallyInvariant PΘ θstar)
    (hint : Integrable (fun ω ↦ ‖θstar ω‖ ^ 2) PΘ) {σSq : ℝ} (hσ : 0 < σSq) :
    let snr := (∫ ω, ‖θstar ω‖ ^ 2 ∂PΘ) / (σSq * (d : ℝ))
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    ∫ ω, linearRedundancyPerSample X (sortedRightEigenbasis X) (θstar ω) σSq ∂PΘ ≤
      2⁻¹ * ((d : ℝ) / (n : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(@Matrix.spectralMeasure (Fin d) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hd) (Xᵀ * X) hXX : Measure ℝ) := by
  obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted X
  exact expected_linearRedundancyPerSample_le hn hd X hU hX hrot hint hσ

end FiniteSampleJensen

/-! ### 3. High-Dimensional Random-Matrix Limit and Theorem 4 -/

section AsymptoticMarchenkoPastur

private lemma spectralMeasure_one_eq_dirac_one (m : ℕ) [Nonempty (Fin m)] :
    ((1 : Matrix (Fin m) (Fin m) ℝ).spectralMeasure Matrix.isHermitian_one) =
      (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  have heig : ∀ i : Fin m, (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvalues i = 1 := by
    intro i
    have hmul := (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).mulVec_eigenvectorBasis i
    have hne' :
        ⇑((Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis i) ≠ (0 : Fin m → ℝ) :=
      fun h0 ↦
        (Matrix.isHermitian_one (n := Fin m) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero
          i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne' (by dsimp only; rw [one_smul]; exact hmul)).symm
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

private lemma nthEigenvalue_one_of_lt {m j : ℕ} (hj : j < m) :
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)).posSemidef.isHermitian.nthEigenvalue j = 1 := by
  set h1 := (Matrix.PosDef.one (n := Fin m) (R := ℝ)).posSemidef.isHermitian
  have hroots : (1 : Matrix (Fin m) (Fin m) ℝ).charpoly.roots =
      Multiset.map (fun _ : Fin m ↦ (1 : ℝ)) Finset.univ.val := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn h1.eigenvalues₀ = List.ofFn (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [← h1.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    have hanti : Antitone (fun _ : Fin m ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
    exact hanti.sortedGE_ofFn
  have hj' : j < Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hj
  rw [h1.nthEigenvalue_of_lt hj']
  simpa only [List.getElem?_ofFn, hj, hj', dite_true, Option.some.injEq] using
    congrArg (fun l : List ℝ ↦ l[j]?) hsort

private lemma isIsotropicSpikedPopulation_one {d : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))]
    (hd : ∀ k, 0 < d k) :
    IsIsotropicSpikedPopulation
      (fun k ↦ (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)) 1 Fin.elim0 := by
  rw [isIsotropicSpikedPopulation_iff, isSpikedPopulation_iff]
  refine ⟨zero_lt_one,
    ⟨isCompactNonnegProbMeasure_dirac_one, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun _ ↦ Matrix.PosDef.one.posSemidef, ?_,
      Eventually.of_forall fun k ↦ ⟨hd k, fun i ↦ Fin.elim0 i⟩, ?_⟩,
    fun _ ↦ Matrix.PosDef.one.posSemidef,
    Eventually.of_forall fun k j _ hj ↦ nthEigenvalue_one_of_lt hj⟩
  · have hspec : ∀ k,
        ((1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).spectralMeasure
          Matrix.PosDef.one.posSemidef.isHermitian) =
        ⟨Measure.dirac 1, inferInstance⟩ := fun k ↦ by
      simpa only using spectralMeasure_one_eq_dirac_one (d k)
    simp_rw [hspec]
    exact tendsto_const_nhds
  · simp only [upperSupportEdge_dirac]
    have heig : ∀ k,
        (Matrix.PosDef.one (n := Fin (d k)) (R := ℝ)).posSemidef.isHermitian.nthEigenvalue 0 =
          1 := fun k ↦ nthEigenvalue_one_of_lt (hd k)
    simp_rw [heig]
    exact tendsto_const_nhds

private lemma transpose_mul_self_normalizedSlice {p n : ℕ} (_hn : 0 < n)
    (W : Matrix (Fin p) (Fin n) ℝ) :
    let X : Matrix (Fin n) (Fin p) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Wᵀ
    Xᵀ * X = Matrix.anisotropicSampleCovariance (1 : Matrix (Fin p) (Fin p) ℝ) W := by
  intro X
  have hsqrt :
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = 1 / (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.sampleCovariance_def]
  simp only [X, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hsqrt, Matrix.conjTranspose_eq_transpose_of_trivial]

private noncomputable def clampedLogMulBCF (snr B : ℝ) (hsnr : 0 ≤ snr) (hB : 0 ≤ B) :
    ℝ →ᵇ ℝ :=
  let f : C(ℝ, ℝ) :=
    ⟨fun x ↦ Real.log (1 + snr * max 0 (min x B)),
      (continuous_const.add
        (continuous_const.mul (continuous_const.max (continuous_id.min continuous_const)))).log
        fun x ↦ by
          have : 0 ≤ snr * max 0 (min x B) := mul_nonneg hsnr (le_max_left _ _)
          change 1 + snr * max 0 (min x B) ≠ 0
          linarith⟩
  BoundedContinuousFunction.mkOfBound f (Real.log (1 + snr * B)) fun x y ↦ by
    have hx0 : 0 ≤ f x := Real.log_nonneg (by
      have : 0 ≤ snr * max 0 (min x B) := mul_nonneg hsnr (le_max_left _ _)
      change 1 ≤ 1 + snr * max 0 (min x B)
      linarith)
    have hy0 : 0 ≤ f y := Real.log_nonneg (by
      have : 0 ≤ snr * max 0 (min y B) := mul_nonneg hsnr (le_max_left _ _)
      change 1 ≤ 1 + snr * max 0 (min y B)
      linarith)
    have hx1 : f x ≤ Real.log (1 + snr * B) :=
      Real.log_le_log
        (by
          have : 0 ≤ snr * max 0 (min x B) := mul_nonneg hsnr (le_max_left _ _)
          change 0 < 1 + snr * max 0 (min x B)
          linarith)
        (by gcongr; exact max_le hB (min_le_right x B))
    have hy1 : f y ≤ Real.log (1 + snr * B) :=
      Real.log_le_log
        (by
          have : 0 ≤ snr * max 0 (min y B) := mul_nonneg hsnr (le_max_left _ _)
          change 0 < 1 + snr * max 0 (min y B)
          linarith)
        (by gcongr; exact max_le hB (min_le_right y B))
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma clampedLogMulBCF_apply_of_mem_Icc {snr B x : ℝ} (hsnr : 0 ≤ snr) (hB : 0 ≤ B)
    (hx : x ∈ Set.Icc 0 B) :
    clampedLogMulBCF snr B hsnr hB x = Real.log (1 + snr * x) := by
  dsimp only [clampedLogMulBCF]
  rw [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    min_eq_left hx.2, max_eq_right hx.1]

private lemma eigenvalues_le_nthEigenvalue_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (i : Fin m) :
    hA.eigenvalues i ≤ hA.nthEigenvalue 0 := by
  have hm : 0 < Fintype.card (Fin m) := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [hA.nthEigenvalue_of_lt hm]
  have hroots₁ := hA.roots_charpoly_eq_eigenvalues
  have hroots₂ := hA.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots₁ hroots₂
  have hmem : hA.eigenvalues i ∈ Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    rw [← hroots₂, hroots₁]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  rw [← hj]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))

private lemma tendsto_ae_spectral_shannonTransform_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))] {γ M₄ snr : ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄) (hsnr : 0 ≤ snr) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (2⁻¹ * (γ * marchenkoPasturShannonTransform γ snr)))) := by
  intro X
  have hA := isIsotropicSpikedPopulation_one hS.featureDim_pos
  have hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹) :=
    summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono
  have hmp := isotropicSpiked_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hA (fun k ↦ hZ.isStandardizedFourthMomentMatrix_nestedMatrixSlice (d k) (n k))
  have hbulk := isotropicSpiked_sampleCovariance_tendsto_ae_bulk hS hn_mono hM₄ hA hZ
  have hgmp : generalizedMarchenkoPasturMeasure γ (Measure.dirac 1) = marchenkoPasturMeasure γ := by
    rw [generalizedMarchenkoPasturMeasure_dirac hS.aspectRatio_pos zero_le_one,
      show (fun x : ℝ ↦ (1 : ℝ) * x) = id by ext x; simp, Measure.map_id]
  have hprob_mp : IsProbabilityMeasure (marchenkoPasturMeasure γ) :=
    isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le
  set B : ℝ := 2 * marchenkoPasturUpperEdge γ
  have hB_pos : 0 < B := by dsimp only [B]; linarith [marchenkoPasturUpperEdge_pos γ]
  let φ : ℝ →ᵇ ℝ := clampedLogMulBCF snr B hsnr hB_pos.le
  have hφ_mp : ∫ x, φ x ∂marchenkoPasturMeasure γ = marchenkoPasturShannonTransform γ snr := by
    rw [marchenkoPasturShannonTransform_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    exact clampedLogMulBCF_apply_of_mem_Icc hsnr hB_pos.le
      ⟨hx.1, le_trans hx.2 (by dsimp only [B]; linarith [marchenkoPasturUpperEdge_pos γ])⟩
  have hae_raw : ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr)) := by
    filter_upwards [hmp, hbulk] with ω hω_mp hω_bulk
    have hspec_eq : ∀ k,
        (((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω))) =
        ((Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
          (nestedMatrixSlice Z (d k) (n k) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _)) := fun k ↦ by
      refine Matrix.spectralMeasure_eq_of_charpoly_eq _ _ ?_
      rw [transpose_mul_self_normalizedSlice (hS.sampleSize_pos k)]
    have hω_mp' : Tendsto
        (fun k ↦ ((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)))
        atTop (𝓝 ⟨marchenkoPasturMeasure γ, hprob_mp⟩) := by
      simp_rw [hspec_eq]
      convert hω_mp using 2
      ext s
      simp [hgmp]
    have hport := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω_mp') φ
    simp only [ProbabilityMeasure.coe_mk] at hport
    rw [hφ_mp] at hport
    have hev_edge : ∀ᶠ k in atTop,
        (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue 0 < B := by
      have hω_bulk' : Tendsto
          (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).nthEigenvalue 0)
          atTop (𝓝 (marchenkoPasturUpperEdge γ)) := by
        simpa only [one_mul] using hω_bulk
      have hev1 : ∀ᶠ k in atTop,
          (Matrix.isHermitian_anisotropicSampleCovariance
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).nthEigenvalue 0 < B :=
        hω_bulk'.eventually
          (Iio_mem_nhds (by dsimp only [B]; linarith [marchenkoPasturUpperEdge_pos γ]))
      refine hev1.mono fun k hk ↦ ?_
      have hchar : ((X k ω)ᵀ * (X k ω)).charpoly =
          (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).charpoly := by
        rw [transpose_mul_self_normalizedSlice (hS.sampleSize_pos k)]
      rwa [(Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue_eq_of_charpoly_eq
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) hchar 0]
    have hev_int_eq : ∀ᶠ k in atTop,
        ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
        ∫ x, φ x ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) := by
      refine hev_edge.mono fun k hk ↦ ?_
      have hXX' : ((X k ω)ᵀ * (X k ω)).IsHermitian := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self (X k ω)
      have hsm_eq :
          (((X k ω)ᵀ * (X k ω)).spectralMeasure
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
          (((X k ω)ᵀ * (X k ω)).spectralMeasure hXX' : Measure ℝ) := rfl
      have hpsd : ((X k ω)ᵀ * (X k ω)).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (X k ω)
      rw [hsm_eq, Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure,
        smul_eq_mul, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnonneg : 0 ≤ hXX'.eigenvalues i := hpsd.eigenvalues_nonneg i
      have hle_B : hXX'.eigenvalues i ≤ B :=
        le_trans (eigenvalues_le_nthEigenvalue_zero hXX' i) hk.le
      exact (clampedLogMulBCF_apply_of_mem_Icc hsnr hB_pos.le ⟨hnonneg, hle_B⟩).symm
    have hint_lim : Tendsto
        (fun k ↦ ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
        atTop (𝓝 (marchenkoPasturShannonTransform γ snr)) :=
      hport.congr' (hev_int_eq.mono fun _ h ↦ h.symm)
    exact hS.tendsto_aspectRatio.mul hint_lim
  refine ⟨hae_raw, hae_raw.mono fun ω hω ↦ ?_⟩
  simpa only [mul_assoc] using hω.const_mul (2⁻¹ : ℝ)

/-- **Portmanteau + Bai–Yin spectral-transform convergence** (repaired Appendix C.4 Eq. `(71)`):
for an i.i.d. standardized finite-fourth-moment matrix sequence `X_k = n_k^{-1/2} Z_k^\top` under
`IsMarchenkoPasturSchedule d n γ`, almost surely:
- `(d_k / n_k) \int \log(1 + \mathrm{SNR} \cdot x)\, d\widehat{F}_{d_k}(x) \to
  \gamma \mathcal{V}_\gamma(\mathrm{SNR})`, and
- `\frac{d_k}{2 n_k} \int \log(1 + \mathrm{SNR} \cdot x)\, d\widehat{F}_{d_k}(x) \to
  \frac{1}{2} \gamma \mathcal{V}_\gamma(\mathrm{SNR})`. -/
theorem tendsto_ae_spectral_shannonTransform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {γ M₄ snr : ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄) (hsnr : 0 ≤ snr) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snr * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (2⁻¹ * (γ * marchenkoPasturShannonTransform γ snr)))) :=
  @tendsto_ae_spectral_shannonTransform_aux Ω _ P _ d n
    (fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) γ M₄ snr hS hn_mono hM₄ Z hZ hsnr

private lemma abs_log_one_add_mul_sub_le {s₁ s₂ x : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hx : 0 ≤ x) :
    |Real.log (1 + s₁ * x) - Real.log (1 + s₂ * x)| ≤ |s₁ - s₂| * x := by
  have h1 : 0 < 1 + s₁ * x := by positivity
  have h2 : 0 < 1 + s₂ * x := by positivity
  wlog hle : s₂ ≤ s₁
  · have hge : s₁ ≤ s₂ := le_of_not_ge hle
    rw [abs_sub_comm, abs_sub_comm s₁ s₂]
    exact this hs₂ hs₁ hx h2 h1 hge
  have hlog_ge : 0 ≤ Real.log (1 + s₁ * x) - Real.log (1 + s₂ * x) :=
    sub_nonneg.mpr (Real.log_le_log h2 (by nlinarith))
  rw [abs_of_nonneg hlog_ge, abs_of_nonneg (sub_nonneg.mpr hle), ← Real.log_div h1.ne' h2.ne']
  have hdiv : (1 + s₁ * x) / (1 + s₂ * x) - 1 = (s₁ - s₂) * x / (1 + s₂ * x) := by
    field_simp [h2.ne']
    ring
  have hlog_ub := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [hdiv] at hlog_ub
  have hfrac_le : (s₁ - s₂) * x / (1 + s₂ * x) ≤ (s₁ - s₂) * x :=
    div_le_self (by nlinarith) (by linarith [mul_nonneg hs₂ hx])
  exact hlog_ub.trans hfrac_le

private lemma tendsto_ae_spectral_shannonTransform_of_tendsto_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))] {γ M₄ snr : ℝ} {snrSeq : ℕ → ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    (hsnrSeq_nn : ∀ k, 0 ≤ snrSeq k) (hsnr : 0 ≤ snr)
    (hsnr_lim : Tendsto snrSeq atTop (𝓝 snr)) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snrSeq k * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snrSeq k * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (2⁻¹ * (γ * marchenkoPasturShannonTransform γ snr)))) := by
  intro X
  obtain ⟨hbase, _⟩ := tendsto_ae_spectral_shannonTransform hS hn_mono hM₄ hZ hsnr
  have hA := isIsotropicSpikedPopulation_one hS.featureDim_pos
  have hbulk := isotropicSpiked_sampleCovariance_tendsto_ae_bulk hS hn_mono hM₄ hA hZ
  set B : ℝ := 2 * marchenkoPasturUpperEdge γ
  have hB_pos : 0 < B := by dsimp only [B]; linarith [marchenkoPasturUpperEdge_pos γ]
  have hae_raw : ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snrSeq k * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr)) := by
    filter_upwards [hbase, hbulk] with ω hω_base hω_bulk
    have hev_edge : ∀ᶠ k in atTop,
        (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue 0 < B := by
      have hω_bulk' : Tendsto
          (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).nthEigenvalue 0)
          atTop (𝓝 (marchenkoPasturUpperEdge γ)) := by
        simpa only [one_mul] using hω_bulk
      have hev1 : ∀ᶠ k in atTop,
          (Matrix.isHermitian_anisotropicSampleCovariance
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).nthEigenvalue 0 < B :=
        hω_bulk'.eventually
          (Iio_mem_nhds (by dsimp only [B]; linarith [marchenkoPasturUpperEdge_pos γ]))
      refine hev1.mono fun k hk ↦ ?_
      have hchar : ((X k ω)ᵀ * (X k ω)).charpoly =
          (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
            (nestedMatrixSlice Z (d k) (n k) ω)).charpoly := by
        rw [transpose_mul_self_normalizedSlice (hS.sampleSize_pos k)]
      rwa [(Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue_eq_of_charpoly_eq
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) hchar 0]
    have hdiff_zero : Tendsto
        (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
            ∫ x, Real.log (1 + snrSeq k * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
              (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) -
          ((d k : ℝ) / (n k : ℝ)) *
            ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
              (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun k ↦ ((d k : ℝ) / (n k : ℝ)) * (|snrSeq k - snr| * B))
          atTop (𝓝 (γ * (0 * B))) := by
        refine hS.tendsto_aspectRatio.mul ?_
        have hzero : Tendsto (fun k ↦ |snrSeq k - snr|) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp hsnr_lim).congr fun _ ↦ rfl
        exact hzero.mul_const B
      rw [zero_mul, mul_zero] at hbound
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [sub_zero, Real.norm_eq_abs]
      refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _)
        (hev_edge.mono fun k hk ↦ ?_) hbound
      have hXX' : ((X k ω)ᵀ * (X k ω)).IsHermitian := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self (X k ω)
      have hsm_eq :
          (((X k ω)ᵀ * (X k ω)).spectralMeasure
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ) =
          (((X k ω)ᵀ * (X k ω)).spectralMeasure hXX' : Measure ℝ) := rfl
      have hpsd : ((X k ω)ᵀ * (X k ω)).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (X k ω)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d k : ℝ) / (n k : ℝ)),
        hsm_eq, Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure, Fintype.card_fin,
        smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (d k))), ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hd_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr (hS.featureDim_pos k)
      calc
        (d k : ℝ)⁻¹ * |∑ i : Fin (d k),
            (Real.log (1 + snrSeq k * hXX'.eigenvalues i) -
              Real.log (1 + snr * hXX'.eigenvalues i))|
          ≤ (d k : ℝ)⁻¹ * ∑ i : Fin (d k),
              |Real.log (1 + snrSeq k * hXX'.eigenvalues i) -
                Real.log (1 + snr * hXX'.eigenvalues i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hd_pos.le)
        _ ≤ (d k : ℝ)⁻¹ * ∑ _i : Fin (d k), (|snrSeq k - snr| * B) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hd_pos.le)
              have hnonneg : 0 ≤ hXX'.eigenvalues i := hpsd.eigenvalues_nonneg i
              have hle_B : hXX'.eigenvalues i ≤ B :=
                le_trans (eigenvalues_le_nthEigenvalue_zero hXX' i) hk.le
              exact le_trans (abs_log_one_add_mul_sub_le (hsnrSeq_nn k) hsnr hnonneg)
                (mul_le_mul_of_nonneg_left hle_B (abs_nonneg _))
        _ = |snrSeq k - snr| * B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    have hω_base' : Tendsto
        (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
          ∫ x, Real.log (1 + snr * x) ∂(((X k ω)ᵀ * (X k ω)).spectralMeasure
            (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
        atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr)) := hω_base
    have hadd := hdiff_zero.add hω_base'
    simpa only [zero_add, sub_add_cancel] using hadd
  refine ⟨hae_raw, hae_raw.mono fun ω hω ↦ ?_⟩
  simpa only [mul_assoc] using hω.const_mul (2⁻¹ : ℝ)

/-- Varying-SNR extension of `tendsto_ae_spectral_shannonTransform`: whenever
`snr_k \to \mathrm{SNR}`, the empirical spectral logarithmic integrals converge almost surely to
`\gamma \mathcal{V}_\gamma(\mathrm{SNR})` (and `\frac{1}{2} \gamma \mathcal{V}_\gamma(\mathrm{SNR})`
with the `1 / 2` factor). -/
theorem tendsto_ae_spectral_shannonTransform_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {γ M₄ snr : ℝ} {snrSeq : ℕ → ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    (hsnrSeq_nn : ∀ k, 0 ≤ snrSeq k) (hsnr : 0 ≤ snr)
    (hsnr_lim : Tendsto snrSeq atTop (𝓝 snr)) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snrSeq k * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (γ * marchenkoPasturShannonTransform γ snr))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
        ∫ x, Real.log (1 + snrSeq k * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
          (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ))
      atTop (𝓝 (2⁻¹ * (γ * marchenkoPasturShannonTransform γ snr)))) :=
  @tendsto_ae_spectral_shannonTransform_of_tendsto_aux Ω _ P _ d n
    (fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k))
    γ M₄ snr snrSeq hS hn_mono hM₄ Z hZ hsnrSeq_nn hsnr hsnr_lim

/-- **Theorem 4 (Appendix A.3, sharp `1/2`-scaled `\limsup` version)**:
under `IsMarchenkoPasturSchedule d n γ`, i.i.d. standardized finite-fourth-moment covariates
`X_k = n_k^{-1/2} Z_k^\top`, and rotationally invariant `\theta_{\star, k}` with
`\mathbb{E}[\Vert \theta_{\star, k} \Vert^2 / (\sigma_k^2 d_k)] \to \mathrm{SNR}`, almost surely
`\limsup_{k \to \infty} \mathbb{E}_{\theta_{\star, k}}[\frac{1}{n_k}
  \mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_{\star, k}}, \mathcal{Q}_{\mathrm{Ridge}}^{X_k})]
  \le \frac{1}{2} \gamma \mathcal{V}_\gamma(\mathrm{SNR})`. -/
theorem limsup_expected_linearRedundancyPerSample_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {γ M₄ snr : ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    {ΩΘ : ℕ → Type*} [∀ k, MeasurableSpace (ΩΘ k)]
    {PΘ : ∀ k, Measure (ΩΘ k)} [∀ k, IsProbabilityMeasure (PΘ k)]
    (θstar : ∀ k, ΩΘ k → EuclideanSpace ℝ (Fin (d k)))
    (hrot : ∀ k, IsRotationallyInvariant (PΘ k) (θstar k))
    (hint : ∀ k, Integrable (fun v ↦ ‖θstar k v‖ ^ 2) (PΘ k))
    {σSq : ℕ → ℝ} (hσ : ∀ k, 0 < σSq k) (hsnr : 0 ≤ snr)
    (hsnr_lim : Tendsto (fun k ↦ (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ)))
      atTop (𝓝 snr))
    (U : ∀ k, Ω → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hU : ∀ k ω, U k ω ∈ Matrix.orthogonalGroup (Fin (d k)) ℝ)
    (hX : ∀ k ω,
      let Xk := (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
      Xkᵀ * Xk = diagConjMatrix (U k ω) (fun i ↦
        (Matrix.isHermitian_conjTranspose_mul_self Xk).eigenvalues i)) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun k ↦ ∫ v, linearRedundancyPerSample (X k ω) (U k ω) (θstar k v) (σSq k) ∂PΘ k)
        atTop ≤
        2⁻¹ * (γ * marchenkoPasturShannonTransform γ snr) := by
  intro X
  let snrSeq : ℕ → ℝ := fun k ↦ (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ))
  have hsnrSeq_nn : ∀ k, 0 ≤ snrSeq k := fun k ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (hσ k).le (Nat.cast_nonneg _))
  obtain ⟨_, hae_lim⟩ := tendsto_ae_spectral_shannonTransform_of_tendsto
    hS hn_mono hM₄ hZ hsnrSeq_nn hsnr hsnr_lim
  filter_upwards [hae_lim] with ω hω
  let u : ℕ → ℝ :=
    fun k ↦ ∫ v, linearRedundancyPerSample (X k ω) (U k ω) (θstar k v) (σSq k) ∂PΘ k
  let v : ℕ → ℝ := fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
    ∫ x, Real.log (1 + snrSeq k * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
      (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
      (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ)
  have hu_le : u ≤ᶠ[atTop] v := Eventually.of_forall fun k ↦
    expected_linearRedundancyPerSample_le (hS.sampleSize_pos k) (hS.featureDim_pos k) (X k ω)
      (hU k ω) (hX k ω) (hrot k) (hint k) (hσ k)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg fun z ↦ by
    rw [linearRedundancyPerSample_def, optimalRedundancy_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_le atTop hu_nn
  exact (limsup_le_limsup hu_le hcob hω.isBoundedUnder_le).trans_eq hω.limsup_eq

/-- Explicit closed-form `\delta`-expression version of
`limsup_expected_linearRedundancyPerSample_le` (Theorem 4, Eq. `(43)`) for `0 < \mathrm{SNR}`,
retaining the sharp `1 / 2` factor. -/
theorem limsup_expected_linearRedundancyPerSample_le_closedForm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {γ M₄ snr : ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    {ΩΘ : ℕ → Type*} [∀ k, MeasurableSpace (ΩΘ k)]
    {PΘ : ∀ k, Measure (ΩΘ k)} [∀ k, IsProbabilityMeasure (PΘ k)]
    (θstar : ∀ k, ΩΘ k → EuclideanSpace ℝ (Fin (d k)))
    (hrot : ∀ k, IsRotationallyInvariant (PΘ k) (θstar k))
    (hint : ∀ k, Integrable (fun v ↦ ‖θstar k v‖ ^ 2) (PΘ k))
    {σSq : ℕ → ℝ} (hσ : ∀ k, 0 < σSq k) (hsnr : 0 < snr)
    (hsnr_eq : ∀ k, (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ)) = snr) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    let δ := marchenkoPasturDelta γ snr
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun k ↦ ∫ v, linearRedundancyPerSample (X k ω)
          (sortedRightEigenbasis (X k ω)) (θstar k v) (σSq k) ∂PΘ k)
        atTop ≤
        2⁻¹ * (γ * Real.log (1 + snr - δ) + Real.log (1 + γ * snr - δ) - δ / snr) := by
  intro X δ
  have hsnr_lim : Tendsto (fun k ↦ (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ)))
      atTop (𝓝 snr) := by
    simp_rw [hsnr_eq]
    exact tendsto_const_nhds
  let U : ∀ k, Ω → Matrix (Fin (d k)) (Fin (d k)) ℝ :=
    fun k ω ↦ sortedRightEigenbasis (X k ω)
  have hU_mem : ∀ k ω, U k ω ∈ Matrix.orthogonalGroup (Fin (d k)) ℝ :=
    fun k ω ↦ (transpose_mul_self_eq_diagConjMatrix_sorted (X k ω)).1
  have hX_sorted : ∀ k ω,
      (X k ω)ᵀ * (X k ω) = diagConjMatrix (U k ω) (fun i ↦
        (Matrix.isHermitian_conjTranspose_mul_self (X k ω)).nthEigenvalue i.val) :=
    fun k ω ↦ (transpose_mul_self_eq_diagConjMatrix_sorted (X k ω)).2
  let snrSeq : ℕ → ℝ := fun k ↦ (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ))
  have hsnrSeq_nn : ∀ k, 0 ≤ snrSeq k := fun k ↦ by
    simpa only [snrSeq, hsnr_eq k] using hsnr.le
  obtain ⟨_, hae_lim⟩ := tendsto_ae_spectral_shannonTransform_of_tendsto
    hS hn_mono hM₄ hZ hsnrSeq_nn hsnr.le hsnr_lim
  filter_upwards [hae_lim] with ω hω
  let u : ℕ → ℝ :=
    fun k ↦ ∫ v, linearRedundancyPerSample (X k ω) (U k ω) (θstar k v) (σSq k) ∂PΘ k
  let v : ℕ → ℝ := fun k ↦ 2⁻¹ * ((d k : ℝ) / (n k : ℝ)) *
    ∫ x, Real.log (1 + snrSeq k * x) ∂(@Matrix.spectralMeasure (Fin (d k)) ℝ _ _ _
      (Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)) ((X k ω)ᵀ * (X k ω))
      (Matrix.isHermitian_conjTranspose_mul_self (X k ω)) : Measure ℝ)
  have hu_le : u ≤ᶠ[atTop] v := Eventually.of_forall fun k ↦
    expected_linearRedundancyPerSample_le (hS.sampleSize_pos k) (hS.featureDim_pos k) (X k ω)
      (hU_mem k ω) (hX_sorted k ω) (hrot k) (hint k) (hσ k)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg fun z ↦ by
    rw [linearRedundancyPerSample_def, optimalRedundancy_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_le atTop hu_nn
  have hmain := (limsup_le_limsup hu_le hcob hω.isBoundedUnder_le).trans_eq hω.limsup_eq
  rwa [mul_marchenkoPasturShannonTransform hS.aspectRatio_pos hsnr.le] at hmain

/-- The paper's stated closed-form upper bound (Theorem 4, Eq. `(43)`, omitting the factor `1 / 2`)
deduced as a corollary since `\gamma \mathcal{V}_\gamma(\mathrm{SNR}) \ge 0` (see
`Papers/arxiv_2006_10189/README.md`). -/
theorem limsup_expected_linearRedundancyPerSample_le_paper_rhs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {γ M₄ snr : ℝ}
    (hS : IsMarchenkoPasturSchedule d n γ) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    {ΩΘ : ℕ → Type*} [∀ k, MeasurableSpace (ΩΘ k)]
    {PΘ : ∀ k, Measure (ΩΘ k)} [∀ k, IsProbabilityMeasure (PΘ k)]
    (θstar : ∀ k, ΩΘ k → EuclideanSpace ℝ (Fin (d k)))
    (hrot : ∀ k, IsRotationallyInvariant (PΘ k) (θstar k))
    (hint : ∀ k, Integrable (fun v ↦ ‖θstar k v‖ ^ 2) (PΘ k))
    {σSq : ℕ → ℝ} (hσ : ∀ k, 0 < σSq k) (hsnr : 0 < snr)
    (hsnr_eq : ∀ k, (∫ v, ‖θstar k v‖ ^ 2 ∂PΘ k) / (σSq k * (d k : ℝ)) = snr) :
    let X : ∀ k, Ω → Matrix (Fin (n k)) (Fin (d k)) ℝ := fun k ω ↦
      (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice Z (d k) (n k) ω)ᵀ
    let δ := marchenkoPasturDelta γ snr
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun k ↦ ∫ v, linearRedundancyPerSample (X k ω)
          (sortedRightEigenbasis (X k ω)) (θstar k v) (σSq k) ∂PΘ k)
        atTop ≤
        γ * Real.log (1 + snr - δ) + Real.log (1 + γ * snr - δ) - δ / snr := by
  intro X δ
  have hshannon_nn :
      0 ≤ γ * Real.log (1 + snr - δ) + Real.log (1 + γ * snr - δ) - δ / snr := by
    rw [← mul_marchenkoPasturShannonTransform hS.aspectRatio_pos hsnr.le,
      marchenkoPasturShannonTransform_def]
    refine mul_nonneg hS.aspectRatio_pos.le (integral_nonneg_of_ae ?_)
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    exact Real.log_nonneg (by have : 0 ≤ snr * x := mul_nonneg hsnr.le hx.1; linarith)
  filter_upwards [limsup_expected_linearRedundancyPerSample_le_closedForm
    hS hn_mono hM₄ hZ θstar hrot hint hσ hsnr hsnr_eq] with ω hω
  linarith

end AsymptoticMarchenkoPastur

/-! ### 4. Non-Vacuous Joint Witness (`rademacherNestedArray` + `stdGaussian`) -/

section SanityWitness

private noncomputable def orthogonalLinearIsometryEquiv {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toLinearEquiv :=
      { toFun := V.toEuclideanLin
        map_add' := map_add V.toEuclideanLin
        map_smul' := map_smul V.toEuclideanLin
        invFun := Vᵀ.toEuclideanLin
        left_inv := fun x ↦ by
          rw [← toEuclideanLin_mul_apply, (Matrix.mem_orthogonalGroup_iff' (A := V)).mp hV,
            Matrix.toLpLin_one, LinearMap.id_apply]
        right_inv := fun x ↦ by
          rw [← toEuclideanLin_mul_apply, (Matrix.mem_orthogonalGroup_iff (A := V)).mp hV,
            Matrix.toLpLin_one, LinearMap.id_apply] }
    norm_map' := fun x ↦ by
      have hsq : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_transpose, ← toEuclideanLin_mul_apply,
          (Matrix.mem_orthogonalGroup_iff' (A := V)).mp hV, Matrix.toLpLin_one, LinearMap.id_apply]
      change ‖V.toEuclideanLin x‖ = ‖x‖
      nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x] }

/-- Any scalar multiple `c • ·` of the standard Gaussian on `EuclideanSpace ℝ (Fin d)` is
rotationally invariant. -/
theorem isRotationallyInvariant_stdGaussian_smul (d : ℕ) (c : ℝ) :
    IsRotationallyInvariant (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun v : EuclideanSpace ℝ (Fin d) ↦ c • v) := by
  intro V hV
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    orthogonalLinearIsometryEquiv V hV
  have hmap : Measure.map e (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map e
  have heid : IdentDistrib e id
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨e.continuous.measurable.aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id]; exact hmap⟩
  have hsmul := heid.comp (continuous_const_smul c).measurable
  have heq_fn : (fun ω ↦ V.toEuclideanLin (c • ω)) = (fun x ↦ c • x) ∘ e :=
    funext fun ω ↦ map_smul V.toEuclideanLin c ω
  rw [heq_fn]
  exact hsmul

/-- Second-moment evaluation for `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`\int \Vert v \Vert^2\, d\mathcal{N}(0, I_d)(v) = d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
  rw [← multivariateGaussian_zero_one]
  have hmem : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    IsGaussian.memLp_two_id
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := Matrix.isHermitian_one
  have hmean : ∫ v, v ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 = 0 :=
    integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) =
      (1 : Matrix (Fin d) (Fin d) ℝ) :=
    covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) =
      fun v ↦ ⟪v - 0, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (v - 0)⟫ := by
    ext v
    rw [sub_zero, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [heq, integral_inner_toEuclideanLin_sub_eq_trace_add hmem h1 0, hmean, sub_self, map_zero,
    inner_zero_right, add_zero, hcov, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]

/-- **Non-vacuous joint Rademacher + Gaussian witness** for Theorem 4
(Appendix A.3): for `d_k = n_k = k + 2` (`\gamma = 1`),
`Z = rademacherNestedArray`, and `\theta_\star \sim \mathcal{N}(0, I_{k + 2})` (`\mathrm{SNR} = 1`,
`\sigma^2 = 1`), all hypotheses hold jointly and the `\limsup` of expected per-sample optimal
redundancy is almost surely bounded above by
`\frac{1}{2} (2 \log((1 + \sqrt{5}) / 2) - (3 - \sqrt{5}) / 2)`. -/
theorem rademacher_stdGaussian_witness :
    let d : ℕ → ℕ := fun k ↦ k + 2
    let n : ℕ → ℕ := fun k ↦ k + 2
    let X : ∀ k, RademacherArraySpace → Matrix (Fin (n k)) (Fin (d k)) ℝ :=
      fun k ω ↦ (Real.sqrt (n k))⁻¹ • (nestedMatrixSlice rademacherNestedArray (d k) (n k) ω)ᵀ
    ∀ᵐ ω ∂rademacherArrayMeasure,
      Filter.limsup
        (fun k ↦ ∫ v : EuclideanSpace ℝ (Fin (d k)),
          linearRedundancyPerSample (X k ω) (sortedRightEigenbasis (X k ω)) v 1
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))))
        atTop ≤
        2⁻¹ * (2 * Real.log ((1 + Real.sqrt 5) / 2) - (3 - Real.sqrt 5) / 2) := by
  intro d n X
  have hS : IsMarchenkoPasturSchedule d n 1 := isMarchenkoPasturSchedule_add_two
  have hn_mono : StrictMono n := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 2
  have hrot : ∀ k, IsRotationallyInvariant (stdGaussian (EuclideanSpace ℝ (Fin (d k))))
      (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ v) := fun k ↦ by
    simpa only [one_smul] using isRotationallyInvariant_stdGaussian_smul (d k) 1
  have hint : ∀ k, Integrable (fun v : EuclideanSpace ℝ (Fin (d k)) ↦ ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := fun k ↦
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))).norm.integrable_sq
  have hsnr_eq : ∀ k,
      (∫ v : EuclideanSpace ℝ (Fin (d k)), ‖v‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))) / ((1 : ℝ) * (d k : ℝ)) = 1 := by
    intro k
    rw [integral_norm_sq_stdGaussian (d k), one_mul]
    have hd_ne : ((d k : ℕ) : ℝ) ≠ 0 := by positivity
    exact div_self hd_ne
  have hlim := limsup_expected_linearRedundancyPerSample_le_closedForm
    hS hn_mono zero_lt_one isStandardizedFourthMomentIIDArray_rademacherNestedArray
    (fun k v ↦ v) hrot hint (fun _ ↦ zero_lt_one) zero_lt_one hsnr_eq
  filter_upwards [hlim] with ω hω
  have hrhs :
      (1 : ℝ) * Real.log (1 + 1 - marchenkoPasturDelta 1 1) +
          Real.log (1 + 1 * 1 - marchenkoPasturDelta 1 1) -
          marchenkoPasturDelta 1 1 / 1 =
        2 * Real.log ((1 + Real.sqrt 5) / 2) - (3 - Real.sqrt 5) / 2 := by
    rw [← mul_marchenkoPasturShannonTransform zero_lt_one zero_le_one, one_mul]
    exact marchenkoPasturShannonTransform_one_one
  exact hω.trans_eq (by rw [hrhs])

end SanityWitness

end Papers.arxiv_2006_10189
