module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.Defs
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import all Papers.arxiv_2009_11353.Defs

/-!
# Spectral Concentration, Kahan–Parlett Alignment, and SGBM Degree Bounds

Formalizes the eigenvector perturbation, sub-Gaussian tail, and SGBM row-concentration
estimates used in the consistency proofs of Higher-Order Spectral Clustering (HOSC) and
HOSC-LI:

* `kahan_parlett_sin_sq_le` and `unit_vec_sign_aligned_norm_sq_le` (using
  `Matrix.rayleighQuotient`): the Kahan–Parlett $\sin\Theta$ bound (Theorem 3, `th-kanan-parlett`)
  and sign-aligned $\ell_2$ error bound (Eq. (19), `ineq:norm_v_star_v_hat`).
* `hoeffding_sum_mem_Icc`: Hoeffding concentration inequality for sums of independent
  `[0, 1]`-valued random variables (replacing the missing factor of 2 in Eq. (14),
  `eq:chernoff-ineq`).
* `sameCommDeg`, `diffCommDeg`, conditional independence/expectation of SGBM adjacency rows
  via Haar translation invariance on `𝕋^d`, and Lemma 4 (Appendix A.4,
  `sgbm_neighbor_count_concentration` and its disassortative counterpart
  `sgbm_neighbor_count_concentration_disassortative`).
* `idealClusterVec` and `sgbm_idealClusterVec_residual_bound`: concentration of the Rayleigh
  quotient `ρ(v_*)` and residual `‖A v_* - ρ(v_*) v_*‖_2` around `(μ_in - μ_out) n / 2`.

## Source correspondence

* Section 4.1 (Theorem 3 `th-kanan-parlett`, Eq. (14) `eq:chernoff-ineq`, Eq. (15) `y_i`,
  Eq. (18) `rho-bound`, Eq. (19) `ineq:norm_v_star_v_hat`, `‖w‖_2` in
  `hosc_main_text_modified_after_reviews.tex:484-628`).
* Appendix A.4, Lemma 4 (`lem: neighb-counting` in `hosc_appendix.tex:114-145`).
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-! ### Exposing core SGBM definitions via private `rfl` bridges -/

private theorem sgbmMeasure_def_priv (d k : ℕ) :
    sgbmMeasure d k =
      (balancedLabelingMeasure k).prod
        ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) := by
  rfl

private theorem sgbmAdjMatrix_def_priv {d k : ℕ} (FIn FOut : Torus d → ℝ)
    (ω : SGBMSpace d k) :
    sgbmAdjMatrix FIn FOut ω =
      Matrix.of fun i j ↦
        if hij : i < j then
          if (ω.2.2 ⟨(i, j), hij⟩ : ℝ) ≤
              sgbmKernel FIn FOut (ω.2.1 i - ω.2.1 j) (ω.1.1 i) (ω.1.1 j)
          then 1 else 0
        else if hji : j < i then
          if (ω.2.2 ⟨(j, i), hji⟩ : ℝ) ≤
              sgbmKernel FIn FOut (ω.2.1 j - ω.2.1 i) (ω.1.1 j) (ω.1.1 i)
          then 1 else 0
        else 0 := by
  rfl

/-- Unfolding equality for `sgbmMeasure`. -/
theorem sgbmMeasure_def (d k : ℕ) :
    sgbmMeasure d k =
      (balancedLabelingMeasure k).prod
        ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) :=
  sgbmMeasure_def_priv d k

/-- Entry formula for `sgbmAdjMatrix` when `i < j`. -/
theorem sgbmAdjMatrix_apply_of_lt {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k)
    {i j : Fin (2 * k)} (hij : i < j) :
    sgbmAdjMatrix FIn FOut ω i j =
      if (ω.2.2 ⟨(i, j), hij⟩ : ℝ) ≤
        sgbmKernel FIn FOut (ω.2.1 i - ω.2.1 j) (ω.1.1 i) (ω.1.1 j) then 1 else 0 := by
  rw [sgbmAdjMatrix_def_priv, Matrix.of_apply, dite_eq_left hij]

/-- Entry formula for `sgbmAdjMatrix` when `j < i`. -/
theorem sgbmAdjMatrix_apply_of_gt {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k)
    {i j : Fin (2 * k)} (hji : j < i) :
    sgbmAdjMatrix FIn FOut ω i j =
      if (ω.2.2 ⟨(j, i), hji⟩ : ℝ) ≤
        sgbmKernel FIn FOut (ω.2.1 j - ω.2.1 i) (ω.1.1 j) (ω.1.1 i) then 1 else 0 := by
  rw [sgbmAdjMatrix_def_priv, Matrix.of_apply, dite_eq_right (not_lt.mpr hji.le),
    dite_eq_left hji]

/-! ### 1. Kahan–Parlett sin Θ Theorem and Eigenvector Alignment -/

/-- Kahan–Parlett $\sin\Theta$ theorem (`th-kanan-parlett`): for a real symmetric matrix `A`,
non-zero vector `v`, and eigenvalue index `iStar` separated from all other eigenvalues `j ≠ iStar`
by `δ > 0` around `ρ = Matrix.rayleighQuotient A v.ofLp`,
`1 - (⟨v, vTilde⟩ / ‖v‖)^2 ≤ (‖A v - ρ v‖ / (‖v‖ * δ))^2`. -/
theorem kahan_parlett_sin_sq_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (iStar : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j : Fin n, j ≠ iStar →
      δ ≤ |hA.eigenvalues j - Matrix.rayleighQuotient A v.ofLp|) :
    1 - (inner ℝ v (hA.eigenvectorBasis iStar) / ‖v‖) ^ 2 ≤
      (‖Matrix.toEuclideanLin A v - Matrix.rayleighQuotient A v.ofLp • v‖ / (‖v‖ * δ)) ^ 2 := by
  set b := hA.eigenvectorBasis
  set ρ := Matrix.rayleighQuotient A v.ofLp
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsym : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hAeig : ∀ j : Fin n, Matrix.toEuclideanLin A (b j) = hA.eigenvalues j • b j := by
    intro j
    apply WithLp.ofLp_injective
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis j
  have hcoeff : ∀ j : Fin n,
      b.repr (Matrix.toEuclideanLin A v - ρ • v) j =
        (hA.eigenvalues j - ρ) * inner ℝ (b j) v := by
    intro j
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    have h1 : inner ℝ (b j) (Matrix.toEuclideanLin A v) =
        hA.eigenvalues j * inner ℝ (b j) v := by
      rw [← hsym (b j) v, hAeig j, real_inner_smul_left]
    rw [h1]
    ring
  have hres_sq :
      ‖Matrix.toEuclideanLin A v - ρ • v‖ ^ 2 =
        ∑ j : Fin n, ((hA.eigenvalues j - ρ) * inner ℝ (b j) v) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff j, Real.norm_eq_abs, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (inner ℝ (b j) v) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hdrop :
      ∑ j ∈ Finset.univ.erase iStar, δ ^ 2 * (inner ℝ (b j) v) ^ 2 ≤
        ‖Matrix.toEuclideanLin A v - ρ • v‖ ^ 2 := by
    rw [hres_sq]
    calc
      ∑ j ∈ Finset.univ.erase iStar, δ ^ 2 * (inner ℝ (b j) v) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase iStar, ((hA.eigenvalues j - ρ) * inner ℝ (b j) v) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsepj : δ ≤ |hA.eigenvalues j - ρ| := hsep j (Finset.ne_of_mem_erase hj)
          have hsq : δ ^ 2 ≤ |hA.eigenvalues j - ρ| ^ 2 := by nlinarith
          rwa [sq_abs] at hsq
      _ ≤ ∑ j : Fin n, ((hA.eigenvalues j - ρ) * inner ℝ (b j) v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have herase :
      ∑ j ∈ Finset.univ.erase iStar, (inner ℝ (b j) v) ^ 2 =
        ‖v‖ ^ 2 - (inner ℝ v (b iStar)) ^ 2 := by
    rw [hv_sq, Finset.sum_erase_eq_sub (Finset.mem_univ iStar), real_inner_comm (b iStar) v]
  have hmain :
      δ ^ 2 * (‖v‖ ^ 2 - (inner ℝ v (b iStar)) ^ 2) ≤
        ‖Matrix.toEuclideanLin A v - ρ • v‖ ^ 2 := by
    rw [← herase, Finset.mul_sum]
    exact hdrop
  rw [div_pow, div_pow, mul_pow]
  have hdiv :
      (‖v‖ ^ 2 - (inner ℝ v (b iStar)) ^ 2) / ‖v‖ ^ 2 ≤
        ‖Matrix.toEuclideanLin A v - ρ • v‖ ^ 2 / (‖v‖ ^ 2 * δ ^ 2) := by
    rw [div_le_div_iff₀ (pow_pos hvnorm 2) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hmain (sq_nonneg ‖v‖)
    linarith
  have hsplit : (‖v‖ ^ 2 - (inner ℝ v (b iStar)) ^ 2) / ‖v‖ ^ 2 =
      1 - (inner ℝ v (b iStar)) ^ 2 / ‖v‖ ^ 2 := by
    field_simp [hvnorm.ne']
  linarith

/-- Explicit sign-aligned norm bound for unit vectors `v, vTilde` in `EuclideanSpace ℝ (Fin n)`.
-/
theorem unit_vec_sign_aligned_norm_sq_le_explicit {n : ℕ}
    {v vTilde : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hvTilde : ‖vTilde‖ = 1) :
    ‖v - (if 0 ≤ inner ℝ v vTilde then (1 : ℝ) else -1) • vTilde‖ ^ 2 ≤
      2 * (1 - (inner ℝ v vTilde) ^ 2) := by
  set c := inner ℝ v vTilde
  set s : ℝ := if 0 ≤ c then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsc : s * c = |c| := by
    dsimp [s]
    split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hc)]
  have hnorm_sq : ‖v - s • vTilde‖ ^ 2 = 2 * (1 - |c|) := by
    rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hvTilde, mul_one,
      real_inner_smul_right, sq_abs, hs_sq]
    change 1 ^ 2 - 2 * (s * c) + 1 = 2 * (1 - |c|)
    rw [hsc]
    ring
  have hcs : |c| ≤ 1 := by
    calc
      |c| ≤ ‖v‖ * ‖vTilde‖ := abs_real_inner_le_norm v vTilde
      _ = 1 := by rw [hv, hvTilde, mul_one]
  have hsq_le : c ^ 2 ≤ |c| := by
    have h1 : |c| ^ 2 ≤ |c| := by nlinarith [abs_nonneg c]
    rwa [sq_abs] at h1
  rw [hnorm_sq]
  linarith

/-- Sign-aligned $\ell_2$ alignment bound (`ineq:norm_v_star_v_hat`): for unit vectors `v, vTilde`,
there exists `s ∈ {1, -1}` such that `‖v - s • vTilde‖^2 ≤ 2 * (1 - ⟨v, vTilde⟩^2)`. -/
theorem unit_vec_sign_aligned_norm_sq_le {n : ℕ}
    {v vTilde : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hvTilde : ‖vTilde‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • vTilde‖ ^ 2 ≤ 2 * (1 - (inner ℝ v vTilde) ^ 2) := by
  refine ⟨if 0 ≤ inner ℝ v vTilde then 1 else -1, ?_,
    unit_vec_sign_aligned_norm_sq_le_explicit hv hvTilde⟩
  split_ifs <;> simp

/-! ### 2. Hoeffding Tail Bound for Bounded Independent Random Variables -/

/-- Two-sided Hoeffding inequality for sums of mutually independent `[0, 1]`-valued random
variables (`eq:chernoff-ineq` replacement with valid sub-Gaussian constant). -/
theorem hoeffding_sum_mem_Icc {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h_mem : ∀ i ∈ s, ∀ ω, X i ω ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, (X i ω - P[X i])|} ≤
      2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  let c : ℝ≥0 := (1 / 2 : ℝ≥0) ^ 2
  have hsubG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - P[X i]) c P := by
    intro i hi
    have h := hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (ae_of_all P (h_mem i hi))
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2) = c := by norm_num [c]
    simpa only [hc] using h
  have h_indep_c : iIndepFun (fun i ω ↦ X i ω - P[X i]) P := by
    simpa only [Function.comp_def] using
      iIndepFun.comp h_indep (fun i (x : ℝ) ↦ x - P[X i]) fun i ↦ measurable_id.sub_const _
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - P[X i])) (∑ _i ∈ s, c) P :=
    HasSubgaussianMGF.sum_of_iIndepFun h_indep_c hsubG
  have hpos := hsum.measure_ge_le ht
  have hneg := hsum.neg.measure_ge_le ht
  have hunion :
      {ω | t ≤ |∑ i ∈ s, (X i ω - P[X i])|} =
        {ω | t ≤ ∑ i ∈ s, (X i ω - P[X i])} ∪
          {ω | t ≤ -(∑ i ∈ s, (X i ω - P[X i]))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  have hcard : (2 * ((∑ _i ∈ s, c : ℝ≥0) : ℝ)) = (s.card : ℝ) / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    have hc_coe : (c : ℝ) = 1 / 4 := by norm_num [c]
    rw [hc_coe]
    ring
  have hexp :
      -t ^ 2 / (2 * ((∑ _i ∈ s, c : ℝ≥0) : ℝ)) = -2 * t ^ 2 / (s.card : ℝ) := by
    rw [hcard]; ring
  rw [hunion]
  calc
    P.real ({ω | t ≤ ∑ i ∈ s, (X i ω - P[X i])} ∪
        {ω | t ≤ -(∑ i ∈ s, (X i ω - P[X i]))})
      ≤ P.real {ω | t ≤ ∑ i ∈ s, (X i ω - P[X i])} +
          P.real {ω | t ≤ -(∑ i ∈ s, (X i ω - P[X i]))} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * ((∑ _i ∈ s, c : ℝ≥0) : ℝ))) +
          Real.exp (-t ^ 2 / (2 * ((∑ _i ∈ s, c : ℝ≥0) : ℝ))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by rw [hexp, two_mul]

/-! ### 3. Conditional SGBM Row Independence, Expectations, and Lemma 4 (Appendix A.4) -/

/-- Intra-community degree `Z_in(i) = ∑_{j ≠ i, σ_j = σ_i} A_{ij}`. -/
def sameCommDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σ j = σ i), A i j

private theorem sameCommDeg_def_priv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) :
    sameCommDeg A σ i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σ j = σ i), A i j := by
  rfl

theorem sameCommDeg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) :
    sameCommDeg A σ i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σ j = σ i), A i j :=
  sameCommDeg_def_priv A σ i

/-- Inter-community degree `Z_out(i) = ∑_{σ_j ≠ σ_i} A_{ij}`. -/
def diffCommDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ σ j ≠ σ i), A i j

private theorem diffCommDeg_def_priv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) :
    diffCommDeg A σ i = ∑ j ∈ Finset.univ.filter (fun j ↦ σ j ≠ σ i), A i j := by
  rfl

theorem diffCommDeg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) :
    diffCommDeg A σ i = ∑ j ∈ Finset.univ.filter (fun j ↦ σ j ≠ σ i), A i j :=
  diffCommDeg_def_priv A σ i

/-- Conditional probability space `(X, U)` for SGBM given a fixed balanced labeling `σ`. -/
abbrev sgbmCondSpace (d k : ℕ) : Type :=
  (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand)

/-- Conditional product measure on `(X, U)` given `σ`. -/
abbrev sgbmCondMeasure (d k : ℕ) : Measure (sgbmCondSpace d k) :=
  (Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
    (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))

private def pairOf {n : ℕ} (i : Fin n) (j : {j : Fin n // j ≠ i}) : UpperPair n :=
  if hij : i < j.1 then ⟨(i, j.1), hij⟩
  else ⟨(j.1, i), lt_of_le_of_ne (not_lt.mp hij) j.2⟩

private lemma pairOf_injective {n : ℕ} (i : Fin n) : Function.Injective (pairOf i) := by
  intro j₁ j₂ h
  dsimp only [pairOf] at h
  by_cases h1 : i < j₁.1 <;> by_cases h2 : i < j₂.1
  · rw [dite_eq_left h1, dite_eq_left h2] at h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext h.2
  · rw [dite_eq_left h1, dite_eq_right h2] at h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact False.elim (j₂.2 h.1.symm)
  · rw [dite_eq_right h1, dite_eq_left h2] at h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact False.elim (j₁.2 h.1)
  · rw [dite_eq_right h1, dite_eq_right h2] at h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext h.1

private def shiftTorus {d n : ℕ} (i : Fin n) (X : Fin n → Torus d) : Fin n → Torus d :=
  fun a ↦ if a = i then X i else X i - X a

private lemma measurable_shiftTorus {d n : ℕ} (i : Fin n) :
    Measurable (shiftTorus (d := d) i) := by
  refine measurable_pi_iff.mpr fun a ↦ ?_
  by_cases ha : a = i
  · simpa only [shiftTorus, ite_eq_left ha] using measurable_pi_apply i
  · simp only [shiftTorus, ite_eq_right ha]
    exact Measurable.sub (measurable_pi_apply i) (measurable_pi_apply a)

private lemma measurePreserving_prod_fiber {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {φ : α → β → β} (hφm : Measurable fun p : α × β ↦ (p.1, φ p.1 p.2))
    (hφ : ∀ x, MeasurePreserving (φ x) ν ν) :
    MeasurePreserving (fun p : α × β ↦ (p.1, φ p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hφm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hφm hs, Measure.prod_apply (hφm hs), Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre :
      Prod.mk x ⁻¹' ((fun p : α × β ↦ (p.1, φ p.1 p.2)) ⁻¹' s) =
        φ x ⁻¹' (Prod.mk x ⁻¹' s) :=
    rfl
  rw [hpre, (hφ x).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet]

private lemma measurePreserving_shiftTorus {d : ℕ} :
    ∀ {n : ℕ} (i : Fin n),
      MeasurePreserving (shiftTorus (d := d) i)
        (Measure.pi fun _ : Fin n ↦ (volume : Measure (Torus d)))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure (Torus d)))
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Torus d) i
    have he := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure (Torus d))) i
    let φ : Torus d → (Fin m → Torus d) → (Fin m → Torus d) := fun x g b ↦ x - g b
    have hφm : Measurable fun p : Torus d × (Fin m → Torus d) ↦ (p.1, φ p.1 p.2) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun b ↦
        Measurable.sub measurable_fst ((measurable_pi_apply b).comp measurable_snd))
    have htorus_sub : ∀ x : Torus d,
        MeasurePreserving (fun y : Torus d ↦ x - y)
          (volume : Measure (Torus d)) (volume : Measure (Torus d)) := fun x ↦
      measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun j ↦
        Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle) (x j)
    have hφ : ∀ x, MeasurePreserving (φ x)
        (Measure.pi fun _ : Fin m ↦ (volume : Measure (Torus d)))
        (Measure.pi fun _ : Fin m ↦ (volume : Measure (Torus d))) := fun x ↦
      measurePreserving_pi _ _ fun _ ↦ htorus_sub x
    have hΨ := measurePreserving_prod_fiber (μ := (volume : Measure (Torus d))) hφm hφ
    have hcomp :
        shiftTorus (d := d) i = fun X ↦ e.symm (let p := e X; (p.1, φ p.1 p.2)) := by
      funext X a
      dsimp only [shiftTorus]
      by_cases ha : a = i
      · rw [ite_eq_left ha, ha]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply]
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
        rw [ite_eq_right (Fin.succAbove_ne i b)]
        simp [e, φ, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
    rw [hcomp]
    exact he.symm.comp (hΨ.comp he)

private lemma measurePreserving_pi_precomp_inj {α β Ω : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Function.Injective f) :
    MeasurePreserving (fun (g : β → Ω) (a : α) ↦ g (f a))
      (Measure.pi fun _ : β ↦ μ) (Measure.pi fun _ : α ↦ μ) := by
  classical
  have hm : Measurable (fun (g : β → Ω) (a : α) ↦ g (f a)) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (f a)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let t : β → Set Ω := fun b ↦ if h : ∃ a, f a = b then s (Classical.choose h) else Set.univ
  have hpre :
      (fun (g : β → Ω) (a : α) ↦ g (f a)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun hg b ↦ ?_, fun hg a ↦ ?_⟩
    · by_cases hb : ∃ a, f a = b
      · dsimp only [t]
        rw [dite_eq_left hb]
        have hgx := hg (Classical.choose hb)
        rw [Classical.choose_spec hb] at hgx
        exact hgx
      · dsimp only [t]
        rw [dite_eq_right hb]
        trivial
    · have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      have hch : Classical.choose hex = a := hf (Classical.choose_spec hex)
      have hga := hg (f a)
      dsimp only [t] at hga
      rwa [dite_eq_left hex, hch] at hga
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  have ht_one : ∀ b ∈ Finset.univ, b ∉ Finset.univ.image f → μ (t b) = 1 := by
    intro b _ hb
    have hnex : ¬ ∃ a, f a = b := fun ⟨a, ha⟩ ↦
      hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    dsimp only [t]
    rw [dite_eq_right hnex, measure_univ]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) ht_one,
    Finset.prod_image (fun x _ y _ hxy ↦ hf hxy)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
  have hch : Classical.choose hex = a := hf (Classical.choose_spec hex)
  dsimp only [t]
  rw [dite_eq_left hex, hch]

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {f : ∀ i, Ω' → β i} (hfm : ∀ i, Measurable (f i)) (hf : iIndepFun f ν) :
    iIndepFun (fun i ω ↦ f i (φ ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hpre :
      (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hfm i) (hsets i hi)
  rw [hpre, hφ.measure_preimage hmeas_inter.nullMeasurableSet, hf S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpre_i : (fun ω ↦ f i (φ ω)) ⁻¹' sets i = φ ⁻¹' (f i ⁻¹' sets i) := rfl
  rw [hpre_i, hφ.measure_preimage ((hfm i) (hsets i hi)).nullMeasurableSet]

private lemma measurable_sgbmKernel_left {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : Measurable FIn) (hFOut : Measurable FOut) (a b : Fin 2) :
    Measurable (fun x : Torus d ↦ sgbmKernel FIn FOut x a b) := by
  by_cases hab : a = b
  · subst hab; simpa only [sgbmKernel_self] using hFIn
  · simpa only [sgbmKernel_of_ne _ _ _ hab] using hFOut

private lemma sgbmAdjMatrix_row_eq_shifted {d k : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (i : Fin (2 * k)) (j : {j : Fin (2 * k) // j ≠ i})
    (X : Fin (2 * k) → Torus d) (U : UpperPair (2 * k) → UnitRand) :
    sgbmAdjMatrix FIn FOut (σ, X, U) i j.1 =
      if (U (pairOf i j) : ℝ) ≤
          sgbmKernel FIn FOut ((shiftTorus i X) j.1) (σ.1 i) (σ.1 j.1) then 1 else 0 := by
  simp only [shiftTorus, j.2, ↓reduceIte]
  by_cases hij : i < j.1
  · rw [sgbmAdjMatrix_apply_of_lt _ _ _ hij]
    simp only [pairOf, hij, ↓reduceDIte]
  · have hji : j.1 < i := lt_of_le_of_ne (not_lt.mp hij) j.2
    rw [sgbmAdjMatrix_apply_of_gt _ _ _ hji]
    simp only [pairOf, hij, ↓reduceDIte]
    have hker :
        sgbmKernel FIn FOut (X j.1 - X i) (σ.1 j.1) (σ.1 i) =
          sgbmKernel FIn FOut (X i - X j.1) (σ.1 i) (σ.1 j.1) := by
      rw [← neg_sub (X i) (X j.1)]
      by_cases hσ : σ.1 i = σ.1 j.1
      · rw [hσ, sgbmKernel_self, sgbmKernel_self, hFIn.2.2]
      · rw [sgbmKernel_of_ne _ _ _ (Ne.symm hσ), sgbmKernel_of_ne _ _ _ hσ, hFOut.2.2]
    rw [hker]

/-- Measurability of a single row entry `(X, U) ↦ sgbmAdjMatrix FIn FOut (σ, X, U) i j`. -/
theorem measurable_sgbmAdjMatrix_row {d k : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (i j : Fin (2 * k)) :
    Measurable (fun p : sgbmCondSpace d k ↦ sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j) := by
  by_cases hji : j = i
  · subst hji; simpa only [sgbmAdjMatrix_diag] using measurable_const
  · let j' : {a : Fin (2 * k) // a ≠ i} := ⟨j, hji⟩
    have heq : (fun p : sgbmCondSpace d k ↦ sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j) =
        fun p ↦ if (p.2 (pairOf i j') : ℝ) ≤
          sgbmKernel FIn FOut ((shiftTorus i p.1) j'.1) (σ.1 i) (σ.1 j'.1) then 1 else 0 := by
      ext p; exact sgbmAdjMatrix_row_eq_shifted hFIn hFOut σ i j' p.1 p.2
    rw [heq]
    have hm1 : Measurable fun p : sgbmCondSpace d k ↦ (p.2 (pairOf i j') : ℝ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply (pairOf i j')).comp measurable_snd)
    have hm2 : Measurable fun p : sgbmCondSpace d k ↦
        sgbmKernel FIn FOut ((shiftTorus i p.1) j'.1) (σ.1 i) (σ.1 j'.1) :=
      (measurable_sgbmKernel_left hFIn.1 hFOut.1 (σ.1 i) (σ.1 j'.1)).comp
        ((measurable_pi_apply j'.1).comp ((measurable_shiftTorus i).comp measurable_fst))
    exact Measurable.ite (measurableSet_le hm1 hm2) measurable_const measurable_const

/-- Conditional mutual independence of row entries `{j // j ≠ i}` of `sgbmAdjMatrix` for fixed
balanced `σ` and fixed vertex `i`, proved via Haar translation invariance `x_j ↦ x_i - x_j` on
`𝕋^d`. -/
theorem sgbmAdjMatrix_row_iIndepFun {d k : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (i : Fin (2 * k)) :
    iIndepFun
      (fun (j : {j : Fin (2 * k) // j ≠ i}) (p : sgbmCondSpace d k) ↦
        sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1)
      (sgbmCondMeasure d k) := by
  let J := {j : Fin (2 * k) // j ≠ i}
  let πX : (Fin (2 * k) → Torus d) → (J → Torus d) := fun X j ↦ X j.1
  let πU : (UpperPair (2 * k) → UnitRand) → (J → UnitRand) := fun U j ↦ U (pairOf i j)
  have hπX := measurePreserving_pi_precomp_inj (volume : Measure (Torus d))
    (f := (Subtype.val : J → Fin (2 * k))) Subtype.val_injective
  have hπU := measurePreserving_pi_precomp_inj (volume : Measure UnitRand) (pairOf_injective i)
  let e := (MeasurableEquiv.arrowProdEquivProdArrow (Torus d) UnitRand J).symm
  have he : MeasurePreserving e
      ((Measure.pi fun _ : J ↦ (volume : Measure (Torus d))).prod
        (Measure.pi fun _ : J ↦ (volume : Measure UnitRand)))
      (Measure.pi fun _ : J ↦ (volume : Measure (Torus d)).prod (volume : Measure UnitRand)) :=
    (measurePreserving_arrowProdEquivProdArrow (Torus d) UnitRand J
      (fun _ ↦ volume) (fun _ ↦ volume)).symm
  let φ : sgbmCondSpace d k → (J → Torus d × UnitRand) := fun p j ↦ (p.1 j.1, p.2 (pairOf i j))
  have hφ : MeasurePreserving φ (sgbmCondMeasure d k)
      (Measure.pi fun _ : J ↦
        (volume : Measure (Torus d)).prod (volume : Measure UnitRand)) := by
    have hcomp : φ = e ∘ Prod.map πX πU := by ext p j <;> rfl
    rw [hcomp]
    exact he.comp (hπX.prod hπU)
  have hind_φ : iIndepFun (fun (j : J) (p : sgbmCondSpace d k) ↦ φ p j)
      (sgbmCondMeasure d k) :=
    iIndepFun_comp_measurePreserving hφ (fun j ↦ measurable_pi_apply j)
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  let g : J → (Torus d × UnitRand) → ℝ := fun j xu ↦
    if (xu.2 : ℝ) ≤ sgbmKernel FIn FOut xu.1 (σ.1 i) (σ.1 j.1) then 1 else 0
  have hg_meas : ∀ j : J, Measurable (g j) := fun j ↦
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      ((measurable_sgbmKernel_left hFIn.1 hFOut.1 (σ.1 i) (σ.1 j.1)).comp measurable_fst))
      measurable_const measurable_const
  let Θ : sgbmCondSpace d k → sgbmCondSpace d k := Prod.map (shiftTorus i) id
  have hΘ : MeasurePreserving Θ (sgbmCondMeasure d k) (sgbmCondMeasure d k) :=
    (measurePreserving_shiftTorus i).prod (MeasurePreserving.id _)
  have hind_Θ := iIndepFun_comp_measurePreserving hΘ
    (fun j ↦ (hg_meas j).comp (measurable_pi_apply j |>.comp hφ.measurable))
    (iIndepFun.comp hind_φ g hg_meas)
  have heq : (fun (j : J) (p : sgbmCondSpace d k) ↦ sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1) =
      fun j p ↦ g j (φ (Θ p) j) := by
    ext j p; exact sgbmAdjMatrix_row_eq_shifted hFIn hFOut σ i j p.1 p.2
  rw [heq]
  exact hind_Θ

private lemma integral_unitRand_indicator_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ u : UnitRand, if (u : ℝ) ≤ p then (1 : ℝ) else 0) = p := by
  let pU : UnitRand := ⟨p, hp⟩
  have hset : (fun u : UnitRand ↦ if (u : ℝ) ≤ p then (1 : ℝ) else 0) =
      (Iic pU).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; simp only [Set.indicator, Set.mem_Iic, pU]; rfl
  rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hp.1]

/-- Conditional expectation of an off-diagonal SGBM adjacency entry `A_{ij}` (`j ≠ i`) given
fixed balanced `σ`: equals `edgeDensity FIn` if `σ_j = σ_i`, and `edgeDensity FOut` otherwise. -/
theorem sgbmAdjMatrix_row_integral {d k : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) {i j : Fin (2 * k)} (hij : j ≠ i) :
    (∫ p : sgbmCondSpace d k, sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j ∂(sgbmCondMeasure d k)) =
      if σ.1 j = σ.1 i then edgeDensity FIn else edgeDensity FOut := by
  let j' : {a : Fin (2 * k) // a ≠ i} := ⟨j, hij⟩
  let Θ : sgbmCondSpace d k → sgbmCondSpace d k := Prod.map (shiftTorus i) id
  have hΘ : MeasurePreserving Θ (sgbmCondMeasure d k) (sgbmCondMeasure d k) :=
    (measurePreserving_shiftTorus i).prod (MeasurePreserving.id _)
  let f : sgbmCondSpace d k → ℝ := fun p ↦
    if (p.2 (pairOf i j') : ℝ) ≤ sgbmKernel FIn FOut (p.1 j) (σ.1 i) (σ.1 j) then 1 else 0
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le
      (measurable_subtype_coe.comp ((measurable_pi_apply (pairOf i j')).comp measurable_snd))
      ((measurable_sgbmKernel_left hFIn.1 hFOut.1 (σ.1 i) (σ.1 j)).comp
        ((measurable_pi_apply j).comp measurable_fst)))
      measurable_const measurable_const
  have hf_int : Integrable f (sgbmCondMeasure d k) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [f]; split_ifs <;> norm_num)
  have hcomp :
      (fun p : sgbmCondSpace d k ↦ sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j) = f ∘ Θ := by
    ext p; exact sgbmAdjMatrix_row_eq_shifted hFIn hFOut σ i j' p.1 p.2
  have hint_eq : (∫ p : sgbmCondSpace d k, f (Θ p) ∂(sgbmCondMeasure d k)) =
      ∫ p : sgbmCondSpace d k, f p ∂(sgbmCondMeasure d k) := by
    rw [← integral_map hΘ.measurable.aemeasurable
      (by simpa only [hΘ.map_eq] using hfm.aestronglyMeasurable), hΘ.map_eq]
  rw [hcomp]
  change (∫ p : sgbmCondSpace d k, f (Θ p) ∂(sgbmCondMeasure d k)) = _
  rw [hint_eq, integral_prod f hf_int]
  have hinner : ∀ X : Fin (2 * k) → Torus d,
      (∫ U : UpperPair (2 * k) → UnitRand, f (X, U)
          ∂(Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) =
        sgbmKernel FIn FOut (X j) (σ.1 i) (σ.1 j) := by
    intro X
    have hev := measurePreserving_eval
      (fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)) (pairOf i j')
    let gU : UnitRand → ℝ := fun u ↦
      if (u : ℝ) ≤ sgbmKernel FIn FOut (X j) (σ.1 i) (σ.1 j) then 1 else 0
    have hgU_m : Measurable gU :=
      Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    change (∫ U : UpperPair (2 * k) → UnitRand, gU (Function.eval (pairOf i j') U)
      ∂(Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) = _
    rw [← integral_map hev.measurable.aemeasurable
      (by simpa only [hev.map_eq] using hgU_m.aestronglyMeasurable), hev.map_eq]
    have hmem : sgbmKernel FIn FOut (X j) (σ.1 i) (σ.1 j) ∈ Icc (0 : ℝ) 1 := by
      by_cases hσ : σ.1 i = σ.1 j
      · rw [hσ, sgbmKernel_self]; exact hFIn.2.1 (X j)
      · rw [sgbmKernel_of_ne _ _ _ hσ]; exact hFOut.2.1 (X j)
    exact integral_unitRand_indicator_le hmem
  simp_rw [hinner]
  have hevX := measurePreserving_eval
    (fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))) j
  have hker_m := measurable_sgbmKernel_left hFIn.1 hFOut.1 (σ.1 i) (σ.1 j)
  have houter : (∫ X : Fin (2 * k) → Torus d, sgbmKernel FIn FOut (X j) (σ.1 i) (σ.1 j)
        ∂(Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d)))) =
      ∫ x : Torus d, sgbmKernel FIn FOut x (σ.1 i) (σ.1 j) := by
    let gX : Torus d → ℝ := fun x ↦ sgbmKernel FIn FOut x (σ.1 i) (σ.1 j)
    change (∫ X : Fin (2 * k) → Torus d, gX (Function.eval j X)
      ∂(Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d)))) =
      ∫ x : Torus d, gX x
    rw [← integral_map hevX.measurable.aemeasurable
      (by simpa only [hevX.map_eq] using hker_m.aestronglyMeasurable), hevX.map_eq]
  rw [houter]
  by_cases hσ : σ.1 j = σ.1 i
  · rw [ite_eq_left hσ]; simp only [hσ, sgbmKernel_self, edgeDensity_def]
  · rw [ite_eq_right hσ]; simp only [sgbmKernel_of_ne _ _ _ (Ne.symm hσ), edgeDensity_def]

/-! #### Conditional and Unconditional Degree-Difference Concentration -/

private lemma isBalancedLabeling_card_ne {n : ℕ} {σ : Fin n → Fin 2}
    (hσ : IsBalancedLabeling n σ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ σ j ≠ σ i)).card = n / 2 := by
  rw [isBalancedLabeling_iff] at hσ
  have h01 : ∀ j : Fin n, σ j ≠ 0 ↔ σ j = 1 := fun j ↦ by omega
  have h10 : ∀ j : Fin n, σ j ≠ 1 ↔ σ j = 0 := fun j ↦ by omega
  have hi01 : σ i = 0 ∨ σ i = 1 := by omega
  rcases hi01 with hi | hi
  · have hset : Finset.univ.filter (fun j : Fin n ↦ σ j ≠ σ i) =
        Finset.univ.filter (fun j : Fin n ↦ σ j = 1) := by ext j; simp [hi, h01 j]
    rw [hset, hσ.2]
  · have hset : Finset.univ.filter (fun j : Fin n ↦ σ j ≠ σ i) =
        Finset.univ.filter (fun j : Fin n ↦ σ j = 0) := by ext j; simp [hi, h10 j]
    rw [hset, hσ.1]

private lemma isBalancedLabeling_card_same_ne {k : ℕ} {σ : Fin (2 * k) → Fin 2}
    (hσ : IsBalancedLabeling (2 * k) σ) (i : Fin (2 * k)) :
    (Finset.univ.filter (fun j : Fin (2 * k) ↦ j ≠ i ∧ σ j = σ i)).card = k - 1 := by
  have hne := isBalancedLabeling_card_ne hσ i
  have h2k : (2 * k) / 2 = k := by omega
  rw [h2k] at hne
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.erase i) (p := fun j : Fin (2 * k) ↦ σ j = σ i)
  have herase : (Finset.univ.erase i : Finset (Fin (2 * k))).card = 2 * k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hf1 : (Finset.univ.erase i).filter (fun j : Fin (2 * k) ↦ σ j = σ i) =
      Finset.univ.filter (fun j : Fin (2 * k) ↦ j ≠ i ∧ σ j = σ i) := by
    ext j; simp [and_comm]
  have hf2 : (Finset.univ.erase i).filter (fun j : Fin (2 * k) ↦ ¬ σ j = σ i) =
      Finset.univ.filter (fun j : Fin (2 * k) ↦ σ j ≠ σ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hji ↦ h (congrArg σ hji), h⟩⟩
  rw [hf1, hf2, hne, herase] at htot
  omega

private lemma degDiff_eq_shifted_sum {d k : ℕ} (FIn FOut : Torus d → ℝ)
    (σ : BalancedLabeling k) (i : Fin (2 * k)) (p : sgbmCondSpace d k) :
    sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
        diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i + (k : ℝ) =
      ∑ j : {j : Fin (2 * k) // j ≠ i},
        if σ.1 j.1 = σ.1 i then sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1
        else 1 - sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1 := by
  let J := {j : Fin (2 * k) // j ≠ i}
  have hsum_split :
      (∑ j : J, if σ.1 j.1 = σ.1 i then sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1
        else 1 - sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1) =
        (∑ j ∈ Finset.univ.filter (fun j : J ↦ σ.1 j.1 = σ.1 i),
            sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1) +
          (∑ j ∈ Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i),
            (1 - sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1)) :=
    Finset.sum_ite _ _
  have h1 :
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ σ.1 j.1 = σ.1 i),
          sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1) =
        sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i := by
    rw [sameCommDeg_def]
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2,
        (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ let ha' := (Finset.mem_filter.mp ha).2
        ⟨⟨a, ha'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard : (Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i)).card = k := by
    have hcard_eq :
        (Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i)).card =
          (Finset.univ.filter (fun j : Fin (2 * k) ↦ σ.1 j ≠ σ.1 i)).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ let ha' := (Finset.mem_filter.mp ha).2
          ⟨⟨a, fun h ↦ ha' (congrArg σ.1 h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩)
    rw [hcard_eq, isBalancedLabeling_card_ne σ.2 i]; omega
  have h2 :
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i),
          (1 - sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1)) =
        (k : ℝ) - diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, diffCommDeg_def]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ let ha' := (Finset.mem_filter.mp ha).2
        ⟨⟨a, fun h ↦ ha' (congrArg σ.1 h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_split, h1, h2]
  ring

private lemma sgbm_degDiff_cond_concentration {d k : ℕ} (hk : 1 ≤ k)
    {FIn FOut : Torus d → ℝ} (hFIn : IsValidConnectivity FIn)
    (hFOut : IsValidConnectivity FOut) (σ : BalancedLabeling k) (i : Fin (2 * k))
    {t : ℝ} (ht : 0 ≤ t) :
    (sgbmCondMeasure d k).real
        {p : sgbmCondSpace d k |
          t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
            diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
              (((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ) -
                edgeDensity FIn)|} ≤
      2 * Real.exp (-2 * t ^ 2 / (((2 * k - 1 : ℕ) : ℝ))) := by
  let J := {j : Fin (2 * k) // j ≠ i}
  let Y : J → sgbmCondSpace d k → ℝ := fun j p ↦
    if σ.1 j.1 = σ.1 i then sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1
    else 1 - sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1
  have hind_Y : iIndepFun Y (sgbmCondMeasure d k) := by
    refine iIndepFun.comp (sgbmAdjMatrix_row_iIndepFun hFIn hFOut σ i)
      (fun j x ↦ if σ.1 j.1 = σ.1 i then x else 1 - x) fun j ↦ ?_
    by_cases hσ : σ.1 j.1 = σ.1 i
    · simp only [ite_eq_left hσ]; exact measurable_id
    · simp only [ite_eq_right hσ]; exact measurable_id.const_sub 1
  have hmeas_Y : ∀ j ∈ (Finset.univ : Finset J), AEMeasurable (Y j) (sgbmCondMeasure d k) := by
    intro j _
    have hm := measurable_sgbmAdjMatrix_row hFIn hFOut σ i j.1
    by_cases hσ : σ.1 j.1 = σ.1 i
    · simpa only [Y, ite_eq_left hσ] using hm.aemeasurable
    · simpa only [Y, ite_eq_right hσ] using (hm.const_sub 1).aemeasurable
  have hmem_Y : ∀ j ∈ (Finset.univ : Finset J), ∀ p, Y j p ∈ Icc (0 : ℝ) 1 := by
    intro j _ p
    rcases sgbmAdjMatrix_mem_zero_one FIn FOut (σ, p.1, p.2) i j.1 with h | h <;>
      dsimp only [Y] <;> split_ifs <;> simp [h]
  have hhoeff := hoeffding_sum_mem_Icc (s := Finset.univ) hind_Y hmeas_Y hmem_Y ht
  have hcard_J : (Finset.univ : Finset J).card = 2 * k - 1 := by
    have hsub : (Finset.univ : Finset J).card =
        (Finset.univ.filter (fun j : Fin (2 * k) ↦ j ≠ i)).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    rw [hsub, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hexp_Y : ∀ j : J, (sgbmCondMeasure d k)[Y j] =
      if σ.1 j.1 = σ.1 i then edgeDensity FIn else 1 - edgeDensity FOut := by
    intro j
    have hint := sgbmAdjMatrix_row_integral hFIn hFOut σ j.2
    have hint_m : Integrable (fun p : sgbmCondSpace d k ↦
        sgbmAdjMatrix FIn FOut (σ, p.1, p.2) i j.1) (sgbmCondMeasure d k) :=
      Integrable.of_bound
        (measurable_sgbmAdjMatrix_row hFIn hFOut σ i j.1).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rcases sgbmAdjMatrix_mem_zero_one FIn FOut (σ, p.1, p.2) i j.1 with h | h <;>
            simp [h])
    by_cases hσ : σ.1 j.1 = σ.1 i
    · simp only [Y, ite_eq_left hσ] at hint ⊢
      exact hint
    · simp only [Y, ite_eq_right hσ] at hint ⊢
      rw [integral_sub (integrable_const 1) hint_m, integral_const, probReal_univ, one_smul, hint]
  have hsum_exp :
      (∑ j : J, (sgbmCondMeasure d k)[Y j]) =
        ((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ) -
          edgeDensity FIn + (k : ℝ) := by
    simp_rw [hexp_Y]
    have hsplit :
        (∑ j : J, if σ.1 j.1 = σ.1 i then edgeDensity FIn else 1 - edgeDensity FOut) =
          ((Finset.univ.filter (fun j : J ↦ σ.1 j.1 = σ.1 i)).card : ℝ) * edgeDensity FIn +
            ((Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i)).card : ℝ) *
              (1 - edgeDensity FOut) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_same : (Finset.univ.filter (fun j : J ↦ σ.1 j.1 = σ.1 i)).card = k - 1 := by
      have heq : (Finset.univ.filter (fun j : J ↦ σ.1 j.1 = σ.1 i)).card =
          (Finset.univ.filter (fun j : Fin (2 * k) ↦ j ≠ i ∧ σ.1 j = σ.1 i)).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2,
            (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ let ha' := (Finset.mem_filter.mp ha).2
            ⟨⟨a, ha'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2⟩, rfl⟩)
      rw [heq, isBalancedLabeling_card_same_ne σ.2 i]
    have hcard_diff : (Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i)).card = k := by
      have heq : (Finset.univ.filter (fun j : J ↦ σ.1 j.1 ≠ σ.1 i)).card =
          (Finset.univ.filter (fun j : Fin (2 * k) ↦ σ.1 j ≠ σ.1 i)).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ let ha' := (Finset.mem_filter.mp ha).2
            ⟨⟨a, fun h ↦ ha' (congrArg σ.1 h)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩)
      rw [heq, isBalancedLabeling_card_ne σ.2 i]; omega
    rw [hsplit, hcard_same, hcard_diff, Nat.cast_sub hk, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have heq_sum : ∀ p : sgbmCondSpace d k,
      (∑ j : J, (Y j p - (sgbmCondMeasure d k)[Y j])) =
        sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
            (((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ) -
              edgeDensity FIn) := by
    intro p; rw [Finset.sum_sub_distrib, ← degDiff_eq_shifted_sum FIn FOut σ i p, hsum_exp]; ring
  simp_rw [heq_sum] at hhoeff
  rwa [hcard_J] at hhoeff

private lemma sgbmMeasure_real_le_of_cond_le {d k : ℕ} {E : Set (SGBMSpace d k)}
    (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ σ : BalancedLabeling k,
      (sgbmCondMeasure d k).real {p : sgbmCondSpace d k | (σ, p) ∈ E} ≤ c) :
    (sgbmMeasure d k).real E ≤ c := by
  rw [Measure.real_def, sgbmMeasure_def, Measure.prod_apply hE]
  have hle : (∫⁻ σ : BalancedLabeling k,
      (sgbmCondMeasure d k) (Prod.mk σ ⁻¹' E) ∂balancedLabelingMeasure k) ≤ ENNReal.ofReal c := by
    calc
      (∫⁻ σ : BalancedLabeling k,
          (sgbmCondMeasure d k) (Prod.mk σ ⁻¹' E) ∂balancedLabelingMeasure k)
        ≤ ∫⁻ _σ : BalancedLabeling k, ENNReal.ofReal c ∂balancedLabelingMeasure k := by
          refine lintegral_mono fun σ ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hcond σ)
      _ = ENNReal.ofReal c := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hc hle

private lemma measurable_of_prod_discrete {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ a, Measurable fun b ↦ f (a, b)) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b ↦ f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod ((hf a) hs)

private lemma measurableSet_sgbm_exists_degDiff {d k : ℕ}
    {FIn FOut : Torus d → ℝ} (hFIn : IsValidConnectivity FIn)
    (hFOut : IsValidConnectivity FOut) (P : Fin (2 * k) → ℝ → Prop)
    (hP : ∀ i, MeasurableSet {x : ℝ | P i x}) :
    MeasurableSet
      {ω : SGBMSpace d k |
        ∃ i : Fin (2 * k),
          P i (sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
            diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i)} := by
  have heq :
      {ω : SGBMSpace d k |
          ∃ i : Fin (2 * k),
            P i (sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
              diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i)} =
        ⋃ i : Fin (2 * k),
          {ω : SGBMSpace d k |
            P i (sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
              diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i)} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ (hP i).preimage (measurable_of_prod_discrete fun σ ↦ ?_)
  simp_rw [sameCommDeg_def, diffCommDeg_def]
  exact Measurable.sub
    (Finset.measurable_sum _ fun j _ ↦ measurable_sgbmAdjMatrix_row hFIn hFOut σ i j)
    (Finset.measurable_sum _ fun j _ ↦ measurable_sgbmAdjMatrix_row hFIn hFOut σ i j)

private lemma tendsto_two_mul_natCast_atTop :
    Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩)

private lemma sqrt_mul_log_le_linear_ev (M c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      Real.sqrt (2 * M * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) ≤
        c * ((2 * k : ℕ) : ℝ) := by
  have hlog_div : Tendsto (fun n : ℝ ↦ Real.log n / n) atTop (𝓝 0) := by
    simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htend :
      Tendsto (fun k : ℕ ↦ 2 * M * (Real.log ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hlog_div.comp tendsto_two_mul_natCast_atTop).const_mul (2 * M)
  filter_upwards [htend.eventually (eventually_le_nhds (sq_pos_of_pos hc)),
    eventually_ge_atTop 1] with k hk hk1
  have hnpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hnpos] at hk
  rw [Real.sqrt_le_left (by positivity)]
  calc
    2 * M * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)
      = (2 * M * Real.log ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) := by ring
    _ ≤ (c ^ 2 * ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hk hnpos.le
    _ = (c * ((2 * k : ℕ) : ℝ)) ^ 2 := by ring

private lemma two_exp_neg_le_inv_sq_ev (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      2 * Real.exp (-c * ((2 * k : ℕ) : ℝ)) ≤ 1 / (((2 * k : ℕ) : ℝ) ^ 2) := by
  have hscale : Tendsto (fun k : ℕ ↦ c * ((2 * k : ℕ) : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_two_mul_natCast_atTop
  have htend :
      Tendsto (fun k : ℕ ↦ (c * ((2 * k : ℕ) : ℝ)) ^ 2 * Real.exp (-(c * ((2 * k : ℕ) : ℝ))))
        atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hscale
  filter_upwards [htend.eventually (eventually_le_nhds (by positivity : 0 < c ^ 2 / 2)),
    eventually_ge_atTop 1] with k hk hk1
  have hnpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hpow : (c * ((2 * k : ℕ) : ℝ)) ^ 2 = c ^ 2 * ((2 * k : ℕ) : ℝ) ^ 2 := by ring
  rw [hpow, mul_assoc] at hk
  have hk' : ((2 * k : ℕ) : ℝ) ^ 2 * Real.exp (-(c * ((2 * k : ℕ) : ℝ))) ≤ 1 / 2 := by
    nlinarith [sq_pos_of_pos hc]
  rw [le_div_iff₀ (pow_pos hnpos 2), mul_assoc, mul_comm (Real.exp _)]
  rw [show -c * ((2 * k : ℕ) : ℝ) = -(c * ((2 * k : ℕ) : ℝ)) by ring]
  nlinarith [hk']

private lemma sgbm_cond_degDiff_union_le {d k : ℕ} (hk : 1 ≤ k) {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) {t c : ℝ} (ht : 0 ≤ t)
    (hc : 2 * Real.exp (-2 * t ^ 2 / (((2 * k - 1 : ℕ) : ℝ))) ≤ c) :
    (sgbmCondMeasure d k).real
        (⋃ i : Fin (2 * k),
          {p : sgbmCondSpace d k |
            t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
              diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
                (((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ) -
                  edgeDensity FIn)|}) ≤
      ((2 * k : ℕ) : ℝ) * c := by
  calc
    (sgbmCondMeasure d k).real (⋃ i : Fin (2 * k), _)
      ≤ ∑ i : Fin (2 * k), (sgbmCondMeasure d k).real _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin (2 * k), c :=
        Finset.sum_le_sum fun i _ ↦ (sgbm_degDiff_cond_concentration hk hFIn hFOut σ i ht).trans hc
    _ = ((2 * k : ℕ) : ℝ) * c := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Lemma 4 (Appendix A.4, `lem: neighb-counting`): in the assortative regime (`μ_out < μ_in`),
with probability at least `1 - 1 / n` (`n = 2 * k`), every vertex satisfies
`Z_in(i) - Z_out(i) ≥ √(2 (μ_in + μ_out) n log n)` for all sufficiently large `k`. -/
theorem sgbm_neighbor_count_concentration {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (hμ : edgeDensity FOut < edgeDensity FIn) :
    ∀ᶠ k : ℕ in atTop,
      (sgbmMeasure d k).real
          {ω : SGBMSpace d k |
            ∃ i : Fin (2 * k),
              sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
                  Real.sqrt (2 * (edgeDensity FIn + edgeDensity FOut) *
                    ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))} ≤
        1 / ((2 * k : ℕ) : ℝ) := by
  set μIn := edgeDensity FIn
  set μOut := edgeDensity FOut
  set Δ := μIn - μOut
  have hΔ : 0 < Δ := sub_pos.mpr hμ
  have hlin_ev : ∀ᶠ k : ℕ in atTop, μIn ≤ (Δ / 8) * ((2 * k : ℕ) : ℝ) :=
    (Tendsto.const_mul_atTop (by positivity : 0 < Δ / 8)
      tendsto_two_mul_natCast_atTop).eventually (eventually_ge_atTop μIn)
  filter_upwards [eventually_ge_atTop 1, sqrt_mul_log_le_linear_ev (μIn + μOut) (Δ / 8)
    (by positivity), two_exp_neg_le_inv_sq_ev (Δ ^ 2 / 8) (by positivity), hlin_ev] with
    k hk1 hsqrt_le hexp hlin
  have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  let E : Set (SGBMSpace d k) :=
    {ω : SGBMSpace d k |
      ∃ i : Fin (2 * k),
        sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
            Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))}
  have hE : MeasurableSet E :=
    measurableSet_sgbm_exists_degDiff hFIn hFOut (fun _ x ↦ x < Real.sqrt _) fun _ ↦
      measurableSet_Iio
  refine sgbmMeasure_real_le_of_cond_le hE (by positivity) fun σ ↦ ?_
  let t : ℝ := (Δ / 4) * ((2 * k : ℕ) : ℝ)
  have ht : 0 ≤ t := by positivity
  have hsub :
      {p : sgbmCondSpace d k | (σ, p) ∈ E} ⊆
        ⋃ i : Fin (2 * k),
          {p : sgbmCondSpace d k |
            t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
              diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
                (((μIn - μOut) / 2) * ((2 * k : ℕ) : ℝ) - μIn)|} := by
    rintro p ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hneg : t ≤ -((sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
        diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i) -
          (((μIn - μOut) / 2) * ((2 * k : ℕ) : ℝ) - μIn)) := by
      dsimp only [t, Δ]; linarith
    exact hneg.trans (neg_le_abs _)
  have hexp_mon :
      2 * Real.exp (-2 * t ^ 2 / (((2 * k - 1 : ℕ) : ℝ))) ≤ 1 / ((2 * k : ℕ) : ℝ) ^ 2 := by
    have h2k1_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (Δ ^ 2 / 8) * ((2 * k : ℕ) : ℝ) = 2 * t ^ 2 / ((2 * k : ℕ) : ℝ) := by
      dsimp only [t]; field_simp [hn_pos.ne']; ring
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) hexp
    rw [show -2 * t ^ 2 / ((2 * k - 1 : ℕ) : ℝ) =
        -(2 * t ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) by ring,
      show -(Δ ^ 2 / 8) * ((2 * k : ℕ) : ℝ) =
        -(2 * t ^ 2 / ((2 * k : ℕ) : ℝ)) by linarith [h1],
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) h2k1_pos (Nat.cast_le.mpr (Nat.sub_le _ _))
  calc
    (sgbmCondMeasure d k).real {p : sgbmCondSpace d k | (σ, p) ∈ E}
      ≤ (sgbmCondMeasure d k).real (⋃ i : Fin (2 * k), _) := measureReal_mono hsub
    _ ≤ ((2 * k : ℕ) : ℝ) * (1 / ((2 * k : ℕ) : ℝ) ^ 2) :=
        sgbm_cond_degDiff_union_le hk1 hFIn hFOut σ ht hexp_mon
    _ = 1 / ((2 * k : ℕ) : ℝ) := by field_simp [hn_pos.ne']

/-- Symmetric disassortative counterpart to Lemma 4 (Appendix A.4, `μ_in < μ_out`):
with probability at least `1 - 1 / n` (`n = 2 * k`), every vertex satisfies
`Z_out(i) - Z_in(i) ≥ √(2 (μ_in + μ_out) n log n)` for all sufficiently large `k`. -/
theorem sgbm_neighbor_count_concentration_disassortative {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut)
    (hμ : edgeDensity FIn < edgeDensity FOut) :
    ∀ᶠ k : ℕ in atTop,
      (sgbmMeasure d k).real
          {ω : SGBMSpace d k |
            ∃ i : Fin (2 * k),
              diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
                  Real.sqrt (2 * (edgeDensity FIn + edgeDensity FOut) *
                    ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))} ≤
        1 / ((2 * k : ℕ) : ℝ) := by
  set μIn := edgeDensity FIn
  set μOut := edgeDensity FOut
  set Δ := μOut - μIn
  have hΔ : 0 < Δ := sub_pos.mpr hμ
  have hμIn_nonneg : 0 ≤ μIn := integral_nonneg fun x ↦ (hFIn.2.1 x).1
  filter_upwards [eventually_ge_atTop 1, sqrt_mul_log_le_linear_ev (μIn + μOut) (Δ / 4)
    (by positivity), two_exp_neg_le_inv_sq_ev (Δ ^ 2 / 8) (by positivity)] with
    k hk1 hsqrt_le hexp
  have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  let E : Set (SGBMSpace d k) :=
    {ω : SGBMSpace d k |
      ∃ i : Fin (2 * k),
        diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
            Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))}
  have hE_eq : E = {ω : SGBMSpace d k | ∃ i : Fin (2 * k),
      -(sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i) <
        Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))} := by
    ext ω; simp only [E, Set.mem_ofPred_eq, neg_sub]
  have hE : MeasurableSet E := by
    rw [hE_eq]
    exact measurableSet_sgbm_exists_degDiff hFIn hFOut (fun _ x ↦ -x < Real.sqrt _) fun _ ↦
      measurableSet_Iio.preimage measurable_neg
  refine sgbmMeasure_real_le_of_cond_le hE (by positivity) fun σ ↦ ?_
  let t : ℝ := (Δ / 4) * ((2 * k : ℕ) : ℝ)
  have ht : 0 ≤ t := by positivity
  have hsub :
      {p : sgbmCondSpace d k | (σ, p) ∈ E} ⊆
        ⋃ i : Fin (2 * k),
          {p : sgbmCondSpace d k |
            t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
              diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
                (((μIn - μOut) / 2) * ((2 * k : ℕ) : ℝ) - μIn)|} := by
    rintro p ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hpos : t ≤ sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
        diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
          (((μIn - μOut) / 2) * ((2 * k : ℕ) : ℝ) - μIn) := by
      dsimp only [t, Δ]; linarith
    exact hpos.trans (le_abs_self _)
  have hexp_mon :
      2 * Real.exp (-2 * t ^ 2 / (((2 * k - 1 : ℕ) : ℝ))) ≤ 1 / ((2 * k : ℕ) : ℝ) ^ 2 := by
    have h2k1_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (Δ ^ 2 / 8) * ((2 * k : ℕ) : ℝ) = 2 * t ^ 2 / ((2 * k : ℕ) : ℝ) := by
      dsimp only [t]; field_simp [hn_pos.ne']; ring
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) hexp
    rw [show -2 * t ^ 2 / ((2 * k - 1 : ℕ) : ℝ) =
        -(2 * t ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) by ring,
      show -(Δ ^ 2 / 8) * ((2 * k : ℕ) : ℝ) =
        -(2 * t ^ 2 / ((2 * k : ℕ) : ℝ)) by linarith [h1],
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) h2k1_pos (Nat.cast_le.mpr (Nat.sub_le _ _))
  calc
    (sgbmCondMeasure d k).real {p : sgbmCondSpace d k | (σ, p) ∈ E}
      ≤ (sgbmCondMeasure d k).real (⋃ i : Fin (2 * k), _) := measureReal_mono hsub
    _ ≤ ((2 * k : ℕ) : ℝ) * (1 / ((2 * k : ℕ) : ℝ) ^ 2) :=
        sgbm_cond_degDiff_union_le hk1 hFIn hFOut σ ht hexp_mon
    _ = 1 / ((2 * k : ℕ) : ℝ) := by field_simp [hn_pos.ne']

/-! ### 4. Ideal Community Vector and Residual Concentration -/

private def signVal (b : Fin 2) : ℝ := if b = 0 then 1 else -1

private lemma signVal_mul_self (b : Fin 2) : signVal b * signVal b = 1 := by
  fin_cases b <;> norm_num [signVal]

private lemma signVal_mul_eq (a b : Fin 2) :
    signVal a * signVal b = if a = b then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> norm_num [signVal]

/-- Ideal unit-norm community indicator vector `v_*` with coordinates
`(v_*)_i = ±1 / √n` according to `σ_i = 0` or `σ_i = 1`. -/
def idealClusterVec {n : ℕ} (σ : Fin n → Fin 2) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)

private theorem idealClusterVec_apply_priv {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    (idealClusterVec σ).ofLp i =
      (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) := by
  rfl

@[simp]
theorem idealClusterVec_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    (idealClusterVec σ).ofLp i =
      (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) :=
  idealClusterVec_apply_priv σ i

theorem idealClusterVec_norm_eq_one {n : ℕ} (hn : 0 < n) (σ : Fin n → Fin 2) :
    ‖idealClusterVec σ‖ = 1 := by
  have hsq : ‖idealClusterVec σ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖(idealClusterVec σ).ofLp i‖ ^ 2 = 1 / (n : ℝ) := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, idealClusterVec_apply, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      have h1 : (if σ i = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      rw [h1]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  nlinarith [norm_nonneg (idealClusterVec σ)]

theorem idealClusterVec_pos_iff {n : ℕ} (hn : 0 < n) (σ : Fin n → Fin 2) (i : Fin n) :
    0 < (idealClusterVec σ).ofLp i ↔ σ i = 0 := by
  rw [idealClusterVec_apply]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  by_cases h0 : σ i = 0 <;> simp [h0, hsqrt]

theorem toEuclideanLin_idealClusterVec_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, A i i = 0) (σ : Fin n → Fin 2) (i : Fin n) :
    (Matrix.toEuclideanLin A (idealClusterVec σ)).ofLp i =
      (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) *
        (sameCommDeg A σ i - diffCommDeg A σ i) := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ j : Fin n, A i j * (idealClusterVec σ).ofLp j) =
        (signVal (σ i) / Real.sqrt (n : ℝ)) *
          ∑ j : Fin n, (signVal (σ i) * signVal (σ j)) * A i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [idealClusterVec_apply]
    change A i j * (signVal (σ j) / Real.sqrt (n : ℝ)) =
      (signVal (σ i) / Real.sqrt (n : ℝ)) * ((signVal (σ i) * signVal (σ j)) * A i j)
    calc
      A i j * (signVal (σ j) / Real.sqrt (n : ℝ))
        = (signVal (σ i) * signVal (σ i)) * (A i j * (signVal (σ j) / Real.sqrt (n : ℝ))) := by
          rw [signVal_mul_self, one_mul]
      _ = (signVal (σ i) / Real.sqrt (n : ℝ)) * ((signVal (σ i) * signVal (σ j)) * A i j) := by
          ring
  have hdeg :
      (∑ j : Fin n, (signVal (σ i) * signVal (σ j)) * A i j) =
        sameCommDeg A σ i - diffCommDeg A σ i := by
    have hrewrite :
        (∑ j : Fin n, (signVal (σ i) * signVal (σ j)) * A i j) =
          ∑ j : Fin n,
            ((if j ≠ i ∧ σ j = σ i then A i j else 0) -
              if σ j ≠ σ i then A i j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [signVal_mul_eq]
      by_cases hji : j = i
      · rw [hji, hdiag i, mul_zero, ite_eq_right (fun h ↦ h.1 rfl),
          ite_eq_right (fun h ↦ h rfl), sub_self]
      · by_cases hσ : σ j = σ i
        · have hσ' : σ i = σ j := hσ.symm
          rw [ite_eq_left hσ', one_mul, ite_eq_left ⟨hji, hσ⟩,
            ite_eq_right (fun h ↦ h hσ), sub_zero]
        · have hσ' : ¬ σ i = σ j := fun h ↦ hσ h.symm
          rw [ite_eq_right hσ', ite_eq_right (fun h ↦ hσ h.2),
            ite_eq_left hσ, zero_sub, neg_one_mul]
    rw [hrewrite, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      sameCommDeg_def, diffCommDeg_def]
  rw [hsplit, hdeg]
  rfl

theorem rayleighQuotient_idealClusterVec_eq {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i : Fin n, A i i = 0) (σ : Fin n → Fin 2) :
    Matrix.rayleighQuotient A (idealClusterVec σ).ofLp =
      (∑ i : Fin n, (sameCommDeg A σ i - diffCommDeg A σ i)) / (n : ℝ) := by
  rw [Matrix.rayleighQuotient_eq_inner_of_norm_eq_one A (idealClusterVec_norm_eq_one hn σ),
    real_inner_comm, PiLp.inner_apply]
  have hterm : ∀ i : Fin n,
      inner ℝ ((idealClusterVec σ).ofLp i)
          ((Matrix.toEuclideanLin A (idealClusterVec σ)).ofLp i) =
        (sameCommDeg A σ i - diffCommDeg A σ i) / (n : ℝ) := by
    intro i
    rw [RCLike.inner_apply, conj_trivial, mul_comm, toEuclideanLin_idealClusterVec_apply hdiag,
      idealClusterVec_apply]
    have hsign_sq : (if σ i = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      ((if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)) *
          (((if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)) *
            (sameCommDeg A σ i - diffCommDeg A σ i))
        = ((if σ i = 0 then (1 : ℝ) else -1) ^ 2 / (Real.sqrt (n : ℝ)) ^ 2) *
            (sameCommDeg A σ i - diffCommDeg A σ i) := by ring
      _ = (sameCommDeg A σ i - diffCommDeg A σ i) / (n : ℝ) := by rw [hsign_sq, hsq]; ring
  simp_rw [hterm, Finset.sum_div]

/-- Residual and Rayleigh quotient concentration (`y_i`, `rho-bound`, `‖w‖_2` in Section 4.1):
there exists a universal constant `C > 0` (explicitly `C = 4`) such that eventually for `k : ℕ`
(with `n = 2 * k`), both `|ρ(v_*) - ((μ_in - μ_out)/2) n| ≤ C √(n log n)` and
`‖A v_* - ρ(v_*) v_*‖_2 ≤ C √(n log n)` hold simultaneously with probability at least `1 - 4 / n`.
-/
theorem sgbm_idealClusterVec_residual_bound {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hFIn : IsValidConnectivity FIn) (hFOut : IsValidConnectivity FOut) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      (sgbmMeasure d k).real
          {ω : SGBMSpace d k |
            ¬ (|Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp -
                  ((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ)| ≤
                C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) ∧
              ‖Matrix.toEuclideanLin (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1) -
                  Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω)
                    (idealClusterVec ω.1.1).ofLp • idealClusterVec ω.1.1‖ ≤
                C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)))} ≤
        4 / ((2 * k : ℕ) : ℝ) := by
  refine ⟨4, by norm_num, ?_⟩
  set μIn := edgeDensity FIn
  set μOut := edgeDensity FOut
  have hμIn_nonneg : 0 ≤ μIn := integral_nonneg fun x ↦ (hFIn.2.1 x).1
  have hμIn_le_one : μIn ≤ 1 := by
    calc
      μIn = ∫ x : Torus d, FIn x := edgeDensity_def FIn
      _ ≤ ∫ _x : Torus d, (1 : ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hFIn.2.1 x).1) (integrable_const 1)
            (ae_of_all _ fun x ↦ (hFIn.2.1 x).2)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hlog_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_two_mul_natCast_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hlog_ev] with k hk2 hlog1
  have hk1 : 1 ≤ k := by omega
  have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hn_real_ge4 : (4 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * k)
  let n : ℕ := 2 * k
  have hn_pos' : (0 : ℝ) < (n : ℝ) := hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos'.ne'
  let t : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h1_le_half : 1 ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have h2 : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.le_sqrt' (by norm_num)]; nlinarith
    linarith
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_plus_one : t + 1 ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have ht_eq : t = Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      dsimp only [t]; rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [ht_eq]
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
  let E : Set (SGBMSpace d k) :=
    {ω : SGBMSpace d k |
      ¬ (|Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp -
            ((μIn - μOut) / 2) * (n : ℝ)| ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ∧
        ‖Matrix.toEuclideanLin (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1) -
            Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp •
              idealClusterVec ω.1.1‖ ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))}
  let B : Set (SGBMSpace d k) :=
    {ω : SGBMSpace d k |
      ∃ i : Fin n,
        t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
            (((μIn - μOut) / 2) * (n : ℝ) - μIn)|}
  have hE_sub_B : E ⊆ B := by
    intro ω hω
    by_contra hnotB
    have hgood : ∀ i : Fin n,
        |sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
            (((μIn - μOut) / 2) * (n : ℝ) - μIn)| < t := by
      intro i; by_contra hge; exact hnotB ⟨i, not_lt.mp hge⟩
    have hdev : ∀ i : Fin n,
        |sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
            ((μIn - μOut) / 2) * (n : ℝ)| ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      intro i
      set d_i := sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
        diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i
      have htri : |d_i - ((μIn - μOut) / 2) * (n : ℝ)| ≤
          |d_i - (((μIn - μOut) / 2) * (n : ℝ) - μIn)| + |μIn| := by
        calc
          |d_i - ((μIn - μOut) / 2) * (n : ℝ)|
            = |(d_i - (((μIn - μOut) / 2) * (n : ℝ) - μIn)) - μIn| := by ring_nf
          _ ≤ _ := abs_sub _ _
      exact htri.trans (by linarith [hgood i, abs_le.mpr ⟨by linarith, hμIn_le_one⟩])
    set A := sgbmAdjMatrix FIn FOut ω
    have hdiag := sgbmAdjMatrix_diag FIn FOut ω
    set ρ := Matrix.rayleighQuotient A (idealClusterVec ω.1.1).ofLp
    have hρ_bound : |ρ - ((μIn - μOut) / 2) * (n : ℝ)| ≤
        2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [show ρ = (∑ i : Fin n, (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i)) / (n : ℝ)
        from rayleighQuotient_idealClusterVec_eq (by omega) hdiag ω.1.1]
      have hdiff_eq :
          (∑ i : Fin n, (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i)) / (n : ℝ) -
              ((μIn - μOut) / 2) * (n : ℝ) =
            (∑ i : Fin n,
              (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i -
                ((μIn - μOut) / 2) * (n : ℝ))) / (n : ℝ) := by
        symm
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hn_ne]
      rw [hdiff_eq, abs_div, abs_of_pos hn_pos', div_le_iff₀ hn_pos']
      calc
        |∑ i : Fin n, (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i -
            ((μIn - μOut) / 2) * (n : ℝ))|
          ≤ ∑ i : Fin n, |sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i -
              ((μIn - μOut) / 2) * (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hdev i
        _ = 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    have hw_bound :
        ‖Matrix.toEuclideanLin A (idealClusterVec ω.1.1) - ρ • idealClusterVec ω.1.1‖ ≤
          4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hw_sq :
          ‖Matrix.toEuclideanLin A (idealClusterVec ω.1.1) - ρ • idealClusterVec ω.1.1‖ ^ 2 ≤
            (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ i : Fin n,
            ‖(Matrix.toEuclideanLin A (idealClusterVec ω.1.1) -
                ρ • idealClusterVec ω.1.1).ofLp i‖ ^ 2 ≤ 16 * Real.log (n : ℝ) := by
          intro i
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            toEuclideanLin_idealClusterVec_apply hdiag, idealClusterVec_apply]
          have hfac :
              (if ω.1.1 i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) *
                  (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i) -
                ρ * ((if ω.1.1 i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)) =
                ((if ω.1.1 i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ)) *
                  ((sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i) - ρ) := by ring
          rw [hfac, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have hsign_sq : (if ω.1.1 i = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
            split_ifs <;> norm_num
          rw [hsign_sq]
          have hgap : |sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i - ρ| ≤
              4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            calc
              |sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i - ρ|
                = |(sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i -
                      ((μIn - μOut) / 2) * (n : ℝ)) -
                    (ρ - ((μIn - μOut) / 2) * (n : ℝ))| := by ring_nf
              _ ≤ _ := abs_sub _ _
              _ ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by linarith [hdev i]
          have hgap_sq :
              (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i - ρ) ^ 2 ≤
                16 * ((n : ℝ) * Real.log (n : ℝ)) := by
            have h1 := sq_le_sq' (a := sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i - ρ)
              (b := 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
              (by linarith [abs_le.mp hgap]) (abs_le.mp hgap).2
            rwa [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (by linarith)),
              show (4 : ℝ) ^ 2 = 16 by norm_num] at h1
          calc
            1 / (n : ℝ) * (sameCommDeg A ω.1.1 i - diffCommDeg A ω.1.1 i - ρ) ^ 2
              ≤ 1 / (n : ℝ) * (16 * ((n : ℝ) * Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hgap_sq (by positivity)
            _ = 16 * Real.log (n : ℝ) := by field_simp [hn_ne]
        calc
          ∑ i : Fin n, ‖(Matrix.toEuclideanLin A (idealClusterVec ω.1.1) -
              ρ • idealClusterVec ω.1.1).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, 16 * Real.log (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
                Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (by linarith))]
              ring
      exact le_of_sq_le_sq hw_sq (by positivity)
    exact hω ⟨hρ_bound.trans (by linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]),
      hw_bound⟩
  have hB : MeasurableSet B :=
    measurableSet_sgbm_exists_degDiff hFIn hFOut
      (fun _ x ↦ t ≤ |x - (((μIn - μOut) / 2) * (n : ℝ) - μIn)|)
      fun _ ↦ measurableSet_Ici.preimage
        (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hB_bound : (sgbmMeasure d k).real B ≤ 4 / (n : ℝ) := by
    refine sgbmMeasure_real_le_of_cond_le hB (by positivity) fun σ ↦ ?_
    have hunion :
        {p : sgbmCondSpace d k | (σ, p) ∈ B} =
          ⋃ i : Fin n,
            {p : sgbmCondSpace d k |
              t ≤ |sameCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
                diffCommDeg (sgbmAdjMatrix FIn FOut (σ, p.1, p.2)) σ.1 i -
                  (((μIn - μOut) / 2) * (n : ℝ) - μIn)|} := by
      ext p; simp [B]
    rw [hunion]
    have hexp_le :
        2 * Real.exp (-2 * t ^ 2 / (((n - 1 : ℕ) : ℝ))) ≤ 2 / (n : ℝ) ^ 4 := by
      have h2k1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have htsq : t ^ 2 = 2 * (n : ℝ) * Real.log (n : ℝ) :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (by linarith))
      have h4log :
          Real.exp (-2 * t ^ 2 / (((n - 1 : ℕ) : ℝ))) ≤ Real.exp (-4 * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [htsq,
          show -2 * (2 * (n : ℝ) * Real.log (n : ℝ)) / ((n - 1 : ℕ) : ℝ) =
              -(2 * (2 * (n : ℝ) * Real.log (n : ℝ)) / ((n - 1 : ℕ) : ℝ)) by ring,
          show -4 * Real.log (n : ℝ) =
              -(2 * (2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) by field_simp [hn_ne]; ring,
          neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) h2k1_pos
          (Nat.cast_le.mpr (Nat.sub_le _ _))
      have hexp_pow : Real.exp (-4 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [show (-4 : ℝ) * Real.log (n : ℝ) = -(4 * Real.log (n : ℝ)) by ring,
          Real.exp_neg, show (4 : ℝ) * Real.log (n : ℝ) =
            ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log hn_pos', one_div]
      calc
        2 * Real.exp (-2 * t ^ 2 / (((n - 1 : ℕ) : ℝ)))
          ≤ 2 * Real.exp (-4 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h4log (by norm_num)
        _ = 2 / (n : ℝ) ^ 4 := by rw [hexp_pow]; ring
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn_real_ge4]
    calc
      (sgbmCondMeasure d k).real (⋃ i : Fin n, _)
        ≤ (n : ℝ) * (2 / (n : ℝ) ^ 4) :=
          sgbm_cond_degDiff_union_le hk1 hFIn hFOut σ ht hexp_le
      _ = 2 / (n : ℝ) ^ 3 := by field_simp [hn_ne]
      _ ≤ 4 / (n : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hn_pos' 3) hn_pos']; nlinarith [hn_sq, hn_pos']
  exact (measureReal_mono hE_sub_B).trans hB_bound

end Papers.arxiv_2009_11353
