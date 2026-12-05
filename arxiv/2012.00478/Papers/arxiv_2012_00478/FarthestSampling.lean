module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones,
"Farthest sampling segmentation of triangulated surfaces",
arXiv:2012.00478 (v1), https://arxiv.org/abs/2012.00478v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_00478.DistanceAffinity
public import PaperLib.Optimization.Combinatorial.FarthestPointClustering
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Farthest-Point Sampling and Coherence–Polarization Bounds (`arXiv:2012.00478v1`)

This module formalizes the greedy farthest-point sampling algorithm, empirical scale bounds,
max-min radius $\beta_l$, stopping rule $k(\varepsilon)$, conditional-probability ratio
$1 - \beta_l / \beta_1$, and coherence–polarization lemma from Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, and Valia Guerra-Ones, *"Farthest sampling
segmentation of triangulated surfaces"* (`arXiv:2012.00478v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Sampled distance and affinity submatrices**: `sampledDistMatrix` ($X$), empirical scale
   `sampledSigma` ($\sigma_k$) with uniform $k$-independent positive lower and upper bounds
   (`exists_sampledSigma_bounds`), `sampledAffinityMatrix`, and `fssAffinityMatrix` ($W^k$).
2. **Max-min radius $\beta_l$, greedy farthest-point sampling, and stopping rule**:
   `minLandmarkDist`, `fpBeta` ($\beta_l$) with nonnegativity, antitonicity, positivity of
   $\beta_1$ (`fpBeta_one_pos`), conditional-probability range $1 - \beta_l / \beta_1 \in [0, 1]$
   (`one_sub_fpBeta_div_mem_Icc`), `IsFPSample`, `greedyFPSample`, `isFPSample_greedyFPSample`,
   bridges to `Optimization.farthestPointSeq` and `Optimization.coveringRadius`
   (`minLandmarkDist_eq_pointSetDist`, `fpBeta_eq_coveringRadius`,
   `isFPSample_farthestPointSeq`), vanishing at $l = |F|$ (`IsFPSample.fpBeta_card_eq_zero`),
   bijectivity at $l = |F|$ (`IsFPSample.bijective_at_card`), and the exact minimal sample size
   `selectSampleSize` with $\beta_l / \beta_1 < \varepsilon$.
3. **Coherence and polarization (Lemma 1)**: entrywise and Euclidean close-face upper bounds and
   far-face lower bounds, unified for both fixed scale $\sigma > 0$ (`fss_coherence_polarization`)
   and the empirical scale $\sigma_k$ (`fss_coherence_polarization_empirical`).

## Main declarations

* `Papers.arxiv_2012_00478.sampledDistMatrix`, `sampledSigma`, `exists_sampledSigma_bounds`,
  `sampledAffinityMatrix`, `fssAffinityMatrix`.
* `Papers.arxiv_2012_00478.minLandmarkDist`, `fpBeta`, `fpBeta_nonneg`, `fpBeta_anti`,
  `fpBeta_one_pos`, `one_sub_fpBeta_div_mem_Icc`.
* `Papers.arxiv_2012_00478.IsFPSample`, `greedyFPSample`, `isFPSample_greedyFPSample`,
  `minLandmarkDist_eq_pointSetDist`, `fpBeta_eq_coveringRadius`, `isFPSample_farthestPointSeq`,
  `IsFPSample.fpBeta_card_eq_zero`, `fpBeta_eq_zero_iff`, `IsFPSample.bijective_at_card`,
  `exists_fpBeta_ratio_lt`, `selectSampleSize`.
* `Papers.arxiv_2012_00478.abs_dist_sub_le`,
  `abs_sampledAffinityMatrix_sub_le`, `norm_sampledAffinityMatrix_row_sub_le`,
  `le_norm_sampledAffinityMatrix_row_sub`, `fss_coherence_polarization`,
  `fss_coherence_polarization_empirical`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00478v1`):
* Section 4.1 (Eqs. , , , ,
  , lines 402–491): `sampledDistMatrix`, `sampledSigma`, `sampledAffinityMatrix`,
  `fssAffinityMatrix`, `minLandmarkDist`, `fpBeta`, `IsFPSample`, `greedyFPSample`,
  `selectSampleSize`.
* Section 4.2 (Lemma 1 , lines 494–518): `abs_dist_sub_le`,
  `abs_sampledAffinityMatrix_sub_le`, `norm_sampledAffinityMatrix_row_sub_le`,
  `sub_two_mul_fpBeta_le_sup_abs_sampledDist`, `le_norm_sampledAffinityMatrix_row_sub`,
  `fss_coherence_polarization`, `fss_coherence_polarization_empirical`.
* Section 5.1 (line 679): `one_sub_fpBeta_div_mem_Icc` for $1 - \beta_l / \beta_1 \in [0, 1]$.

## Formalization Notes

None (in the proof of Lemma 1, line 511 writes $d_{i, i^*} \le d_{j, i^*} \le \beta_k$; only
$d_{i, i^*} \le \beta_k$ is needed and guaranteed by choosing $i^*$ nearest to $f_i$, and the
lemma holds verbatim).
-/

public section

namespace Papers.arxiv_2012_00478

open Matrix

section SamplingDefs

variable {F : Type*}

/-- Sampled distance matrix $X$ of order $|F| \times k$ recording the distances from every face
to the first $k$ landmarks of `j`. -/
def sampledDistMatrix (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) : Matrix F (Fin k) ℝ :=
  Matrix.of fun i (r : Fin k) ↦ D i (j r)

/-- Definitional equation for `sampledDistMatrix`. -/
theorem sampledDistMatrix_def (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) :
    sampledDistMatrix D j k = Matrix.of fun i (r : Fin k) ↦ D i (j r) := by
  rfl

/-- Entrywise evaluation of `sampledDistMatrix`. -/
@[simp, grind =]
theorem sampledDistMatrix_apply (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (i : F) (r : Fin k) :
    sampledDistMatrix D j k i r = D i (j r) := by
  rfl

/-- Empirical Gaussian scale parameter $\sigma_k = \frac{1}{|F| k} \sum_{i,r} D_{i, j_r}$. -/
noncomputable def sampledSigma [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) : ℝ :=
  (∑ i : F, ∑ r : Fin k, D i (j r)) / ((Fintype.card F : ℝ) * (k : ℝ))

/-- Definitional equation for `sampledSigma`. -/
theorem sampledSigma_def [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) :
    sampledSigma D j =
      fun k ↦ (∑ i : F, ∑ r : Fin k, D i (j r)) / ((Fintype.card F : ℝ) * (k : ℝ)) := by
  rfl

/-- Evaluation of `sampledSigma`. -/
@[simp, grind =]
theorem sampledSigma_apply [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) :
    sampledSigma D j k =
      (∑ i : F, ∑ r : Fin k, D i (j r)) / ((Fintype.card F : ℝ) * (k : ℝ)) := by
  rfl

/-- Nonnegativity of `sampledSigma` whenever all entries of `D` are nonnegative. -/
theorem sampledSigma_nonneg [Fintype F] {D : Matrix F F ℝ} (hnonneg : ∀ i m, 0 ≤ D i m)
    (j : ℕ → F) (k : ℕ) : 0 ≤ sampledSigma D j k := by
  rw [sampledSigma_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnonneg _ _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Positivity of `sampledSigma` for any sample size $k \ge 1$ when $|F| \ge 2$ and off-diagonal
entries of `D` are strictly positive. -/
theorem sampledSigma_pos [Fintype F] {D : Matrix F F ℝ} (hnonneg : ∀ i m, 0 ≤ D i m)
    (hpos : ∀ i m, i ≠ m → 0 < D i m) (hcard : 1 < Fintype.card F) (j : ℕ → F) (k : ℕ)
    [NeZero k] : 0 < sampledSigma D j k := by
  classical
  rw [sampledSigma_apply]
  have hn_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hcard)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine div_pos ?_ (mul_pos hn_pos hk_pos)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let r₀ : Fin k := ⟨0, NeZero.pos k⟩
  have h1 : D a (j r₀) ≤ ∑ r : Fin k, D a (j r) :=
    Finset.single_le_sum (fun (r : Fin k) _ ↦ hnonneg a (j r)) (Finset.mem_univ r₀)
  have h2 : D b (j r₀) ≤ ∑ r : Fin k, D b (j r) :=
    Finset.single_le_sum (fun (r : Fin k) _ ↦ hnonneg b (j r)) (Finset.mem_univ r₀)
  have h12 : (∑ r : Fin k, D a (j r)) + (∑ r : Fin k, D b (j r)) ≤
      ∑ i : F, ∑ r : Fin k, D i (j r) := by
    calc (∑ r : Fin k, D a (j r)) + (∑ r : Fin k, D b (j r))
        = ∑ i ∈ ({a, b} : Finset F), ∑ r : Fin k, D i (j r) := by
            rw [Finset.sum_pair hab]
      _ ≤ ∑ i : F, ∑ r : Fin k, D i (j r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnonneg _ _
  have hpos_pair : 0 < D a (j r₀) + D b (j r₀) := by
    by_cases ha : a = j r₀
    · linarith [hnonneg a (j r₀), hpos b (j r₀) (fun h ↦ hab (ha.trans h.symm))]
    · linarith [hpos a (j r₀) ha, hnonneg b (j r₀)]
  linarith

/-- Uniform $k$-independent positive lower and upper bounds on the empirical scale
`sampledSigma D j k` across all landmark sequences `j` and all sample sizes $k \ge 1$. -/
theorem exists_sampledSigma_bounds [Fintype F] {D : Matrix F F ℝ} (hdiag : ∀ i, D i i = 0)
    (hpos : ∀ i m, i ≠ m → 0 < D i m) (hcard : 1 < Fintype.card F) :
    ∃ σMin σMax : ℝ, 0 < σMin ∧ σMin ≤ σMax ∧
      ∀ (j : ℕ → F) (k : ℕ) [NeZero k],
        σMin ≤ sampledSigma D j k ∧ sampledSigma D j k ≤ σMax := by
  classical
  let S : Finset (F × F) := (Finset.univ : Finset F).offDiag
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  have habS : (a, b) ∈ S := Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩
  have hS : S.Nonempty := ⟨(a, b), habS⟩
  let dMin : ℝ := S.inf' hS fun p ↦ D p.1 p.2
  let dMax : ℝ := S.sup' hS fun p ↦ D p.1 p.2
  have hdMin_pos : 0 < dMin :=
    (Finset.lt_inf'_iff hS).mpr fun p hp ↦ hpos p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hdMin_le_dMax : dMin ≤ dMax :=
    le_trans (Finset.inf'_le (fun p : F × F ↦ D p.1 p.2) habS)
      (Finset.le_sup' (fun p : F × F ↦ D p.1 p.2) habS)
  have hD_nonneg : ∀ i m, 0 ≤ D i m := fun i m ↦ by
    by_cases h : i = m
    · rw [h, hdiag m]
    · exact (hpos i m h).le
  have hD_le_dMax : ∀ i m, D i m ≤ dMax := fun i m ↦ by
    by_cases h : i = m
    · rw [h, hdiag m]
      exact le_trans hdMin_pos.le hdMin_le_dMax
    · have him : (i, m) ∈ S := Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ m, h⟩
      exact Finset.le_sup' (fun p : F × F ↦ D p.1 p.2) him
  let σMin : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) * dMin
  have hn_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hcard)
  have hnm1_pos : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hcard
  have hratio_le : ((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.sub_le (Fintype.card F) 1
  refine ⟨σMin, dMax, mul_pos (div_pos hnm1_pos hn_pos) hdMin_pos, ?_, fun j k _ ↦ ?_⟩
  · calc σMin ≤ 1 * dMin := mul_le_mul_of_nonneg_right hratio_le hdMin_pos.le
      _ = dMin := one_mul dMin
      _ ≤ dMax := hdMin_le_dMax
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) * (k : ℝ) := mul_pos hn_pos hk_pos
    rw [sampledSigma_apply]
    constructor
    · have hcol : ∀ r : Fin k,
          ((Fintype.card F - 1 : ℕ) : ℝ) * dMin ≤ ∑ i : F, D i (j r) := by
        intro r
        have hsub : ∑ i ∈ (Finset.univ : Finset F).erase (j r), D i (j r) ≤
            ∑ i : F, D i (j r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun i _ _ ↦ hD_nonneg i (j r)
        have hlow : ∑ _i ∈ (Finset.univ : Finset F).erase (j r), dMin ≤
            ∑ i ∈ (Finset.univ : Finset F).erase (j r), D i (j r) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : i ≠ j r := (Finset.mem_erase.mp hi).1
          have hir : (i, j r) ∈ S :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ (j r), hne⟩
          exact Finset.inf'_le (fun p : F × F ↦ D p.1 p.2) hir
        have hcard_erase : ((Finset.univ : Finset F).erase (j r)).card = Fintype.card F - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        rw [Finset.sum_const, hcard_erase, nsmul_eq_mul] at hlow
        exact le_trans hlow hsub
      have htot : (k : ℝ) * (((Fintype.card F - 1 : ℕ) : ℝ) * dMin) ≤
          ∑ i : F, ∑ r : Fin k, D i (j r) := by
        rw [Finset.sum_comm]
        calc (k : ℝ) * (((Fintype.card F - 1 : ℕ) : ℝ) * dMin)
            = ∑ _r : Fin k, ((Fintype.card F - 1 : ℕ) : ℝ) * dMin := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ r : Fin k, ∑ i : F, D i (j r) := Finset.sum_le_sum fun r _ ↦ hcol r
      rw [le_div_iff₀ hden_pos]
      have hmul : σMin * ((Fintype.card F : ℝ) * (k : ℝ)) =
          (k : ℝ) * (((Fintype.card F - 1 : ℕ) : ℝ) * dMin) := by
        dsimp only [σMin]
        field_simp [hn_pos.ne']
      linarith
    · rw [div_le_iff₀ hden_pos]
      calc ∑ i : F, ∑ r : Fin k, D i (j r)
          ≤ ∑ _i : F, ∑ _r : Fin k, dMax :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ hD_le_dMax i (j r)
        _ = dMax * ((Fintype.card F : ℝ) * (k : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring

/-- Sampled Gaussian affinity matrix $W^k$ with scale parameter $\sigma$, having entries
$\exp(-D_{i, j_r} / (2\sigma^2))$. -/
noncomputable def sampledAffinityMatrix (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (σ : ℝ) :
    Matrix F (Fin k) ℝ :=
  Matrix.of fun i (r : Fin k) ↦ Real.exp (-D i (j r) / (2 * σ ^ 2))

/-- Definitional equation for `sampledAffinityMatrix`. -/
theorem sampledAffinityMatrix_def (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (σ : ℝ) :
    sampledAffinityMatrix D j k σ =
      Matrix.of fun i (r : Fin k) ↦ Real.exp (-D i (j r) / (2 * σ ^ 2)) := by
  rfl

/-- Entrywise evaluation of `sampledAffinityMatrix`. -/
@[simp, grind =]
theorem sampledAffinityMatrix_apply (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (σ : ℝ) (i : F)
    (r : Fin k) : sampledAffinityMatrix D j k σ i r = Real.exp (-D i (j r) / (2 * σ ^ 2)) := by
  rfl

/-- Every entry of `sampledAffinityMatrix` is strictly positive. -/
theorem sampledAffinityMatrix_pos (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (σ : ℝ) (i : F)
    (r : Fin k) : 0 < sampledAffinityMatrix D j k σ i r := by
  rw [sampledAffinityMatrix_apply]
  exact Real.exp_pos _

/-- Every entry of `sampledAffinityMatrix` is at most `1` when distances are nonnegative. -/
theorem sampledAffinityMatrix_le_one {D : Matrix F F ℝ} (hnonneg : ∀ i m, 0 ≤ D i m) (j : ℕ → F)
    (k : ℕ) (σ : ℝ) (i : F) (r : Fin k) : sampledAffinityMatrix D j k σ i r ≤ 1 := by
  rw [sampledAffinityMatrix_apply]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnonneg i (j r))) (by positivity))

/-- Sampled Gaussian affinity matrix $W^k$ evaluated at the empirical scale $\sigma_k$. -/
noncomputable def fssAffinityMatrix [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) :
    Matrix F (Fin k) ℝ :=
  sampledAffinityMatrix D j k (sampledSigma D j k)

/-- Definitional equation for `fssAffinityMatrix`. -/
theorem fssAffinityMatrix_def [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) :
    fssAffinityMatrix D j k = sampledAffinityMatrix D j k (sampledSigma D j k) := by
  rfl

/-- Entrywise evaluation of `fssAffinityMatrix`. -/
@[simp, grind =]
theorem fssAffinityMatrix_apply [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (i : F)
    (r : Fin k) :
    fssAffinityMatrix D j k i r = Real.exp (-D i (j r) / (2 * sampledSigma D j k ^ 2)) := by
  rfl

/-- Every entry of `fssAffinityMatrix` is strictly positive. -/
theorem fssAffinityMatrix_pos [Fintype F] (D : Matrix F F ℝ) (j : ℕ → F) (k : ℕ) (i : F)
    (r : Fin k) : 0 < fssAffinityMatrix D j k i r :=
  sampledAffinityMatrix_pos D j k (sampledSigma D j k) i r

/-- Every entry of `fssAffinityMatrix` is at most `1` when distances are nonnegative. -/
theorem fssAffinityMatrix_le_one [Fintype F] {D : Matrix F F ℝ} (hnonneg : ∀ i m, 0 ≤ D i m)
    (j : ℕ → F) (k : ℕ) (i : F) (r : Fin k) : fssAffinityMatrix D j k i r ≤ 1 :=
  sampledAffinityMatrix_le_one hnonneg j k (sampledSigma D j k) i r

/-- Minimum distance from face `i` to the first `l` landmarks ($l \ge 1$). -/
def minLandmarkDist (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] (i : F) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun r : Fin l ↦ D i (j r)

/-- Definitional equation for `minLandmarkDist`. -/
theorem minLandmarkDist_def (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] :
    minLandmarkDist D j l =
      fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun r : Fin l ↦ D i (j r) := by
  rfl

/-- Pointwise evaluation of `minLandmarkDist`. -/
@[simp, grind =]
theorem minLandmarkDist_apply (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] (i : F) :
    minLandmarkDist D j l i =
      Finset.univ.inf' Finset.univ_nonempty fun r : Fin l ↦ D i (j r) := by
  rfl

/-- Farthest-point max-min radius $\beta_l = \max_{i \in F} \min_{r < l} D_{i, j_r}$. -/
def fpBeta [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : F ↦ minLandmarkDist D j l i

/-- Definitional equation for `fpBeta`. -/
theorem fpBeta_def [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) :
    (fun (l : ℕ) [NeZero l] ↦ fpBeta D j l) =
      fun l [NeZero l] ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : F ↦ minLandmarkDist D j l i := by
  rfl

/-- Evaluation of `fpBeta`. -/
@[simp, grind =]
theorem fpBeta_apply [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] :
    fpBeta D j l = Finset.univ.sup' Finset.univ_nonempty fun i : F ↦ minLandmarkDist D j l i := by
  rfl

end SamplingDefs

section BetaProperties

variable {F : Type*}

/-- The nearest-landmark distance from `i` to the first `l` landmarks is bounded above by the
distance from `i` to any landmark `j r` with `r : Fin l`. -/
theorem minLandmarkDist_le (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l] (i : F)
    (r : Fin l) : minLandmarkDist D j l i ≤ D i (j r) := by
  rw [minLandmarkDist_apply]
  exact Finset.inf'_le (fun r' : Fin l ↦ D i (j r')) (Finset.mem_univ r)

/-- For every face `i`, there is a landmark `r : Fin l` attaining `minLandmarkDist D j l i`. -/
theorem exists_landmark_dist_le_minLandmarkDist (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ) [NeZero l]
    (i : F) : ∃ r : Fin l, D i (j r) = minLandmarkDist D j l i := by
  rw [minLandmarkDist_apply]
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r' : Fin l ↦ D i (j r'))
  exact ⟨r, hr.symm⟩

/-- Every face's nearest-landmark distance is bounded above by `fpBeta D j l`. -/
theorem minLandmarkDist_le_fpBeta [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F)
    (l : ℕ) [NeZero l] (i : F) : minLandmarkDist D j l i ≤ fpBeta D j l := by
  rw [fpBeta_apply]
  exact Finset.le_sup' (fun i' : F ↦ minLandmarkDist D j l i') (Finset.mem_univ i)

/-- Every face `i` lies within distance `fpBeta D j l` of at least one of the first `l`
landmarks. -/
theorem exists_landmark_dist_le_fpBeta [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F)
    (l : ℕ) [NeZero l] (i : F) : ∃ r : Fin l, D i (j r) ≤ fpBeta D j l := by
  obtain ⟨r, hr⟩ := exists_landmark_dist_le_minLandmarkDist D j l i
  exact ⟨r, hr ▸ minLandmarkDist_le_fpBeta D j l i⟩

/-- Nonnegativity of `fpBeta` whenever all distances in `D` are nonnegative. -/
theorem fpBeta_nonneg [Fintype F] [Nonempty F] {D : Matrix F F ℝ} (hnonneg : ∀ i m, 0 ≤ D i m)
    (j : ℕ → F) (l : ℕ) [NeZero l] : 0 ≤ fpBeta D j l := by
  obtain ⟨i₀⟩ := ‹Nonempty F›
  have hmin : 0 ≤ minLandmarkDist D j l i₀ := by
    rw [minLandmarkDist_apply]
    exact Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ hnonneg i₀ (j r)
  exact le_trans hmin (minLandmarkDist_le_fpBeta D j l i₀)

/-- Antitonicity (monotonic decrease) of `fpBeta D j l` as the sample size `l` increases. -/
theorem fpBeta_anti [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) {l₁ l₂ : ℕ}
    [NeZero l₁] [NeZero l₂] (h : l₁ ≤ l₂) : fpBeta D j l₂ ≤ fpBeta D j l₁ := by
  rw [fpBeta_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  have hmin : minLandmarkDist D j l₂ i ≤ minLandmarkDist D j l₁ i := by
    rw [minLandmarkDist_apply D j l₁ i]
    refine Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_
    simpa only [Fin.val_castLE] using minLandmarkDist_le D j l₂ i (Fin.castLE h r)
  exact le_trans hmin (minLandmarkDist_le_fpBeta D j l₁ i)

/-- On any finite face set with at least two faces and strictly positive off-diagonal distances,
the initial max-min radius $\beta_1$ is strictly positive. -/
theorem fpBeta_one_pos [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hpos : ∀ i m, i ≠ m → 0 < D i m) (hcard : 1 < Fintype.card F) (j : ℕ → F) :
    0 < fpBeta D j 1 := by
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨i, hi⟩ := exists_ne (j 0)
  have hmin : D i (j 0) ≤ minLandmarkDist D j 1 i := by
    rw [minLandmarkDist_apply]
    refine Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_
    rw [Fin.eq_zero r]
    rfl
  exact lt_of_lt_of_le (hpos i (j 0) hi) (le_trans hmin (minLandmarkDist_le_fpBeta D j 1 i))

/-- Conditional-probability ratio range: for every $l \ge 1$, the quantity $1 - \beta_l / \beta_1$
lies in $[0, 1]$ whenever all distances are nonnegative and $\beta_1 > 0$. -/
theorem one_sub_fpBeta_div_mem_Icc [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hnonneg : ∀ i m, 0 ≤ D i m) (j : ℕ → F) (hβ1 : 0 < fpBeta D j 1) (l : ℕ) [NeZero l] :
    0 ≤ 1 - fpBeta D j l / fpBeta D j 1 ∧ 1 - fpBeta D j l / fpBeta D j 1 ≤ 1 := by
  have h1l : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hanti : fpBeta D j l ≤ fpBeta D j 1 := fpBeta_anti D j h1l
  have hnonneg_l : 0 ≤ fpBeta D j l := fpBeta_nonneg hnonneg j l
  constructor
  · exact sub_nonneg.mpr ((div_le_one hβ1).mpr hanti)
  · linarith [div_nonneg hnonneg_l hβ1.le]

end BetaProperties

section GreedyFPSample

variable {F : Type*}

/-- Predicate asserting that `j : ℕ → F` is a greedy farthest-point sample sequence: for every
$l \ge 1$, the next landmark `j l` maximizes `minLandmarkDist D j l` over all faces. -/
def IsFPSample [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) : Prop :=
  ∀ l : ℕ, [NeZero l] → minLandmarkDist D j l (j l) = fpBeta D j l

/-- Definitional equation for `IsFPSample`. -/
theorem isFPSample_def [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) :
    IsFPSample D j = (∀ l : ℕ, [NeZero l] → minLandmarkDist D j l (j l) = fpBeta D j l) := by
  rfl

/-- Characterization of `IsFPSample`. -/
@[simp, grind =]
theorem isFPSample_iff [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F) :
    IsFPSample D j ↔ ∀ l : ℕ, [NeZero l] → minLandmarkDist D j l (j l) = fpBeta D j l := by
  rfl

/-- Concrete greedy farthest-point sample starting at `j₀` and inductively selecting at each
step `l + 1` a face maximizing `minLandmarkDist` to the already chosen landmarks. -/
noncomputable def greedyFPSample [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₀ : F) : ℕ → F
  | 0 => j₀
  | l + 1 =>
    let m : F → ℝ := fun i ↦
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin (l + 1) ↦ D i (greedyFPSample D j₀ r))
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty m).choose

/-- At step `0`, `greedyFPSample D j₀ 0` equals the initial face `j₀`. -/
@[simp, grind =]
theorem greedyFPSample_zero [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₀ : F) :
    greedyFPSample D j₀ 0 = j₀ := by
  rw [greedyFPSample]

/-- Every concrete `greedyFPSample D j₀` satisfies `IsFPSample D`. -/
theorem isFPSample_greedyFPSample [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j₀ : F) :
    IsFPSample D (greedyFPSample D j₀) := by
  rw [isFPSample_iff]
  intro l hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.out
  let g : F → ℝ := fun i ↦
    Finset.univ.inf' Finset.univ_nonempty (fun r : Fin (m + 1) ↦ D i (greedyFPSample D j₀ r))
  have hspec := (Finset.exists_mem_eq_sup' Finset.univ_nonempty g).choose_spec.2
  have hstep : greedyFPSample D j₀ (m + 1) =
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty g).choose := by
    conv_lhs => rw [greedyFPSample]
  rw [minLandmarkDist_apply, fpBeta_apply]
  change g (greedyFPSample D j₀ (m + 1)) = Finset.univ.sup' Finset.univ_nonempty g
  rw [hstep]
  exact hspec.symm

/-- `minLandmarkDist D j l i` coincides with `Optimization.pointSetDist` from `i` to the image
of the first `l` landmarks ($l \ge 1$). -/
theorem minLandmarkDist_eq_pointSetDist [DecidableEq F] (D : Matrix F F ℝ) (j : ℕ → F) (l : ℕ)
    [NeZero l] (i : F) :
    minLandmarkDist D j l i =
      Optimization.pointSetDist (fun a b ↦ D a b) i (Finset.univ.image fun r : Fin l ↦ j r) := by
  have hC : (Finset.univ.image fun r : Fin l ↦ j r).Nonempty := Finset.univ_nonempty.image _
  rw [minLandmarkDist_apply, Optimization.pointSetDist_of_nonempty (fun a b ↦ D a b) i hC,
    Finset.inf'_image]
  rfl

/-- `fpBeta D j l` coincides with `Optimization.coveringRadius` of the first `l` landmarks over
`Finset.univ` ($l \ge 1$). -/
theorem fpBeta_eq_coveringRadius [Fintype F] [Nonempty F] [DecidableEq F] (D : Matrix F F ℝ)
    (j : ℕ → F) (l : ℕ) [NeZero l] :
    fpBeta D j l =
      Optimization.coveringRadius (fun a b ↦ D a b) Finset.univ
        (Finset.univ.image fun r : Fin l ↦ j r) := by
  rw [fpBeta_apply, Optimization.coveringRadius_of_nonempty (fun a b ↦ D a b) Finset.univ_nonempty]
  simp only [minLandmarkDist_eq_pointSetDist]

private theorem farthestPointCenters_succ_eq_image [Fintype F] [Nonempty F] [DecidableEq F]
    (D : Matrix F F ℝ) (j₀ : F) (m : ℕ) :
    Optimization.farthestPointCenters (fun a b ↦ D a b) id Finset.univ_nonempty j₀ (m + 1) =
      Finset.univ.image
        (fun r : Fin (m + 1) ↦
          Optimization.farthestPointSeq (fun a b ↦ D a b) id Finset.univ_nonempty j₀ r) := by
  induction m with
  | zero =>
    rw [Optimization.farthestPointCenters_one]
    ext x
    simp [Optimization.farthestPointSeq_zero]
  | succ m ih =>
    rw [Optimization.farthestPointCenters_succ_succ, ih]
    ext x
    simp only [Finset.mem_insert, id_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨Fin.last (m + 1), rfl⟩
      · exact ⟨r.castSucc, rfl⟩
    · rintro ⟨r, rfl⟩
      cases r using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast i => exact Or.inr ⟨i, rfl⟩

/-- The canonical greedy farthest-point sequence `Optimization.farthestPointSeq` satisfies
`IsFPSample D`. -/
theorem isFPSample_farthestPointSeq [Fintype F] [Nonempty F] (D : Matrix F F ℝ)
    (j₀ : F) :
    IsFPSample D
      (Optimization.farthestPointSeq (fun a b ↦ D a b) id Finset.univ_nonempty j₀) := by
  classical
  rw [isFPSample_iff]
  intro l hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.out
  rw [minLandmarkDist_eq_pointSetDist, fpBeta_eq_coveringRadius,
    ← farthestPointCenters_succ_eq_image D j₀ m, Optimization.farthestPointSeq_succ]
  exact Optimization.pointSetDist_farthestPointStep_eq Finset.univ_nonempty _

/-- Whenever `D` vanishes on the diagonal and `0 < fpBeta D j l`, the `(l + 1)`-st landmark `j l`
of any greedy farthest-point sample differs from all preceding landmarks `j r` (`r : Fin l`). -/
theorem IsFPSample.ne_of_pos [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) {l : ℕ} [NeZero l] (hβ : 0 < fpBeta D j l)
    (r : Fin l) : j l ≠ j r := by
  intro h
  have h1 : 0 < minLandmarkDist D j l (j l) := by
    rw [(isFPSample_iff D j).mp hj l]
    exact hβ
  have h2 : minLandmarkDist D j l (j l) ≤ D (j l) (j r) := minLandmarkDist_le D j l (j l) r
  have h3 : D (j l) (j r) = 0 := by rw [h, hdiag (j r)]
  linarith

/-- Whenever `D` vanishes on the diagonal and `0 < fpBeta D j m`, the first `m + 1` landmarks
`j 0, ..., j m` of a greedy farthest-point sample are pairwise distinct. -/
theorem IsFPSample.injOn_Iic_of_pos [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) {m : ℕ} [NeZero m] (hβ : 0 < fpBeta D j m) :
    Set.InjOn j (Set.Iic m) := by
  intro a ha b hb heq
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hb_ne : NeZero b := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) hab)⟩
    have hβb : 0 < fpBeta D j b := lt_of_lt_of_le hβ (fpBeta_anti D j hb)
    exact absurd heq.symm (hj.ne_of_pos hdiag hβb ⟨a, hab⟩)
  · rfl
  · have ha_ne : NeZero a := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le b) hba)⟩
    have hβa : 0 < fpBeta D j a := lt_of_lt_of_le hβ (fpBeta_anti D j ha)
    exact absurd heq (hj.ne_of_pos hdiag hβa ⟨b, hba⟩)

/-- For any greedy farthest-point sample on a finite nonempty face set of cardinality `n`, the
max-min radius `fpBeta D j n` vanishes whenever `D` is nonnegative with zero diagonal. -/
theorem IsFPSample.fpBeta_card_eq_zero [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hnonneg : ∀ i m, 0 ≤ D i m) :
    fpBeta D j (Fintype.card F) = 0 := by
  have h0 : 0 ≤ fpBeta D j (Fintype.card F) := fpBeta_nonneg hnonneg j (Fintype.card F)
  refine le_antisymm ?_ h0
  by_contra hlt
  push Not at hlt
  have hinjOn : Set.InjOn j (Set.Iic (Fintype.card F)) := hj.injOn_Iic_of_pos hdiag hlt
  have hinj : Function.Injective (fun r : Fin (Fintype.card F + 1) ↦ j r) := by
    intro r₁ r₂ hr
    exact Fin.ext (hinjOn (Nat.lt_succ_iff.mp r₁.isLt) (Nat.lt_succ_iff.mp r₂.isLt) hr)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard
  omega

/-- For a distance matrix `D` with zero diagonal and strictly positive off-diagonal entries,
`fpBeta D j l = 0` holds if and only if the first `l` landmarks of `j` cover every face in `F`. -/
theorem fpBeta_eq_zero_iff [Fintype F] [Nonempty F] {D : Matrix F F ℝ} (hdiag : ∀ i, D i i = 0)
    (hpos : ∀ i m, i ≠ m → 0 < D i m) (j : ℕ → F) (l : ℕ) [NeZero l] :
    fpBeta D j l = 0 ↔ ∀ i : F, ∃ r : Fin l, j r = i := by
  have hnonneg : ∀ i m, 0 ≤ D i m := fun i m ↦ by
    by_cases h : i = m
    · rw [h, hdiag m]
    · exact (hpos i m h).le
  constructor
  · intro hβ i
    obtain ⟨r, hr⟩ := exists_landmark_dist_le_fpBeta D j l i
    rw [hβ] at hr
    by_contra hne
    push Not at hne
    exact absurd (hpos i (j r) (fun h ↦ hne r h.symm)) (not_lt.mpr hr)
  · intro hcov
    refine le_antisymm ?_ (fpBeta_nonneg hnonneg j l)
    rw [fpBeta_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨r, hr⟩ := hcov i
    have hle : minLandmarkDist D j l i ≤ D i (j r) := minLandmarkDist_le D j l i r
    rwa [hr, hdiag i] at hle

/-- On a finite metric space of faces, the first `|F|` landmarks of any greedy farthest-point
sample form a bijection `Fin (Fintype.card F) → F`. -/
theorem IsFPSample.bijective_at_card [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m) :
    Function.Bijective (fun r : Fin (Fintype.card F) ↦ j r) := by
  have hnonneg : ∀ i m, 0 ≤ D i m := fun i m ↦ by
    by_cases h : i = m
    · rw [h, hdiag m]
    · exact (hpos i m h).le
  have hsurj : Function.Surjective (fun r : Fin (Fintype.card F) ↦ j r) :=
    (fpBeta_eq_zero_iff hdiag hpos j (Fintype.card F)).mp
      (hj.fpBeta_card_eq_zero hdiag hnonneg)
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, Fintype.card_fin _⟩

/-- Whenever a finite face set has at least two faces with strictly positive off-diagonal
distances, $\beta_1 > 0$ and any relative tolerance $\varepsilon > 0$ is satisfied at some sample
size $2 \le l \le |F|$. -/
theorem exists_fpBeta_ratio_lt [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m)
    (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ Fintype.card F ∧
      ∃ _ : NeZero l, fpBeta D j l / fpBeta D j 1 < ε := by
  have hnonneg : ∀ i m, 0 ≤ D i m := fun i m ↦ by
    by_cases h : i = m
    · rw [h, hdiag m]
    · exact (hpos i m h).le
  have hβ1 : 0 < fpBeta D j 1 := fpBeta_one_pos hpos (by omega) j
  refine ⟨Fintype.card F, hcard, le_rfl, ⟨Fintype.card_ne_zero⟩, ?_⟩
  rw [hj.fpBeta_card_eq_zero hdiag hnonneg, zero_div]
  exact hε

/-- The minimal sample size $k \in \{2, \dots, |F|\}$ satisfying $\beta_k / \beta_1 < \varepsilon$
for a greedy farthest-point sample. -/
noncomputable def selectSampleSize [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m)
    (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (exists_fpBeta_ratio_lt hj hdiag hpos hcard hε)

/-- Bounds $2 \le k \le |F|$ for the stopping-rule sample size `selectSampleSize`. -/
theorem selectSampleSize_bounds [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m)
    (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε) :
    2 ≤ selectSampleSize hj hdiag hpos hcard hε ∧
      selectSampleSize hj hdiag hpos hcard hε ≤ Fintype.card F := by
  classical
  have hspec := Nat.find_spec (exists_fpBeta_ratio_lt hj hdiag hpos hcard hε)
  exact ⟨hspec.1, hspec.2.1⟩

/-- The stopping-rule sample size `selectSampleSize` is nonzero. -/
theorem selectSampleSize_neZero [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m)
    (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε) :
    NeZero (selectSampleSize hj hdiag hpos hcard hε) :=
  ⟨by have := (selectSampleSize_bounds hj hdiag hpos hcard hε).1; omega⟩

/-- The stopping-rule sample size `selectSampleSize` satisfies
$\beta_k / \beta_1 < \varepsilon$. -/
theorem fpBeta_selectSampleSize_div_lt [Fintype F] [Nonempty F] {D : Matrix F F ℝ} {j : ℕ → F}
    (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0) (hpos : ∀ i m, i ≠ m → 0 < D i m)
    (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε)
    [NeZero (selectSampleSize hj hdiag hpos hcard hε)] :
    fpBeta D j (selectSampleSize hj hdiag hpos hcard hε) / fpBeta D j 1 < ε := by
  classical
  obtain ⟨_, _, hl, hlt⟩ := Nat.find_spec (exists_fpBeta_ratio_lt hj hdiag hpos hcard hε)
  convert hlt using 2
  · rfl

/-- Minimality of `selectSampleSize`: every $2 \le l < k$ satisfies
$\varepsilon \le \beta_l / \beta_1$. -/
theorem le_fpBeta_div_of_lt_selectSampleSize [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    {j : ℕ → F} (hj : IsFPSample D j) (hdiag : ∀ i, D i i = 0)
    (hpos : ∀ i m, i ≠ m → 0 < D i m) (hcard : 2 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε)
    {l : ℕ} [NeZero l] (hl2 : 2 ≤ l) (hlt : l < selectSampleSize hj hdiag hpos hcard hε) :
    ε ≤ fpBeta D j l / fpBeta D j 1 := by
  classical
  have hmin := Nat.find_min (exists_fpBeta_ratio_lt hj hdiag hpos hcard hε) hlt
  have hle : l ≤ Fintype.card F :=
    le_trans hlt.le (selectSampleSize_bounds hj hdiag hpos hcard hε).2
  by_contra hlt'
  push Not at hlt'
  exact hmin ⟨hl2, hle, ⟨‹NeZero l›, hlt'⟩⟩

end GreedyFPSample

section CoherencePolarization

variable {F : Type*}

/-- Exponential Lipschitz bound on $[0, \infty)$: for $a, b \ge 0$, $t > 0$, and $|a - b| \le c$,
one has $|\exp(-a / t) - \exp(-b / t)| \le 1 - \exp(-c / t)$. -/
private theorem abs_exp_neg_sub_exp_neg_le {a b c : ℝ} (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤
    b) (ht : 0 < t)
    (hab : |a - b| ≤ c) :
    |Real.exp (-a / t) - Real.exp (-b / t)| ≤ 1 - Real.exp (-c / t) := by
  have hbound : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y - x ≤ c →
      Real.exp (-x / t) - Real.exp (-y / t) ≤ 1 - Real.exp (-c / t) := by
    intro x y hx hxy hyx
    have h1 : Real.exp (-x / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht.le)
    have h2 : Real.exp (-c / t) ≤ Real.exp (-(y - x) / t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hyx) ht.le)
    have h3 : 0 ≤ 1 - Real.exp (-(y - x) / t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hxy)) ht.le))
    have hid : Real.exp (-x / t) - Real.exp (-y / t) =
        Real.exp (-x / t) * (1 - Real.exp (-(y - x) / t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hid]
    calc Real.exp (-x / t) * (1 - Real.exp (-(y - x) / t))
        ≤ 1 * (1 - Real.exp (-(y - x) / t)) := mul_le_mul_of_nonneg_right h1 h3
      _ = 1 - Real.exp (-(y - x) / t) := one_mul _
      _ ≤ 1 - Real.exp (-c / t) := sub_le_sub_left h2 1
  rcases le_total a b with hab_le | hba_le
  · have hpos : 0 ≤ Real.exp (-a / t) - Real.exp (-b / t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab_le) ht.le))
    rw [abs_of_nonneg hpos]
    exact hbound a b ha hab_le (by linarith [le_abs_self (b - a), abs_sub_comm a b])
  · have hneg : Real.exp (-a / t) - Real.exp (-b / t) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hba_le) ht.le))
    rw [abs_of_nonpos hneg, neg_sub]
    exact hbound b a hb hba_le (by linarith [le_abs_self (a - b)])

/-- Triangle-inequality distance stability: for any symmetric matrix satisfying the triangle
inequality, `|D i r - D l r| ≤ D i l`. -/
theorem abs_dist_sub_le {D : Matrix F F ℝ} (hsymm : D.IsSymm)
    (htri : ∀ a b c, D a c ≤ D a b + D b c) (i l r : F) :
    |D i r - D l r| ≤ D i l := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [htri i l r]
  · have hsym : D l i = D i l := hsymm.apply i l
    linarith [htri l i r]

/-- Entrywise row difference of the sampled distance matrix $X$ is bounded by $D_{i, l}$ for any
landmark sequence `j`. -/
theorem abs_sampledDistMatrix_sub_le {D : Matrix F F ℝ} (hsymm : D.IsSymm)
    (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) (i l : F) (r : Fin k) :
    |sampledDistMatrix D j k i r - sampledDistMatrix D j k l r| ≤ D i l :=
  abs_dist_sub_le hsymm htri i l (j r)

/-- Entrywise row difference of the sampled Gaussian affinity matrix $W^k$ is bounded above by
$1 - \exp(-D_{i, l} / (2\sigma^2))$. -/
theorem abs_sampledAffinityMatrix_sub_le {D : Matrix F F ℝ} (hsymm : D.IsSymm)
    (htri : ∀ a b c, D a c ≤ D a b + D b c) (hnonneg : ∀ a b, 0 ≤ D a b) (j : ℕ → F) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (i l : F) (r : Fin k) :
    |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| ≤
      1 - Real.exp (-D i l / (2 * σ ^ 2)) :=
  abs_exp_neg_sub_exp_neg_le (2 * σ ^ 2) (hnonneg i (j r)) (hnonneg l (j r)) (by positivity)
    (abs_dist_sub_le hsymm htri i l (j r))

/-- Linearized entrywise Lipschitz bound for the sampled Gaussian affinity matrix: row entries
differ by at most $D_{i, l} / (2\sigma^2)$. -/
theorem abs_sampledAffinityMatrix_sub_le_linear {D : Matrix F F ℝ} (hsymm : D.IsSymm)
    (htri : ∀ a b c, D a c ≤ D a b + D b c) (hnonneg : ∀ a b, 0 ≤ D a b) (j : ℕ → F) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (i l : F) (r : Fin k) :
    |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| ≤
      D i l / (2 * σ ^ 2) := by
  have hexp := Real.add_one_le_exp (-D i l / (2 * σ ^ 2))
  have h1 : 1 - Real.exp (-D i l / (2 * σ ^ 2)) ≤ D i l / (2 * σ ^ 2) := by
    have hneg : -D i l / (2 * σ ^ 2) = -(D i l / (2 * σ ^ 2)) := neg_div _ _
    linarith
  exact le_trans (abs_sampledAffinityMatrix_sub_le hsymm htri hnonneg j k hσ i l r) h1

/-- Euclidean ($\ell_2$) row distance in $W^k$ between faces `i` and `l` is bounded above by
$\sqrt{k}\,(1 - \exp(-D_{i, l} / (2\sigma^2)))$. -/
theorem norm_sampledAffinityMatrix_row_sub_le {D : Matrix F F ℝ} (hsymm : D.IsSymm)
    (htri : ∀ a b c, D a c ≤ D a b + D b c) (hnonneg : ∀ a b, 0 ≤ D a b) (j : ℕ → F) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (i l : F) :
    ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
        WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖ ≤
      Real.sqrt k * (1 - Real.exp (-D i l / (2 * σ ^ 2))) := by
  have hC : 0 ≤ 1 - Real.exp (-D i l / (2 * σ ^ 2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnonneg i l)) (by positivity)))
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ r : Fin k,
        ‖(WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
            WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)) r‖ ^ 2 ≤
      (k : ℝ) * (1 - Real.exp (-D i l / (2 * σ ^ 2))) ^ 2 := by
    calc ∑ r : Fin k,
          ‖(WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
              WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)) r‖ ^ 2
        = ∑ r : Fin k,
            |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ∑ _r : Fin k, (1 - Real.exp (-D i l / (2 * σ ^ 2))) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (abs_nonneg _)
              (abs_sampledAffinityMatrix_sub_le hsymm htri hnonneg j k hσ i l r) 2
      _ = (k : ℝ) * (1 - Real.exp (-D i l / (2 * σ ^ 2))) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc √(∑ r : Fin k,
          ‖(WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
              WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)) r‖ ^ 2)
      ≤ √((k : ℝ) * (1 - Real.exp (-D i l / (2 * σ ^ 2))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt k * (1 - Real.exp (-D i l / (2 * σ ^ 2))) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hC]

/-- For any nonempty sample of size `k` ($k \ge 1$) and any pair of faces `i, l`, there exists a
landmark `r : Fin k` within distance `fpBeta D j k` of `i`, witnessing the lower bound
$D_{l, i} - 2 \beta_k \le |X_{l, r} - X_{i, r}|$. -/
theorem exists_sampledDistMatrix_sub_ge [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) [NeZero k]
    (i l : F) :
    ∃ r : Fin k,
      D i (j r) ≤ fpBeta D j k ∧
      D l i ≤ D l (j r) + fpBeta D j k ∧
      D l i - 2 * fpBeta D j k ≤
        |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r| := by
  obtain ⟨r, hr⟩ := exists_landmark_dist_le_fpBeta D j k i
  have hsym : D (j r) i = D i (j r) := hsymm.apply i (j r)
  have htri_li : D l i ≤ D l (j r) + fpBeta D j k := by linarith [htri l (j r) i]
  have hdiff : D l i - 2 * fpBeta D j k ≤
      |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r| :=
    le_trans (by linarith) (le_abs_self (D l (j r) - D i (j r)))
  exact ⟨r, hr, htri_li, hdiff⟩

/-- The $\ell_\infty$ distance between rows `l` and `i` of the sampled distance matrix $X$ is at
least $D_{l, i} - 2 \beta_k$. -/
theorem sub_two_mul_fpBeta_le_sup_abs_sampledDist [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) [NeZero k]
    (i l : F) :
    D l i - 2 * fpBeta D j k ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun r : Fin k ↦ |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r| := by
  obtain ⟨r, _, _, hr⟩ := exists_sampledDistMatrix_sub_ge hsymm htri j k i l
  exact le_trans hr (Finset.le_sup'
    (fun r' : Fin k ↦ |sampledDistMatrix D j k l r' - sampledDistMatrix D j k i r'|)
    (Finset.mem_univ r))

/-- Whenever `fpBeta D j k < ε / 2`, the $\ell_\infty$ distance between rows `l` and `i` of $X$
exceeds $D_{l, i} - \varepsilon$. -/
theorem sub_lt_sup_abs_sampledDist_of_fpBeta_lt [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) [NeZero k]
    (i l : F) {ε : ℝ} (hβ : fpBeta D j k < ε / 2) :
    D l i - ε <
      Finset.univ.sup' Finset.univ_nonempty
        fun r : Fin k ↦ |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r| := by
  linarith [sub_two_mul_fpBeta_le_sup_abs_sampledDist hsymm htri j k i l]

/-- Entrywise lower bound on the affinity-row difference at the landmark nearest to `i`: for any
$k \ge 1$ and any $\sigma \in \mathbb{R}$, some column `r : Fin k` separates rows `i` and `l` of
$W^k$ by at least $\exp(-\beta_k / (2\sigma^2)) - \exp(-(D_{l, i} - \beta_k) / (2\sigma^2))$. -/
theorem exists_abs_sampledAffinityMatrix_sub_ge [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) [NeZero k]
    (σ : ℝ) (i l : F) :
    ∃ r : Fin k,
      Real.exp (-fpBeta D j k / (2 * σ ^ 2)) -
          Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) ≤
        |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| := by
  obtain ⟨r, hir, hlir, _⟩ := exists_sampledDistMatrix_sub_ge hsymm htri j k i l
  have hden : 0 ≤ 2 * σ ^ 2 := by positivity
  have h1 : Real.exp (-fpBeta D j k / (2 * σ ^ 2)) ≤ sampledAffinityMatrix D j k σ i r := by
    rw [sampledAffinityMatrix_apply]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hir) hden)
  have h2 : sampledAffinityMatrix D j k σ l r ≤
      Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) := by
    rw [sampledAffinityMatrix_apply]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by linarith)) hden)
  exact ⟨r, le_trans (sub_le_sub h1 h2) (le_abs_self _)⟩

/-- Euclidean ($\ell_2$) lower bound on the row difference in $W^k$ between faces `i` and `l`. -/
theorem le_norm_sampledAffinityMatrix_row_sub [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c) (j : ℕ → F) (k : ℕ) [NeZero k]
    (σ : ℝ) (i l : F) :
    Real.exp (-fpBeta D j k / (2 * σ ^ 2)) -
        Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) ≤
      ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
          WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖ := by
  obtain ⟨r, hr⟩ := exists_abs_sampledAffinityMatrix_sub_ge hsymm htri j k σ i l
  have hcoord : |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| ≤
      ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
          WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖ := by
    have h := PiLp.norm_apply_le
      (WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
        WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)) r
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using h
  exact le_trans hr hcoord

/-- Strict positivity of the affinity-row separation lower bound whenever
$2\beta_k < D_{l, i}$ and $\sigma \ne 0$. -/
theorem sub_exp_pos_of_two_mul_fpBeta_lt [Fintype F] [Nonempty F] (D : Matrix F F ℝ) (j : ℕ → F)
    (k : ℕ) [NeZero k] {σ : ℝ} (hσ : σ ≠ 0) {i l : F} (hfar : 2 * fpBeta D j k < D l i) :
    0 < Real.exp (-fpBeta D j k / (2 * σ ^ 2)) -
      Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by positivity)))

private theorem one_sub_exp_neg_div_anti {d σ₁ σ₂ : ℝ} (hd : 0 ≤ d) (hσ₁ : 0 < σ₁)
    (hσ : σ₁ ≤ σ₂) :
    1 - Real.exp (-d / (2 * σ₂ ^ 2)) ≤ 1 - Real.exp (-d / (2 * σ₁ ^ 2)) := by
  have hsq : 2 * σ₁ ^ 2 ≤ 2 * σ₂ ^ 2 := by nlinarith
  have hdiv : d / (2 * σ₂ ^ 2) ≤ d / (2 * σ₁ ^ 2) :=
    div_le_div_of_nonneg_left hd (by positivity) hsq
  have hneg : -d / (2 * σ₁ ^ 2) ≤ -d / (2 * σ₂ ^ 2) := by
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  exact sub_le_sub_left (Real.exp_le_exp.mpr hneg) 1

/-- Unified coherence and polarization theorem (fixed scale $\sigma > 0$): for any symmetric
metric `D` and greedy farthest-point sample `j`, (1) close faces produce entrywise and Euclidean
close rows in $W^k$ for every $k$, (2) far-away faces are separated in $W^k$ whenever
$2\beta_k < D_{l, i}$, and (3) for every $\varepsilon > 0$ there exists a threshold
$k^* < |F|$ such that for all $k > k^*$, every pair of faces satisfies both the $X$-row
separation $> D_{l, i} - \varepsilon$ and the full-metric $W^k$-row lower bound
$1 - \exp(-D_{l, i} / (2\sigma^2))$. -/
theorem fss_coherence_polarization [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hdiag : ∀ a, D a a = 0) (hpos : ∀ a b, a ≠ b → 0 < D a b)
    {j : ℕ → F} (hj : IsFPSample D j) {σ : ℝ} (hσ : 0 < σ) :
    (∀ (k : ℕ) (i l : F),
      (∀ r : Fin k,
        |sampledAffinityMatrix D j k σ i r - sampledAffinityMatrix D j k σ l r| ≤
          1 - Real.exp (-D i l / (2 * σ ^ 2))) ∧
      ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
          WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖ ≤
        Real.sqrt k * (1 - Real.exp (-D i l / (2 * σ ^ 2)))) ∧
    (∀ (k : ℕ) [NeZero k] (i l : F), 2 * fpBeta D j k < D l i →
      0 < Real.exp (-fpBeta D j k / (2 * σ ^ 2)) -
          Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) ∧
      Real.exp (-fpBeta D j k / (2 * σ ^ 2)) -
          Real.exp (-(D l i - fpBeta D j k) / (2 * σ ^ 2)) ≤
        ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
            WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ kStar : ℕ, kStar < Fintype.card F ∧ ∀ (k : ℕ), kStar < k →
      ∃ _ : NeZero k, ∀ i l : F,
        D l i - ε <
          Finset.univ.sup' Finset.univ_nonempty
            (fun r : Fin k ↦ |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r|) ∧
        1 - Real.exp (-D l i / (2 * σ ^ 2)) ≤
          ‖WithLp.toLp 2 (sampledAffinityMatrix D j k σ i) -
              WithLp.toLp 2 (sampledAffinityMatrix D j k σ l)‖) := by
  have hnonneg : ∀ a b, 0 ≤ D a b := fun a b ↦ by
    by_cases h : a = b
    · rw [h, hdiag b]
    · exact (hpos a b h).le
  refine ⟨?_, ?_, ?_⟩
  · intro k i l
    exact ⟨fun r ↦ abs_sampledAffinityMatrix_sub_le hsymm htri hnonneg j k hσ i l r,
      norm_sampledAffinityMatrix_row_sub_le hsymm htri hnonneg j k hσ i l⟩
  · intro k _ i l hfar
    exact ⟨sub_exp_pos_of_two_mul_fpBeta_lt D j k hσ.ne' hfar,
      le_norm_sampledAffinityMatrix_row_sub hsymm htri j k σ i l⟩
  · intro ε hε
    have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
    refine ⟨Fintype.card F - 1, Nat.sub_lt hcard_pos Nat.zero_lt_one, fun k hk ↦ ?_⟩
    have hkn : Fintype.card F ≤ k := by omega
    have hk_ne : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le hcard_pos hkn)⟩
    have hβ0 : fpBeta D j k = 0 := by
      have hle := fpBeta_anti D j hkn
      rw [hj.fpBeta_card_eq_zero hdiag hnonneg] at hle
      exact le_antisymm hle (fpBeta_nonneg hnonneg j k)
    refine ⟨hk_ne, fun i l ↦ ⟨?_, ?_⟩⟩
    · exact sub_lt_sup_abs_sampledDist_of_fpBeta_lt hsymm htri j k i l (by linarith)
    · have hnorm := le_norm_sampledAffinityMatrix_row_sub hsymm htri j k σ i l
      rw [hβ0] at hnorm
      simpa using hnorm

/-- Unified coherence and polarization theorem directly for the empirical-scale FSS affinity
matrix `fssAffinityMatrix D j k` ($\sigma_k = \mathrm{sampledSigma}\ D\ j\ k$): there exist
$k$-independent constants $0 < \sigma_{\min} \le \sigma_{\max}$ such that close faces stay
uniformly close at scale $\sigma_{\min}$ for every $k \ge 1$, far-away faces are separated
whenever $2\beta_k < D_{l, i}$, and for every $\varepsilon > 0$ there exists $k^* < |F|$ such
that all $k > k^*$ achieve both $X$-row separation $> D_{l, i} - \varepsilon$ and uniform
$W^k$-row separation $\ge 1 - \exp(-D_{l, i} / (2\sigma_{\max}^2))$. -/
theorem fss_coherence_polarization_empirical [Fintype F] [Nonempty F] {D : Matrix F F ℝ}
    (hsymm : D.IsSymm) (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hdiag : ∀ a, D a a = 0) (hpos : ∀ a b, a ≠ b → 0 < D a b)
    (hcard : 1 < Fintype.card F) {j : ℕ → F} (hj : IsFPSample D j) :
    ∃ σMin σMax : ℝ, 0 < σMin ∧ σMin ≤ σMax ∧
      (∀ (k : ℕ) [NeZero k] (i l : F),
        (∀ r : Fin k,
          |fssAffinityMatrix D j k i r - fssAffinityMatrix D j k l r| ≤
            1 - Real.exp (-D i l / (2 * σMin ^ 2))) ∧
        ‖WithLp.toLp 2 (fssAffinityMatrix D j k i) -
            WithLp.toLp 2 (fssAffinityMatrix D j k l)‖ ≤
          Real.sqrt k * (1 - Real.exp (-D i l / (2 * σMin ^ 2)))) ∧
      (∀ (k : ℕ) [NeZero k] (i l : F), 2 * fpBeta D j k < D l i →
        0 < Real.exp (-fpBeta D j k / (2 * sampledSigma D j k ^ 2)) -
            Real.exp (-(D l i - fpBeta D j k) / (2 * sampledSigma D j k ^ 2)) ∧
        Real.exp (-fpBeta D j k / (2 * sampledSigma D j k ^ 2)) -
            Real.exp (-(D l i - fpBeta D j k) / (2 * sampledSigma D j k ^ 2)) ≤
          ‖WithLp.toLp 2 (fssAffinityMatrix D j k i) -
              WithLp.toLp 2 (fssAffinityMatrix D j k l)‖) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ kStar : ℕ, kStar < Fintype.card F ∧ ∀ (k : ℕ), kStar < k →
        ∃ _ : NeZero k, ∀ i l : F,
          D l i - ε <
            Finset.univ.sup' Finset.univ_nonempty
              (fun r : Fin k ↦ |sampledDistMatrix D j k l r - sampledDistMatrix D j k i r|) ∧
          1 - Real.exp (-D l i / (2 * σMax ^ 2)) ≤
            ‖WithLp.toLp 2 (fssAffinityMatrix D j k i) -
                WithLp.toLp 2 (fssAffinityMatrix D j k l)‖) := by
  have hnonneg : ∀ a b, 0 ≤ D a b := fun a b ↦ by
    by_cases h : a = b
    · rw [h, hdiag b]
    · exact (hpos a b h).le
  obtain ⟨σMin, σMax, hσMin_pos, hσ_le, hσ_bounds⟩ := exists_sampledSigma_bounds hdiag hpos hcard
  refine ⟨σMin, σMax, hσMin_pos, hσ_le, ?_, ?_, ?_⟩
  · intro k _ i l
    obtain ⟨hlo, _⟩ := hσ_bounds j k
    have hσk_pos : 0 < sampledSigma D j k := lt_of_lt_of_le hσMin_pos hlo
    have hmono := one_sub_exp_neg_div_anti (hnonneg i l) hσMin_pos hlo
    rw [fssAffinityMatrix_def]
    refine ⟨fun r ↦ le_trans (abs_sampledAffinityMatrix_sub_le hsymm htri hnonneg j k hσk_pos i l r)
        hmono, ?_⟩
    exact le_trans (norm_sampledAffinityMatrix_row_sub_le hsymm htri hnonneg j k hσk_pos i l)
      (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg k))
  · intro k _ i l hfar
    obtain ⟨hlo, _⟩ := hσ_bounds j k
    have hσk_pos : 0 < sampledSigma D j k := lt_of_lt_of_le hσMin_pos hlo
    rw [fssAffinityMatrix_def]
    exact ⟨sub_exp_pos_of_two_mul_fpBeta_lt D j k hσk_pos.ne' hfar,
      le_norm_sampledAffinityMatrix_row_sub hsymm htri j k (sampledSigma D j k) i l⟩
  · intro ε hε
    have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
    refine ⟨Fintype.card F - 1, Nat.sub_lt hcard_pos Nat.zero_lt_one, fun k hk ↦ ?_⟩
    have hkn : Fintype.card F ≤ k := by omega
    have hk_ne : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le hcard_pos hkn)⟩
    have hβ0 : fpBeta D j k = 0 := by
      have hle := fpBeta_anti D j hkn
      rw [hj.fpBeta_card_eq_zero hdiag hnonneg] at hle
      exact le_antisymm hle (fpBeta_nonneg hnonneg j k)
    obtain ⟨hlo, hhi⟩ := hσ_bounds j k
    have hσk_pos : 0 < sampledSigma D j k := lt_of_lt_of_le hσMin_pos hlo
    refine ⟨hk_ne, fun i l ↦ ⟨?_, ?_⟩⟩
    · exact sub_lt_sup_abs_sampledDist_of_fpBeta_lt hsymm htri j k i l (by linarith)
    · rw [fssAffinityMatrix_def]
      have hnorm := le_norm_sampledAffinityMatrix_row_sub hsymm htri j k (sampledSigma D j k) i l
      rw [hβ0] at hnorm
      have hnorm' : 1 - Real.exp (-D l i / (2 * sampledSigma D j k ^ 2)) ≤
          ‖WithLp.toLp 2 (sampledAffinityMatrix D j k (sampledSigma D j k) i) -
              WithLp.toLp 2 (sampledAffinityMatrix D j k (sampledSigma D j k) l)‖ := by
        simpa using hnorm
      exact le_trans (one_sub_exp_neg_div_anti (hnonneg l i) hσk_pos hhi) hnorm'

end CoherencePolarization

end Papers.arxiv_2012_00478
