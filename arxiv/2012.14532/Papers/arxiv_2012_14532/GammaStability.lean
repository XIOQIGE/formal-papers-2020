module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2012_14532.CurveReparam
public import Papers.arxiv_2012_14532.CurvatureSemicontinuity
public import Papers.arxiv_2012_14532.SmoothDensity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Unpenalized Non-`C¹` Minimizers and Measure-Stability `Γ`-Convergence (Lemmas 2.7–2.8)

Formalization of Section 2 stability results from `arXiv:2012.14532v1`:

1. **Lemma 2.7 (`\label{non reg}`)**: Slepčev's 3-point atomic probability measure
   `slepcevCornerMeasure` on `ℝ²` with `λ = 7 / 20` and `p = 1`, whose unpenalized functional
   `E_μ^{λ,1}` admits a unique minimizer `slepcevCornerCurve` (up to orientation reversal) that
   fails to be `C¹` regular (`exists_measure_unique_nonC1_minimizer_avgDist`).
2. **Lemma 2.8 (unnumbered `lem`)**: `Γ`-convergence of `ℰ_{μ_n}^{λ,ε,p}` to `ℰ_μ^{λ,ε,p}` on `𝒞`
   under weak-* convergence `μ_n ⇀* μ` of finite measures with uniformly compact support
   (`tendstoGamma_curvPenalizedEnergy_of_weakStar`).
3. **Uniform-support counterexample**: an explicit sequence of compactly supported probability
   measures `escapingMassMeasure n` converging weakly-* to `δ₀` for which `Γ`-convergence of
   `ℰ_{μ_n}^{1,1,2}` to `ℰ_{δ₀}^{1,1,2}` fails
   (`escapingMassSeq_refutes_gamma_without_uniform_support`).

## Main declarations

- `Papers.«arxiv-2012.14532».slepcevCornerMeasure`, `slepcevCornerCurve`,
  `exists_measure_unique_nonC1_minimizer_avgDist`: Lemma 2.7 (`\label{non reg}`).
- `Papers.«arxiv-2012.14532».tendsto_integral_infDist_rpow_of_weakStar`,
  `tendstoGamma_curvPenalizedEnergy_of_weakStar`: Lemma 2.8.
- `Papers.«arxiv-2012.14532».escapingMassMeasure`,
  `escapingMassSeq_refutes_gamma_without_uniform_support`: escaping-mass counterexample showing
  necessity of the uniform compact support assumption in Lemma 2.8.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.7 (`\label{non reg}`, lines 1415–1435)
- `curve-pen-arXiv.tex`, Lemma 2.8 (lines 1438–1489)

## Formalization notes

- Without a uniform compact support bound `K ⊇ supp μ_n`, weak-* convergence `μ_n ⇀* μ` of
  compactly supported probability measures does not imply `Γ`-convergence of `ℰ_{μ_n}^{λ,ε,p}`
  to `ℰ_μ^{λ,ε,p}` (`escapingMassSeq_refutes_gamma_without_uniform_support`).
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Private Euclidean geometry and measure-support helpers -/

private theorem support_subset_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] {μ : Measure X} {S : Set X} (hS : S.Finite) (h0 : μ Sᶜ = 0) :
    μ.support ⊆ S := by
  intro x hx
  by_contra hxS
  have hev : ∀ᶠ u in (𝓝 x).smallSets, ¬ (0 < μ u) :=
    Filter.eventually_smallSets.2 ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds hxS,
      fun _ ht ↦ not_lt_of_ge ((measure_mono ht).trans_eq h0)⟩
  exact (Measure.mem_support_iff.1 hx) hev

private theorem norm_fin2_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_fin2_le_one {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    ‖WithLp.toLp 2 ![x, y]‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_fin2_sq]
    simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]

private theorem norm_fin2_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x, y]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = 1 := by
    rw [norm_fin2_sq]
    simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]

private theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem eq_smul_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t L : ℝ} (ht0 : 0 ≤ t) {e x : E} (he : ‖e‖ = 1)
    (hx1 : ‖x‖ ≤ t) (hx2 : ‖L • e - x‖ ≤ L - t) : x = t • e := by
  have h1 : ⟪x, e⟫_ℝ ≤ t := (real_inner_le_norm x e).trans (by rw [he, mul_one]; exact hx1)
  have hsub : ⟪L • e - x, e⟫_ℝ = L - ⟪x, e⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have h2 : L - ⟪x, e⟫_ℝ ≤ L - t := by
    rw [← hsub]
    exact (real_inner_le_norm (L • e - x) e).trans (by rw [he, mul_one]; exact hx2)
  have hin : ⟪x, e⟫_ℝ = t := by linarith
  have hsq : ‖x - t • e‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hin, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0, he, mul_one]
    have hxsq : ‖x‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm hsq (sq_nonneg _))))

private theorem eq_norm_smul_of_norm_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v e : E} (he : ‖e‖ = 1) (h : ‖v‖ ≤ ⟪v, e⟫_ℝ) :
    v = ‖v‖ • e := by
  have hin : ⟪v, e⟫_ℝ = ‖v‖ :=
    le_antisymm ((real_inner_le_norm v e).trans (by rw [he, mul_one])) h
  have hsq : ‖v - ‖v‖ • e‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hin, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v), he, mul_one]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-! ### Lemma 2.7 (`\label{non reg}`): Slepčev corner measure and non-`C¹` unique minimizer -/

private noncomputable def slepcevA : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1, 0]

private noncomputable def slepcevB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def slepcevC : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private noncomputable def slepcevV : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 2 / (3 * Real.sqrt 5)]

private noncomputable def slepcevHalfLen : ℝ := 7 / (3 * Real.sqrt 5)

private noncomputable def slepcevLen : ℝ := 14 / (3 * Real.sqrt 5)

private noncomputable def slepcevDirL : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * Real.sqrt 5 / 7, 2 / 7]

private noncomputable def slepcevDirR : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * Real.sqrt 5 / 7, -2 / 7]

private theorem slepcevHalfLen_pos : 0 < slepcevHalfLen := by
  unfold slepcevHalfLen
  positivity

private theorem slepcevLen_pos : 0 < slepcevLen := by
  unfold slepcevLen
  positivity

private theorem slepcevLen_eq_two_mul : slepcevLen = 2 * slepcevHalfLen := by
  unfold slepcevLen slepcevHalfLen
  ring

private theorem norm_slepcevDirL : ‖slepcevDirL‖ = 1 := by
  apply norm_fin2_eq_one
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc (3 * Real.sqrt 5 / 7) ^ 2 + (2 / 7) ^ 2
      = (9 * Real.sqrt 5 ^ 2 + 4) / 49 := by ring
    _ = 1 := by rw [h5]; norm_num

private theorem norm_slepcevDirR : ‖slepcevDirR‖ = 1 := by
  apply norm_fin2_eq_one
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc (3 * Real.sqrt 5 / 7) ^ 2 + (-2 / 7) ^ 2
      = (9 * Real.sqrt 5 ^ 2 + 4) / 49 := by ring
    _ = 1 := by rw [h5]; norm_num

private theorem slepcevA_add_halfLen_smul :
    slepcevA + slepcevHalfLen • slepcevDirL = slepcevV := by
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  ext i
  fin_cases i <;> simp [slepcevA, slepcevV, slepcevHalfLen, slepcevDirL]

private theorem slepcevV_add_halfLen_smul :
    slepcevV + slepcevHalfLen • slepcevDirR = slepcevB := by
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  ext i
  fin_cases i <;> simp [slepcevV, slepcevB, slepcevHalfLen, slepcevDirR]; ring

private noncomputable def slepcevCornerRaw (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ slepcevHalfLen then slepcevA + t • slepcevDirL
  else slepcevV + (t - slepcevHalfLen) • slepcevDirR

private theorem slepcevCornerRaw_lipschitz : LipschitzWith 1 slepcevCornerRaw := by
  refine lipschitzWith_iff_dist_le_mul.2 fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hst)]
  have hL : ∀ u v : ℝ,
      ‖(slepcevA + u • slepcevDirL) - (slepcevA + v • slepcevDirL)‖ = |u - v| := fun u v ↦ by
    rw [show (slepcevA + u • slepcevDirL) - (slepcevA + v • slepcevDirL) =
      (u - v) • slepcevDirL by module, norm_smul, Real.norm_eq_abs, norm_slepcevDirL, mul_one]
  have hR : ∀ u v : ℝ,
      ‖(slepcevV + (u - slepcevHalfLen) • slepcevDirR) -
        (slepcevV + (v - slepcevHalfLen) • slepcevDirR)‖ = |u - v| := fun u v ↦ by
    rw [show (slepcevV + (u - slepcevHalfLen) • slepcevDirR) -
      (slepcevV + (v - slepcevHalfLen) • slepcevDirR) = (u - v) • slepcevDirR by module,
      norm_smul, Real.norm_eq_abs, norm_slepcevDirR, mul_one]
  unfold slepcevCornerRaw
  by_cases htm : t ≤ slepcevHalfLen
  · simp only [hst.trans htm, htm, ↓reduceIte, hL]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · by_cases hsm : s ≤ slepcevHalfLen
    · simp only [hsm, htm, ↓reduceIte]
      have hmt : slepcevHalfLen < t := lt_of_not_ge htm
      calc ‖(slepcevA + s • slepcevDirL) - (slepcevV + (t - slepcevHalfLen) • slepcevDirR)‖
          ≤ ‖(slepcevA + s • slepcevDirL) - (slepcevA + slepcevHalfLen • slepcevDirL)‖ +
            ‖(slepcevV + (slepcevHalfLen - slepcevHalfLen) • slepcevDirR) -
              (slepcevV + (t - slepcevHalfLen) • slepcevDirR)‖ := by
            rw [slepcevA_add_halfLen_smul, sub_self, zero_smul, add_zero]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = |s - slepcevHalfLen| + |slepcevHalfLen - t| := by rw [hL, hR]
        _ = (slepcevHalfLen - s) + (t - slepcevHalfLen) := by
            rw [abs_of_nonpos (sub_nonpos.2 hsm), neg_sub,
              abs_of_nonpos (sub_nonpos.2 hmt.le), neg_sub]
        _ = t - s := by ring
    · simp only [hsm, htm, ↓reduceIte, hR]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]

/-- Slepčev's 3-point atomic probability measure
`(2/5) δ_{(-1,0)} + (2/5) δ_{(1,0)} + (1/5) δ_{(0,1)}` on `ℝ²` (Lemma 2.7 / `\label{non reg}`). -/
noncomputable def slepcevCornerMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (2 / 5) • Measure.dirac (WithLp.toLp 2 ![-1, 0]) +
    ENNReal.ofReal (2 / 5) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
    ENNReal.ofReal (1 / 5) • Measure.dirac (WithLp.toLp 2 ![0, 1])

theorem slepcevCornerMeasure_def :
    slepcevCornerMeasure =
      ENNReal.ofReal (2 / 5) • Measure.dirac (WithLp.toLp 2 ![-1, 0]) +
        ENNReal.ofReal (2 / 5) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
        ENNReal.ofReal (1 / 5) • Measure.dirac (WithLp.toLp 2 ![0, 1]) := by
  rfl

private theorem slepcevCornerMeasure_eq :
    slepcevCornerMeasure =
      ENNReal.ofReal (2 / 5) • Measure.dirac slepcevA +
        ENNReal.ofReal (2 / 5) • Measure.dirac slepcevB +
        ENNReal.ofReal (1 / 5) • Measure.dirac slepcevC := by
  rfl

/-- `slepcevCornerMeasure` is a probability measure. -/
theorem isProbabilityMeasure_slepcevCornerMeasure :
    IsProbabilityMeasure slepcevCornerMeasure := by
  refine ⟨?_⟩
  rw [slepcevCornerMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `slepcevCornerMeasure` has compact support. -/
theorem isCompact_support_slepcevCornerMeasure :
    IsCompact slepcevCornerMeasure.support := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {slepcevA, slepcevB, slepcevC}
  have hS : S.Finite := Set.finite_singleton slepcevC |>.insert slepcevB |>.insert slepcevA
  have h0 : slepcevCornerMeasure Sᶜ = 0 := by
    rw [slepcevCornerMeasure_eq]
    simp [S]
  exact (hS.subset (support_subset_of_finite hS h0)).isCompact

private theorem integral_slepcevCornerMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂slepcevCornerMeasure =
      (2 / 5 : ℝ) * f slepcevA + (2 / 5 : ℝ) * f slepcevB + (1 / 5 : ℝ) * f slepcevC := by
  rw [slepcevCornerMeasure_eq]
  have hA : Integrable f (ENNReal.ofReal (2 / 5) • Measure.dirac slepcevA) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hB : Integrable f (ENNReal.ofReal (2 / 5) • Measure.dirac slepcevB) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hC : Integrable f (ENNReal.ofReal (1 / 5) • Measure.dirac slepcevC) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hA.add_measure hB) hC, integral_add_measure hA hB,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 5), smul_eq_mul]

/-- Unit-speed V-shaped 2-segment curve on `[0, 14 / (3 * √5)]` from `(-1, 0)` through
`(0, 2 / (3 * √5))` to `(1, 0)`, realizing the unique non-`C¹` minimizer in Lemma 2.7
(`\label{non reg}`). -/
noncomputable def slepcevCornerCurve : ArcLengthCurve 2 where
  domainLen := 14 / (3 * Real.sqrt 5)
  domainLen_nonneg := slepcevLen_pos.le
  toFun t := slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ)
  eq_projIcc t := by
    change slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ) =
      slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le
        (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ) : ℝ)
    rw [congrArg Subtype.val
      (projIcc_of_mem slepcevLen_pos.le (projIcc 0 slepcevLen slepcevLen_pos.le t).2)]
  lipschitzOn := ⟨1, fun s hs t ht ↦ by
    change edist (slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le s : ℝ))
      (slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ)) ≤ 1 * edist s t
    rw [projIcc_of_mem slepcevLen_pos.le hs, projIcc_of_mem slepcevLen_pos.le ht]
    exact slepcevCornerRaw_lipschitz s t⟩
  unit_speed := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_iff.2 (show volume {t : ℝ | ¬ (t ≠ slepcevHalfLen)} = 0 by simp)]
      with t hne ht
    change ‖deriv (fun r ↦ slepcevCornerRaw
      (projIcc 0 slepcevLen slepcevLen_pos.le r : ℝ)) t‖ = 1
    have ht_lt : t ∈ Ioo 0 slepcevLen := ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (fun r ↦ slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le r : ℝ))
          =ᶠ[𝓝 t] fun r ↦ slepcevA + r • slepcevDirL := by
        filter_upwards [Ioo_mem_nhds ht_lt.1 hlt] with r hr
        rw [projIcc_of_mem slepcevLen_pos.le ⟨hr.1.le, hr.2.le.trans (by
          rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos])⟩]
        simp [slepcevCornerRaw, hr.2.le]
      rw [heq.deriv_eq, (((hasDerivAt_id' t).smul_const slepcevDirL).const_add slepcevA).deriv,
        one_smul, norm_slepcevDirL]
    · have heq : (fun r ↦ slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le r : ℝ))
          =ᶠ[𝓝 t] fun r ↦ slepcevV + (r - slepcevHalfLen) • slepcevDirR := by
        filter_upwards [Ioo_mem_nhds hgt ht_lt.2] with r hr
        rw [projIcc_of_mem slepcevLen_pos.le ⟨(slepcevHalfLen_pos.trans hr.1).le, hr.2.le⟩]
        simp [slepcevCornerRaw, not_le.2 hr.1]
      rw [heq.deriv_eq,
        ((((hasDerivAt_id' t).sub_const slepcevHalfLen).smul_const slepcevDirR).const_add
          slepcevV).deriv, one_smul, norm_slepcevDirR]

@[simp]
theorem slepcevCornerCurve_domainLen :
    slepcevCornerCurve.domainLen = 14 / (3 * Real.sqrt 5) := by
  rfl

@[simp]
theorem slepcevCornerCurve_length :
    slepcevCornerCurve.length = 14 / (3 * Real.sqrt 5) := by
  rw [ArcLengthCurve.length_eq_domainLen, slepcevCornerCurve_domainLen]

private theorem slepcevCornerCurve_apply_of_mem_left {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ slepcevHalfLen) :
    slepcevCornerCurve t = slepcevA + t • slepcevDirL := by
  have htL : t ∈ Icc 0 slepcevLen := ⟨ht0, ht.trans (by
    rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos])⟩
  change slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ) = _
  rw [projIcc_of_mem slepcevLen_pos.le htL]
  simp [slepcevCornerRaw, ht]

private theorem slepcevCornerCurve_apply_of_mem_right {t : ℝ} (ht1 : slepcevHalfLen ≤ t)
    (ht2 : t ≤ slepcevLen) :
    slepcevCornerCurve t = slepcevV + (t - slepcevHalfLen) • slepcevDirR := by
  have htL : t ∈ Icc 0 slepcevLen := ⟨slepcevHalfLen_pos.le.trans ht1, ht2⟩
  change slepcevCornerRaw (projIcc 0 slepcevLen slepcevLen_pos.le t : ℝ) = _
  rw [projIcc_of_mem slepcevLen_pos.le htL]
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [slepcevCornerRaw, slepcevA_add_halfLen_smul]
  · simp [slepcevCornerRaw, not_le.2 hlt]

private theorem slepcevCornerCurve_apply_zero : slepcevCornerCurve 0 = slepcevA := by
  rw [slepcevCornerCurve_apply_of_mem_left le_rfl slepcevHalfLen_pos.le, zero_smul, add_zero]

private theorem slepcevCornerCurve_apply_half :
    slepcevCornerCurve slepcevHalfLen = slepcevV := by
  rw [slepcevCornerCurve_apply_of_mem_left slepcevHalfLen_pos.le le_rfl,
    slepcevA_add_halfLen_smul]

private theorem slepcevCornerCurve_apply_len : slepcevCornerCurve slepcevLen = slepcevB := by
  rw [slepcevCornerCurve_apply_of_mem_right
    (by rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos]) le_rfl,
    show slepcevLen - slepcevHalfLen = slepcevHalfLen by
      rw [slepcevLen_eq_two_mul]; ring,
    slepcevV_add_halfLen_smul]

/-- Exact energy value `E_μ^{7/20, 1}(slepcevCornerCurve) = 1 / 5 + 3 √5 / 10`. -/
theorem avgDistCurveEnergy_slepcevCornerCurve :
    avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 slepcevCornerCurve =
      1 / 5 + 3 * Real.sqrt 5 / 10 := by
  rw [avgDistCurveEnergy_def, slepcevCornerCurve_length]
  have hint : ∫ x, infDist x slepcevCornerCurve.curveImage ^ (1 : ℝ) ∂slepcevCornerMeasure =
      (2 / 5 : ℝ) * infDist slepcevA slepcevCornerCurve.curveImage +
        (2 / 5 : ℝ) * infDist slepcevB slepcevCornerCurve.curveImage +
        (1 / 5 : ℝ) * infDist slepcevC slepcevCornerCurve.curveImage := by
    rw [integral_slepcevCornerMeasure]
    simp only [Real.rpow_one]
  have hA_mem : slepcevA ∈ slepcevCornerCurve.curveImage := by
    rw [ArcLengthCurve.curveImage_def]
    exact ⟨0, ⟨le_rfl, slepcevLen_pos.le⟩, slepcevCornerCurve_apply_zero⟩
  have hB_mem : slepcevB ∈ slepcevCornerCurve.curveImage := by
    rw [ArcLengthCurve.curveImage_def]
    exact ⟨slepcevLen, ⟨slepcevLen_pos.le, le_rfl⟩, slepcevCornerCurve_apply_len⟩
  have hV_mem : slepcevV ∈ slepcevCornerCurve.curveImage := by
    rw [ArcLengthCurve.curveImage_def]
    exact ⟨slepcevHalfLen, ⟨slepcevHalfLen_pos.le, by
      change slepcevHalfLen ≤ slepcevLen
      rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos]⟩, slepcevCornerCurve_apply_half⟩
  have hA0 : infDist slepcevA slepcevCornerCurve.curveImage = 0 :=
    infDist_zero_of_mem hA_mem
  have hB0 : infDist slepcevB slepcevCornerCurve.curveImage = 0 :=
    infDist_zero_of_mem hB_mem
  have hC_eq : infDist slepcevC slepcevCornerCurve.curveImage = 1 - 2 / (3 * Real.sqrt 5) := by
    have hlt1 : 2 / (3 * Real.sqrt 5) < 1 := by
      have h5 : 1 < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      rw [div_lt_one (by positivity)]
      linarith
    have hCV : dist slepcevC slepcevV = 1 - 2 / (3 * Real.sqrt 5) := by
      rw [dist_eq_norm, show slepcevC - slepcevV =
        (1 - 2 / (3 * Real.sqrt 5)) • WithLp.toLp 2 ![0, 1] by
          ext i; fin_cases i <;> simp [slepcevC, slepcevV],
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlt1),
        norm_fin2_eq_one (by norm_num), mul_one]
    refine le_antisymm ((infDist_le_dist_of_mem hV_mem).trans_eq hCV) ?_
    refine (le_infDist slepcevCornerCurve.curveImage_nonempty).2 ?_
    intro y hy
    rw [ArcLengthCurve.curveImage_def] at hy
    rcases hy with ⟨t, ht, rfl⟩
    have hy1 : slepcevCornerCurve t 1 ≤ 2 / (3 * Real.sqrt 5) := by
      rw [slepcevCornerCurve_domainLen] at ht
      change t ∈ Icc 0 slepcevLen at ht
      rcases le_total t slepcevHalfLen with htl | htr
      · rw [slepcevCornerCurve_apply_of_mem_left ht.1 htl]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, slepcevA, slepcevDirL,
          Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
        have : t * (2 / 7) ≤ slepcevHalfLen * (2 / 7) := by gcongr
        refine this.trans_eq ?_
        have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        unfold slepcevHalfLen; field_simp
      · rw [slepcevCornerCurve_apply_of_mem_right htr ht.2]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, slepcevV, slepcevDirR,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have : (t - slepcevHalfLen) * (-2 / 7) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htr) (by norm_num)
        linarith
    have hcoord : |1 - slepcevCornerCurve t 1| ≤ dist slepcevC (slepcevCornerCurve t) := by
      rw [dist_eq_norm]
      simpa [slepcevC, Real.norm_eq_abs] using
        PiLp.norm_apply_le (slepcevC - slepcevCornerCurve t) 1
    exact (le_abs_self _).trans' (by linarith) |>.trans hcoord
  rw [hint, hA0, hB0, hC_eq]
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [h5sq]
  ring

/-- `slepcevCornerCurve` is not `C¹` regular on `[0, L(slepcevCornerCurve)]`. -/
theorem not_contDiffOn_slepcevCornerCurve :
    ¬ ContDiffOn ℝ 1 slepcevCornerCurve (Icc 0 slepcevCornerCurve.length) := by
  intro hC1
  rw [slepcevCornerCurve_length] at hC1
  have hmem : slepcevHalfLen ∈ Ioo 0 slepcevLen :=
    ⟨slepcevHalfLen_pos, by rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos]⟩
  have hdiff : DifferentiableAt ℝ slepcevCornerCurve slepcevHalfLen :=
    (hC1.contDiffAt (Icc_mem_nhds hmem.1 hmem.2)).differentiableAt one_ne_zero
  have hL : HasDerivWithinAt slepcevCornerCurve slepcevDirL (Icc 0 slepcevHalfLen)
      slepcevHalfLen := by
    have hd : HasDerivAt (fun t : ℝ ↦ slepcevA + t • slepcevDirL) slepcevDirL slepcevHalfLen := by
      simpa using ((hasDerivAt_id' slepcevHalfLen).smul_const slepcevDirL).const_add slepcevA
    exact hd.hasDerivWithinAt.congr
      (fun t ht ↦ slepcevCornerCurve_apply_of_mem_left ht.1 ht.2)
      (slepcevCornerCurve_apply_of_mem_left slepcevHalfLen_pos.le le_rfl)
  have hR : HasDerivWithinAt slepcevCornerCurve slepcevDirR (Icc slepcevHalfLen slepcevLen)
      slepcevHalfLen := by
    have hd : HasDerivAt (fun t : ℝ ↦ slepcevV + (t - slepcevHalfLen) • slepcevDirR)
        slepcevDirR slepcevHalfLen := by
      simpa using (((hasDerivAt_id' slepcevHalfLen).sub_const slepcevHalfLen).smul_const
        slepcevDirR).const_add slepcevV
    exact hd.hasDerivWithinAt.congr
      (fun t ht ↦ slepcevCornerCurve_apply_of_mem_right ht.1 ht.2)
      (slepcevCornerCurve_apply_of_mem_right le_rfl (by
        rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos]))
  have hlen_gt : slepcevHalfLen < slepcevLen := by
    rw [slepcevLen_eq_two_mul]; linarith [slepcevHalfLen_pos]
  have hvL : deriv slepcevCornerCurve slepcevHalfLen = slepcevDirL :=
    (uniqueDiffOn_Icc slepcevHalfLen_pos _
      (right_mem_Icc.2 slepcevHalfLen_pos.le)).eq_deriv _
      hdiff.hasDerivAt.hasDerivWithinAt hL
  have hvR : deriv slepcevCornerCurve slepcevHalfLen = slepcevDirR :=
    (uniqueDiffOn_Icc hlen_gt _ (left_mem_Icc.2 hlen_gt.le)).eq_deriv _
      hdiff.hasDerivAt.hasDerivWithinAt hR
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hvL.symm.trans hvR)
  simp [slepcevDirL, slepcevDirR] at hcoord
  linarith

private theorem exists_nearest_on_curveImage (φ : ArcLengthCurve 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ t ∈ Icc 0 φ.length, infDist x φ.curveImage = ‖x - φ t‖ := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 φ.domainLen_nonneg) (continuous_const.dist φ.continuous).continuousOn
  have htL : t ∈ Icc 0 φ.length := by rwa [φ.length_eq_domainLen]
  refine ⟨t, htL, le_antisymm ?_ ?_⟩
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (by rw [ArcLengthCurve.curveImage_def]; exact ⟨t, ht, rfl⟩)
  · rw [← dist_eq_norm]
    refine (le_infDist φ.curveImage_nonempty).2 fun y hy ↦ ?_
    rw [ArcLengthCurve.curveImage_def] at hy
    rcases hy with ⟨s, hs, rfl⟩
    exact hmin hs

private theorem slepcev_avgDist_eval (φ : ArcLengthCurve 2)
    {tA tB tC : ℝ}
    (hA : infDist slepcevA φ.curveImage = ‖slepcevA - φ tA‖)
    (hB : infDist slepcevB φ.curveImage = ‖slepcevB - φ tB‖)
    (hC : infDist slepcevC φ.curveImage = ‖slepcevC - φ tC‖) :
    avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ =
      (2 / 5 : ℝ) * ‖slepcevA - φ tA‖ + (2 / 5 : ℝ) * ‖slepcevB - φ tB‖ +
        (1 / 5 : ℝ) * ‖slepcevC - φ tC‖ + (7 / 20 : ℝ) * φ.length := by
  rw [avgDistCurveEnergy_def, integral_slepcevCornerMeasure]
  simp only [Real.rpow_one, hA, hB, hC]

private theorem slepcev_sqrt5_gap : 1 / 5 + 3 * Real.sqrt 5 / 10 < 113 / 125 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

private theorem slepcev_A_between_bound {φ : ArcLengthCurve 2}
    {tA tB tC : ℝ} (htB : tB ∈ Icc 0 φ.length)
    (htC : tC ∈ Icc 0 φ.length) (hord : (tC ≤ tA ∧ tA ≤ tB) ∨ (tB ≤ tA ∧ tA ≤ tC))
    (hA : infDist slepcevA φ.curveImage = ‖slepcevA - φ tA‖)
    (hB : infDist slepcevB φ.curveImage = ‖slepcevB - φ tB‖)
    (hC : infDist slepcevC φ.curveImage = ‖slepcevC - φ tC‖) :
    113 / 125 ≤ avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ := by
  set pA := φ tA; set pB := φ tB; set pC := φ tC
  have hlen : ‖pC - pA‖ + ‖pA - pB‖ ≤ φ.length := by
    have h1 : ‖pC - pA‖ ≤ |tC - tA| := φ.norm_apply_sub_le tA tC
    have h2 : ‖pA - pB‖ ≤ |tA - tB| := φ.norm_apply_sub_le tB tA
    rcases hord with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [abs_of_nonpos (sub_nonpos.2 h1'), neg_sub] at h1
      rw [abs_of_nonpos (sub_nonpos.2 h2'), neg_sub] at h2
      linarith [htC.1, htB.2]
    · rw [abs_of_nonneg (sub_nonneg.2 h2')] at h1
      rw [abs_of_nonneg (sub_nonneg.2 h1')] at h2
      linarith [htB.1, htC.2]
  have htriB : ‖slepcevB - pA‖ ≤ ‖slepcevB - pB‖ + ‖pA - pB‖ := by
    have := norm_add_le (slepcevB - pB) (pB - pA)
    rwa [show (slepcevB - pB) + (pB - pA) = slepcevB - pA by abel, norm_sub_rev pB pA] at this
  have htriC : ‖slepcevC - pA‖ ≤ ‖slepcevC - pC‖ + ‖pC - pA‖ := by
    have := norm_add_le (slepcevC - pC) (pC - pA)
    rwa [show (slepcevC - pC) + (pC - pA) = slepcevC - pA by abel] at this
  let uA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-24 / 25, -7 / 25]
  let uB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![164 / 175, -40 / 175]
  let uC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 25, 24 / 25]
  have huA : ‖uA‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have huB : ‖uB‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have huC : ‖uC‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have hiA : ⟪slepcevA - pA, uA⟫_ℝ ≤ ‖slepcevA - pA‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) huA)
  have hiB : ⟪slepcevB - pA, uB⟫_ℝ ≤ ‖slepcevB - pA‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) huB)
  have hiC : ⟪slepcevC - pA, uC⟫_ℝ ≤ ‖slepcevC - pA‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) huC)
  have hsum : 8 * ⟪slepcevA - pA, uA⟫_ℝ + 7 * ⟪slepcevB - pA, uB⟫_ℝ +
      4 * ⟪slepcevC - pA, uC⟫_ℝ = 452 / 25 := by
    simp only [inner_fin2, slepcevA, slepcevB, slepcevC, uA, uB, uC]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring
  rw [slepcev_avgDist_eval φ hA hB hC]
  linarith [norm_nonneg (slepcevB - pB), norm_nonneg (pC - pA)]

private theorem slepcev_B_between_bound {φ : ArcLengthCurve 2}
    {tA tB tC : ℝ} (htA : tA ∈ Icc 0 φ.length)
    (htC : tC ∈ Icc 0 φ.length) (hord : (tC ≤ tB ∧ tB ≤ tA) ∨ (tA ≤ tB ∧ tB ≤ tC))
    (hA : infDist slepcevA φ.curveImage = ‖slepcevA - φ tA‖)
    (hB : infDist slepcevB φ.curveImage = ‖slepcevB - φ tB‖)
    (hC : infDist slepcevC φ.curveImage = ‖slepcevC - φ tC‖) :
    113 / 125 ≤ avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ := by
  set pA := φ tA; set pB := φ tB; set pC := φ tC
  have hlen : ‖pC - pB‖ + ‖pB - pA‖ ≤ φ.length := by
    have h1 : ‖pC - pB‖ ≤ |tC - tB| := φ.norm_apply_sub_le tB tC
    have h2 : ‖pB - pA‖ ≤ |tB - tA| := φ.norm_apply_sub_le tA tB
    rcases hord with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [abs_of_nonpos (sub_nonpos.2 h1'), neg_sub] at h1
      rw [abs_of_nonpos (sub_nonpos.2 h2'), neg_sub] at h2
      linarith [htC.1, htA.2]
    · rw [abs_of_nonneg (sub_nonneg.2 h2')] at h1
      rw [abs_of_nonneg (sub_nonneg.2 h1')] at h2
      linarith [htA.1, htC.2]
  have htriA : ‖slepcevA - pB‖ ≤ ‖slepcevA - pA‖ + ‖pB - pA‖ := by
    have := norm_add_le (slepcevA - pA) (pA - pB)
    rwa [show (slepcevA - pA) + (pA - pB) = slepcevA - pB by abel, norm_sub_rev pA pB] at this
  have htriC : ‖slepcevC - pB‖ ≤ ‖slepcevC - pC‖ + ‖pC - pB‖ := by
    have := norm_add_le (slepcevC - pC) (pC - pB)
    rwa [show (slepcevC - pC) + (pC - pB) = slepcevC - pB by abel] at this
  let vA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-164 / 175, -40 / 175]
  let vB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, -7 / 25]
  let vC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-7 / 25, 24 / 25]
  have hvA : ‖vA‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have hvB : ‖vB‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have hvC : ‖vC‖ ≤ 1 := norm_fin2_le_one (by norm_num)
  have hiA : ⟪slepcevA - pB, vA⟫_ℝ ≤ ‖slepcevA - pB‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hvA)
  have hiB : ⟪slepcevB - pB, vB⟫_ℝ ≤ ‖slepcevB - pB‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hvB)
  have hiC : ⟪slepcevC - pB, vC⟫_ℝ ≤ ‖slepcevC - pB‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hvC)
  have hsum : 7 * ⟪slepcevA - pB, vA⟫_ℝ + 8 * ⟪slepcevB - pB, vB⟫_ℝ +
      4 * ⟪slepcevC - pB, vC⟫_ℝ = 452 / 25 := by
    simp only [inner_fin2, slepcevA, slepcevB, slepcevC, vA, vB, vC]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring
  rw [slepcev_avgDist_eval φ hA hB hC]
  linarith [norm_nonneg (slepcevA - pA), norm_nonneg (pC - pB)]

private theorem slepcev_C_between_eq {φ : ArcLengthCurve 2}
    {tA tB tC : ℝ} (htA : tA ∈ Icc 0 φ.length) (htB : tB ∈ Icc 0 φ.length)
    (hAC : tA ≤ tC) (hCB : tC ≤ tB)
    (hA : infDist slepcevA φ.curveImage = ‖slepcevA - φ tA‖)
    (hB : infDist slepcevB φ.curveImage = ‖slepcevB - φ tB‖)
    (hC : infDist slepcevC φ.curveImage = ‖slepcevC - φ tC‖)
    (hE : avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ ≤ 1 / 5 + 3 * Real.sqrt 5 / 10) :
    φ = slepcevCornerCurve := by
  set pA := φ tA; set pB := φ tB; set pC := φ tC
  have hAC_lip : ‖pC - pA‖ ≤ tC - tA := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hAC)] using
      φ.norm_apply_sub_le tA tC
  have hCB_lip : ‖pB - pC‖ ≤ tB - tC := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hCB)] using
      φ.norm_apply_sub_le tC tB
  have hlen_lip : ‖pA - pC‖ + ‖pC - pB‖ ≤ φ.length := by
    rw [norm_sub_rev pA pC, norm_sub_rev pC pB]
    linarith [htA.1, htB.2]
  have htriL : ‖pC - slepcevA‖ ≤ ‖slepcevA - pA‖ + ‖pA - pC‖ := by
    have := norm_add_le (pC - pA) (pA - slepcevA)
    rwa [show (pC - pA) + (pA - slepcevA) = pC - slepcevA by abel,
      norm_sub_rev pC pA, norm_sub_rev pA slepcevA, add_comm] at this
  have htriR : ‖slepcevB - pC‖ ≤ ‖slepcevB - pB‖ + ‖pC - pB‖ := by
    have := norm_add_le (slepcevB - pB) (pB - pC)
    rwa [show (slepcevB - pB) + (pB - pC) = slepcevB - pC by abel, norm_sub_rev pB pC] at this
  have hprojL : ⟪pC - slepcevA, slepcevDirL⟫_ℝ ≤ ‖pC - slepcevA‖ := by
    simpa [norm_slepcevDirL] using real_inner_le_norm (pC - slepcevA) slepcevDirL
  have hprojR : ⟪slepcevB - pC, slepcevDirR⟫_ℝ ≤ ‖slepcevB - pC‖ := by
    simpa [norm_slepcevDirR] using real_inner_le_norm (slepcevB - pC) slepcevDirR
  have hprojC : 1 - pC 1 ≤ ‖slepcevC - pC‖ := by
    have h1 : |(slepcevC - pC) 1| ≤ ‖slepcevC - pC‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (slepcevC - pC) 1
    have h2 : (slepcevC - pC) 1 = 1 - pC 1 := by simp [slepcevC]
    exact (le_abs_self _).trans (h2 ▸ h1)
  have hid : (7 / 20 : ℝ) * (⟪pC - slepcevA, slepcevDirL⟫_ℝ + ⟪slepcevB - pC, slepcevDirR⟫_ℝ) +
      (1 / 5 : ℝ) * (1 - pC 1) = 1 / 5 + 3 * Real.sqrt 5 / 10 := by
    simp only [inner_fin2, slepcevA, slepcevB, slepcevDirL, slepcevDirR,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring
  rw [slepcev_avgDist_eval φ hA hB hC] at hE
  have hpA0 : ‖slepcevA - pA‖ = 0 := by
    linarith [norm_nonneg (slepcevA - pA), norm_nonneg (slepcevB - pB)]
  have hpB0 : ‖slepcevB - pB‖ = 0 := by
    linarith [norm_nonneg (slepcevA - pA), norm_nonneg (slepcevB - pB)]
  have hpA : pA = slepcevA := (sub_eq_zero.1 (norm_eq_zero.1 hpA0)).symm
  have hpB : pB = slepcevB := (sub_eq_zero.1 (norm_eq_zero.1 hpB0)).symm
  have hdirL_le : ‖pC - slepcevA‖ ≤ ⟪pC - slepcevA, slepcevDirL⟫_ℝ := by
    linarith [norm_nonneg (slepcevA - pA), norm_nonneg (slepcevB - pB)]
  have hdirR_le : ‖slepcevB - pC‖ ≤ ⟪slepcevB - pC, slepcevDirR⟫_ℝ := by
    linarith [norm_nonneg (slepcevA - pA), norm_nonneg (slepcevB - pB)]
  set s1 : ℝ := ‖pC - slepcevA‖
  set s2 : ℝ := ‖slepcevB - pC‖
  have hs1 : pC - slepcevA = s1 • slepcevDirL :=
    eq_norm_smul_of_norm_le_inner norm_slepcevDirL hdirL_le
  have hs2 : slepcevB - pC = s2 • slepcevDirR :=
    eq_norm_smul_of_norm_le_inner norm_slepcevDirR hdirR_le
  have hc1L : pC 1 = s1 * (2 / 7) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs1
    simpa [slepcevA, slepcevDirL] using this
  have hc1R : -pC 1 = s2 * (-2 / 7) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs2
    simpa [slepcevB, slepcevDirR] using this
  have hs12 : s1 = s2 := by linarith
  have hc0L : pC 0 + 1 = s1 * (3 * Real.sqrt 5 / 7) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs1
    simp [slepcevA, slepcevDirL] at h0
    linarith
  have hc0R : 1 - pC 0 = s2 * (3 * Real.sqrt 5 / 7) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs2
    simpa [slepcevB, slepcevDirR] using this
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs1_eq : s1 = slepcevHalfLen := by
    rw [← hs12] at hc0R
    have hmul : s1 * (3 * Real.sqrt 5 / 7) = 1 := by linarith
    unfold slepcevHalfLen
    field_simp at hmul ⊢
    linarith
  have hs2_eq : s2 = slepcevHalfLen := hs12.symm.trans hs1_eq
  have hpC : pC = slepcevV := by
    rw [eq_add_of_sub_eq' hs1, hs1_eq, slepcevA_add_halfLen_smul]
  have hlen_eq : φ.length = slepcevLen := by
    have h1 : ‖pA - pC‖ = slepcevHalfLen := by rw [norm_sub_rev, hpA]; exact hs1_eq
    have h2 : ‖pC - pB‖ = slepcevHalfLen := by rw [hpB, norm_sub_rev]; exact hs2_eq
    have h3 : φ.length = ‖pA - pC‖ + ‖pC - pB‖ := by
      linarith [norm_nonneg (slepcevA - pA), norm_nonneg (slepcevB - pB)]
    rw [h3, h1, h2, slepcevLen_eq_two_mul]; ring
  have h1 : slepcevHalfLen ≤ tC - tA := by
    calc slepcevHalfLen = s1 := hs1_eq.symm
      _ = ‖pC - pA‖ := by rw [hpA]
      _ ≤ tC - tA := hAC_lip
  have h2 : slepcevHalfLen ≤ tB - tC := by
    calc slepcevHalfLen = s2 := hs2_eq.symm
      _ = ‖pB - pC‖ := by rw [hpB]
      _ ≤ tB - tC := hCB_lip
  have htb_ge : slepcevLen ≤ tB - tA := by
    rw [slepcevLen_eq_two_mul]
    linarith
  rw [hlen_eq] at htA htB
  have htA0 : tA = 0 := by linarith [htA.1, htB.2, htb_ge]
  have htBL : tB = slepcevLen := by linarith [htA.1, htB.2, htb_ge]
  have htC_eq : tC = slepcevHalfLen := by linarith [slepcevLen_eq_two_mul]
  have hφ0 : φ 0 = slepcevA := by simpa [pA, htA0] using hpA
  have hφH : φ slepcevHalfLen = slepcevV := by simpa [pC, htC_eq] using hpC
  have hφL : φ slepcevLen = slepcevB := by simpa [pB, htBL] using hpB
  have hdom : φ.domainLen = slepcevCornerCurve.domainLen := by
    rw [← φ.length_eq_domainLen, hlen_eq, slepcevCornerCurve_domainLen, slepcevLen]
  refine ArcLengthCurve.ext_on hdom fun t ht ↦ ?_
  rw [← φ.length_eq_domainLen, hlen_eq] at ht
  rcases le_total t slepcevHalfLen with htl | htr
  · rw [slepcevCornerCurve_apply_of_mem_left ht.1 htl]
    have hx1 : ‖φ t - slepcevA‖ ≤ t := by
      rw [← hφ0]
      simpa only [sub_zero, abs_of_nonneg ht.1] using φ.norm_apply_sub_le 0 t
    have hx2 : ‖slepcevHalfLen • slepcevDirL - (φ t - slepcevA)‖ ≤ slepcevHalfLen - t := by
      rw [show slepcevHalfLen • slepcevDirL - (φ t - slepcevA) = slepcevV - φ t by
          rw [← slepcevA_add_halfLen_smul]; abel, ← hφH]
      simpa only [abs_of_nonneg (sub_nonneg.2 htl)] using
        φ.norm_apply_sub_le t slepcevHalfLen
    exact eq_add_of_sub_eq' (eq_smul_of_norm_le ht.1 norm_slepcevDirL hx1 hx2)
  · rw [slepcevCornerCurve_apply_of_mem_right htr ht.2]
    have ht'0 : 0 ≤ t - slepcevHalfLen := sub_nonneg.2 htr
    have hx1 : ‖φ t - slepcevV‖ ≤ t - slepcevHalfLen := by
      rw [← hφH]
      simpa only [abs_of_nonneg ht'0] using φ.norm_apply_sub_le slepcevHalfLen t
    have hx2 : ‖slepcevHalfLen • slepcevDirR - (φ t - slepcevV)‖ ≤
        slepcevHalfLen - (t - slepcevHalfLen) := by
      rw [show slepcevHalfLen • slepcevDirR - (φ t - slepcevV) = slepcevB - φ t by
          rw [← slepcevV_add_halfLen_smul]; abel, ← hφL]
      have habs : |slepcevLen - t| = slepcevHalfLen - (t - slepcevHalfLen) := by
        rw [abs_of_nonneg (sub_nonneg.2 ht.2), slepcevLen_eq_two_mul]; ring
      simpa only [habs] using φ.norm_apply_sub_le t slepcevLen
    exact eq_add_of_sub_eq' (eq_smul_of_norm_le ht'0 norm_slepcevDirR hx1 hx2)

/-- Lower bound and uniqueness of `slepcevCornerCurve` (up to orientation reversal) for
`E_{slepcevCornerMeasure}^{7/20, 1}`. -/
theorem slepcevCornerCurve_isMin_and_unique (φ : ArcLengthCurve 2) :
    avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 slepcevCornerCurve ≤
      avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ ∧
    (avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ ≤
        avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 slepcevCornerCurve →
      dist φ slepcevCornerCurve = 0) := by
  obtain ⟨tA, htA, hA⟩ := exists_nearest_on_curveImage φ slepcevA
  obtain ⟨tB, htB, hB⟩ := exists_nearest_on_curveImage φ slepcevB
  obtain ⟨tC, htC, hC⟩ := exists_nearest_on_curveImage φ slepcevC
  have hbound : avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ ≤
      1 / 5 + 3 * Real.sqrt 5 / 10 → dist φ slepcevCornerCurve = 0 := by
    intro hle
    rcases le_total tA tB with hAB | hBA <;>
      rcases le_total tA tC with hAC | hCA <;>
      rcases le_total tB tC with hBC | hCB
    · exfalso; linarith [slepcev_B_between_bound htA htC (Or.inr ⟨hAB, hBC⟩) hA hB hC,
        slepcev_sqrt5_gap]
    · have hEq : φ = slepcevCornerCurve :=
        slepcev_C_between_eq htA htB hAC hCB hA hB hC hle
      rw [hEq, dist_self]
    · exfalso; linarith [slepcev_A_between_bound htB htC (Or.inl ⟨hCA, hAB⟩) hA hB hC,
        slepcev_sqrt5_gap]
    · exfalso; linarith [slepcev_A_between_bound htB htC (Or.inl ⟨hCA, hAB⟩) hA hB hC,
        slepcev_sqrt5_gap]
    · exfalso; linarith [slepcev_A_between_bound htB htC (Or.inr ⟨hBA, hAC⟩) hA hB hC,
        slepcev_sqrt5_gap]
    · exfalso; linarith [slepcev_A_between_bound htB htC (Or.inr ⟨hBA, hAC⟩) hA hB hC,
        slepcev_sqrt5_gap]
    · have htA' : φ.length - tA ∈ Icc 0 φ.reverse.length := by
        rw [ArcLengthCurve.reverse_length]; exact ⟨sub_nonneg.2 htA.2, by linarith [htA.1]⟩
      have htB' : φ.length - tB ∈ Icc 0 φ.reverse.length := by
        rw [ArcLengthCurve.reverse_length]; exact ⟨sub_nonneg.2 htB.2, by linarith [htB.1]⟩
      have hA' : infDist slepcevA φ.reverse.curveImage =
          ‖slepcevA - φ.reverse (φ.length - tA)‖ := by
        simpa [ArcLengthCurve.curveImage_reverse, ArcLengthCurve.reverse_apply] using hA
      have hB' : infDist slepcevB φ.reverse.curveImage =
          ‖slepcevB - φ.reverse (φ.length - tB)‖ := by
        simpa [ArcLengthCurve.curveImage_reverse, ArcLengthCurve.reverse_apply] using hB
      have hC' : infDist slepcevC φ.reverse.curveImage =
          ‖slepcevC - φ.reverse (φ.length - tC)‖ := by
        simpa [ArcLengthCurve.curveImage_reverse, ArcLengthCurve.reverse_apply] using hC
      have hE' : avgDistCurveEnergy slepcevCornerMeasure (7 / 20) 1 φ.reverse ≤
          1 / 5 + 3 * Real.sqrt 5 / 10 := by
        simpa [avgDistCurveEnergy_reverse] using hle
      have hEq : φ.reverse = slepcevCornerCurve :=
        slepcev_C_between_eq htA' htB' (by linarith) (by linarith) hA' hB' hC' hE'
      exact ArcLengthCurve.dist_eq_zero_iff.2 (Or.inr hEq)
    · exfalso; linarith [slepcev_B_between_bound htA htC (Or.inl ⟨hCB, hBA⟩) hA hB hC,
        slepcev_sqrt5_gap]
  refine ⟨?_, fun hle ↦ hbound (hle.trans_eq avgDistCurveEnergy_slepcevCornerCurve)⟩
  by_contra hlt
  push Not at hlt
  rw [avgDistCurveEnergy_slepcevCornerCurve] at hlt
  have hd0 := hbound hlt.le
  rcases ArcLengthCurve.dist_eq_zero_iff.1 hd0 with rfl | hrev
  · linarith [avgDistCurveEnergy_slepcevCornerCurve]
  · rw [← avgDistCurveEnergy_reverse (φ := φ), hrev,
      avgDistCurveEnergy_slepcevCornerCurve] at hlt
    linarith

/-- **Lemma 2.7 (`\label{non reg}`)**: There exist a compactly supported probability measure
`μ` on `ℝ²`, `λ > 0`, and a curve `φ₀ ∈ 𝒞` that is the unique minimizer (up to orientation
reversal) of the unpenalized functional `E_μ^{λ,1}` yet is not `C¹` regular on `[0, L(φ₀)]`. -/
theorem exists_measure_unique_nonC1_minimizer_avgDist :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (lam : ℝ) (φ₀ : ArcLengthCurve 2),
      IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ 0 < lam ∧
      IsMinOn (avgDistCurveEnergy μ lam 1) univ φ₀ ∧
      (∀ φ : ArcLengthCurve 2,
        avgDistCurveEnergy μ lam 1 φ ≤ avgDistCurveEnergy μ lam 1 φ₀ →
          dist φ φ₀ = 0) ∧
      ¬ ContDiffOn ℝ 1 φ₀ (Icc 0 φ₀.length) :=
  ⟨slepcevCornerMeasure, 7 / 20, slepcevCornerCurve,
    isProbabilityMeasure_slepcevCornerMeasure, isCompact_support_slepcevCornerMeasure,
    by norm_num, fun φ _ ↦ (slepcevCornerCurve_isMin_and_unique φ).1,
    fun φ hle ↦ (slepcevCornerCurve_isMin_and_unique φ).2 hle,
    not_contDiffOn_slepcevCornerCurve⟩

/-! ### Lemma 2.8: `Γ`-convergence under weak-* convergence with uniformly compact support -/

private theorem measureReal_univ_bdd_of_weakStar {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hweak : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∃ C ≥ 0, ∀ n, (μs n).real univ ≤ C := by
  have h1 := hweak (BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) 1)
  have hev : ∀ᶠ n in atTop, (μs n).real univ < μ.real univ + 1 := by
    have hlt := (tendsto_order.1 h1).2 (μ.real univ + 1) (by
      simpa only [BoundedContinuousFunction.const_apply', integral_const,
        smul_eq_mul, mul_one] using lt_add_one (μ.real univ))
    filter_upwards [hlt] with n hn
    simpa only [BoundedContinuousFunction.const_apply', integral_const,
      smul_eq_mul, mul_one] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨(∑ k ∈ Finset.range N, (μs k).real univ) + (μ.real univ + 1), by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · have hle : (μs n).real univ ≤ ∑ k ∈ Finset.range N, (μs k).real univ :=
      Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.2 hlt)
    linarith [measureReal_nonneg (μ := μ) (s := univ)]
  · have hsum : 0 ≤ ∑ k ∈ Finset.range N, (μs k).real univ :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    linarith [hN n hge]

/-- Convergence of the `p`-th average-distance integral under weak-* convergence of uniformly
compactly supported finite measures `μ_n ⇀* μ` and convergent curves `φ_n → φ` in `𝒞`
(`p ≥ 1`). -/
theorem tendsto_integral_infDist_rpow_of_weakStar {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hμ_supp : μ.support ⊆ K) (hμs_supp : ∀ n, (μs n).support ⊆ K)
    (hweak : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ)))
    {p : ℝ} (hp : 1 ≤ p) {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d}
    (hφ : Tendsto φs atTop (𝓝 φ)) :
    Tendsto (fun n ↦ ∫ x, infDist x (φs n).curveImage ^ p ∂(μs n)) atTop
      (𝓝 (∫ x, infDist x φ.curveImage ^ p ∂μ)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hμs_cpt : ∀ n, IsCompact (μs n).support := fun n ↦
    hK.of_isClosed_subset Measure.isClosed_support (hμs_supp n)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_infDist_pt φ.curveImage).continuousOn
  set M₀ : ℝ := max M 0 + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ (min (infDist x φ.curveImage) M₀) ^ p)
      (((continuous_infDist_pt φ.curveImage).min continuous_const).rpow_const fun _ ↦
        Or.inr hp0)
      (M₀ ^ p) fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_min infDist_nonneg hM₀_nn) p)]
        exact Real.rpow_le_rpow (le_min infDist_nonneg hM₀_nn) (min_le_right _ _) hp0
  have hg_μ : ∫ x, g x ∂μ = ∫ x, infDist x φ.curveImage ^ p ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [μ.support_mem_ae] with x hx
    have hxM : infDist x φ.curveImage ≤ M₀ :=
      ((hM (mem_image_of_mem _ (hμ_supp hx))).trans (le_max_left M 0)).trans (by linarith)
    change (min (infDist x φ.curveImage) M₀) ^ p = _
    rw [min_eq_left hxM]
  have hg_μs : ∀ n, ∫ x, g x ∂(μs n) = ∫ x, infDist x φ.curveImage ^ p ∂(μs n) := fun n ↦ by
    refine integral_congr_ae ?_
    filter_upwards [(μs n).support_mem_ae] with x hx
    have hxM : infDist x φ.curveImage ≤ M₀ :=
      ((hM (mem_image_of_mem _ (hμs_supp n hx))).trans (le_max_left M 0)).trans (by linarith)
    change (min (infDist x φ.curveImage) M₀) ^ p = _
    rw [min_eq_left hxM]
  have hweak_φ : Tendsto (fun n ↦ ∫ x, infDist x φ.curveImage ^ p ∂(μs n)) atTop
      (𝓝 (∫ x, infDist x φ.curveImage ^ p ∂μ)) := by
    simpa only [hg_μ, hg_μs] using hweak g
  obtain ⟨Cμ, hCμ_nn, hCμ⟩ := measureReal_univ_bdd_of_weakStar hweak
  have hdist_lim : Tendsto (fun n ↦ dist (φs n) φ) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hφ
  have hev : ∀ᶠ n in atTop, dist (φs n) φ < 1 := (tendsto_order.1 hdist_lim).2 1 zero_lt_one
  have hdiff_lim : Tendsto
      (fun n ↦ (∫ x, infDist x (φs n).curveImage ^ p ∂(μs n)) -
        (∫ x, infDist x φ.curveImage ^ p ∂(μs n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hdist_lim.const_mul (p * M₀ ^ (p - 1) * Cμ))
    filter_upwards [hev] with n hn
    have hH : hausdorffDist (φs n).curveImage φ.curveImage ≤ dist (φs n) φ :=
      hausdorffDist_curveImage_le_dist (φs n) φ
    have h1 : Integrable (fun x ↦ infDist x (φs n).curveImage ^ p) (μs n) :=
      integrable_infDist_rpow (hμs_cpt n) hp0 _
    have h2 : Integrable (fun x ↦ infDist x φ.curveImage ^ p) (μs n) :=
      integrable_infDist_rpow (hμs_cpt n) hp0 _
    rw [sub_zero, Real.norm_eq_abs, ← integral_sub h1 h2]
    refine (abs_integral_le_integral_abs).trans ?_
    have hae : ∀ᵐ x ∂(μs n),
        |infDist x (φs n).curveImage ^ p - infDist x φ.curveImage ^ p| ≤
          p * M₀ ^ (p - 1) * dist (φs n) φ := by
      filter_upwards [(μs n).support_mem_ae] with x hx
      have hx_φ : infDist x φ.curveImage ≤ M₀ :=
        ((hM (mem_image_of_mem _ (hμs_supp n hx))).trans (le_max_left M 0)).trans (by linarith)
      have hhd := abs_infDist_sub_infDist_le_hausdorffDist
        (φs n).curveImage_nonempty (φs n).isCompact_curveImage.isBounded
        φ.curveImage_nonempty φ.isCompact_curveImage.isBounded x
      have hx_φn : infDist x (φs n).curveImage ≤ M₀ := by
        have hmx : infDist x φ.curveImage ≤ max M 0 :=
          (hM (mem_image_of_mem _ (hμs_supp n hx))).trans (le_max_left M 0)
        linarith [(abs_sub_le_iff.1 hhd).1, hH]
      have hrp := abs_rpow_sub_rpow_le hp infDist_nonneg hx_φn infDist_nonneg hx_φ
      have hmul : p * |infDist x (φs n).curveImage - infDist x φ.curveImage| * M₀ ^ (p - 1) ≤
          p * M₀ ^ (p - 1) * dist (φs n) φ := by
        have : |infDist x (φs n).curveImage - infDist x φ.curveImage| ≤ dist (φs n) φ :=
          hhd.trans hH
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left this (mul_nonneg hp0 (Real.rpow_nonneg hM₀_nn _))
      exact hrp.trans hmul
    refine (integral_mono_ae (h1.sub h2).abs (integrable_const _) hae).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    calc p * M₀ ^ (p - 1) * dist (φs n) φ * (μs n).real univ
        ≤ p * M₀ ^ (p - 1) * dist (φs n) φ * Cμ :=
          mul_le_mul_of_nonneg_left (hCμ n)
            (mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hM₀_nn _))
              (dist_nonneg : 0 ≤ dist (φs n) φ))
      _ = p * M₀ ^ (p - 1) * Cμ * dist (φs n) φ := by ring
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hweak_φ

private theorem tendsto_avgDistCurveEnergy_of_weakStar {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hμ_supp : μ.support ⊆ K) (hμs_supp : ∀ n, (μs n).support ⊆ K)
    (hweak : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ)))
    (lam : ℝ) {p : ℝ} (hp : 1 ≤ p) {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d}
    (hφ : Tendsto φs atTop (𝓝 φ)) :
    Tendsto (fun n ↦ avgDistCurveEnergy (μs n) lam p (φs n)) atTop
      (𝓝 (avgDistCurveEnergy μ lam p φ)) := by
  have hint := tendsto_integral_infDist_rpow_of_weakStar hK hμ_supp hμs_supp hweak hp hφ
  have hlen := (tendsto_arcLengthCurve_iff.1 hφ).1
  simpa only [avgDistCurveEnergy_def] using hint.add (hlen.const_mul lam)

/-- **Lemma 2.8 (stability under weak-* convergence of uniformly compactly supported measures)**:
for `K ⊆ ℝ^d` compact, finite measures `μ_n` and a measure `μ` supported in `K` with `μ_n ⇀* μ`,
`λ : ℝ`, `ε > 0`, and `p ≥ 1`, the functionals `ℰ_{μ_n}^{λ,ε,p}` `Γ`-converge to `ℰ_μ^{λ,ε,p}` on
`𝒞`. -/
theorem tendstoGamma_curvPenalizedEnergy_of_weakStar {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hμ_supp : μ.support ⊆ K) (hμs_supp : ∀ n, (μs n).support ⊆ K)
    (hweak : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ)))
    (lam : ℝ) {eps p : ℝ} (heps : 0 < eps) (hp : 1 ≤ p) :
    TauCeti.TendstoGamma (fun n ↦ curvPenalizedEnergy (μs n) lam eps p)
      (curvPenalizedEnergy μ lam eps p) := by
  refine ⟨?_, ?_⟩
  · intro φ φs hφ
    by_contra hlt
    push Not at hlt
    obtain ⟨rE, hrE_gt, hrE_lt⟩ := exists_between hlt
    have hrE_ne_bot : rE ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hrE_gt)
    have hrE_ne_top : rE ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hrE_lt le_top)
    set r : ℝ := rE.toReal
    have hrE_eq : rE = (r : EReal) := (EReal.coe_toReal hrE_ne_top hrE_ne_bot).symm
    rw [hrE_eq] at hrE_gt hrE_lt
    have hnot : ¬ ((r : EReal) ≤
        liminf (fun n ↦ curvPenalizedEnergy (μs n) lam eps p (φs n)) atTop) :=
      not_le_of_gt hrE_gt
    rw [le_liminf_iff] at hnot
    push Not at hnot
    obtain ⟨b, hb_lt, hb_freq⟩ := hnot
    have hfreq : ∃ᶠ n in atTop, curvPenalizedEnergy (μs n) lam eps p (φs n) < (r : EReal) :=
      hb_freq.mono fun _ hn ↦ hn.trans_lt hb_lt
    obtain ⟨ns, hns_mono, hns_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hH2 : ∀ k, (φs (ns k)).MemH2 := fun k ↦
      curvPenalizedEnergy_lt_top_iff.1 ((hns_lt k).trans (EReal.coe_lt_top r))
    have hineq : ∀ k, avgDistCurveEnergy (μs (ns k)) lam p (φs (ns k)) +
        eps * (φs (ns k)).curvatureSqIntegral < r := fun k ↦ by
      have hk := hns_lt k
      rwa [curvPenalizedEnergy_of_memH2 _ _ _ _ (hH2 k), EReal.coe_lt_coe_iff] at hk
    have havg_lim : Tendsto (fun k ↦ avgDistCurveEnergy (μs (ns k)) lam p (φs (ns k))) atTop
        (𝓝 (avgDistCurveEnergy μ lam p φ)) :=
      (tendsto_avgDistCurveEnergy_of_weakStar hK hμ_supp hμs_supp hweak lam hp hφ).comp
        hns_mono.tendsto_atTop
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
      ((tendsto_order.1 havg_lim).1 (avgDistCurveEnergy μ lam p φ - 1) (by linarith))
    have hcurv_tail : ∀ j, (φs (ns (j + K₀))).curvatureSqIntegral ≤
        (r - (avgDistCurveEnergy μ lam p φ - 1)) / eps := fun j ↦ by
      rw [le_div_iff₀ heps]
      linarith [hineq (j + K₀), hK₀ (j + K₀) (Nat.le_add_left K₀ j)]
    obtain ⟨hφ_H2, hφ_curv⟩ := memH2_and_curvatureSqIntegral_le_liminf_of_tendsto
      ((hφ.comp hns_mono.tendsto_atTop).comp (tendsto_add_atTop_nat K₀))
      (fun j ↦ hH2 (j + K₀)) ⟨_, hcurv_tail⟩
    have hcurv_le : φ.curvatureSqIntegral ≤ (r - avgDistCurveEnergy μ lam p φ) / eps := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        ((tendsto_order.1 (havg_lim.comp (tendsto_add_atTop_nat K₀))).1
          (avgDistCurveEnergy μ lam p φ - δ * eps / 2) (by nlinarith))
      obtain ⟨ms, hms_lim, hms_top⟩ :=
        exists_seq_tendsto_liminf (u := fun j ↦ (φs (ns (j + K₀))).curvatureSqIntegral)
          (f := atTop) (Filter.isBoundedUnder_of ⟨_, hcurv_tail⟩).isCobounded_ge
          (Filter.isBoundedUnder_of ⟨0, fun j ↦ (φs (ns (j + K₀))).curvatureSqIntegral_nonneg⟩)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hms_top.eventually_ge_atTop N₁)
      have hlim_le : liminf (fun j ↦ (φs (ns (j + K₀))).curvatureSqIntegral) atTop ≤
          (r - avgDistCurveEnergy μ lam p φ + δ * eps / 2) / eps :=
        le_of_tendsto hms_lim (eventually_atTop.2 ⟨M₁, fun i hi ↦ by
          have h1 := hN₁ (ms i) (hM₁ i hi)
          have h2 := hineq (ms i + K₀)
          rw [le_div_iff₀ heps]
          simp only [Function.comp_apply] at h1 ⊢
          linarith [mul_comm eps (φs (ns (ms i + K₀))).curvatureSqIntegral]⟩)
      have htot := hφ_curv.trans hlim_le
      have : (r - avgDistCurveEnergy μ lam p φ + δ * eps / 2) / eps =
          (r - avgDistCurveEnergy μ lam p φ) / eps + δ / 2 := by field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcurv_le heps.le
    rw [mul_div_cancel₀ _ heps.ne'] at hmul
    have hfin : curvPenalizedEnergy μ lam eps p φ ≤ (r : EReal) := by
      rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, EReal.coe_le_coe_iff]
      linarith
    exact not_le_of_gt hrE_lt hfin
  · intro φ
    refine ⟨fun _ ↦ φ, tendsto_const_nhds, ?_⟩
    by_cases hH2 : φ.MemH2
    · have hEq : (fun n ↦ curvPenalizedEnergy (μs n) lam eps p φ) =
          fun n ↦ ((avgDistCurveEnergy (μs n) lam p φ +
            eps * φ.curvatureSqIntegral : ℝ) : EReal) :=
        funext fun n ↦ curvPenalizedEnergy_of_memH2 _ _ _ _ hH2
      have havg := tendsto_avgDistCurveEnergy_of_weakStar hK hμ_supp hμs_supp hweak lam hp
        (tendsto_const_nhds (x := φ))
      have hlim : Tendsto (fun n ↦ curvPenalizedEnergy (μs n) lam eps p φ) atTop
          (𝓝 (curvPenalizedEnergy μ lam eps p φ)) := by
        rw [hEq, curvPenalizedEnergy_of_memH2 _ _ _ _ hH2]
        exact (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
          (havg.add_const (eps * φ.curvatureSqIntegral))
      exact le_of_eq hlim.limsup_eq
    · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ hH2]
      exact le_top

/-! ### Escaping-mass counterexample showing necessity of uniform compact support in Lemma 2.8 -/

/-- Sequence of 2-point probability measures `(1 - 1/(n+2)) δ₀ + (1/(n+2)) δ_{(n+2, 0)}` on `ℝ²`
converging weakly-* to `δ₀` without uniform compact support. -/
noncomputable def escapingMassMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (1 - 1 / (n + 2 : ℝ)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (n + 2 : ℝ)) • Measure.dirac ((n + 2 : ℝ) • EuclideanSpace.single 0 1)

theorem escapingMassMeasure_def :
    escapingMassMeasure = fun n : ℕ ↦
      ENNReal.ofReal (1 - 1 / (n + 2 : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (n + 2 : ℝ)) •
          Measure.dirac ((n + 2 : ℝ) • EuclideanSpace.single 0 1) := by
  rfl

private theorem escapingMass_coeff_bounds (n : ℕ) :
    0 ≤ 1 / (n + 2 : ℝ) ∧ 0 ≤ 1 - 1 / (n + 2 : ℝ) := by
  have h2 : (1 : ℝ) ≤ n + 2 := by linarith
  exact ⟨by positivity, sub_nonneg.2 (div_le_one_of_le₀ h2 (by positivity))⟩

private theorem integral_escapingMassMeasure (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂(escapingMassMeasure n) =
      (1 - 1 / (n + 2 : ℝ)) * f 0 +
        (1 / (n + 2 : ℝ)) * f ((n + 2 : ℝ) • EuclideanSpace.single 0 1) := by
  rw [escapingMassMeasure_def]
  have ⟨h1, h2⟩ := escapingMass_coeff_bounds n
  have ha : Integrable f (ENNReal.ofReal (1 - 1 / (n + 2 : ℝ)) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f
      (ENNReal.ofReal (1 / (n + 2 : ℝ)) •
        Measure.dirac ((n + 2 : ℝ) • EuclideanSpace.single 0 1)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h1,
    smul_eq_mul, smul_eq_mul]

/-- **Counterexample (necessity of uniform compact support in Lemma 2.8)**: each
`escapingMassMeasure n` is a compactly supported probability measure on `ℝ²` and
`escapingMassMeasure n ⇀* δ₀`, yet `ℰ_{μ_n}^{1,1,2}` fails to `Γ`-converge to
`ℰ_{δ₀}^{1,1,2}`. -/
theorem escapingMassSeq_refutes_gamma_without_uniform_support :
    (∀ n, IsProbabilityMeasure (escapingMassMeasure n)) ∧
    (∀ n, IsCompact (escapingMassMeasure n).support) ∧
    (∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(escapingMassMeasure n)) atTop
        (𝓝 (∫ x, f x ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))))) ∧
    ¬ TauCeti.TendstoGamma (fun n ↦ curvPenalizedEnergy (escapingMassMeasure n) 1 1 2)
      (curvPenalizedEnergy (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 1 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_⟩
    rw [escapingMassMeasure_def]
    have ⟨h1, h2⟩ := escapingMass_coeff_bounds n
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add h2 h1, sub_add_cancel, ENNReal.ofReal_one]
  · intro n
    let xn : EuclideanSpace ℝ (Fin 2) := (n + 2 : ℝ) • EuclideanSpace.single 0 1
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {0, xn}
    have hS : S.Finite := (Set.finite_singleton xn).insert 0
    have h0 : escapingMassMeasure n Sᶜ = 0 := by
      rw [escapingMassMeasure_def]
      simp [S, xn]
    exact (hS.subset (support_subset_of_finite hS h0)).isCompact
  · intro f
    rw [integral_dirac]
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) *
        (f (((n : ℝ) + 2) • EuclideanSpace.single 0 1) - f 0)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hinv : Tendsto (fun n : ℕ ↦ (2 * ‖f‖) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp : (fun n : ℕ ↦ (2 * ‖f‖) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ (2 * ‖f‖) * ((Nat.cast ∘ fun a : ℕ ↦ a + 2) n)⁻¹ := by
          funext n; simp [div_eq_mul_inv]
        rw [hcomp]
        simpa only [mul_zero, Pi.inv_apply] using
          ((tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 2)).inv_tendsto_atTop.const_mul (2 * ‖f‖))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hinv
      rw [sub_zero, norm_mul, Real.norm_of_nonneg (by positivity), one_div,
        ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖f (((n : ℝ) + 2) • EuclideanSpace.single 0 1) - f 0‖
          ≤ ‖f (((n : ℝ) + 2) • EuclideanSpace.single 0 1)‖ + ‖f 0‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    have heq : (fun n : ℕ ↦ ∫ x, f x ∂(escapingMassMeasure n)) =
        fun n : ℕ ↦ f 0 + (1 / ((n : ℝ) + 2)) *
          (f (((n : ℝ) + 2) • EuclideanSpace.single 0 1) - f 0) := funext fun n ↦ by
      rw [integral_escapingMassMeasure]; ring
    rw [heq]
    simpa only [add_zero] using tendsto_const_nhds.add h0
  · intro hΓ
    set φ₀ : ArcLengthCurve 2 := ArcLengthCurve.singleton 0
    have hφ₀_val :
        curvPenalizedEnergy (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 1 2 φ₀ = 0 := by
      rw [curvPenalizedEnergy_singleton, integral_dirac, dist_self,
        Real.zero_rpow (by norm_num), EReal.coe_zero]
    obtain ⟨φs, hφ_lim, hsup⟩ := hΓ.exists_tendsto_limsup_le φ₀
    rw [hφ₀_val] at hsup
    have hev_lt :
        ∀ᶠ n in atTop, curvPenalizedEnergy (escapingMassMeasure n) 1 1 2 (φs n) < (1 : EReal) :=
      Filter.eventually_lt_of_limsup_lt (hsup.trans_lt (by norm_num : (0 : EReal) < 1))
    have hev_dist : ∀ᶠ n in atTop, dist (φs n) φ₀ < 1 :=
      (tendsto_order.1 (tendsto_iff_dist_tendsto_zero.1 hφ_lim)).2 1 zero_lt_one
    obtain ⟨n, hn_ge, hn_lt, hn_dist⟩ :=
      (eventually_ge_atTop 1 |>.and (hev_lt.and hev_dist)).exists
    have hH2 : (φs n).MemH2 :=
      curvPenalizedEnergy_lt_top_iff.1 (hn_lt.trans (EReal.coe_lt_top 1))
    let xn : EuclideanSpace ℝ (Fin 2) := (n + 2 : ℝ) • EuclideanSpace.single 0 1
    have hxn_norm : ‖xn‖ = (n + 2 : ℝ) := by
      have he := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
      dsimp only [xn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he, mul_one]
    have hdist_xn : (n + 1 : ℝ) ≤ infDist xn (φs n).curveImage := by
      refine (le_infDist (φs n).curveImage_nonempty).2 fun y hy ↦ ?_
      have hy_norm : ‖y‖ < 1 := by
        have hhd := abs_infDist_sub_infDist_le_hausdorffDist
          (φs n).curveImage_nonempty (φs n).isCompact_curveImage.isBounded
          φ₀.curveImage_nonempty φ₀.isCompact_curveImage.isBounded y
        have hle := hhd.trans_lt
          ((hausdorffDist_curveImage_le_dist (φs n) φ₀).trans_lt hn_dist)
        rw [infDist_zero_of_mem hy, ArcLengthCurve.curveImage_singleton, infDist_singleton,
          dist_zero_right, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg y)] at hle
        exact hle
      rw [dist_eq_norm]
      have htri : ‖xn‖ - ‖y‖ ≤ ‖xn - y‖ := by
        linarith [norm_sub_norm_le xn y]
      linarith
    have hE_ge : (1 : ℝ) ≤
        avgDistCurveEnergy (escapingMassMeasure n) 1 2 (φs n) +
          1 * (φs n).curvatureSqIntegral := by
      rw [avgDistCurveEnergy_def, integral_escapingMassMeasure]
      have hpow : (n + 1 : ℝ) ^ (2 : ℝ) ≤ infDist xn (φs n).curveImage ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdist_xn (by norm_num)
      have hterm1 : 0 ≤ (1 - 1 / (n + 2 : ℝ)) * infDist 0 (φs n).curveImage ^ (2 : ℝ) :=
        mul_nonneg (escapingMass_coeff_bounds n).2 (Real.rpow_nonneg infDist_nonneg _)
      have hterm2 : (1 : ℝ) ≤ (1 / (n + 2 : ℝ)) * infDist xn (φs n).curveImage ^ (2 : ℝ) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge
        have hnum : (n + 2 : ℝ) ≤ (n + 1 : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          push_cast
          nlinarith [hn1]
        have hdiv : (1 : ℝ) ≤ (1 / (n + 2 : ℝ)) * (n + 1 : ℝ) ^ (2 : ℝ) := by
          rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
          exact hnum
        exact hdiv.trans (mul_le_mul_of_nonneg_left hpow (escapingMass_coeff_bounds n).1)
      linarith [(φs n).length_nonneg, (φs n).curvatureSqIntegral_nonneg]
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hH2, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hn_lt
    linarith

end Papers.arxiv_2012_14532
