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

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2012_14532.CurvatureSemicontinuity
public import Papers.arxiv_2012_14532.VelocityCompactness
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Existence and A Priori Bounds for Minimizers (Lemma 2.3, Theorem 2.4, Lemma 2.5)

Sublevel compactness in `(𝒞, m)` (Lemma 2.3 / `\label{C closed}`), unconditional existence of
minimizers for `ℰ_μ^{λ,ε,p}` (Theorem 2.4 / `\label{ext}`), a priori length, curvature, and
confinement bounds (Lemma 2.5 / `\label{comp}`), and sharp counterexamples for `μ = 0` in Lemma 2.3
and non-probability finite measures in Lemma 2.5 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.14532».isCompact_thickenedSupport`: compactness of the closed `r`-neighborhood
  `{x | infDist x K ≤ r}` of a nonempty compact set `K ⊆ ℝ^d`.
- `Papers.«arxiv-2012.14532».exists_mem_curveImage_mem_thickenedSupport`: every curve with
  `∫ d(x, Γ_φ)^p dμ ≤ R^p μ(ℝ^d)` meets `(supp μ)_R` when `μ ≠ 0`.
- `Papers.«arxiv-2012.14532».exists_subseq_tendsto_of_curvPenalizedEnergy_le`: Lemma 2.3
  (`\label{C closed}`), subsequential compactness of sublevel sets `{ℰ_μ^{λ,ε,p} ≤ M}` in `𝒞`.
- `Papers.«arxiv-2012.14532».shiftingUnitSegments_not_tendsto_of_zero_measure`: counterexample
  showing `μ ≠ 0` is essential in Lemma 2.3.
- `Papers.«arxiv-2012.14532».exists_isMinOn_curvPenalizedEnergy`: Theorem 2.4 (`\label{ext}`),
  existence of an `H²` minimizer of `ℰ_μ^{λ,ε,p}` on `𝒞`.
- `Papers.«arxiv-2012.14532».minimizer_length_curvature_confinement_bounds` and
  `paper_minimizer_bounds_of_isProbabilityMeasure`: Lemma 2.5 (`\label{comp}`), repaired for
  general finite measures via the factor `μ.real Set.univ` and specialized to
  `[IsProbabilityMeasure]`.
- `Papers.«arxiv-2012.14532».twoPointMass_refutes_unadjusted_length_bound`: finite-measure
  counterexample (`μ(ℝ²) = 4`) exceeding the unadjusted probability-measure length bound
  `(diam supp μ)^p / λ`.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.3 (`\label{C closed}`, lines 1153–1251)
- `curve-pen-arXiv.tex`, Theorem 2.4 (`\label{ext}`, lines 1258–1308)
- `curve-pen-arXiv.tex`, Lemma 2.5 (`\label{comp}`, lines 1310–1345)

## Formalization notes

- Lemma 2.3 (`\label{C closed}`) omits the hypothesis `μ ≠ 0` (witnessed by
  `shiftingUnitSegments_not_tendsto_of_zero_measure`).
- Lemma 2.5 (`\label{comp}`) omits the total-mass factor `μ(ℝ^d)` in the upper bounds for
  general finite measures (witnessed by `twoPointMass_refutes_unadjusted_length_bound`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real Topology

/-! ### Private geometric, energy, and segment helpers -/

private theorem tendsto_apply_of_tendsto_continuousMap {α X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup Y] {l : Filter α} {F : α → C(X, Y)} {f : C(X, Y)}
    (h : Tendsto F l (𝓝 f)) (x : X) : Tendsto (fun n ↦ F n x) l (𝓝 (f x)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ContinuousMap.norm_coe_le_norm (F n - f) x) (tendsto_iff_norm_sub_tendsto_zero.1 h)

private theorem toConstSpeedMap_eq_toContinuousMap {d : ℕ} (φ : ArcLengthCurve d) :
    φ.toConstSpeed.toContinuousMap = φ.toConstSpeedMap :=
  ContinuousMap.ext fun t ↦ by
    rw [ConstSpeedCurve.toContinuousMap_apply, ArcLengthCurve.toConstSpeedMap_apply,
      ArcLengthCurve.toConstSpeed_apply_of_mem _ t.2]

private theorem measureReal_univ_pos_of_ne_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    0 < μ.real univ :=
  ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.1 hμ) (measure_ne_top μ univ)

private theorem dist_le_length_of_mem_curveImage {d : ℕ} (φ : ArcLengthCurve d)
    {y y₀ : EuclideanSpace ℝ (Fin d)} (hy : y ∈ φ.curveImage) (hy₀ : y₀ ∈ φ.curveImage) :
    dist y y₀ ≤ φ.length := by
  rw [ArcLengthCurve.curveImage_def] at hy hy₀
  rcases hy with ⟨s, hs, rfl⟩
  rcases hy₀ with ⟨t, ht, rfl⟩
  have hnorm : dist (φ s) (φ t) ≤ |s - t| := by
    rw [dist_eq_norm]
    exact φ.norm_apply_sub_le t s
  have habs : |s - t| ≤ φ.domainLen :=
    abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  exact hnorm.trans (habs.trans_eq φ.length_eq_domainLen.symm)

private theorem curvPenalizedEnergy_nonneg {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {lam eps p : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 ≤ eps) (φ : ArcLengthCurve d) :
    (0 : EReal) ≤ curvPenalizedEnergy μ lam eps p φ := by
  by_cases h : φ.MemH2
  · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ h, avgDistCurveEnergy_def, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have hint : 0 ≤ ∫ x, infDist x φ.curveImage ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg infDist_nonneg p
    linarith [mul_nonneg hlam φ.length_nonneg, mul_nonneg heps φ.curvatureSqIntegral_nonneg]
  · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ h]
    exact le_top

private theorem hasDerivAt_shift_fin2 (x₀ t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![x₀ + r, (0 : ℝ)])
      (WithLp.toLp 2 ![(1 : ℝ), 0]) t := by
  have h1 := ((hasDerivAt_id' t).const_add x₀).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hfun : (fun r : ℝ ↦ (x₀ + r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      fun r ↦ WithLp.toLp 2 ![x₀ + r, (0 : ℝ)] := funext fun r ↦ by
    ext i
    fin_cases i <;> simp
  have hv : (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
      WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp
  rwa [hfun, hv] at h1

private noncomputable def horizontalSegment (x₀ L : ℝ) (hL : 0 ≤ L) : ArcLengthCurve 2 where
  domainLen := L
  domainLen_nonneg := hL
  toFun t := WithLp.toLp 2 ![x₀ + (projIcc 0 L hL t : ℝ), 0]
  eq_projIcc t := by
    have hidem : (projIcc 0 L hL (projIcc 0 L hL t : ℝ) : ℝ) = (projIcc 0 L hL t : ℝ) :=
      congrArg Subtype.val (projIcc_of_mem hL (projIcc 0 L hL t).2)
    rw [hidem]
  lipschitzOn := by
    refine ⟨1, fun s hs t ht ↦ ?_⟩
    simp only [projIcc_of_mem hL hs, projIcc_of_mem hL ht, edist_dist, dist_eq_norm,
      ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : WithLp.toLp 2 ![x₀ + s, (0 : ℝ)] - WithLp.toLp 2 ![x₀ + t, 0] =
        WithLp.toLp 2 ![s - t, 0] := by
      ext i
      fin_cases i <;> simp
    rw [hsub]
    have hsq : ‖WithLp.toLp 2 ![s - t, (0 : ℝ)]‖ ^ 2 = |s - t| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hle : ‖WithLp.toLp 2 ![s - t, (0 : ℝ)]‖ ≤ |s - t| := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s - t, (0 : ℝ)]), abs_nonneg (s - t)]
    simpa [Real.dist_eq] using hle
  unit_speed := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have heq : (fun r : ℝ ↦ WithLp.toLp 2 ![x₀ + (projIcc 0 L hL r : ℝ), 0]) =ᶠ[𝓝 t]
        fun r : ℝ ↦ WithLp.toLp 2 ![x₀ + r, 0] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [projIcc_of_mem hL (Ioo_subset_Icc_self hr)]
    rw [heq.deriv_eq, (hasDerivAt_shift_fin2 x₀ t).deriv]
    have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]

private theorem horizontalSegment_domainLen (x₀ L : ℝ) (hL : 0 ≤ L) :
    (horizontalSegment x₀ L hL).domainLen = L := by
  rfl

private theorem horizontalSegment_length (x₀ L : ℝ) (hL : 0 ≤ L) :
    (horizontalSegment x₀ L hL).length = L := by
  rw [ArcLengthCurve.length_eq_domainLen, horizontalSegment_domainLen]

private theorem horizontalSegment_apply_of_mem (x₀ L : ℝ) (hL : 0 ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    horizontalSegment x₀ L hL t = WithLp.toLp 2 ![x₀ + t, 0] := by
  change WithLp.toLp 2 ![x₀ + (projIcc 0 L hL t : ℝ), 0] = _
  rw [projIcc_of_mem hL ht]

private theorem memH2_horizontalSegment (x₀ L : ℝ) (hL : 0 ≤ L) :
    (horizontalSegment x₀ L hL).MemH2 := by
  rw [ArcLengthCurve.memH2_def]
  intro hLpos i
  rw [horizontalSegment_length] at hLpos ⊢
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let g : ℝ → ℝ := fun t ↦ if i = 0 then x₀ + t else 0
  have hg : ContDiff ℝ 2 g := by
    fin_cases i
    · exact contDiff_const.add contDiff_id
    · exact contDiff_const
  obtain ⟨w, hw, -, -⟩ := Wkp.exists_two_of_contDiffOn hg.contDiffOn
    (memLp_of_continuousOn_Icc hg.continuous.continuousOn 2)
    (memLp_of_continuousOn_Icc (hg.continuous_deriv (by norm_num)).continuousOn 2)
    (memLp_of_continuousOn_Icc (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn 2)
  refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun t ht ↦ ?_))⟩
  fin_cases i
  · change x₀ + t = x₀ + (projIcc 0 L hL t : ℝ)
    rw [projIcc_of_mem hL (Ioo_subset_Icc_self ht)]
  · rfl

private theorem curvatureSqIntegral_horizontalSegment (x₀ L : ℝ) (hL : 0 ≤ L) :
    (horizontalSegment x₀ L hL).curvatureSqIntegral = 0 := by
  rw [ArcLengthCurve.curvatureSqIntegral_def, horizontalSegment_length]
  have hae : (fun t ↦ ‖(horizontalSegment x₀ L hL).curvatureVec t‖ ^ 2)
      =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hd_nhds : (fun s : ℝ ↦ ‖deriv (horizontalSegment x₀ L hL) s‖⁻¹ •
        deriv (horizontalSegment x₀ L hL) s) =ᶠ[𝓝 t]
        fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have heq : (horizontalSegment x₀ L hL : ℝ → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 s]
          fun r ↦ WithLp.toLp 2 ![x₀ + r, 0] := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact horizontalSegment_apply_of_mem x₀ L hL (Ioo_subset_Icc_self hr)
      have hd : deriv (horizontalSegment x₀ L hL) s = WithLp.toLp 2 ![(1 : ℝ), 0] := by
        rw [heq.deriv_eq, (hasDerivAt_shift_fin2 x₀ s).deriv]
      have hnorm : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]
      rw [hd, hnorm, inv_one, one_smul]
    rw [ArcLengthCurve.curvatureVec_def, hd_nhds.deriv_eq, deriv_const']
    simp
  rw [integral_congr_ae hae, integral_zero]

/-! ### Thickened support compactness and curve intersection -/

/-- The closed `r`-neighborhood `{x | infDist x K ≤ r}` of a nonempty compact set `K ⊆ ℝ^d` is
compact. -/
theorem isCompact_thickenedSupport {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hK : IsCompact K) {r : ℝ} (_hr : 0 ≤ r) :
    IsCompact {x | infDist x K ≤ r} := by
  have hclosed : IsClosed {x | infDist x K ≤ r} :=
    isClosed_le (continuous_infDist_pt K) continuous_const
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hsub : {x | infDist x K ≤ r} ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + R₀) := by
    intro x hx
    obtain ⟨y, hyK, hy⟩ := hK.exists_infDist_eq_dist hKne x
    have hxy : dist x y ≤ r := hy ▸ hx
    have hy0 : dist y 0 ≤ R₀ := mem_closedBall.1 (hR₀ hyK)
    have hx0 : dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
    rw [mem_closedBall]
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    ((isBounded_closedBall).subset hsub)

/-- If `μ ≠ 0` is a compactly supported finite measure and `∫ d(x, Γ_φ)^p dμ ≤ R^p μ(ℝ^d)` for
`p > 0` and `R ≥ 0`, then `Γ_φ` intersects `(supp μ)_R`. -/
theorem exists_mem_curveImage_mem_thickenedSupport {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hsupp : IsCompact μ.support) {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    {φ : ArcLengthCurve d} (hle : (∫ x, infDist x φ.curveImage ^ p ∂μ) ≤ R ^ p * μ.real univ) :
    (φ.curveImage ∩ thickenedSupport μ R).Nonempty := by
  by_contra hempty
  have hgt : ∀ x ∈ μ.support, 0 < infDist x φ.curveImage ^ p - R ^ p := by
    intro x hx
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      φ.isCompact_curveImage.exists_infDist_eq_dist φ.curveImage_nonempty x
    have hy_not : y ∉ thickenedSupport μ R := fun hyR ↦ hempty ⟨y, hy_mem, hyR⟩
    rw [mem_thickenedSupport_iff, not_le] at hy_not
    have hinf_le : infDist y μ.support ≤ dist y x := infDist_le_dist_of_mem hx
    have hRlt : R < infDist x φ.curveImage := by
      rw [hy_dist, dist_comm]
      exact hy_not.trans_le hinf_le
    exact sub_pos.2 (Real.rpow_lt_rpow hR hRlt hp)
  have hint_p : Integrable (fun x ↦ infDist x φ.curveImage ^ p) μ :=
    integrable_infDist_rpow hsupp hp.le φ.curveImage
  have hint_diff : Integrable (fun x ↦ infDist x φ.curveImage ^ p - R ^ p) μ :=
    hint_p.sub (integrable_const _)
  have hae_pos : ∀ᵐ x ∂μ, 0 < infDist x φ.curveImage ^ p - R ^ p := by
    filter_upwards [μ.support_mem_ae] with x hx using hgt x hx
  have hae_nn : 0 ≤ᵐ[μ] fun x ↦ infDist x φ.curveImage ^ p - R ^ p :=
    hae_pos.mono fun _ h ↦ h.le
  have hint_le : ∫ x, (infDist x φ.curveImage ^ p - R ^ p) ∂μ ≤ 0 := by
    rw [integral_sub hint_p (integrable_const _), integral_const, smul_eq_mul, mul_comm]
    linarith
  have hint_eq : ∫ x, (infDist x φ.curveImage ^ p - R ^ p) ∂μ = 0 :=
    le_antisymm hint_le (integral_nonneg_of_ae hae_nn)
  have hae_zero : (fun x ↦ infDist x φ.curveImage ^ p - R ^ p) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).1 hint_eq
  have hae_false : ∀ᵐ _x ∂μ, False := by
    filter_upwards [hae_pos, hae_zero] with x hx0 hxeq
    exact (ne_of_gt hx0) hxeq
  have hμ0 : μ univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hae_false
  exact hμ (Measure.measure_univ_eq_zero.1 hμ0)

/-! ### Lemma 2.3 (`\label{C closed}`): sublevel compactness and `μ = 0` counterexample -/

/-- **Lemma 2.3 (`\label{C closed}`)**: For a nonzero compactly supported finite measure `μ` and
parameters `λ, ε > 0`, `p ≥ 1`, every sequence in `𝒞 ∩ {ℰ_μ^{λ,ε,p} ≤ M}` admits a subsequence
converging in `(𝒞, m)` to an `H²` curve. -/
theorem exists_subseq_tendsto_of_curvPenalizedEnergy_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hsupp : IsCompact μ.support)
    {lam eps p M : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φs : ℕ → ArcLengthCurve d}
    (hbound : ∀ n, curvPenalizedEnergy μ lam eps p (φs n) ≤ (M : EReal)) :
    ∃ (σ : ℕ → ℕ) (φ : ArcLengthCurve d),
      StrictMono σ ∧ φ.MemH2 ∧ Tendsto (fun k ↦ φs (σ k)) atTop (𝓝 φ) := by
  have hH2 : ∀ n, (φs n).MemH2 := fun n ↦
    curvPenalizedEnergy_lt_top_iff.1 ((hbound n).trans_lt (EReal.coe_lt_top M))
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hineq : ∀ n, (∫ x, infDist x (φs n).curveImage ^ p ∂μ) +
      lam * (φs n).length + eps * (φs n).curvatureSqIntegral ≤ M₀ := fun n ↦ by
    have hle := hbound n
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (hH2 n), avgDistCurveEnergy_def,
      EReal.coe_le_coe_iff] at hle
    exact hle.trans (le_max_left M 0)
  have hlen_le : ∀ n, (φs n).length ≤ M₀ / lam := fun n ↦ by
    have hint_nn : 0 ≤ ∫ x, infDist x (φs n).curveImage ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg infDist_nonneg p
    have hcurv_nn : 0 ≤ eps * (φs n).curvatureSqIntegral :=
      mul_nonneg heps.le (φs n).curvatureSqIntegral_nonneg
    rw [le_div_iff₀ hlam, mul_comm]
    linarith [hineq n]
  have hcurv_le : ∀ n, (φs n).curvatureSqIntegral ≤ M₀ / eps := fun n ↦ by
    have hint_nn : 0 ≤ ∫ x, infDist x (φs n).curveImage ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg infDist_nonneg p
    have hlen_nn : 0 ≤ lam * (φs n).length := mul_nonneg hlam.le (φs n).length_nonneg
    rw [le_div_iff₀ heps, mul_comm]
    linarith [hineq n]
  have hint_le : ∀ n, ∫ x, infDist x (φs n).curveImage ^ p ∂μ ≤ M₀ := fun n ↦ by
    have hlen_nn : 0 ≤ lam * (φs n).length := mul_nonneg hlam.le (φs n).length_nonneg
    have hcurv_nn : 0 ≤ eps * (φs n).curvatureSqIntegral :=
      mul_nonneg heps.le (φs n).curvatureSqIntegral_nonneg
    linarith [hineq n]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos_of_ne_zero hμ
  set R₀ : ℝ := (M₀ / μ.real univ) ^ (1 / p)
  have hR₀_nn : 0 ≤ R₀ := Real.rpow_nonneg (div_nonneg hM₀_nn hμ_pos.le) _
  have hR₀_pow : R₀ ^ p * μ.real univ = M₀ := by
    dsimp only [R₀]
    rw [← Real.rpow_mul (div_nonneg hM₀_nn hμ_pos.le), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one, div_mul_cancel₀ _ hμ_pos.ne']
  set R : ℝ := R₀ + M₀ / lam
  have hR_nn : 0 ≤ R := add_nonneg hR₀_nn (div_nonneg hM₀_nn hlam.le)
  set K : Set (EuclideanSpace ℝ (Fin d)) := thickenedSupport μ R
  have hK : IsCompact K := by
    rw [show K = {x | infDist x μ.support ≤ R} from thickenedSupport_def μ R]
    exact isCompact_thickenedSupport (Measure.nonempty_support hμ) hsupp hR_nn
  have hK_mem : ∀ n, (φs n).curveImage ⊆ K := fun n y hy ↦ by
    obtain ⟨y₀, hy₀_curve, hy₀_supp⟩ := exists_mem_curveImage_mem_thickenedSupport hμ hsupp
      hp_pos hR₀_nn ((hint_le n).trans_eq hR₀_pow.symm)
    rw [mem_thickenedSupport_iff] at hy₀_supp ⊢
    calc
      infDist y μ.support ≤ infDist y₀ μ.support + dist y y₀ := infDist_le_infDist_add_dist
      _ ≤ R₀ + (φs n).length :=
        add_le_add hy₀_supp (dist_le_length_of_mem_curveImage _ hy hy₀_curve)
      _ ≤ R := by linarith [hlen_le n]
  by_cases hvan : ∃ σ₁ : ℕ → ℕ, StrictMono σ₁ ∧
      Tendsto (fun k ↦ (φs (σ₁ k)).length) atTop (𝓝 0)
  · rcases hvan with ⟨σ₁, hσ₁, hlen_lim⟩
    let y : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ φs (σ₁ k) 0
    have hy_mem : ∀ k, y k ∈ K := fun k ↦ hK_mem (σ₁ k) (by
      rw [ArcLengthCurve.curveImage_def]
      exact ⟨0, left_mem_Icc.2 (φs (σ₁ k)).domainLen_nonneg, rfl⟩)
    obtain ⟨z, -, σ₂, hσ₂, hz_lim⟩ := hK.tendsto_subseq hy_mem
    let σ : ℕ → ℕ := σ₁ ∘ σ₂
    refine ⟨σ, ArcLengthCurve.singleton z, hσ₁.comp hσ₂, ArcLengthCurve.memH2_singleton z, ?_⟩
    rw [tendsto_arcLengthCurve_iff]
    refine ⟨by simpa only [ArcLengthCurve.singleton_length, Function.comp_def, σ] using
      hlen_lim.comp hσ₂.tendsto_atTop, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_lim : Tendsto (fun j ↦ (φs (σ j)).length + ‖y (σ₂ j) - z‖) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_def, σ] using
        (hlen_lim.comp hσ₂.tendsto_atTop).add (tendsto_iff_norm_sub_tendsto_zero.1 hz_lim)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hsum_lim
    rw [norm_preferredOrientation_sub_eq_min]
    refine (min_le_left _ _).trans ?_
    rw [ContinuousMap.norm_le _ (add_nonneg (φs (σ j)).length_nonneg (norm_nonneg _))]
    intro t
    rw [ContinuousMap.sub_apply, ArcLengthCurve.toConstSpeedMap_apply,
      ArcLengthCurve.toConstSpeedMap_apply, ArcLengthCurve.singleton_length, mul_zero,
      ArcLengthCurve.singleton_apply]
    have h1 : ‖φs (σ j) (t.1 * (φs (σ j)).length) - φs (σ j) 0‖ ≤ (φs (σ j)).length := by
      refine ((φs (σ j)).norm_apply_sub_le 0 (t.1 * (φs (σ j)).length)).trans ?_
      rw [sub_zero, abs_of_nonneg (mul_nonneg t.2.1 (φs (σ j)).length_nonneg)]
      exact mul_le_of_le_one_left (φs (σ j)).length_nonneg t.2.2
    have htri : ‖φs (σ j) (t.1 * (φs (σ j)).length) - z‖ ≤
        ‖φs (σ j) (t.1 * (φs (σ j)).length) - φs (σ j) 0‖ + ‖y (σ₂ j) - z‖ := by
      simpa [y, σ] using norm_sub_le_norm_sub_add_norm_sub
        (φs (σ j) (t.1 * (φs (σ j)).length)) (φs (σ j) 0) z
    exact htri.trans (add_le_add h1 le_rfl)
  · have hlower : ∃ N₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N₀, c ≤ (φs n).length := by
      by_contra hno
      push Not at hno
      have hstep : ∀ k m : ℕ, ∃ n ≥ m, (φs n).length < 1 / (k + 1 : ℝ) := fun k m ↦
        hno m (1 / (k + 1 : ℝ)) (by positivity)
      let σ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
        fun k prev ↦ Classical.choose (hstep (k + 1) (prev + 1))
      have hσ₁_mono : StrictMono σ₁ := strictMono_nat_of_lt_succ fun k ↦
        (Nat.lt_succ_self _).trans_le (Classical.choose_spec (hstep (k + 1) (σ₁ k + 1))).1
      have hσ₁_lt : ∀ k, (φs (σ₁ k)).length < 1 / (k + 1 : ℝ) := fun k ↦ by
        cases k with
        | zero => exact (Classical.choose_spec (hstep 0 0)).2
        | succ k => exact (Classical.choose_spec (hstep (k + 1) (σ₁ k + 1))).2
      have hlim : Tendsto (fun k ↦ (φs (σ₁ k)).length) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ (φs (σ₁ k)).length_nonneg) (fun k ↦ (hσ₁_lt k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact hvan ⟨σ₁, hσ₁_mono, hlim⟩
    rcases hlower with ⟨N₀, c, hc, hN₀⟩
    let γs : ℕ → ConstSpeedCurve d := fun k ↦ (φs (k + N₀)).toConstSpeed
    have hγ_pos : ∀ k, 0 < (γs k).length := fun k ↦ by
      simp only [γs, ArcLengthCurve.length_toConstSpeed]
      exact hc.trans_le (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
    have hγ_H2 : ∀ k, (γs k).MemH2 := fun k ↦ by
      dsimp only [γs]
      rw [← (φs (k + N₀)).toConstSpeed.memH2_toArcLength_iff (hγ_pos k),
        ArcLengthCurve.toArcLength_toConstSpeed (by
          simpa only [γs, ArcLengthCurve.length_toConstSpeed] using hγ_pos k)]
      exact hH2 (k + N₀)
    have hγ_K : ∀ k, (γs k).curveImage ⊆ K := fun k ↦ by
      dsimp only [γs]
      rw [ArcLengthCurve.curveImage_toConstSpeed]
      exact hK_mem (k + N₀)
    have hγ_len : ∀ k, (γs k).length ≤ M₀ / lam := fun k ↦ by
      simp only [γs, ArcLengthCurve.length_toConstSpeed]
      exact hlen_le (k + N₀)
    set V : ℝ := (M₀ / lam) ^ 2 * Real.sqrt ((M₀ / eps) / c)
    have hγ_bv : ∀ k, HasVelocityVariationBound (γs k) V := fun k ↦ by
      obtain ⟨v, hv_ae, hv_var⟩ :=
        hasVelocityVariationBound_iff.1 ((γs k).hasVelocityVariationBound_of_memH2 (hγ_H2 k))
      refine hasVelocityVariationBound_iff.2 ⟨v, hv_ae, hv_var.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hlen_sq : (γs k).length ^ 2 ≤ (M₀ / lam) ^ 2 :=
        pow_le_pow_left₀ (γs k).length_nonneg (hγ_len k) 2
      have hcurv_k : (γs k).curvatureSqIntegral ≤ (M₀ / eps) / c := by
        dsimp only [γs]
        have hpos_k : 0 < (φs (k + N₀)).length := by
          simpa only [γs, ArcLengthCurve.length_toConstSpeed] using hγ_pos k
        rw [(φs (k + N₀)).curvatureSqIntegral_toConstSpeed hpos_k (hH2 (k + N₀))]
        exact div_le_div₀ (div_nonneg hM₀_nn heps.le) (hcurv_le (k + N₀)) hc
          (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
      exact mul_le_mul hlen_sq (Real.sqrt_le_sqrt hcurv_k)
        (Real.sqrt_nonneg _) (sq_nonneg _)
    obtain ⟨σ₀, γ, hσ₀, -, hunif, -, -, hlen_lim, -⟩ :=
      exists_subseq_constSpeedCurve_of_velocity_bv hK hγ_K hγ_len hγ_bv
    let σ : ℕ → ℕ := fun j ↦ σ₀ j + N₀
    let φ : ArcLengthCurve d := γ.toArcLength
    have hσ : StrictMono σ := (strictMono_id.add_const N₀).comp hσ₀
    have htend : Tendsto (fun j ↦ φs (σ j)) atTop (𝓝 φ) := by
      rw [tendsto_arcLengthCurve_iff]
      refine ⟨?_, ?_⟩
      · simpa only [φ, γs, σ, ConstSpeedCurve.length_toArcLength,
          ArcLengthCurve.length_toConstSpeed] using hlen_lim
      · have hmap_eq : ∀ j, (φs (σ j)).toConstSpeedMap = (γs (σ₀ j)).toContinuousMap :=
          fun j ↦ (toConstSpeedMap_eq_toContinuousMap (φs (σ j))).symm
        have hφ_eq : φ.toConstSpeedMap = γ.toContinuousMap := by
          rw [← toConstSpeedMap_eq_toContinuousMap φ]
          exact congrArg ConstSpeedCurve.toContinuousMap
            (ConstSpeedCurve.toConstSpeed_toArcLength γ)
        have hunif' : Tendsto (fun j ↦ (φs (σ j)).toConstSpeedMap) atTop
            (𝓝 φ.toConstSpeedMap) := by
          simpa only [hmap_eq, hφ_eq] using hunif
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hunif')
        rw [norm_preferredOrientation_sub_eq_min]
        exact min_le_left _ _
    exact ⟨σ, φ, hσ, (memH2_and_curvatureSqIntegral_le_of_tendsto htend
      (fun j ↦ hH2 (σ j)) (fun j ↦ hcurv_le (σ j))).1, htend⟩

/-- Horizontal unit-speed segment `t ↦ (n + t, 0)` on `[0, 1]` in `ℝ²`, witnessing the necessity
of `μ ≠ 0` in Lemma 2.3. -/
noncomputable def shiftingUnitSegment (n : ℕ) : ArcLengthCurve 2 :=
  horizontalSegment n 1 zero_le_one

@[simp]
theorem shiftingUnitSegment_domainLen (n : ℕ) : (shiftingUnitSegment n).domainLen = 1 :=
  horizontalSegment_domainLen n 1 zero_le_one

@[simp]
theorem shiftingUnitSegment_length (n : ℕ) : (shiftingUnitSegment n).length = 1 :=
  horizontalSegment_length n 1 zero_le_one

@[simp]
theorem shiftingUnitSegment_apply_of_mem (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shiftingUnitSegment n t = WithLp.toLp 2 ![(n : ℝ) + t, 0] :=
  horizontalSegment_apply_of_mem n 1 zero_le_one ht

private theorem shiftingUnitSegment_memH2 (n : ℕ) : (shiftingUnitSegment n).MemH2 :=
  memH2_horizontalSegment n 1 zero_le_one

private theorem shiftingUnitSegment_curvatureSqIntegral (n : ℕ) :
    (shiftingUnitSegment n).curvatureSqIntegral = 0 :=
  curvatureSqIntegral_horizontalSegment n 1 zero_le_one

/-- **Counterexample (`μ = 0` in Lemma 2.3)**: For the zero measure on `ℝ²`, the
translated unit segments `shiftingUnitSegment n` all have `ℰ_0^{1,1,1} = 1`, yet no subsequence
converges in `(𝒞, m)`. -/
theorem shiftingUnitSegments_not_tendsto_of_zero_measure :
    (∀ n : ℕ, curvPenalizedEnergy (0 : Measure (EuclideanSpace ℝ (Fin 2))) 1 1 1
      (shiftingUnitSegment n) = (1 : EReal)) ∧
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ φ : ArcLengthCurve 2,
      ¬ Tendsto (fun k ↦ shiftingUnitSegment (σ k)) atTop (𝓝 φ) := by
  refine ⟨fun n ↦ ?_, fun σ hσ φ htend ↦ ?_⟩
  · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (shiftingUnitSegment_memH2 n),
      avgDistCurveEnergy_def, integral_zero_measure, shiftingUnitSegment_length,
      shiftingUnitSegment_curvatureSqIntegral n]
    norm_num
  · have hunif := (tendsto_arcLengthCurve_iff.1 htend).2
    let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
    have hpt : Tendsto (fun k ↦ (preferredOrientation (shiftingUnitSegment (σ k)) φ t₀) 0)
        atTop (𝓝 ((φ.toConstSpeedMap t₀) 0)) :=
      ((EuclideanSpace.proj 0).continuous.tendsto _).comp
        (tendsto_apply_of_tendsto_continuousMap hunif t₀)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 hpt).2 ((φ.toConstSpeedMap t₀) 0 + 1) (by linarith))
    obtain ⟨m, hm⟩ := exists_nat_gt ((φ.toConstSpeedMap t₀) 0 + 1)
    set k := max K m
    have hk_le : (σ k : ℝ) ≤ (preferredOrientation (shiftingUnitSegment (σ k)) φ t₀) 0 := by
      rw [preferredOrientation_def]
      split_ifs
      · rw [ArcLengthCurve.toConstSpeedMap_apply, shiftingUnitSegment_length]
        dsimp only [t₀]
        rw [zero_mul, shiftingUnitSegment_apply_of_mem _ (left_mem_Icc.2 zero_le_one)]
        simp
      · rw [ArcLengthCurve.toConstSpeedMap_apply, ArcLengthCurve.reverse_apply,
          ArcLengthCurve.reverse_length, shiftingUnitSegment_length]
        dsimp only [t₀]
        rw [zero_mul, sub_zero, shiftingUnitSegment_apply_of_mem _ (right_mem_Icc.2 zero_le_one)]
        simp
    have hm_le : (m : ℝ) ≤ (σ k : ℝ) := by
      exact_mod_cast (le_max_right K m).trans (hσ.id_le k)
    linarith [hK k (le_max_left K m)]

/-! ### Theorem 2.4 (`\label{ext}`): existence of minimizers -/

/-- **Theorem 2.4 (`\label{ext}`)**: Given a compactly supported finite measure `μ` on `ℝ^d` and
parameters `λ, ε > 0`, `p ≥ 1`, the functional `ℰ_μ^{λ,ε,p}` attains its minimum on `𝒞` at an `H²`
curve. -/
theorem exists_isMinOn_curvPenalizedEnergy {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p) :
    ∃ φ : ArcLengthCurve d, φ.MemH2 ∧ IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ := by
  by_cases hμ : μ = 0
  · subst hμ
    refine ⟨ArcLengthCurve.singleton 0, ArcLengthCurve.memH2_singleton 0, fun ψ _ ↦ ?_⟩
    rw [curvPenalizedEnergy_singleton, integral_zero_measure, EReal.coe_zero]
    exact curvPenalizedEnergy_nonneg 0 hlam.le heps.le ψ
  · obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support hμ
    set S := range (curvPenalizedEnergy μ lam eps p)
    set m : EReal := sInf S
    have hm_nn : (0 : EReal) ≤ m := le_sInf fun y ⟨ψ, hy⟩ ↦
      hy ▸ curvPenalizedEnergy_nonneg μ hlam.le heps.le ψ
    have hm_ub : m ≤ ((diam μ.support ^ p * μ.real univ : ℝ) : EReal) :=
      (sInf_le (mem_range_self (ArcLengthCurve.singleton z₀))).trans
        (curvPenalizedEnergy_singleton_le hsupp lam eps (zero_le_one.trans hp) hz₀)
    have hm_ne_bot : m ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hm_nn)
    have hm_ne_top : m ≠ ⊤ := ne_of_lt (hm_ub.trans_lt (EReal.coe_lt_top _))
    have hm_coe : (m.toReal : EReal) = m := EReal.coe_toReal hm_ne_top hm_ne_bot
    have hseq : ∀ n : ℕ, ∃ ψ : ArcLengthCurve d,
        curvPenalizedEnergy μ lam eps p ψ ≤ ((m.toReal + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
      intro n
      have hm_lt : m < ((m.toReal + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
        conv_lhs => rw [← hm_coe]
        rw [EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      by_contra hno
      push Not at hno
      have hle : ((m.toReal + 1 / (n + 1 : ℝ) : ℝ) : EReal) ≤ m :=
        le_sInf fun y ⟨ψ, hy⟩ ↦ hy ▸ (hno ψ).le
      exact not_le_of_gt hm_lt hle
    choose φs hφs using hseq
    have hbound : ∀ n, curvPenalizedEnergy μ lam eps p (φs n) ≤ ((m.toReal + 1 : ℝ) : EReal) :=
      fun n ↦ (hφs n).trans (EReal.coe_le_coe_iff.2 (by
        have h1 : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith))
    obtain ⟨σ, φ, hσ, hφ_H2, htend⟩ :=
      exists_subseq_tendsto_of_curvPenalizedEnergy_le hμ hsupp hlam heps hp hbound
    have hlsc := lowerSemicontinuous_curvPenalizedEnergy hsupp lam heps (zero_le_one.trans hp)
    have hle_delta : ∀ δ : ℝ, 0 < δ →
        curvPenalizedEnergy μ lam eps p φ ≤ ((m.toReal + δ : ℝ) : EReal) := fun δ hδ ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
      have hclosed : IsClosed (curvPenalizedEnergy μ lam eps p ⁻¹'
          Iic ((m.toReal + δ : ℝ) : EReal)) :=
        (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) _
      refine hclosed.mem_of_tendsto htend (eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩)
      have hdiv : 1 / (σ k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
        gcongr
        exact_mod_cast hk.trans (hσ.id_le k)
      exact (hφs (σ k)).trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hφ_le_m : curvPenalizedEnergy μ lam eps p φ ≤ m := by
      rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, ← hm_coe, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h := hle_delta δ hδ
      rwa [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, EReal.coe_le_coe_iff] at h
    exact ⟨φ, hφ_H2, fun ψ _ ↦ hφ_le_m.trans (sInf_le (mem_range_self ψ))⟩

/-! ### Lemma 2.5 (`\label{comp}`): a priori bounds and finite-measure counterexample -/

/-- **Lemma 2.5 (`\label{comp}`, repaired for general finite measures)**: Any minimizer `φ` of
`ℰ_μ^{λ,ε,p}` (`λ, ε > 0`, `p ≥ 1`) for a compactly supported finite measure `μ` satisfies `φ ∈ H²`,
the length bound `L(φ) ≤ (diam supp μ)^p μ(ℝ^d) / λ`, the curvature bound
`∫ |κ_φ|² ≤ (diam supp μ)^p μ(ℝ^d) / ε`, and confinement `Γ_φ ⊆ (supp μ)_{diam supp μ +
(diam supp μ)^p μ(ℝ^d) / λ}`. -/
theorem minimizer_length_curvature_confinement_bounds {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ) :
    φ.MemH2 ∧
      φ.length ≤ diam μ.support ^ p * μ.real univ / lam ∧
      φ.curvatureSqIntegral ≤ diam μ.support ^ p * μ.real univ / eps ∧
      φ.curveImage ⊆
        thickenedSupport μ (diam μ.support + diam μ.support ^ p * μ.real univ / lam) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hle0 : curvPenalizedEnergy (0 : Measure (EuclideanSpace ℝ (Fin d))) lam eps p φ ≤
        (0 : EReal) := by
      simpa [curvPenalizedEnergy_singleton] using hmin (mem_univ (ArcLengthCurve.singleton 0))
    have hφ_H2 : φ.MemH2 :=
      curvPenalizedEnergy_lt_top_iff.1 (hle0.trans_lt (EReal.coe_lt_top 0))
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, avgDistCurveEnergy_def,
      integral_zero_measure, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle0
    have hlen_nn : 0 ≤ lam * φ.length := mul_nonneg hlam.le φ.length_nonneg
    have hcurv_nn : 0 ≤ eps * φ.curvatureSqIntegral :=
      mul_nonneg heps.le φ.curvatureSqIntegral_nonneg
    have hlen0 : φ.length = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlam) φ.length_nonneg
    have hcurv0 : φ.curvatureSqIntegral = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) heps) φ.curvatureSqIntegral_nonneg
    refine ⟨hφ_H2, by simp [hlen0], by simp [hcurv0], fun y _ ↦ ?_⟩
    rw [mem_thickenedSupport_iff, Measure.support_zero, infDist_empty, diam_empty]
    simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support hμ
    have hle_ub : curvPenalizedEnergy μ lam eps p φ ≤
        ((diam μ.support ^ p * μ.real univ : ℝ) : EReal) :=
      (hmin (mem_univ (ArcLengthCurve.singleton z₀))).trans
        (curvPenalizedEnergy_singleton_le hsupp lam eps (zero_le_one.trans hp) hz₀)
    have hφ_H2 : φ.MemH2 :=
      curvPenalizedEnergy_lt_top_iff.1 (hle_ub.trans_lt (EReal.coe_lt_top _))
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, avgDistCurveEnergy_def,
      EReal.coe_le_coe_iff] at hle_ub
    have hint_nn : 0 ≤ ∫ x, infDist x φ.curveImage ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg infDist_nonneg p
    have hlen_nn : 0 ≤ lam * φ.length := mul_nonneg hlam.le φ.length_nonneg
    have hcurv_nn : 0 ≤ eps * φ.curvatureSqIntegral :=
      mul_nonneg heps.le φ.curvatureSqIntegral_nonneg
    have hlen_le : φ.length ≤ diam μ.support ^ p * μ.real univ / lam := by
      rw [le_div_iff₀ hlam, mul_comm]
      linarith
    have hcurv_le : φ.curvatureSqIntegral ≤ diam μ.support ^ p * μ.real univ / eps := by
      rw [le_div_iff₀ heps, mul_comm]
      linarith
    have hint_le : ∫ x, infDist x φ.curveImage ^ p ∂μ ≤ diam μ.support ^ p * μ.real univ := by
      linarith
    refine ⟨hφ_H2, hlen_le, hcurv_le, fun y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀_curve, hy₀_supp⟩ := exists_mem_curveImage_mem_thickenedSupport hμ hsupp
      (zero_lt_one.trans_le hp) diam_nonneg hint_le
    rw [mem_thickenedSupport_iff] at hy₀_supp ⊢
    calc
      infDist y μ.support ≤ infDist y₀ μ.support + dist y y₀ := infDist_le_infDist_add_dist
      _ ≤ diam μ.support + φ.length :=
        add_le_add hy₀_supp (dist_le_length_of_mem_curveImage φ hy hy₀_curve)
      _ ≤ diam μ.support + diam μ.support ^ p * μ.real univ / lam :=
        add_le_add le_rfl hlen_le

/-- Probability-measure specialization of `minimizer_length_curvature_confinement_bounds`,
recovering the exact formulas in Lemma 2.5 (`\label{comp}`). -/
theorem paper_minimizer_bounds_of_isProbabilityMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ) :
    φ.MemH2 ∧
      φ.length ≤ diam μ.support ^ p / lam ∧
      φ.curvatureSqIntegral ≤ diam μ.support ^ p / eps ∧
      φ.curveImage ⊆ thickenedSupport μ (diam μ.support + diam μ.support ^ p / lam) := by
  simpa using minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin

/-- Unit-speed horizontal segment `t ↦ (-1 + t, 0)` on `[0, 2]` connecting `(-1, 0)` to `(1, 0)`.
-/
noncomputable def segAB : ArcLengthCurve 2 :=
  horizontalSegment (-1) 2 zero_le_two

@[simp]
theorem segAB_domainLen : segAB.domainLen = 2 :=
  horizontalSegment_domainLen (-1) 2 zero_le_two

@[simp]
theorem segAB_length : segAB.length = 2 :=
  horizontalSegment_length (-1) 2 zero_le_two

@[simp]
theorem segAB_apply_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    segAB t = WithLp.toLp 2 ![-1 + t, 0] :=
  horizontalSegment_apply_of_mem (-1) 2 zero_le_two ht

private theorem segAB_memH2 : segAB.MemH2 :=
  memH2_horizontalSegment (-1) 2 zero_le_two

private theorem segAB_curvatureSqIntegral : segAB.curvatureSqIntegral = 0 :=
  curvatureSqIntegral_horizontalSegment (-1) 2 zero_le_two

/-- **Finite-measure counterexample to the unadjusted length bound in Lemma 2.5**: For the two-point
mass `μ = 2 δ_{(-1,0)} + 2 δ_{(1,0)}` (`μ(ℝ²) = 4`), `λ = 3/2`, `ε = 1`, `p = 1`, the segment
`segAB` minimizes `ℰ_μ^{3/2, 1, 1}` on `𝒞` with length `2 > 4/3 = (diam supp μ)^1 / λ`. -/
theorem twoPointMass_refutes_unadjusted_length_bound :
    let pA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let pB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (2 : ℝ≥0∞) • Measure.dirac pA + (2 : ℝ≥0∞) • Measure.dirac pB
    IsFiniteMeasure μ ∧ IsCompact μ.support ∧ segAB.MemH2 ∧
      IsMinOn (curvPenalizedEnergy μ (3 / 2) 1 1) univ segAB ∧
      diam μ.support ^ (1 : ℝ) / (3 / 2 : ℝ) < segAB.length := by
  dsimp only
  let pA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let pB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ≥0∞) • Measure.dirac pA + (2 : ℝ≥0∞) • Measure.dirac pB
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨by simp, by simp⟩
  have hsupp_eq : μ.support = {pA, pB} := by
    refine Subset.antisymm ?_ ?_
    · refine Measure.support_subset_of_isClosed (Set.toFinite ({pA, pB} : Set _)).isClosed ?_
      rw [mem_ae_iff]
      simp [μ]
    · intro x hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      rcases mem_insert_iff.1 hx with rfl | hx'
      · have hxU : pA ∈ U := mem_of_mem_nhds hU
        have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) * Measure.dirac pA U := by
          rw [Measure.dirac_apply_of_mem hxU, mul_one]
          norm_num
        exact hpos.trans_le (le_add_right le_rfl)
      · rw [mem_singleton_iff.1 hx'] at hU
        have hxU : pB ∈ U := mem_of_mem_nhds hU
        have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) * Measure.dirac pB U := by
          rw [Measure.dirac_apply_of_mem hxU, mul_one]
          norm_num
        exact hpos.trans_le (le_add_left le_rfl)
  have hsupp_cpt : IsCompact μ.support := by
    rw [hsupp_eq]
    exact (Set.toFinite _).isCompact
  have hdistAB : dist pA pB = 2 := by
    rw [dist_eq_norm]
    have hsub : pA - pB = WithLp.toLp 2 ![-2, (0 : ℝ)] := by
      ext i
      fin_cases i <;> simp [pA, pB]; norm_num
    rw [hsub]
    have hsq : ‖WithLp.toLp 2 ![-2, (0 : ℝ)]‖ ^ 2 = 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-2, (0 : ℝ)])]
  have hdiam : diam μ.support = 2 := by
    rw [hsupp_eq]
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_two fun x hx y hy ↦ ?_) ?_
    · rcases mem_insert_iff.1 hx with rfl | hx'
      · rcases mem_insert_iff.1 hy with rfl | hy'
        · simp
        · rw [mem_singleton_iff.1 hy', hdistAB]
      · rw [mem_singleton_iff.1 hx']
        rcases mem_insert_iff.1 hy with rfl | hy'
        · rw [dist_comm, hdistAB]
        · rw [mem_singleton_iff.1 hy']
          simp
    · rw [← hdistAB]
      exact dist_le_diam_of_mem (Set.toFinite _).isBounded
        (mem_insert pA {pB}) (mem_insert_of_mem pA (mem_singleton pB))
  have hint_eval : ∀ ψ : ArcLengthCurve 2,
      ∫ x, infDist x ψ.curveImage ^ (1 : ℝ) ∂μ =
        2 * infDist pA ψ.curveImage + 2 * infDist pB ψ.curveImage := fun ψ ↦ by
    have h1 : Integrable (fun x ↦ infDist x ψ.curveImage ^ (1 : ℝ))
        ((2 : ℝ≥0∞) • Measure.dirac pA) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun x ↦ infDist x ψ.curveImage ^ (1 : ℝ))
        ((2 : ℝ≥0∞) • Measure.dirac pB) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show μ = (2 : ℝ≥0∞) • Measure.dirac pA + (2 : ℝ≥0∞) • Measure.dirac pB from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul,
      Real.rpow_one, Real.rpow_one]
  have hpA_mem : pA ∈ segAB.curveImage := by
    rw [ArcLengthCurve.curveImage_def]
    refine ⟨0, ⟨le_refl 0, by rw [segAB_domainLen]; norm_num⟩, ?_⟩
    rw [segAB_apply_of_mem (by norm_num)]
    ext i
    fin_cases i <;> simp [pA]
  have hpB_mem : pB ∈ segAB.curveImage := by
    rw [ArcLengthCurve.curveImage_def]
    refine ⟨2, ⟨by norm_num, by rw [segAB_domainLen]⟩, ?_⟩
    rw [segAB_apply_of_mem (by norm_num)]
    ext i
    fin_cases i <;> simp [pB]; norm_num
  have heval_seg : curvPenalizedEnergy μ (3 / 2) 1 1 segAB = (3 : EReal) := by
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ segAB_memH2,
      avgDistCurveEnergy_def, hint_eval, infDist_zero_of_mem hpA_mem, infDist_zero_of_mem hpB_mem,
      segAB_length, segAB_curvatureSqIntegral]
    norm_num
    rfl
  have hmin : IsMinOn (curvPenalizedEnergy μ (3 / 2) 1 1) univ segAB := by
    intro ψ _
    change curvPenalizedEnergy μ (3 / 2) 1 1 segAB ≤ curvPenalizedEnergy μ (3 / 2) 1 1 ψ
    rw [heval_seg]
    by_cases hH2 : ψ.MemH2
    · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hH2, avgDistCurveEnergy_def, hint_eval,
        show (3 : EReal) = ((3 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      have hcurv_nn : 0 ≤ ψ.curvatureSqIntegral := ψ.curvatureSqIntegral_nonneg
      rcases le_total 2 ψ.length with hge | hle
      · have hdA : 0 ≤ infDist pA ψ.curveImage := infDist_nonneg
        have hdB : 0 ≤ infDist pB ψ.curveImage := infDist_nonneg
        linarith
      · obtain ⟨yA, hyA_mem, hyA⟩ :=
          ψ.isCompact_curveImage.exists_infDist_eq_dist ψ.curveImage_nonempty pA
        obtain ⟨yB, hyB_mem, hyB⟩ :=
          ψ.isCompact_curveImage.exists_infDist_eq_dist ψ.curveImage_nonempty pB
        have hy_len : dist yA yB ≤ ψ.length :=
          dist_le_length_of_mem_curveImage ψ hyA_mem hyB_mem
        have htri : dist pA pB ≤ dist pA yA + dist yA yB + dist yB pB :=
          (dist_triangle pA yB pB).trans (add_le_add (dist_triangle pA yA yB) le_rfl)
        rw [hdistAB, ← hyA, dist_comm yB pB, ← hyB] at htri
        linarith
    · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ hH2]
      exact le_top
  refine ⟨hfin, hsupp_cpt, segAB_memH2, hmin, ?_⟩
  rw [hdiam, segAB_length, Real.rpow_one]
  norm_num

end Papers.arxiv_2012_14532
