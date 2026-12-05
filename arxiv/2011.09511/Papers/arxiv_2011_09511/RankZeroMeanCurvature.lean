module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.RankZeroCurvature

/-!
# Singularities of Rank 0: Boundedness and Extendibility of Mean Curvature

Formalizes the remainder of Section 5 of T. A. Medina-Tejeda, *Extendibility and boundedness of
invariants on singularities of wavefronts* (`arXiv:2011.09511v2`):

- **Proposition 5.2**: when the mean curvature `H` is bounded near a rank-0 singularity `p`,
  `K < 0` with `K → -∞`, `λ_Ω` does not change sign, `k₁` and `k₂` diverge to opposite infinities,
  there are no rank-1 singularities near `p`, and `k₁ / k₂ → -1` along the singular locus.
- **Proposition 5.3 (`\label{H1}`)**: five-way equivalence on a compact neighborhood `W` with
  `K_Ω ≠ 0` between boundedness of `H`, `|H_Ω| ≤ C |λ_Ω|`, `|eG + gE - 2fF| ≤ C |λ_Ω|^2`,
  `|1/k₁ + 1/k₂| ≤ C |λ_Ω|`, and boundedness of `1/k_{1Ω} + 1/k_{2Ω}`.
- **Proposition 5.4**: five-way equivalence on an open neighborhood `V` with `K_Ω ≠ 0` between
  `C^∞` extendibility of `H`, `H_Ω ∈ 𝔗_Ω(V)`, `eG + gE - 2fF ∈ 𝔗_Ω^2(V)`,
  `1/k₁ + 1/k₂ ∈ 𝔗_Ω(V)`, and `C^∞` extendibility of `1/k_{1Ω} + 1/k_{2Ω}`.

## Main declarations

- `Papers.arxiv_2011_09511.bounded_meanCurv_rankZero_props`
- `Papers.arxiv_2011_09511.bounded_meanCurv_rankZero_tfae`
- `Papers.arxiv_2011_09511.smooth_extension_meanCurv_rankZero_tfae`
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Metric Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Second Fundamental Form Combination Identity -/

private lemma meanCurv_comb_eq_mul_relMeanCurv {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbSurfaceSecondForm x w q 0 0 * ParametricSurface.firstFundForm x q 1 1 +
      tmbSurfaceSecondForm x w q 1 1 * ParametricSurface.firstFundForm x q 0 0 -
      2 * tmbSurfaceSecondForm x w q 0 1 * ParametricSurface.firstFundForm x q 0 1 =
      2 * tmbRelMeanCurv x w q * (tmbFirstForm w q).det * tmbDensity x w q := by
  have hreg : EqOn
      (fun r ↦ tmbSurfaceSecondForm x w r 0 0 * ParametricSurface.firstFundForm x r 1 1 +
        tmbSurfaceSecondForm x w r 1 1 * ParametricSurface.firstFundForm x r 0 0 -
        2 * tmbSurfaceSecondForm x w r 0 1 * ParametricSurface.firstFundForm x r 0 1)
      (fun r ↦ 2 * tmbRelMeanCurv x w r * (tmbFirstForm w r).det * tmbDensity x w r)
      (U \ singularSet x) := by
    intro r hr
    dsimp only
    have hlam : tmbDensity x w r ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hp.1 hr.1).mp hr
    have hI_det : (ParametricSurface.firstFundForm x r).det =
        (tmbFirstForm w r).det * tmbDensity x w r ^ 2 := by
      rw [hp.1.firstFundForm_eq hr.1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        ← tmbDensity_def]
      ring
    have hI_sym : ParametricSurface.firstFundForm x r 1 0 =
        ParametricSurface.firstFundForm x r 0 1 :=
      (ParametricSurface.firstFundForm_isSymm x r).apply 0 1
    have hII_sym : tmbSurfaceSecondForm x w r 1 0 = tmbSurfaceSecondForm x w r 0 1 :=
      (hp.1.tmbSurfaceSecondForm_isSymm hr.1).apply 0 1
    have hIΩ_det_pos : 0 < (tmbFirstForm w r).det := (hp.1.tmbFirstForm_posDef hr.1).det_pos
    have hIdet_ne : (ParametricSurface.firstFundForm x r).det ≠ 0 := by
      rw [hI_det]; exact mul_ne_zero hIΩ_det_pos.ne' (pow_ne_zero 2 hlam)
    have hH_det : 2 * tmbMeanCurv x w r * (ParametricSurface.firstFundForm x r).det =
        tmbSurfaceSecondForm x w r 0 0 * ParametricSurface.firstFundForm x r 1 1 +
        tmbSurfaceSecondForm x w r 1 1 * ParametricSurface.firstFundForm x r 0 0 -
        2 * tmbSurfaceSecondForm x w r 0 1 * ParametricSurface.firstFundForm x r 0 1 := by
      have htr : tmbMeanCurv x w r = -(1 / 2 : ℝ) * (ParametricSurface.firstFundForm x r).det⁻¹ *
          (-(tmbSurfaceSecondForm x w r)ᵀ *
            (ParametricSurface.firstFundForm x r).adjugate).trace := by
        change -(1 / 2 : ℝ) *
            (-(tmbSurfaceSecondForm x w r)ᵀ * (ParametricSurface.firstFundForm x r)⁻¹).trace = _
        rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      rw [htr, show 2 * (-(1 / 2) * (ParametricSurface.firstFundForm x r).det⁻¹ *
          (-(tmbSurfaceSecondForm x w r)ᵀ * (ParametricSurface.firstFundForm x r).adjugate).trace) *
          (ParametricSurface.firstFundForm x r).det =
        -((-(tmbSurfaceSecondForm x w r)ᵀ * (ParametricSurface.firstFundForm x r).adjugate).trace) *
          ((ParametricSurface.firstFundForm x r).det⁻¹ * (ParametricSurface.firstFundForm x r).det)
        by ring, inv_mul_cancel₀ hIdet_ne, mul_one]
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
        Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, hI_sym, hII_sym]
      ring
    rw [← hH_det, (relCurv_and_relMeanCurv_eq_mul_on_regular hp.1 hr).2, hI_det]; ring
  have hTan (i : Fin 2) : ContDiffOn ℝ ∞ (fun r ↦ ParametricSurface.paramTangent x r i) U :=
    fun r hr ↦ (((hp.1.contDiffOn_surface.contDiffAt (hp.1.isOpen.mem_nhds hr)).fderiv_right
      (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hDNorm (j : Fin 2) : ContDiffOn ℝ ∞
      (fun r ↦ fderiv ℝ (tmbNormal w) r (EuclideanSpace.single j 1)) U :=
    fun r hr ↦ (((hp.1.contDiffOn_tmbNormal.contDiffAt (hp.1.isOpen.mem_nhds hr)).fderiv_right
      (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hI_cont (i j : Fin 2) : ContinuousOn (fun r ↦ ParametricSurface.firstFundForm x r i j) U :=
    (ContDiffOn.inner ℝ (hTan i) (hTan j)).continuousOn
  have hII_cont (i j : Fin 2) : ContinuousOn (fun r ↦ tmbSurfaceSecondForm x w r i j) U :=
    (ContDiffOn.inner ℝ (hTan i) (hDNorm j)).neg.continuousOn
  have hc1 : ContinuousOn
      (fun r ↦ tmbSurfaceSecondForm x w r 0 0 * ParametricSurface.firstFundForm x r 1 1 +
        tmbSurfaceSecondForm x w r 1 1 * ParametricSurface.firstFundForm x r 0 0 -
        2 * tmbSurfaceSecondForm x w r 0 1 * ParametricSurface.firstFundForm x r 0 1) U :=
    (((hII_cont 0 0).mul (hI_cont 1 1)).add ((hII_cont 1 1).mul (hI_cont 0 0))).sub
      ((continuousOn_const.mul (hII_cont 0 1)).mul (hI_cont 0 1))
  have hc2 : ContinuousOn
      (fun r ↦ 2 * tmbRelMeanCurv x w r * (tmbFirstForm w r).det * tmbDensity x w r) U :=
    ((continuousOn_const.mul hp.1.contDiffOn_tmbRelMeanCurv.continuousOn).mul
      (contDiffOn_tmbFirstForm_det hp.1).continuousOn).mul
      hp.1.contDiffOn_tmbDensity.continuousOn
  exact eqOn_of_dense_subset hc1 hc2 hp.2 sdiff_subset hreg hq

/-! ### 2. Proposition 5.2: Bounded Mean Curvature at Rank-0 Singularities -/

/-- **Proposition 5.2**: on a proper wavefront `(x, w)` on `U`, if the mean curvature `H` is
bounded on `V₀ \ Σ(x)` near a rank-0 singular point `p ∈ U ∩ Σ(x)`, then:
1. `K < 0` on `V \ Σ(x)` and `K → -∞` along `U \ Σ(x)` at `p`;
2. `λ_Ω` does not change sign on an open neighborhood `V ⊆ U` of `p`;
3. if `λ_Ω ≥ 0` (resp. `λ_Ω ≤ 0`) on `V`, then `k₁ → -∞` and `k₂ → +∞` (resp. `k₁ → +∞` and
   `k₂ → -∞`) along `U \ Σ(x)` at `p`;
4. there are no rank-1 singular points in `V`;
5. `k₁ / k₂ → -1` along `V \ Σ(x)` at every singular point `q₀ ∈ V ∩ Σ(x)`, uniformly on
   `V \ Σ(x)` near `Σ(x) ∩ K₀` for every compact `K₀ ⊆ V`. -/
theorem bounded_meanCurv_rankZero_props {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk0 : IsRankZeroSingularPoint x p)
    (hbdd : ∃ V₀ ⊆ U, IsOpen V₀ ∧ p ∈ V₀ ∧
      ∃ C > 0, ∀ q ∈ V₀ \ singularSet x, |tmbMeanCurv x w q| ≤ C) :
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      (∀ q ∈ V \ singularSet x, tmbGaussCurv x w q < 0) ∧
      Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atBot) ∧
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V) ∧
    (∀ V ⊆ U, IsOpen V → p ∈ V →
      ((∀ q ∈ V, 0 ≤ tmbDensity x w q) →
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atBot ∧
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atTop) ∧
      ((∀ q ∈ V, tmbDensity x w q ≤ 0) →
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atTop ∧
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atBot)) ∧
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, ¬IsRankOneSingularPoint x q) ∧
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      (∀ q₀ ∈ V ∩ singularSet x,
        Tendsto (fun q ↦ tmbPrincipalCurv1 x w q / tmbPrincipalCurv2 x w q)
          (𝓝[V \ singularSet x] q₀) (𝓝 (-1))) ∧
      (∀ K₀ ⊆ V, IsCompact K₀ → ∀ ε > 0,
        ∃ W_ε : Set ℝ², IsOpen W_ε ∧ singularSet x ∩ K₀ ⊆ W_ε ∧
          ∀ q ∈ W_ε \ singularSet x,
            |tmbPrincipalCurv1 x w q / tmbPrincipalCurv2 x w q - (-1)| < ε)) := by
  have hw := hf.1.1
  have hnb : NeBot (𝓝[U \ singularSet x] p) := hf.1.nhdsWithin_reg_neBot hp.1
  obtain ⟨_, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
    ⟨U, hw.isOpen, hp.1, Subset.rfl, hf.2, hrk0⟩
  obtain ⟨_, hK_abs_div, ⟨V_k, hVkU, hVk, hpVk, hK_Vk, _, hq1_cont, _⟩,
    ⟨hk1_abs_div, hk2_abs_div⟩, _⟩ := prop_5_1 hf hp hrk0
  obtain ⟨V₀, hV₀U, hV₀, hpV₀, C, hC_pos, hH_le⟩ := hbdd
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  -- Part (1): `K < 0` on `V₁ \ Σ(x)` and `K → -∞`
  have hK_gt_ev := hK_abs_div.eventually (Filter.eventually_gt_atTop (C ^ 2 + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hK_gt_ev
  obtain ⟨δ, hδ_pos, hδ_K⟩ := hK_gt_ev
  let V₁ : Set ℝ² := V₀ ∩ Metric.ball p δ
  have hV₁ : IsOpen V₁ := hV₀.inter Metric.isOpen_ball
  have hpV₁ : p ∈ V₁ := ⟨hpV₀, Metric.mem_ball_self hδ_pos⟩
  have hV₁U : V₁ ⊆ U := fun _ hq ↦ hV₀U hq.1
  have hK_neg_V₁ : ∀ q ∈ V₁ \ singularSet x, tmbGaussCurv x w q < 0 := by
    intro q hq
    have hqreg : q ∈ U \ singularSet x := ⟨hV₁U hq.1, hq.2⟩
    have hxq2 : ContDiffAt ℝ 2 x q :=
      (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hqreg.1)).of_le (by simp)
    have hdisc := ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg hxq2
    obtain ⟨hKeq, hHeq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
    have hHsq : tmbMeanCurv x w q ^ 2 = ParametricSurface.meanCurvature x q ^ 2 := by
      rw [hHeq]; split_ifs <;> ring
    have hHsq_le : tmbMeanCurv x w q ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_le q ⟨hq.1.1, hq.2⟩) 2
    have hK_le : tmbGaussCurv x w q ≤ C ^ 2 := by rw [← hHsq, ← hKeq] at hdisc; linarith
    have hK_abs : C ^ 2 + 1 < |tmbGaussCurv x w q| := hδ_K hq.1.2 hqreg
    by_contra hge; push Not at hge
    rw [abs_of_nonneg hge] at hK_abs; linarith
  have hK_bot : Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atBot := by
    refine tendsto_neg_atTop_iff.mp (hK_abs_div.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with q hqV hqreg
    exact abs_of_neg (hK_neg_V₁ q ⟨hqV, hqreg.2⟩)
  -- Part (2): `λ_Ω` does not change sign on `V₂`
  let V₂ : Set ℝ² := {q ∈ V₁ | 0 < tmbRelCurv w q * tmbRelCurv w p}
  have hV₂ : IsOpen V₂ := isOpen_inter_relCurv_mul_pos hw hV₁ hV₁U p
  have hpV₂ : p ∈ V₂ := ⟨hpV₁, mul_self_pos.mpr hKne⟩
  have hV₂U : V₂ ⊆ U := fun _ hq ↦ hV₁U hq.1
  have hV₂_dense : V₂ ⊆ closure (V₂ \ singularSet x) := hf.1.subset_closure_diff hV₂ hV₂U
  have hlam_sign : DoesNotChangeSignOn (tmbDensity x w) V₂ := by
    rcases lt_or_gt_of_ne hKne with hKp_neg | hKp_pos
    · refine Or.inl (leOn_of_dense_subset continuousOn_const
        (hw.contDiffOn_tmbDensity.continuousOn.mono hV₂U) hV₂_dense sdiff_subset fun q hq ↦ ?_)
      have hKq_neg : tmbRelCurv w q < 0 := neg_of_mul_pos_left hq.1.2 hKp_neg.le
      have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hV₂U hq.1, hq.2⟩
      have hprod_neg : tmbDensity x w q * tmbRelCurv w q < 0 := by
        rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hV₂U hq.1, hq.2⟩).1,
          show tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) =
            tmbDensity x w q ^ 2 * tmbGaussCurv x w q by ring]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hlamq) (hK_neg_V₁ q ⟨hq.1.1, hq.2⟩)
      exact (pos_of_mul_neg_left hprod_neg hKq_neg.le).le
    · refine Or.inr (leOn_of_dense_subset (hw.contDiffOn_tmbDensity.continuousOn.mono hV₂U)
        continuousOn_const hV₂_dense sdiff_subset fun q hq ↦ ?_)
      have hKq_pos : 0 < tmbRelCurv w q := pos_of_mul_pos_left hq.1.2 hKp_pos.le
      have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hV₂U hq.1, hq.2⟩
      have hprod_neg : tmbDensity x w q * tmbRelCurv w q < 0 := by
        rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hV₂U hq.1, hq.2⟩).1,
          show tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) =
            tmbDensity x w q ^ 2 * tmbGaussCurv x w q by ring]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hlamq) (hK_neg_V₁ q ⟨hq.1.1, hq.2⟩)
      exact (neg_of_mul_neg_left hprod_neg hKq_pos.le).le
  -- Part (3): opposite divergences of `k₁` and `k₂`
  have hpart3 : ∀ V ⊆ U, IsOpen V → p ∈ V →
      ((∀ q ∈ V, 0 ≤ tmbDensity x w q) →
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atBot ∧
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atTop) ∧
      ((∀ q ∈ V, tmbDensity x w q ≤ 0) →
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atTop ∧
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atBot) := by
    intro V hVU hV hpV
    have hVV₁ : V ∩ V₁ ∈ 𝓝 p := (hV.inter hV₁).mem_nhds ⟨hpV, hpV₁⟩
    refine ⟨fun hlam_ge ↦ ?_, fun hlam_le ↦ ?_⟩
    · refine ⟨tendsto_neg_atTop_iff.mp (hk1_abs_div.congr' ?_), hk2_abs_div.congr' ?_⟩
      · filter_upwards [nhdsWithin_le_nhds hVV₁, self_mem_nhdsWithin] with q hqV hqreg
        have hlam_pos : 0 < tmbDensity x w q :=
          lt_of_le_of_ne (hlam_ge q hqV.1) (hlam_ne q hqreg).symm
        have hKq : tmbGaussCurv x w q < 0 := hK_neg_V₁ q ⟨hqV.2, hqreg.2⟩
        obtain ⟨hK_eq, hH_eq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlam_pos h] at hH_eq
        rw [(hw.tmbPrincipalCurv_eq_parametric hqreg.1 (hlam_ne q hqreg)).1 hlam_pos |>.1,
          ParametricSurface.principalCurvMin_def, ← hK_eq, ← hH_eq]
        have hlt : |tmbMeanCurv x w q| < √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        exact abs_of_neg (by linarith [le_abs_self (tmbMeanCurv x w q)])
      · filter_upwards [nhdsWithin_le_nhds hVV₁, self_mem_nhdsWithin] with q hqV hqreg
        have hlam_pos : 0 < tmbDensity x w q :=
          lt_of_le_of_ne (hlam_ge q hqV.1) (hlam_ne q hqreg).symm
        have hKq : tmbGaussCurv x w q < 0 := hK_neg_V₁ q ⟨hqV.2, hqreg.2⟩
        obtain ⟨hK_eq, hH_eq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlam_pos h] at hH_eq
        rw [(hw.tmbPrincipalCurv_eq_parametric hqreg.1 (hlam_ne q hqreg)).1 hlam_pos |>.2,
          ParametricSurface.principalCurvMax_def, ← hK_eq, ← hH_eq]
        have hlt : |tmbMeanCurv x w q| < √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        exact abs_of_pos (by linarith [neg_abs_le (tmbMeanCurv x w q)])
    · refine ⟨hk1_abs_div.congr' ?_, tendsto_neg_atTop_iff.mp (hk2_abs_div.congr' ?_)⟩
      · filter_upwards [nhdsWithin_le_nhds hVV₁, self_mem_nhdsWithin] with q hqV hqreg
        have hlam_neg : tmbDensity x w q < 0 :=
          lt_of_le_of_ne (hlam_le q hqV.1) (hlam_ne q hqreg)
        have hKq : tmbGaussCurv x w q < 0 := hK_neg_V₁ q ⟨hqV.2, hqreg.2⟩
        obtain ⟨hK_eq, hH_eq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam_neg.le)] at hH_eq
        have hH_eq' : ParametricSurface.meanCurvature x q = -tmbMeanCurv x w q := by linarith
        rw [(hw.tmbPrincipalCurv_eq_parametric hqreg.1 (hlam_ne q hqreg)).2 hlam_neg |>.1,
          ParametricSurface.principalCurvMin_def, ← hK_eq, hH_eq', neg_sq]
        have hlt : |tmbMeanCurv x w q| < √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        have hrew : -(-tmbMeanCurv x w q - √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)) =
            tmbMeanCurv x w q + √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by ring
        rw [hrew]
        exact abs_of_pos (by linarith [neg_abs_le (tmbMeanCurv x w q)])
      · filter_upwards [nhdsWithin_le_nhds hVV₁, self_mem_nhdsWithin] with q hqV hqreg
        have hlam_neg : tmbDensity x w q < 0 :=
          lt_of_le_of_ne (hlam_le q hqV.1) (hlam_ne q hqreg)
        have hKq : tmbGaussCurv x w q < 0 := hK_neg_V₁ q ⟨hqV.2, hqreg.2⟩
        obtain ⟨hK_eq, hH_eq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam_neg.le)] at hH_eq
        have hH_eq' : ParametricSurface.meanCurvature x q = -tmbMeanCurv x w q := by linarith
        rw [(hw.tmbPrincipalCurv_eq_parametric hqreg.1 (hlam_ne q hqreg)).2 hlam_neg |>.2,
          ParametricSurface.principalCurvMax_def, ← hK_eq, hH_eq', neg_sq]
        have hlt : |tmbMeanCurv x w q| < √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        have hrew : -(-tmbMeanCurv x w q + √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)) =
            tmbMeanCurv x w q - √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) := by ring
        rw [hrew]
        exact abs_of_neg (by linarith [le_abs_self (tmbMeanCurv x w q)])
  -- Part (4): no rank-1 singularities in `V₀`
  have hno_rk1 : ∀ q ∈ V₀, ¬IsRankOneSingularPoint x q := by
    intro q hq hrk1
    have : NeBot (𝓝[U \ singularSet x] q) := hf.1.nhdsWithin_reg_neBot (hV₀U hq)
    have hHq_ne : tmbRelMeanCurv x w q ≠ 0 :=
      (isFrontNear_rankOne_iff hw (hV₀U hq) hrk1.1).mp
        ⟨U, hw.isOpen, hV₀U hq, Subset.rfl, hf.2, hrk1⟩
    have hlam_q : tmbDensity x w q = 0 :=
      not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hV₀U hq)).not.mp
        fun h ↦ h.2 hrk1.1)
    have hH_div : Tendsto (fun r ↦ |tmbMeanCurv x w r|) (𝓝[U \ singularSet x] q) atTop := by
      refine (tendsto_abs_div_atTop_of_ne_zero
        (hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds (hV₀U hq)))
        hHq_ne
        (hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds (hV₀U hq)))
        hlam_q hlam_ne).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hr).2,
        mul_div_cancel_left₀ _ (hlam_ne r hr)]
    have hH_bd_ev : ∀ᶠ r in 𝓝[U \ singularSet x] q, |tmbMeanCurv x w r| ≤ C := by
      filter_upwards [nhdsWithin_le_nhds (hV₀.mem_nhds hq), self_mem_nhdsWithin] with r hrV hrreg
      exact hH_le r ⟨hrV, hrreg.2⟩
    obtain ⟨r, hr_gt, hr_le⟩ :=
      ((hH_div.eventually (Filter.eventually_gt_atTop C)).and hH_bd_ev).exists
    linarith
  -- Part (5): `k₁ / k₂ → -1` along `V₅ \ Σ(x)`
  let V₅ : Set ℝ² := V₀ ∩ V_k
  have hV₅ : IsOpen V₅ := hV₀.inter hVk
  have hpV₅ : p ∈ V₅ := ⟨hpV₀, hpVk⟩
  have hV₅U : V₅ ⊆ U := fun _ hq ↦ hV₀U hq.1
  let φ : ℝ² → ℝ := fun q ↦ 2 * C * |tmbRelPrincipalCurv1 x w q / tmbRelCurv w q|
  have hφ_cont : ContinuousOn φ V₅ :=
    continuousOn_const.mul (hq1_cont.mono inter_subset_right).norm
  have hφ_zero_sing : ∀ q₀ ∈ V₅ ∩ singularSet x, φ q₀ = 0 := by
    intro q₀ hq₀
    have hrk0_q₀ : IsRankZeroSingularPoint x q₀ :=
      ((isSingularPoint_iff_rankZero_or_rankOne x q₀).mp hq₀.2).resolve_right (hno_rk1 q₀ hq₀.1.1)
    obtain ⟨⟨hk1_q₀, _⟩, _⟩ := prop_5_1 hf ⟨hV₅U hq₀.1, hq₀.2⟩ hrk0_q₀
    simp [φ, hk1_q₀]
  have hratio_le_φ : ∀ q ∈ V₅ \ singularSet x,
      |tmbPrincipalCurv1 x w q / tmbPrincipalCurv2 x w q - (-1)| ≤ φ q := by
    intro q hq
    have hqreg : q ∈ U \ singularSet x := ⟨hV₅U hq.1, hq.2⟩
    have hid := tmbPrincipalCurv_inv_identities hw hqreg (hK_Vk q hq.1.2)
    have hsum := tmbPrincipalCurv1_add_tmbPrincipalCurv2 hw hqreg
    have hH_bd : |tmbMeanCurv x w q| ≤ C := hH_le q ⟨hq.1.1, hq.2⟩
    have heq : tmbPrincipalCurv1 x w q / tmbPrincipalCurv2 x w q - (-1) =
        (2 * tmbMeanCurv x w q) * (tmbPrincipalCurv2 x w q)⁻¹ := by
      have hk2_ne := hid.2.1; field_simp [hk2_ne]; linarith
    rw [heq, abs_mul, abs_mul, Nat.abs_ofNat, hid.2.2.2.1]
    dsimp [φ]
    nlinarith [abs_nonneg (tmbRelPrincipalCurv1 x w q / tmbRelCurv w q)]
  refine ⟨⟨V₁, hV₁U, hV₁, hpV₁, hK_neg_V₁, hK_bot⟩,
    ⟨V₂, hV₂U, hV₂, hpV₂, hlam_sign⟩,
    hpart3,
    ⟨V₀, hV₀U, hV₀, hpV₀, hno_rk1⟩,
    ⟨V₅, hV₅U, hV₅, hpV₅, fun q₀ hq₀ ↦ ?_, fun K₀ hK₀V _ ε hε_pos ↦ ?_⟩⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have hφ_lim : Tendsto φ (𝓝[V₅ \ singularSet x] q₀) (𝓝 0) := by
      simpa [hφ_zero_sing q₀ hq₀] using
        (hφ_cont.continuousAt (hV₅.mem_nhds hq₀.1)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hφ_lim
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.dist_eq]; exact hratio_le_φ q hq
  · refine ⟨{q ∈ V₅ | φ q < ε}, hφ_cont.isOpen_inter_preimage hV₅ isOpen_Iio,
      fun q ⟨hqsing, hqK₀⟩ ↦ ⟨hK₀V hqK₀, by rw [hφ_zero_sing q ⟨hK₀V hqK₀, hqsing⟩]; exact hε_pos⟩,
      fun q hq ↦ lt_of_le_of_lt (hratio_le_φ q ⟨hq.1.1, hq.2⟩) hq.1.2⟩

/-! ### 3. Propositions 5.3 (`\label{H1}`) and 5.4: Boundedness and Extendibility of `H` -/

/-- **Proposition 5.3 (`\label{H1}`)**: on a proper wavefront `(x, w)` on `U`, let `W ⊆ U` be a
compact neighborhood of `p` (`p ∈ interior W`, `W ⊆ closure (W \ Σ(x))`) on which `K_Ω` never
vanishes (for instance, a compact neighborhood of a rank-0 singular point). Then the following five
conditions are equivalent:
1. `H` is bounded on `W \ Σ(x)`;
2. `∃ C > 0, ∀ q ∈ W, |H_Ω(q)| ≤ C |λ_Ω(q)|`;
3. `∃ C > 0, ∀ q ∈ W, |e G + g E - 2 f F| ≤ C |λ_Ω(q)|^2`;
4. `∃ C > 0, ∀ q ∈ W \ Σ(x), |1/k₁(q) + 1/k₂(q)| ≤ C |λ_Ω(q)|`;
5. `1/k_{1Ω} + 1/k_{2Ω}` is bounded on `W \ Σ(x)`. -/
theorem bounded_meanCurv_rankZero_tfae {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hf : IsProperFrontOn x w U) {p : ℝ²}
    {W : Set ℝ²} (hW_comp : IsCompact W) (hWU : W ⊆ U) (hpW : p ∈ interior W)
    (hW_dense : W ⊆ closure (W \ singularSet x))
    (hK_ne : ∀ q ∈ W, tmbRelCurv w q ≠ 0) :
    List.TFAE [
      ∃ C > 0, ∀ q ∈ W \ singularSet x, |tmbMeanCurv x w q| ≤ C,
      ∃ C > 0, ∀ q ∈ W, |tmbRelMeanCurv x w q| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W,
        |tmbSurfaceSecondForm x w q 0 0 * ParametricSurface.firstFundForm x q 1 1 +
          tmbSurfaceSecondForm x w q 1 1 * ParametricSurface.firstFundForm x q 0 0 -
          2 * tmbSurfaceSecondForm x w q 0 1 * ParametricSurface.firstFundForm x q 0 1| ≤
          C * |tmbDensity x w q| ^ 2,
      ∃ C > 0, ∀ q ∈ W \ singularSet x,
        |(tmbPrincipalCurv1 x w q)⁻¹ + (tmbPrincipalCurv2 x w q)⁻¹| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W \ singularSet x,
        |(tmbRelPrincipalCurv1 x w q)⁻¹ + (tmbRelPrincipalCurv2 x w q)⁻¹| ≤ C
    ] := by
  have hw := hf.1.1
  have hW_ne : W.Nonempty := ⟨p, interior_subset hpW⟩
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  obtain ⟨qK_min, hqK_min, hK_min⟩ := hW_comp.exists_isMinOn hW_ne
    (hw.contDiffOn_tmbRelCurv.continuousOn.norm.mono hWU)
  obtain ⟨qK_max, hqK_max, hK_max⟩ := hW_comp.exists_isMaxOn hW_ne
    (hw.contDiffOn_tmbRelCurv.continuousOn.norm.mono hWU)
  let mK : ℝ := |tmbRelCurv w qK_min|
  let MK : ℝ := |tmbRelCurv w qK_max| + 1
  have hmK_pos : 0 < mK := abs_pos.mpr (hK_ne qK_min hqK_min)
  have hMK_pos : 0 < MK := by positivity
  obtain ⟨qI_min, hqI_min, hI_min⟩ := hW_comp.exists_isMinOn hW_ne
    ((contDiffOn_tmbFirstForm_det hw).continuousOn.mono hWU)
  obtain ⟨qI_max, hqI_max, hI_max⟩ := hW_comp.exists_isMaxOn hW_ne
    ((contDiffOn_tmbFirstForm_det hw).continuousOn.mono hWU)
  let mI : ℝ := (tmbFirstForm w qI_min).det
  let MI : ℝ := (tmbFirstForm w qI_max).det + 1
  have hmI_pos : 0 < mI := (hw.tmbFirstForm_posDef (hWU hqI_min)).det_pos
  have hMI_pos : 0 < MI := by
    have := (hw.tmbFirstForm_posDef (hWU hqI_max)).det_pos; positivity
  have hsum_rel_id : ∀ q ∈ W \ singularSet x,
      (tmbPrincipalCurv1 x w q)⁻¹ + (tmbPrincipalCurv2 x w q)⁻¹ =
      tmbDensity x w q * ((tmbRelPrincipalCurv1 x w q)⁻¹ + (tmbRelPrincipalCurv2 x w q)⁻¹) := by
    intro q hq
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hWU hq.1, hq.2⟩
    obtain ⟨hk1_rel, hk2_rel⟩ := relPrincipalCurv_eq_mul_on_regular hw ⟨hWU hq.1, hq.2⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hWU hq.1, hq.2⟩ (hK_ne q hq.1)
    rw [hk1_rel, hk2_rel]
    have hk1 := hid.1; have hk2 := hid.2.1
    field_simp [hlamq, hk1, hk2]
  tfae_have 1 → 2 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C, hC_pos, leOn_of_dense_subset
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.norm.mono hWU)
      (continuousOn_const.mul (hw.contDiffOn_tmbDensity.continuousOn.norm.mono hWU))
      hW_dense sdiff_subset fun q hq ↦ ?_⟩
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hWU hq.1, hq.2⟩).2, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC q hq) (abs_nonneg _)
  tfae_have 2 → 1 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C, hC_pos, fun q hq ↦ ?_⟩
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hWU hq.1, hq.2⟩
    have h1 := hC q hq.1
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hWU hq.1, hq.2⟩).2, abs_mul, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (abs_pos.mpr hlamq)
  tfae_have 2 → 3 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨2 * C * MI, by positivity, fun q hq ↦ ?_⟩
    rw [meanCurv_comb_eq_mul_relMeanCurv hf.1 (hWU hq), abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
    have hdet_pos : 0 < (tmbFirstForm w q).det := (hw.tmbFirstForm_posDef (hWU hq)).det_pos
    rw [abs_of_pos hdet_pos]
    have hI_le : (tmbFirstForm w q).det ≤ MI := by
      have hm : (tmbFirstForm w q).det ≤ (tmbFirstForm w qI_max).det := hI_max hq
      dsimp [MI]; linarith
    have h1 : 2 * |tmbRelMeanCurv x w q| * (tmbFirstForm w q).det ≤
        2 * (C * |tmbDensity x w q|) * MI :=
      mul_le_mul (by linarith [hC q hq]) hI_le hdet_pos.le (by positivity)
    calc
      2 * |tmbRelMeanCurv x w q| * (tmbFirstForm w q).det * |tmbDensity x w q|
        ≤ (2 * (C * |tmbDensity x w q|) * MI) * |tmbDensity x w q| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 2 * C * MI * |tmbDensity x w q| ^ 2 := by ring
  tfae_have 3 → 2 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C / (2 * mI), by positivity, leOn_of_dense_subset
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.norm.mono hWU)
      (continuousOn_const.mul (hw.contDiffOn_tmbDensity.continuousOn.norm.mono hWU))
      hW_dense sdiff_subset fun q hq ↦ ?_⟩
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hWU hq.1, hq.2⟩
    have h1 := hC q hq.1
    rw [meanCurv_comb_eq_mul_relMeanCurv hf.1 (hWU hq.1), abs_mul, abs_mul, abs_mul,
      Nat.abs_ofNat] at h1
    have hdet_pos : 0 < (tmbFirstForm w q).det := (hw.tmbFirstForm_posDef (hWU hq.1)).det_pos
    rw [abs_of_pos hdet_pos] at h1
    have hI_ge : mI ≤ (tmbFirstForm w q).det := hI_min hq.1
    have h2 : (2 * mI * |tmbRelMeanCurv x w q|) * |tmbDensity x w q| ≤
        (C * |tmbDensity x w q|) * |tmbDensity x w q| := by
      have ha : 2 * |tmbRelMeanCurv x w q| * mI ≤
          2 * |tmbRelMeanCurv x w q| * (tmbFirstForm w q).det :=
        mul_le_mul_of_nonneg_left hI_ge (by positivity)
      have hb := (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans h1
      linarith [show (2 * mI * |tmbRelMeanCurv x w q|) * |tmbDensity x w q| =
        2 * |tmbRelMeanCurv x w q| * mI * |tmbDensity x w q| by ring,
        show (C * |tmbDensity x w q|) * |tmbDensity x w q| = C * |tmbDensity x w q| ^ 2 by ring]
    have h4 := le_of_mul_le_mul_right h2 (abs_pos.mpr hlamq)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  tfae_have 2 → 4 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨2 * C / mK, by positivity, fun q hq ↦ ?_⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hWU hq.1, hq.2⟩ (hK_ne q hq.1)
    rw [hid.2.2.2.2, abs_div, abs_mul, Nat.abs_ofNat, div_le_iff₀ (abs_pos.mpr (hK_ne q hq.1))]
    have hK_ge : mK ≤ |tmbRelCurv w q| := hK_min hq.1
    have h1 : 2 * |tmbRelMeanCurv x w q| ≤ 2 * (C * |tmbDensity x w q|) := by linarith [hC q hq.1]
    have h2 : (2 * C / mK) * |tmbDensity x w q| * mK ≤
        (2 * C / mK) * |tmbDensity x w q| * |tmbRelCurv w q| :=
      mul_le_mul_of_nonneg_left hK_ge (by positivity)
    have h3 : (2 * C / mK) * |tmbDensity x w q| * mK = 2 * (C * |tmbDensity x w q|) := by
      field_simp [hmK_pos.ne']
    linarith
  tfae_have 4 → 2 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C * MK / 2, by positivity, leOn_of_dense_subset
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.norm.mono hWU)
      (continuousOn_const.mul (hw.contDiffOn_tmbDensity.continuousOn.norm.mono hWU))
      hW_dense sdiff_subset fun q hq ↦ ?_⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hWU hq.1, hq.2⟩ (hK_ne q hq.1)
    have h1 := hC q hq
    rw [hid.2.2.2.2, abs_div, abs_mul, Nat.abs_ofNat,
      div_le_iff₀ (abs_pos.mpr (hK_ne q hq.1))] at h1
    have hK_le : |tmbRelCurv w q| ≤ MK := by
      have hm : |tmbRelCurv w q| ≤ |tmbRelCurv w qK_max| := hK_max hq.1
      dsimp [MK]; linarith
    have h2 : C * |tmbDensity x w q| * |tmbRelCurv w q| ≤ C * |tmbDensity x w q| * MK :=
      mul_le_mul_of_nonneg_left hK_le (by positivity)
    have h3 := h1.trans h2
    linarith [show C * MK / 2 * |tmbDensity x w q| = (C * |tmbDensity x w q| * MK) / 2 by ring]
  tfae_have 4 → 5 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C, hC_pos, fun q hq ↦ ?_⟩
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hWU hq.1, hq.2⟩
    have h1 := hC q hq
    rw [hsum_rel_id q hq, abs_mul, mul_comm C] at h1
    exact le_of_mul_le_mul_left h1 (abs_pos.mpr hlamq)
  tfae_have 5 → 4 := by
    rintro ⟨C, hC_pos, hC⟩
    refine ⟨C, hC_pos, fun q hq ↦ ?_⟩
    rw [hsum_rel_id q hq, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC q hq) (abs_nonneg _)
  tfae_finish

/-- **Proposition 5.4**: on a proper wavefront `(x, w)` on `U`, let `V ⊆ U` be an open subset on
which `K_Ω` never vanishes (for instance, an open neighborhood of a rank-0 singular point). Then
the following five conditions are equivalent:
1. `H` admits a `C^∞` extension to `V` across `Σ(x)`;
2. `H_Ω ∈ 𝔗_Ω(V)`;
3. `e G + g E - 2 f F ∈ 𝔗_Ω^2(V)`;
4. `1/k₁ + 1/k₂` (extended smoothly on `V` by `2 H_Ω / K_Ω`) belongs to `𝔗_Ω(V)`;
5. `1/k_{1Ω} + 1/k_{2Ω}` admits a `C^∞` extension to `V` across `Σ(x)`. -/
theorem smooth_extension_meanCurv_rankZero_tfae {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hf : IsProperFrontOn x w U) {V : Set ℝ²} (hV : IsOpen V) (hVU : V ⊆ U)
    (hK_ne : ∀ q ∈ V, tmbRelCurv w q ≠ 0) :
    List.TFAE [
      HasSmoothExtensionOn (tmbMeanCurv x w) (singularSet x) V,
      InPrincipalIdealOn (tmbRelMeanCurv x w) (tmbDensity x w) V,
      InPrincipalIdealSqOn
        (fun q ↦ tmbSurfaceSecondForm x w q 0 0 * ParametricSurface.firstFundForm x q 1 1 +
          tmbSurfaceSecondForm x w q 1 1 * ParametricSurface.firstFundForm x q 0 0 -
          2 * tmbSurfaceSecondForm x w q 0 1 * ParametricSurface.firstFundForm x q 0 1)
        (tmbDensity x w) V,
      InPrincipalIdealOn (fun q ↦ 2 * tmbRelMeanCurv x w q / tmbRelCurv w q)
        (tmbDensity x w) V,
      HasSmoothExtensionOn
        (fun q ↦ (tmbRelPrincipalCurv1 x w q)⁻¹ + (tmbRelPrincipalCurv2 x w q)⁻¹)
        (singularSet x) V
    ] := by
  have hw := hf.1.1
  have hV_dense : V ⊆ closure (V \ singularSet x) := hf.1.subset_closure_diff hV hVU
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hdetIΩ_ne : ∀ q ∈ U, (tmbFirstForm w q).det ≠ 0 :=
    fun q hq ↦ (hw.tmbFirstForm_posDef hq).det_pos.ne'
  have hsum_rel_id : ∀ q ∈ V \ singularSet x,
      (tmbPrincipalCurv1 x w q)⁻¹ + (tmbPrincipalCurv2 x w q)⁻¹ =
      tmbDensity x w q * ((tmbRelPrincipalCurv1 x w q)⁻¹ + (tmbRelPrincipalCurv2 x w q)⁻¹) := by
    intro q hq
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
    obtain ⟨hk1_rel, hk2_rel⟩ := relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hVU hq.1, hq.2⟩ (hK_ne q hq.1)
    rw [hk1_rel, hk2_rel]
    have hk1 := hid.1; have hk2 := hid.2.1
    field_simp [hlamq, hk1, hk2]
  tfae_have 1 → 2 := by
    rintro ⟨g, hg_cd, hg_eq⟩
    refine ⟨g, hg_cd, eqOn_of_dense_subset (hw.contDiffOn_tmbRelMeanCurv.continuousOn.mono hVU)
      (hg_cd.continuousOn.mul (hw.contDiffOn_tmbDensity.continuousOn.mono hVU))
      hV_dense sdiff_subset fun q hq ↦ ?_⟩
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).2, hg_eq q hq]; ring
  tfae_have 2 → 1 := by
    rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨φ, hφ_cd, fun q hq ↦ ?_⟩
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
    have h1 := hφ_eq q hq.1
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).2] at h1
    exact mul_left_cancel₀ hlamq (by linear_combination -h1)
  tfae_have 2 → 3 := by
    rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ 2 * φ q * (tmbFirstForm w q).det,
      (contDiffOn_const.mul hφ_cd).mul ((contDiffOn_tmbFirstForm_det hw).mono hVU), fun q hq ↦ ?_⟩
    dsimp only
    rw [meanCurv_comb_eq_mul_relMeanCurv hf.1 (hVU hq), hφ_eq q hq]; ring
  tfae_have 3 → 2 := by
    rintro ⟨ψ, hψ_cd, hψ_eq⟩
    let φ : ℝ² → ℝ := fun q ↦ ψ q / (2 * (tmbFirstForm w q).det)
    have hφ_cd : ContDiffOn ℝ ∞ φ V :=
      hψ_cd.div (contDiffOn_const.mul ((contDiffOn_tmbFirstForm_det hw).mono hVU))
        fun q hq ↦ mul_ne_zero two_ne_zero (hdetIΩ_ne q (hVU hq))
    refine ⟨φ, hφ_cd, eqOn_of_dense_subset (hw.contDiffOn_tmbRelMeanCurv.continuousOn.mono hVU)
      (hφ_cd.continuousOn.mul (hw.contDiffOn_tmbDensity.continuousOn.mono hVU))
      hV_dense sdiff_subset fun q hq ↦ ?_⟩
    dsimp only [φ]
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
    have hdet_ne : (tmbFirstForm w q).det ≠ 0 := hdetIΩ_ne q (hVU hq.1)
    have h1 := hψ_eq q hq.1
    dsimp only at h1
    rw [meanCurv_comb_eq_mul_relMeanCurv hf.1 (hVU hq.1)] at h1
    have h2 : tmbDensity x w q * (2 * tmbRelMeanCurv x w q * (tmbFirstForm w q).det) =
        tmbDensity x w q * (ψ q * tmbDensity x w q) := by linear_combination h1
    have h3 := mul_left_cancel₀ hlamq h2
    field_simp [hdet_ne]; linarith
  tfae_have 2 → 4 := by
    rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ 2 * φ q / tmbRelCurv w q,
      (contDiffOn_const.mul hφ_cd).div (hw.contDiffOn_tmbRelCurv.mono hVU) hK_ne,
      fun q hq ↦ ?_⟩
    dsimp only; rw [hφ_eq q hq]; ring
  tfae_have 4 → 2 := by
    rintro ⟨ψ, hψ_cd, hψ_eq⟩
    refine ⟨fun q ↦ ψ q * tmbRelCurv w q / 2,
      (hψ_cd.mul (hw.contDiffOn_tmbRelCurv.mono hVU)).div_const 2, fun q hq ↦ ?_⟩
    have h1 := hψ_eq q hq
    dsimp only at h1
    have h2 : 2 * tmbRelMeanCurv x w q = ψ q * tmbDensity x w q * tmbRelCurv w q := by
      rwa [div_eq_iff (hK_ne q hq)] at h1
    linarith [show ψ q * tmbRelCurv w q / 2 * tmbDensity x w q =
      (ψ q * tmbDensity x w q * tmbRelCurv w q) / 2 by ring]
  tfae_have 4 → 5 := by
    rintro ⟨ψ, hψ_cd, hψ_eq⟩
    refine ⟨ψ, hψ_cd, fun q hq ↦ ?_⟩
    dsimp only
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hVU hq.1, hq.2⟩ (hK_ne q hq.1)
    have h1 := hψ_eq q hq.1
    dsimp only at h1
    rw [← hid.2.2.2.2, hsum_rel_id q hq] at h1
    exact mul_left_cancel₀ hlamq (by linear_combination -h1)
  tfae_have 5 → 4 := by
    rintro ⟨g, hg_cd, hg_eq⟩
    refine ⟨g, hg_cd, eqOn_of_dense_subset
      ((contDiffOn_const.mul (hw.contDiffOn_tmbRelMeanCurv.mono hVU)).div
        (hw.contDiffOn_tmbRelCurv.mono hVU) hK_ne).continuousOn
      (hg_cd.continuousOn.mul (hw.contDiffOn_tmbDensity.continuousOn.mono hVU))
      hV_dense sdiff_subset fun q hq ↦ ?_⟩
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hVU hq.1, hq.2⟩ (hK_ne q hq.1)
    rw [← hid.2.2.2.2, hsum_rel_id q hq, hg_eq q hq]; ring
  tfae_finish

end

end Papers.arxiv_2011_09511
