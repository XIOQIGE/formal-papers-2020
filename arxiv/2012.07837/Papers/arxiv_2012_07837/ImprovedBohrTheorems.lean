module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
public import Papers.arxiv_2012_07837.BohrCommon

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Improved Area-Polynomial and Coefficient-Square Bohr Inequalities

Re-exports the classical subdisk-area Bohr refinements of Kayumov–Ponnusamy for bounded analytic
functions on $\mathbb{D}$ and establishes their harmonic analogues for normalized mappings
$f \in \mathcal{P}_{\mathcal{H}}^0(M)$ under standard Lean axioms: the area-polynomial Bohr
inequality involving $P_N(S_r(f)/\pi)$ and the dilogarithm remainder profile, and the
coefficient-square Bohr inequality involving $n(n - 1)(|a_n| + |b_n|)^2$.

## Main declarations

* Re-exported from `PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy`:
  `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt`,
  `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt`.
* `Papers.arxiv_2012_07837.areaPoly`, `Papers.arxiv_2012_07837.areaRemainderFn`,
  `Papers.arxiv_2012_07837.areaPolyBohrRadiusFn`, `Papers.arxiv_2012_07837.areaPolyBohrRadius`,
  `Papers.arxiv_2012_07837.theorem_2_10`, `Papers.arxiv_2012_07837.theorem_2_10_sharp`:
  area-polynomial Bohr radius equation, sharp radius, general inequality, and sharpness analysis.
* `Papers.arxiv_2012_07837.coeffSquareBohrRadiusFn`,
  `Papers.arxiv_2012_07837.coeffSquareBohrRadius`,
  `Papers.arxiv_2012_07837.theorem_2_13`, `Papers.arxiv_2012_07837.theorem_2_13_sharp`:
  coefficient-square Bohr radius equation, sharp radius, general inequality, and sharpness
  analysis.

## Source correspondence

* `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
  - Theorem 3.1 (, Kayumov–Ponnusamy 2017):
  `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt`,
  `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt`.
  - Theorem 3.4, , : `areaPoly`,
    `areaRemainderFn`, `areaPolyBohrRadiusFn`, `areaPolyBohrRadius`, `areaPolyBohrRadius_spec`,
    `theorem_2_10`, `theorem_2_10_sharp`.
  - Theorem 3.7, , : `coeffSquareBohrRadiusFn`,
    `coeffSquareBohrRadius`, `coeffSquareBohrRadius_spec`, `theorem_2_13`, `theorem_2_13_sharp`.

## Formalization Notes

* Equation  and $G(r)$ sign discrepancy in Theorem 3.4:
   places an outer factor $2M$ multiplying $P(r^2 + 4M^2 G(r))$ (absent in
  ) and writes $(1 - r^2)\ln(1 - r^2)$ in $G(r)$ instead of
  $(r^2 - 1)\ln(1 - r^2) = -(1 - r^2)\ln(1 - r^2)$ (required to equal
  $\sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$); `areaRemainderFn` and `areaPolyBohrRadiusFn` use
  the expressions matching  (also note $P(w) = w^N + \cdots + w$ has degree $N$ for
  $N \ge 1$, printed as $N - 1$ in prose).
* Sign discrepancy in  of Theorem 3.7: the printed equation
  writes $-2M(2M + 1)(r + (1 - r)\ln(1 - r))$ (which stays strictly negative on $(0, 1)$);
  `coeffSquareBohrRadiusFn` uses $+2M(2M + 1)(r + (1 - r)\ln(1 - r))$.
* Parameter bound $M < \frac{1}{2(2\ln 2 - 1)}$: Theorem 3.4 and Theorem 3.7 require $0 < M <
  \frac{1}{2(2\ln 2 - 1)}$ (`criticalMUpper`) for existence of
  a root in $(0, 1)$.
* Univalence and sharpness threshold $M \le \frac{1}{2\ln 2}$: `extremalFunction M` attains
  equality at the stated radius for $0 < M \le \frac{1}{2\ln 2}$ (`criticalMUnivalent`), whereas
  for $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$ it is non-univalent and satisfies strict
  inequality (`theorem_2_10_sharp`, `theorem_2_13_sharp`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

/-! ### Area-Polynomial Bohr Radius -/

/-- Auxiliary polynomial $P_N(w) = \sum_{k=1}^N w^k = w^N + w^{N-1} + \cdots + w$. -/
noncomputable def areaPoly (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, w ^ k

lemma areaPoly_def (N : ℕ) (w : ℝ) : areaPoly N w = ∑ k ∈ Finset.Icc 1 N, w ^ k := rfl

private lemma areaPoly_zero (N : ℕ) : areaPoly N 0 = 0 := by
  simp only [areaPoly]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  exact zero_pow hk0

private lemma areaPoly_mono {N : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hle : w₁ ≤ w₂) :
    areaPoly N w₁ ≤ areaPoly N w₂ :=
  Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hw₁ hle k

private lemma continuous_areaPoly (N : ℕ) : Continuous (areaPoly N) := by
  unfold areaPoly; fun_prop

/-- Subdisk-area remainder profile
$G_1(r) = r^2(\mathrm{Li}_2(r^2) - 1) + (r^2 - 1)\ln(1 - r^2)$, equal to
$\sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$ for $r \in [0, 1)$. -/
noncomputable def areaRemainderFn (r : ℝ) : ℝ :=
  r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (r ^ 2 - 1) * Real.log (1 - r ^ 2)

lemma areaRemainderFn_def (r : ℝ) :
    areaRemainderFn r =
      r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (r ^ 2 - 1) * Real.log (1 - r ^ 2) := rfl

private lemma areaRemainderFn_zero : areaRemainderFn 0 = 0 := by
  simp [areaRemainderFn]

private lemma hasSum_areaRemainderFn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
      (areaRemainderFn r) := by
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 two_ne_zero
  refine (hasSum_pow_div_nat_mul_pred_sq hr2).congr_fun fun n ↦ ?_
  rw [← pow_mul, mul_comm 2 (n + 2)]

/-- Nonnegativity of `areaRemainderFn r` on $[0, 1)$. -/
lemma areaRemainderFn_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ areaRemainderFn r :=
  (hasSum_areaRemainderFn hr0 hr1).nonneg fun _ ↦ div_nonneg (pow_nonneg hr0 _) (by positivity)

private lemma areaRemainderFn_monoOn : MonotoneOn areaRemainderFn (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have h1 := hasSum_areaRemainderFn hr₁.1 hr₁.2
  have h2 := hasSum_areaRemainderFn hr₂.1 hr₂.2
  refine h1.tsum_eq.symm.trans_le (le_trans (h1.summable.tsum_le_tsum (fun n ↦ ?_) h2.summable)
    h2.tsum_eq.le)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hle _) (by positivity)

private lemma continuousOn_areaRemainderFn : ContinuousOn areaRemainderFn (Ico 0 1) := by
  have hc_li : ContinuousOn (fun x : ℝ ↦ realPolylogTwo x) (Ico 0 1) := by
    have hball : Ico (0 : ℝ) 1 ⊆ (fun x : ℝ ↦ (x : ℂ)) ⁻¹' closedBall (0 : ℂ) 1 := by
      intro x hx
      rw [mem_preimage, mem_closedBall_zero_iff, Complex.norm_of_nonneg hx.1]
      exact hx.2.le
    exact Complex.continuous_re.comp_continuousOn
      (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
        (Complex.continuous_ofReal.continuousOn) hball)
  have hc_li2 : ContinuousOn (fun r : ℝ ↦ realPolylogTwo (r ^ 2)) (Ico 0 1) :=
    hc_li.comp (continuous_pow 2).continuousOn fun r hr ↦
      ⟨sq_nonneg r, pow_lt_one₀ hr.1 hr.2 two_ne_zero⟩
  have hc_log : ContinuousOn (fun r : ℝ ↦ (r ^ 2 - 1) * Real.log (1 - r ^ 2)) (Ico 0 1) := by
    have hcont : Continuous fun r : ℝ ↦ -((1 - r ^ 2) * Real.log (1 - r ^ 2)) :=
      (Real.continuous_mul_log.comp (continuous_const.sub (continuous_pow 2))).neg
    refine hcont.continuousOn.congr fun r _ ↦ ?_
    ring
  have hsq : ContinuousOn (fun r : ℝ ↦ r ^ 2 * (realPolylogTwo (r ^ 2) - 1)) (Ico 0 1) :=
    ((continuous_pow 2).continuousOn).mul (hc_li2.sub continuousOn_const)
  exact hsq.add hc_log

/-- Radial equation function for the area-polynomial Bohr inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_4(r) = r + 2M(r + (1 - r)\ln(1 - r)) + P_N(r^2 + 4M^2 G_1(r)) - (1 + 2M(1 - 2\ln 2))$. -/
noncomputable def areaPolyBohrRadiusFn (M : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  radialUpperFn M r + areaPoly N (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) -
    (1 + 2 * M * (1 - 2 * Real.log 2))

lemma areaPolyBohrRadiusFn_def (M : ℝ) (N : ℕ) (r : ℝ) :
    areaPolyBohrRadiusFn M N r =
      radialUpperFn M r + areaPoly N (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := rfl

private lemma areaPolyBohrRadiusFn_zero (M : ℝ) (N : ℕ) :
    areaPolyBohrRadiusFn M N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  simp [areaPolyBohrRadiusFn, radialUpperFn_zero, areaRemainderFn_zero, areaPoly_zero]

private lemma continuousOn_areaPolyBohrRadiusFn (M : ℝ) (N : ℕ) :
    ContinuousOn (areaPolyBohrRadiusFn M N) (Ico 0 1) := by
  have hc_arg : ContinuousOn (fun r : ℝ ↦ r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) (Ico 0 1) :=
    (continuous_pow 2).continuousOn.add (continuousOn_const.mul continuousOn_areaRemainderFn)
  exact ((continuousOn_radialUpperFn M).add
    ((continuous_areaPoly N).comp_continuousOn hc_arg)).sub continuousOn_const

/-- Strict monotonicity of `areaPolyBohrRadiusFn M N` on $[0, 1)$ for $M > 0$. -/
lemma strictMonoOn_areaPolyBohrRadiusFn {M : ℝ} (hM : 0 < M) (N : ℕ) :
    StrictMonoOn (areaPolyBohrRadiusFn M N) (Ico 0 1) := by
  have hs1 := strictMonoOn_radialUpperFn hM
  intro r₁ hr₁ r₂ hr₂ hlt
  have harg_le : r₁ ^ 2 + 4 * M ^ 2 * areaRemainderFn r₁ ≤
      r₂ ^ 2 + 4 * M ^ 2 * areaRemainderFn r₂ := by
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.1 hlt.le 2
    have hrem := areaRemainderFn_monoOn hr₁ hr₂ hlt.le
    nlinarith [sq_nonneg M]
  have harg_nn : 0 ≤ r₁ ^ 2 + 4 * M ^ 2 * areaRemainderFn r₁ := by
    have hrem := areaRemainderFn_nonneg hr₁.1 hr₁.2
    positivity
  have hp := areaPoly_mono (N := N) harg_nn harg_le
  have h1 := hs1 hr₁ hr₂ hlt
  dsimp [areaPolyBohrRadiusFn]
  linarith

private lemma exists_unique_root_areaPolyBohrRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) (N : ℕ) :
    ∃! r ∈ Ioo (0 : ℝ) 1, areaPolyBohrRadiusFn M N r = 0 := by
  refine exists_unique_root_Ioo (continuousOn_areaPolyBohrRadiusFn M N)
    (strictMonoOn_areaPolyBohrRadiusFn hM N) ?_ ?_
  · rw [areaPolyBohrRadiusFn_zero]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have hlim1 : Tendsto (radialUpperFn M) (𝓝[<] 1) (𝓝 (1 + 2 * M)) :=
      tendsto_radialUpperFn_one M
    have hL : 0 < 1 + 2 * M - (1 + 2 * M * (1 - 2 * Real.log 2)) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        0 < radialUpperFn M r - (1 + 2 * M * (1 - 2 * Real.log 2)) :=
      (hlim1.sub tendsto_const_nhds).eventually (lt_mem_nhds hL)
    obtain ⟨r₁, hr₁⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    refine ⟨r₁, hr₁.2, ?_⟩
    have harg_nn : 0 ≤ r₁ ^ 2 + 4 * M ^ 2 * areaRemainderFn r₁ := by
      have hrem := areaRemainderFn_nonneg hr₁.2.1.le hr₁.2.2
      positivity
    have hp_nn : 0 ≤ areaPoly N (r₁ ^ 2 + 4 * M ^ 2 * areaRemainderFn r₁) := by
      rw [← areaPoly_zero N]
      exact areaPoly_mono le_rfl harg_nn
    dsimp [areaPolyBohrRadiusFn]
    linarith [hr₁.1]

/-- The area-polynomial Bohr radius $r_N(M)$, defined as the infimum of roots of
`areaPolyBohrRadiusFn M N` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$). -/
noncomputable def areaPolyBohrRadius (M : ℝ) (N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | areaPolyBohrRadiusFn M N r = 0}

lemma areaPolyBohrRadius_def (M : ℝ) (N : ℕ) :
    areaPolyBohrRadius M N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | areaPolyBohrRadiusFn M N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `areaPolyBohrRadius M N` as a root of
`areaPolyBohrRadiusFn M N` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$. -/
lemma areaPolyBohrRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper) (N : ℕ) :
    areaPolyBohrRadius M N ∈ Ioo (0 : ℝ) 1 ∧
      areaPolyBohrRadiusFn M N (areaPolyBohrRadius M N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, areaPolyBohrRadiusFn M N r = 0 → r = areaPolyBohrRadius M N :=
  sInf_root_eq_unique (exists_unique_root_areaPolyBohrRadiusFn hM hM_lt N)

private lemma harmonicSubdiskArea_nonneg_of_le_exp_sub_one {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {r : ℝ} (hr1 : r < 1)
    (hr_exp : r ≤ Real.exp (1 / (2 * M)) - 1) :
    0 ≤ harmonicSubdiskArea f r := by
  rw [harmonicSubdiskArea_def]
  refine setIntegral_nonneg isOpen_ball.measurableSet fun z hz ↦ ?_
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  rw [complexJacobian_eq_analyticPart_coanalyticPart hf.isNormalizedHarmonicZero.1.1 hz1]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hpos : 0 ≤ (deriv (analyticPart f) z).re - ‖deriv (coanalyticPart f) z‖ := by
    by_cases hz0 : z = 0
    · obtain ⟨_, hdan0, _, hdco0⟩ :=
        hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero
      rw [hz0, hdan0, hdco0]; norm_num
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u := z / (‖z‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_of_nonneg hz_nn, div_self hz_pos.ne']
      have hzu : (‖z‖ : ℂ) * u = z := by
        have hne' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        dsimp [u]; field_simp [hne']
      have hlow := hf.one_sub_two_mul_log_le_re_deriv_sub_norm_deriv hu hz_nn hz_lt
      rw [hzu] at hlow
      have hz_r : ‖z‖ < r := mem_ball_zero_iff.mp hz
      have hz_exp : 1 + ‖z‖ < Real.exp (1 / (2 * M)) := by linarith
      have hlog_lt : Real.log (1 + ‖z‖) < 1 / (2 * M) := by
        simpa [Real.log_exp] using Real.log_lt_log (by linarith) hz_exp
      have h2M_pos : 0 < 2 * M := mul_pos two_pos hf.pos
      have hmul_lt : 2 * M * Real.log (1 + ‖z‖) < 1 := by rwa [← lt_div_iff₀' h2M_pos]
      linarith
  have hre_le := Complex.re_le_norm (deriv (analyticPart f) z)
  have hnorm_le : ‖deriv (coanalyticPart f) z‖ ≤ ‖deriv (analyticPart f) z‖ := by linarith
  have hsq : ‖deriv (coanalyticPart f) z‖ ^ 2 ≤ ‖deriv (analyticPart f) z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  linarith

private lemma areaPolyBohrRadius_le_exp_sub_one {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {N : ℕ} (hN : 1 ≤ N) :
    areaPolyBohrRadius M N ≤ Real.exp (1 / (2 * M)) - 1 := by
  obtain ⟨hr_mem, hFr, _⟩ := areaPolyBohrRadius_spec hM hM_lt N
  set r : ℝ := areaPolyBohrRadius M N
  have hr0 : 0 ≤ r := hr_mem.1.le
  have hr1 : r < 1 := hr_mem.2
  have hrem_nn : 0 ≤ areaRemainderFn r := areaRemainderFn_nonneg hr0 hr1
  have hlog_nn : 0 ≤ r + (1 - r) * Real.log (1 - r) := by
    have hsum : HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        (r + (1 - r) * Real.log (1 - r)) :=
      hasSum_pow_div_nat_mul_log (by rw [abs_of_nonneg hr0]; exact hr1)
    exact hsum.nonneg fun n ↦ div_nonneg (pow_nonneg hr0 _) (by positivity)
  have hp_ge : r ^ 2 ≤ areaPoly N (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) := by
    have hw1 : r ^ 2 ≤ r ^ 2 + 4 * M ^ 2 * areaRemainderFn r := by nlinarith [sq_nonneg M]
    have hterm : (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) ^ 1 ≤
        areaPoly N (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) :=
      Finset.single_le_sum (fun k _ ↦ pow_nonneg (by positivity) k)
        (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    nlinarith [pow_one (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r)]
  have hquad : r + r ^ 2 ≤ 1 + 2 * M * (1 - 2 * Real.log 2) := by
    rw [areaPolyBohrRadiusFn_def, radialUpperFn_def] at hFr
    nlinarith
  rcases le_or_gt M (1 / 2) with hM_le | hM_gt
  · have hinv : 1 ≤ 1 / (2 * M) := by rw [le_div_iff₀ (mul_pos two_pos hM)]; linarith
    have hexp : 2 < Real.exp (1 / (2 * M)) :=
      lt_of_lt_of_le Real.exp_one_gt_two (Real.exp_le_exp.mpr hinv)
    linarith
  · have hr_quad : r + r ^ 2 ≤ 2 - 2 * Real.log 2 := by
      have h12 : 1 - 2 * Real.log 2 ≤ 0 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hr_lt45 : r < 0.45 := by
      by_contra hge
      push Not at hge
      have h1 : 0.45 + 0.45 ^ 2 ≤ r + r ^ 2 := by nlinarith
      have h2 : 2 - 2 * Real.log 2 < 0.62 := by linarith [Real.log_two_gt_d9]
      linarith
    have hinv_gt : 2 * Real.log 2 - 1 < 1 / (2 * M) := by
      have h := (lt_div_iff₀ (mul_pos two_pos (by linarith [Real.log_two_gt_d9] :
        0 < 2 * Real.log 2 - 1))).mp hM_lt
      rw [lt_div_iff₀ (mul_pos two_pos hM)]
      linarith
    have h4e : 1.45 ≤ Real.exp (2 * Real.log 2 - 1) := by
      have hmul : (1.45 : ℝ) * Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        calc
          (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by positivity)).symm
          _ = Real.exp (Real.log ((2 : ℝ) ^ 2)) := by norm_num
          _ = Real.exp (2 * Real.log 2) := by rw [Real.log_pow]; norm_num
      have hexp_sub : Real.exp (2 * Real.log 2 - 1) = 4 / Real.exp 1 := by
        rw [Real.exp_sub, h4]
      rw [hexp_sub, le_div_iff₀ (Real.exp_pos 1)]
      exact hmul
    have hexp_gt : 1.45 < Real.exp (1 / (2 * M)) :=
      lt_of_le_of_lt h4e (Real.exp_lt_exp.mpr hinv_gt)
    linarith

/-- Area-polynomial Bohr inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 1$, then
$r + \sum_{k=0}^\infty (\|a_{k+2}\| + \|b_{k+2}\|) r^{k+2} + P_N(S_r(f)/\pi) \le
d(f(0), \partial f(\mathbb{D}))$ for every $r \in [0, r_N(M)]$. -/
theorem theorem_2_10 {M : ℝ} (hM_lt : M < criticalMUpper) {N : ℕ} (hN : 1 ≤ N)
    {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ areaPolyBohrRadius M N) :
    r + (∑' k : ℕ, (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) * r ^ (k + 2)) +
      areaPoly N (harmonicSubdiskArea f r / Real.pi) ≤ distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := areaPolyBohrRadius_spec hf.pos hM_lt N
  have hr1 : r < 1 := hr.trans_lt hr_mem.2
  have htail := hf.tail_coeff_sum_le (by norm_num : 2 ≤ 2) hr0 hr1
  rw [tailLogSumFn_two] at htail
  have harea := hf.harmonicSubdiskArea_div_pi_le hr0 hr1
  have harea_nn : 0 ≤ harmonicSubdiskArea f r / Real.pi :=
    div_nonneg (harmonicSubdiskArea_nonneg_of_le_exp_sub_one hf hr1
      (hr.trans (areaPolyBohrRadius_le_exp_sub_one hf.pos hM_lt hN))) Real.pi_pos.le
  have hp := areaPoly_mono (N := N) harea_nn harea
  have hle0 : areaPolyBohrRadiusFn M N r ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_areaPolyBohrRadiusFn hf.pos N) hr_mem hFr hr0 hr
  rw [areaPolyBohrRadiusFn_def, radialUpperFn_def, areaRemainderFn_def] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `areaPolyBohrRadius M N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and every
$N : \mathbb{N}$: when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at $r_N(M)$
and exceeds $d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_N(M), 1)$; when
$M > \frac{1}{2\ln 2}$, `extremalFunction M` satisfies strict inequality at $r_N(M)$. -/
theorem theorem_2_10_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper) (N : ℕ) :
    (M ≤ criticalMUnivalent →
      let rstar := areaPolyBohrRadius M N
      (rstar + (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * rstar ^ (k + 2)) +
        areaPoly N (harmonicSubdiskArea (extremalFunction M) rstar / Real.pi) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          r + (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * r ^ (k + 2)) +
            areaPoly N (harmonicSubdiskArea (extremalFunction M) r / Real.pi)) ∧
    (criticalMUnivalent < M →
      let rstar := areaPolyBohrRadius M N
      rstar + (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * rstar ^ (k + 2)) +
        areaPoly N (harmonicSubdiskArea (extremalFunction M) rstar / Real.pi) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := areaPolyBohrRadius_spec hM hM_lt N
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      r + (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * r ^ (k + 2)) +
        areaPoly N (harmonicSubdiskArea (extremalFunction M) r / Real.pi) =
        radialUpperFn M r + areaPoly N (r ^ 2 + 4 * M ^ 2 * areaRemainderFn r) := by
    intro r hr0 hr1
    have htail := tsum_tail_extremalFunction hM (by norm_num : 2 ≤ 2) hr0 hr1
    rw [tailLogSumFn_two] at htail
    have harea : harmonicSubdiskArea (extremalFunction M) r / Real.pi =
        r ^ 2 + 4 * M ^ 2 * areaRemainderFn r := by
      rw [(isInHarmonicClassP0_extremalFunction hM).harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1]
      congr 1
      have hsum_rhs := (hasSum_areaRemainderFn hr0 hr1).mul_left (4 * M ^ 2)
      rw [← hsum_rhs.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have hcoeff := norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM
        (n := n + 2) (by omega)
      rw [coanalyticCoeff_extremalFunction, norm_zero, add_zero] at hcoeff
      have hn_cast : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [coanalyticCoeff_extremalFunction, norm_zero, hcoeff, hn_cast]
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        ((n + 2 : ℕ) : ℝ) * ((2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 - 0 ^ 2) *
            r ^ (2 * (n + 2))
          = ((n + 2 : ℕ) : ℝ) * (4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) *
              r ^ (2 * (n + 2)) := by ring
        _ = 4 * M ^ 2 * (r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
            field_simp [hne]
    rw [htail, harea, radialUpperFn_def]
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      dsimp [areaPolyBohrRadiusFn] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : areaPolyBohrRadiusFn M N (areaPolyBohrRadius M N) < areaPolyBohrRadiusFn M N r :=
        strictMonoOn_areaPolyBohrRadiusFn hM N ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr] at hgt
      dsimp [areaPolyBohrRadiusFn] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    dsimp [areaPolyBohrRadiusFn] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

/-! ### Coefficient-Square Bohr Radius -/

/-- Radial equation function for the coefficient-square Bohr inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_5(r) = r + 2M(2M + 1)(r + (1 - r)\ln(1 - r)) - (1 + 2M(1 - 2\ln 2))$. -/
noncomputable def coeffSquareBohrRadiusFn (M r : ℝ) : ℝ :=
  r + 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) -
    (1 + 2 * M * (1 - 2 * Real.log 2))

lemma coeffSquareBohrRadiusFn_def (M r : ℝ) :
    coeffSquareBohrRadiusFn M r =
      r + 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := rfl

/-- Value of `coeffSquareBohrRadiusFn M` at $r = 0$. -/
lemma coeffSquareBohrRadiusFn_zero (M : ℝ) :
    coeffSquareBohrRadiusFn M 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  simp [coeffSquareBohrRadiusFn]

private lemma hasDerivAt_coeffSquareBohrRadiusFn (M : ℝ) {r : ℝ} (hr1 : r < 1) :
    HasDerivAt (coeffSquareBohrRadiusFn M)
      (1 - 2 * M * (2 * M + 1) * Real.log (1 - r)) r := by
  have hd := (hasDerivAt_id r).add
    ((hasDerivAt_one_sub_mul_log hr1).const_mul (2 * M * (2 * M + 1)))
  exact (hd.sub_const _).congr_deriv (by ring)

private lemma continuousOn_coeffSquareBohrRadiusFn (M : ℝ) :
    ContinuousOn (coeffSquareBohrRadiusFn M) (Ico 0 1) :=
  fun _ hr ↦ (hasDerivAt_coeffSquareBohrRadiusFn M hr.2).continuousAt.continuousWithinAt

/-- Strict monotonicity of `coeffSquareBohrRadiusFn M` on $[0, 1)$ for $M > 0$. -/
lemma strictMonoOn_coeffSquareBohrRadiusFn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (coeffSquareBohrRadiusFn M) (Ico 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1)
    (continuousOn_coeffSquareBohrRadiusFn M)
    (fun _ hr ↦ (hasDerivAt_coeffSquareBohrRadiusFn M (interior_subset hr).2).hasDerivWithinAt)
    fun r hr ↦ ?_
  have hr_mem : r ∈ Ioo 0 1 := by simpa [interior_Ico] using hr
  have hlog : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith [hr_mem.2])
    (by linarith [hr_mem.1])
  have hprod : 0 ≤ 2 * M * (2 * M + 1) := by positivity
  have hneg : 2 * M * (2 * M + 1) * Real.log (1 - r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hprod hlog
  linarith

private lemma tendsto_coeffSquareBohrRadiusFn_one (M : ℝ) :
    Tendsto (coeffSquareBohrRadiusFn M) (𝓝[<] 1)
      (𝓝 (1 + 2 * M * (2 * M + 1) - (1 + 2 * M * (1 - 2 * Real.log 2)))) := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousWithinAt.tendsto
  have hmul : Tendsto (fun r : ℝ ↦ 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)))
      (𝓝[<] 1) (𝓝 (2 * M * (2 * M + 1))) := by
    simpa using tendsto_const_nhds.mul tendsto_one_sub_mul_log_one
  change Tendsto (fun r : ℝ ↦ r + 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) -
    (1 + 2 * M * (1 - 2 * Real.log 2))) (𝓝[<] 1) _
  exact (hid.add hmul).sub tendsto_const_nhds

private lemma exists_unique_root_coeffSquareBohrRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) :
    ∃! r ∈ Ioo (0 : ℝ) 1, coeffSquareBohrRadiusFn M r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_pos (continuousOn_coeffSquareBohrRadiusFn M)
    (strictMonoOn_coeffSquareBohrRadiusFn hM) ?_ ?_ (tendsto_coeffSquareBohrRadiusFn_one M)
  · rw [coeffSquareBohrRadiusFn_zero]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : 1 + 2 * M * (2 * M + 1) - (1 + 2 * M * (1 - 2 * Real.log 2)) =
        4 * M ^ 2 + 4 * M * Real.log 2 := by ring
    rw [heq]
    positivity

/-- The coefficient-square Bohr radius $r_M$, defined as the infimum of roots of
`coeffSquareBohrRadiusFn M` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$). -/
noncomputable def coeffSquareBohrRadius (M : ℝ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | coeffSquareBohrRadiusFn M r = 0}

lemma coeffSquareBohrRadius_def (M : ℝ) :
    coeffSquareBohrRadius M =
      sInf {r ∈ Ioo (0 : ℝ) 1 | coeffSquareBohrRadiusFn M r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `coeffSquareBohrRadius M` as a root of
`coeffSquareBohrRadiusFn M` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$. -/
lemma coeffSquareBohrRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper) :
    coeffSquareBohrRadius M ∈ Ioo (0 : ℝ) 1 ∧
      coeffSquareBohrRadiusFn M (coeffSquareBohrRadius M) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, coeffSquareBohrRadiusFn M r = 0 → r = coeffSquareBohrRadius M :=
  sInf_root_eq_unique (exists_unique_root_coeffSquareBohrRadiusFn hM hM_lt)

/-- Coefficient-square Bohr inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$, then
$r + \sum_{k=0}^\infty \bigl(\|a_{k+2}\| + \|b_{k+2}\| +
(k + 2)(k + 1)(\|a_{k+2}\| + \|b_{k+2}\|)^2\bigr) r^{k+2} \le
d(f(0), \partial f(\mathbb{D}))$ for every $r \in [0, r_M]$. -/
theorem theorem_2_13 {M : ℝ} (hM_lt : M < criticalMUpper) {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ coeffSquareBohrRadius M) :
    r + (∑' k : ℕ, ((‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) +
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2) * r ^ (k + 2)) ≤
      distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := coeffSquareBohrRadius_spec hf.pos hM_lt
  have hr1 : r < 1 := hr.trans_lt hr_mem.2
  have hsum_rhs := (hasSum_tailLogSumFn (by norm_num : 2 ≤ 2)
    (by rw [abs_of_nonneg hr0]; exact hr1)).mul_left (2 * M * (2 * M + 1))
  rw [tailLogSumFn_two] at hsum_rhs
  have hs1 := (summable_nat_add_iff 2).mpr
    (summable_norm_analyticCoeff_add_norm_coanalyticCoeff_mul_pow f
      (by rw [abs_of_nonneg hr0]; exact hr1))
  have hs2 := (summable_nat_add_iff 2).mpr
    (summable_nat_mul_pred_mul_norm_coeff_add_sq_mul_pow f hr0 hr1)
  have hs_lhs : Summable fun k : ℕ ↦ ((‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) +
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2) * r ^ (k + 2) :=
    (hs1.add hs2).congr fun k ↦ by ring
  have hseries_le : (∑' k : ℕ, ((‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) +
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2) * r ^ (k + 2)) ≤
      2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) := by
    rw [← hsum_rhs.tsum_eq]
    refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) hsum_rhs.summable
    have hcoeff := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := k + 2) (by omega)
    have hden_pos : 0 < ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hsq : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 ≤
        4 * M ^ 2 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hcoeff 2
      have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
      refine h2.trans_eq ?_
      field_simp [hden_pos.ne']
      ring
    calc
      ((‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) +
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2) * r ^ (k + 2)
        ≤ (2 * M / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) +
            4 * M ^ 2 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) * r ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (add_le_add hcoeff hsq) (pow_nonneg hr0 _)
      _ = 2 * M * (2 * M + 1) *
            (r ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) := by ring
  have hle0 : coeffSquareBohrRadiusFn M r ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_coeffSquareBohrRadiusFn hf.pos) hr_mem hFr hr0 hr
  dsimp [coeffSquareBohrRadiusFn] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `coeffSquareBohrRadius M` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$: when
$M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at $r_M$ and exceeds
$d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_M, 1)$; when $M > \frac{1}{2\ln 2}$,
`extremalFunction M` satisfies strict inequality at $r_M$. -/
theorem theorem_2_13_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper) :
    (M ≤ criticalMUnivalent →
      let rstar := coeffSquareBohrRadius M
      (rstar + (∑' k : ℕ, ((‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) +
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2) * rstar ^ (k + 2)) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          r + (∑' k : ℕ, ((‖analyticCoeff (extremalFunction M) (k + 2)‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) +
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
                ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2) * r ^ (k + 2))) ∧
    (criticalMUnivalent < M →
      let rstar := coeffSquareBohrRadius M
      rstar + (∑' k : ℕ, ((‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) +
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2) * rstar ^ (k + 2)) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := coeffSquareBohrRadius_spec hM hM_lt
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      r + (∑' k : ℕ, ((‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) +
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2) * r ^ (k + 2)) =
        r + 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) := by
    intro r hr0 hr1
    congr 1
    have hsum_rhs := (hasSum_tailLogSumFn (by norm_num : 2 ≤ 2)
      (by rw [abs_of_nonneg hr0]; exact hr1)).mul_left (2 * M * (2 * M + 1))
    rw [tailLogSumFn_two] at hsum_rhs
    rw [← hsum_rhs.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM (by omega)]
    have hden_ne : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    field_simp [hden_ne]
    ring
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      dsimp [coeffSquareBohrRadiusFn] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : coeffSquareBohrRadiusFn M (coeffSquareBohrRadius M) <
          coeffSquareBohrRadiusFn M r :=
        strictMonoOn_coeffSquareBohrRadiusFn hM ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr] at hgt
      dsimp [coeffSquareBohrRadiusFn] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    dsimp [coeffSquareBohrRadiusFn] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

end Papers.arxiv_2012_07837
