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

public import Papers.arxiv_2012_07837.BohrCommon

/-!
# Bohr–Rogosinski Inequalities for $\mathcal{P}_{\mathcal{H}}^0(M)$

Establishes sharp linear, squared, and power-argument Bohr–Rogosinski inequalities for normalized
harmonic mappings $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ on the open unit disc in Lean with
standard axioms. For $0 < M < \frac{1}{2(2\ln 2 - 1)}$, each defining radial equation admits a
unique root in $(0, 1)$; the corresponding inequality holds up to that radius, attains equality on
`extremalFunction M` for $0 < M \le \frac{1}{2\ln 2}$, and satisfies strict inequality on
`extremalFunction M` for $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$.

## Main declarations

* `Papers.arxiv_2012_07837.bohrRogosinskiRadiusFn`,
  `Papers.arxiv_2012_07837.bohrRogosinskiRadius`,
  `Papers.arxiv_2012_07837.remark_2_1_part1`,
  `Papers.arxiv_2012_07837.theorem_2_1`,
  `Papers.arxiv_2012_07837.theorem_2_1_sharp`: linear Bohr–Rogosinski radius equation, sharp
  radius, root non-existence above `criticalMUpper`, general inequality, and sharpness analysis.
* `Papers.arxiv_2012_07837.squaredBohrRogosinskiRadiusFn`,
  `Papers.arxiv_2012_07837.squaredBohrRogosinskiRadius`,
  `Papers.arxiv_2012_07837.theorem_2_4`,
  `Papers.arxiv_2012_07837.theorem_2_4_sharp`: squared Bohr–Rogosinski radius equation, sharp
  radius, general inequality, and sharpness analysis.
* `Papers.arxiv_2012_07837.powerArgBohrRogosinskiRadiusFn`,
  `Papers.arxiv_2012_07837.powerArgBohrRogosinskiRadius`,
  `Papers.arxiv_2012_07837.theorem_2_7`,
  `Papers.arxiv_2012_07837.theorem_2_7_analyticTail`,
  `Papers.arxiv_2012_07837.theorem_2_7_sharp`: power-argument Bohr–Rogosinski radius equation,
  sharp radius, harmonic and analytic-tail inequalities, and sharpness analysis.

## Source correspondence

* `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
  - , , : `bohrRogosinskiRadiusFn`,
    `bohrRogosinskiRadius`, `bohrRogosinskiRadius_spec`, `theorem_2_1`, `theorem_2_1_sharp`.
  - Remark after  (part (i)): `remark_2_1_part1`.
  - , , : `squaredBohrRogosinskiRadiusFn`,
    `squaredBohrRogosinskiRadius`, `squaredBohrRogosinskiRadius_spec`, `theorem_2_4`,
    `theorem_2_4_sharp`.
  - , , : `powerArgBohrRogosinskiRadiusFn`,
    `powerArgBohrRogosinskiRadius`, `powerArgBohrRogosinskiRadius_spec`, `theorem_2_7`,
    `theorem_2_7_analyticTail`, `theorem_2_7_sharp`.

## Formalization Notes

* Parameter bound $M < \frac{1}{2(2\ln 2 - 1)}$: , , and
   state the existence of a root in $(0, 1)$ under $M > 0$ alone; for
  $M \ge \frac{1}{2(2\ln 2 - 1)}$ (`criticalMUpper`), each defining radial function is nonnegative
  at $0$ and strictly increasing on $[0, 1)$, so no root exists in $(0, 1)$ (`remark_2_1_part1`).
* Remark after , parts (ii)–(iii): the remark states that $H_{N, M}(r) = 0$ has no
  solutions in $(0, 1)$ for odd $N$ and no real roots for even $N$, whereas for
  $0 < M < \frac{1}{2(2\ln 2 - 1)}$ it admits a unique root in $(0, 1)$ for every $N \ge 2$
  (`exists_unique_root_bohrRogosinskiRadiusFn`).
* Univalence and sharpness threshold $M \le \frac{1}{2\ln 2}$: `extremalFunction M` attains
  $d(0, \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$ and equality at the stated radius for
  $0 < M \le \frac{1}{2\ln 2}$ (`criticalMUnivalent`), whereas for
  $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$ it is non-univalent on $\mathbb{D}$ and yields
  strict inequality (`theorem_2_1_sharp`, `theorem_2_4_sharp`, `theorem_2_7_sharp`).
* Summation index in : the printed sum starts at $n = 1$ (where $n(n - 1) = 0$);
  `squaredBohrRogosinskiRadiusFn` starts at $n = 2$, matching .
* Sign discrepancy in : the printed equation writes $-2M(\dots)$ and
  $+\sum_{n=2}^{N-1} \frac{r^n}{n(n-1)}$ (which remains strictly negative on $(0, 1)$);
  `powerArgBohrRogosinskiRadiusFn` uses $+2M(\dots)$ and $-\sum_{n=2}^{N-1} \frac{r^n}{n(n-1)}$,
  matching .
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

private lemma strictMonoOn_add_two_mul_tail {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Ico 0 1)) :
    StrictMonoOn (fun r ↦ g r + 2 * M * tailLogSumFn N r -
      (1 + 2 * M * (1 - 2 * Real.log 2))) (Ico 0 1) := by
  have hs2 : MonotoneOn (fun r ↦ 2 * M * tailLogSumFn N r) (Ico 0 1) :=
    fun r₁ hr₁ r₂ hr₂ hle ↦ mul_le_mul_of_nonneg_left (tailLogSumFn_monoOn hN hr₁ hr₂ hle)
      (mul_pos two_pos hM).le
  intro r₁ hr₁ r₂ hr₂ hlt
  linarith [hg hr₁ hr₂ hlt, hs2 hr₁ hr₂ hlt.le]

/-! ### Linear Bohr–Rogosinski Radius -/

/-- Radial equation function for the linear Bohr–Rogosinski inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_1(r) = r - 1 + 2M\bigl(2r - 1 + 2(1 - r)\ln(1 - r) - \sum_{n=2}^{N-1} \frac{r^n}{n(n-1)} +
\ln 4\bigr)$. -/
noncomputable def bohrRogosinskiRadiusFn (M : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 + 2 * M *
    (2 * r - 1 + 2 * (1 - r) * Real.log (1 - r) -
      ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4)

lemma bohrRogosinskiRadiusFn_def (M : ℝ) (N : ℕ) (r : ℝ) :
    bohrRogosinskiRadiusFn M N r =
      r - 1 + 2 * M *
        (2 * r - 1 + 2 * (1 - r) * Real.log (1 - r) -
          ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4) := rfl

/-- Rewrites `bohrRogosinskiRadiusFn M N r` in terms of `radialUpperFn M r` and
`tailLogSumFn N r`. -/
lemma bohrRogosinskiRadiusFn_eq (M : ℝ) (N : ℕ) (r : ℝ) :
    bohrRogosinskiRadiusFn M N r =
      radialUpperFn M r + 2 * M * tailLogSumFn N r - (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [bohrRogosinskiRadiusFn, radialUpperFn_def, tailLogSumFn_def, hlog4]
  ring

private lemma bohrRogosinskiRadiusFn_zero (M : ℝ) (N : ℕ) :
    bohrRogosinskiRadiusFn M N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  rw [bohrRogosinskiRadiusFn_eq, radialUpperFn_zero, tailLogSumFn_zero]
  ring

/-- Continuity of `bohrRogosinskiRadiusFn M N` on $[0, 1)$. -/
lemma continuousOn_bohrRogosinskiRadiusFn (M : ℝ) (N : ℕ) :
    ContinuousOn (bohrRogosinskiRadiusFn M N) (Ico 0 1) := by
  have heq : EqOn (bohrRogosinskiRadiusFn M N)
      (fun r ↦ radialUpperFn M r + 2 * M * tailLogSumFn N r - (1 + 2 * M * (1 - 2 * Real.log 2)))
      (Ico 0 1) := fun r _ ↦ bohrRogosinskiRadiusFn_eq M N r
  exact ((continuousOn_radialUpperFn M).add
    (continuousOn_const.mul (continuousOn_tailLogSumFn N))).sub continuousOn_const |>.congr heq

/-- Strict monotonicity of `bohrRogosinskiRadiusFn M N` on $[0, 1)$ for $M > 0$ and $N \ge 2$. -/
lemma strictMonoOn_bohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (bohrRogosinskiRadiusFn M N) (Ico 0 1) := by
  have heq : bohrRogosinskiRadiusFn M N = fun r ↦
      radialUpperFn M r + 2 * M * tailLogSumFn N r - (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (bohrRogosinskiRadiusFn_eq M N)
  rw [heq]
  exact strictMonoOn_add_two_mul_tail hM hN (strictMonoOn_radialUpperFn hM)

private lemma tendsto_bohrRogosinskiRadiusFn_one (M : ℝ) (N : ℕ) :
    Tendsto (bohrRogosinskiRadiusFn M N) (𝓝[<] 1)
      (𝓝 (2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * M * Real.log 4)) := by
  have heq : bohrRogosinskiRadiusFn M N = fun r ↦
      radialUpperFn M r + 2 * M * tailLogSumFn N r - (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (bohrRogosinskiRadiusFn_eq M N)
  rw [heq]
  have hlim1 : Tendsto (fun r : ℝ ↦ 2 * M * tailLogSumFn N r) (𝓝[<] 1)
      (𝓝 (2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))))) :=
    tendsto_const_nhds.mul (tendsto_tailLogSumFn_one N)
  have hlim2 : Tendsto (fun r : ℝ ↦ radialUpperFn M r + 2 * M * tailLogSumFn N r) (𝓝[<] 1)
      (𝓝 ((1 + 2 * M) + 2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))))) :=
    (tendsto_radialUpperFn_one M).add hlim1
  have hlim3 := hlim2.sub (tendsto_const_nhds (x := 1 + 2 * M * (1 - 2 * Real.log 2)))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlim_eq : (1 + 2 * M) + 2 * M *
      (1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) -
      (1 + 2 * M * (1 - 2 * Real.log 2)) =
      2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * M * Real.log 4 := by
    rw [hlog4]; ring
  exact hlim_eq ▸ hlim3

/-- For $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$, `bohrRogosinskiRadiusFn M N` admits a
unique root in $(0, 1)$. -/
lemma exists_unique_root_bohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) {N : ℕ} (hN : 2 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, bohrRogosinskiRadiusFn M N r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_pos (continuousOn_bohrRogosinskiRadiusFn M N)
    (strictMonoOn_bohrRogosinskiRadiusFn hM hN) ?_ ?_ (tendsto_bohrRogosinskiRadiusFn_one M N)
  · rw [bohrRogosinskiRadiusFn_zero]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have hpos1 : 0 < 1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      tendsto_tailLogSumFn_one_pos hN
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity

/-- The linear Bohr–Rogosinski radius $r_N(M)$, defined as the infimum of roots of
`bohrRogosinskiRadiusFn M N` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$). -/
noncomputable def bohrRogosinskiRadius (M : ℝ) (N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | bohrRogosinskiRadiusFn M N r = 0}

lemma bohrRogosinskiRadius_def (M : ℝ) (N : ℕ) :
    bohrRogosinskiRadius M N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | bohrRogosinskiRadiusFn M N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `bohrRogosinskiRadius M N` as a root of
`bohrRogosinskiRadiusFn M N` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$. -/
lemma bohrRogosinskiRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {N : ℕ} (hN : 2 ≤ N) :
    bohrRogosinskiRadius M N ∈ Ioo (0 : ℝ) 1 ∧
      bohrRogosinskiRadiusFn M N (bohrRogosinskiRadius M N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, bohrRogosinskiRadiusFn M N r = 0 →
        r = bohrRogosinskiRadius M N :=
  sInf_root_eq_unique (exists_unique_root_bohrRogosinskiRadiusFn hM hM_lt hN)

/-- For $M \ge \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$, the linear Bohr–Rogosinski radial equation
`bohrRogosinskiRadiusFn M N r = 0` has no root in $(0, 1)$. -/
theorem remark_2_1_part1 {M : ℝ} (hM_ge : criticalMUpper ≤ M) {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : bohrRogosinskiRadiusFn M N r ≠ 0 := by
  have hM : 0 < M := lt_of_lt_of_le criticalMUpper_pos hM_ge
  have h0 : 0 ≤ bohrRogosinskiRadiusFn M N 0 := by
    rw [bohrRogosinskiRadiusFn_zero]
    linarith [one_add_two_mul_one_sub_two_log_two_le_zero hM_ge]
  have hstrict := strictMonoOn_bohrRogosinskiRadiusFn hM hN
  have hgt : bohrRogosinskiRadiusFn M N 0 < bohrRogosinskiRadiusFn M N r :=
    hstrict ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
  linarith

/-- Linear Bohr–Rogosinski inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$, then
$\|f z\| + \sum_{k=0}^\infty (\|a_{k+N}\| + \|b_{k+N}\|) \|z\|^{k+N} \le
d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_N(M)$. -/
theorem theorem_2_1 {M : ℝ} (hM_lt : M < criticalMUpper) {N : ℕ} (hN : 2 ≤ N)
    {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRogosinskiRadius M N) :
    ‖f z‖ + (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) *
      ‖z‖ ^ (k + N)) ≤ distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := bohrRogosinskiRadius_spec hf.pos hM_lt hN
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hnorm : ‖f z‖ ≤ radialUpperFn M ‖z‖ := hf.norm_le hz_ball
  have htail := hf.tail_coeff_sum_le_of_mem_ball hN hz_ball
  have hle0 : bohrRogosinskiRadiusFn M N ‖z‖ ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_bohrRogosinskiRadiusFn hf.pos hN) hr_mem hFr
      (norm_nonneg z) hz
  rw [bohrRogosinskiRadiusFn_eq] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `bohrRogosinskiRadius M N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$:
when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at $r_N(M)$ and exceeds
$d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_N(M), 1)$; when $M > \frac{1}{2\ln 2}$,
`extremalFunction M` satisfies strict inequality at $r_N(M)$. -/
theorem theorem_2_1_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {N : ℕ} (hN : 2 ≤ N) :
    (M ≤ criticalMUnivalent →
      let rstar := bohrRogosinskiRadius M N
      (‖extremalFunction M (rstar : ℂ)‖ +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          ‖extremalFunction M (r : ℂ)‖ +
            (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N))) ∧
    (criticalMUnivalent < M →
      let rstar := bohrRogosinskiRadius M N
      ‖extremalFunction M (rstar : ℂ)‖ +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := bohrRogosinskiRadius_spec hM hM_lt hN
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ‖extremalFunction M (r : ℂ)‖ +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N)) =
        radialUpperFn M r + 2 * M * tailLogSumFn N r := fun hr0 hr1 ↦ by
    rw [norm_extremalFunction_ofReal hM hr0 hr1, tsum_tail_extremalFunction hM hN hr0 hr1]
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      rw [bohrRogosinskiRadiusFn_eq] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : bohrRogosinskiRadiusFn M N (bohrRogosinskiRadius M N) <
          bohrRogosinskiRadiusFn M N r :=
        strictMonoOn_bohrRogosinskiRadiusFn hM hN ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr, bohrRogosinskiRadiusFn_eq] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    rw [bohrRogosinskiRadiusFn_eq] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

/-! ### Squared Bohr–Rogosinski Radius -/

/-- Radial equation function for the squared Bohr–Rogosinski inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_2(r) = (r + 2M(r + (1 - r)\ln(1 - r)))^2 - 1 + 2M\bigl(r - 1 + (1 - r)\ln(1 - r) -
\sum_{n=2}^{N-1} \frac{r^n}{n(n-1)} + \ln 4\bigr)$. -/
noncomputable def squaredBohrRogosinskiRadiusFn (M : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (radialUpperFn M r) ^ 2 - 1 +
    2 * M * (r - 1 + (1 - r) * Real.log (1 - r) -
      ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4)

lemma squaredBohrRogosinskiRadiusFn_def (M : ℝ) (N : ℕ) (r : ℝ) :
    squaredBohrRogosinskiRadiusFn M N r =
      (radialUpperFn M r) ^ 2 - 1 +
        2 * M * (r - 1 + (1 - r) * Real.log (1 - r) -
          ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4) := rfl

private lemma squaredBohrRogosinskiRadiusFn_eq (M : ℝ) (N : ℕ) (r : ℝ) :
    squaredBohrRogosinskiRadiusFn M N r =
      (radialUpperFn M r) ^ 2 + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [squaredBohrRogosinskiRadiusFn, tailLogSumFn_def, hlog4]; ring

/-- Value of `squaredBohrRogosinskiRadiusFn M N` at $r = 0$. -/
lemma squaredBohrRogosinskiRadiusFn_zero (M : ℝ) (N : ℕ) :
    squaredBohrRogosinskiRadiusFn M N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  rw [squaredBohrRogosinskiRadiusFn_eq, radialUpperFn_zero, tailLogSumFn_zero]
  ring

private lemma continuousOn_squaredBohrRogosinskiRadiusFn (M : ℝ) (N : ℕ) :
    ContinuousOn (squaredBohrRogosinskiRadiusFn M N) (Ico 0 1) := by
  have heq : EqOn (squaredBohrRogosinskiRadiusFn M N)
      (fun r ↦ (radialUpperFn M r) ^ 2 + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2))) (Ico 0 1) :=
    fun r _ ↦ squaredBohrRogosinskiRadiusFn_eq M N r
  exact (((continuousOn_radialUpperFn M).pow 2).add
    (continuousOn_const.mul (continuousOn_tailLogSumFn N))).sub continuousOn_const |>.congr heq

/-- Strict monotonicity of `squaredBohrRogosinskiRadiusFn M N` on $[0, 1)$ for $M > 0$ and
$N \ge 2$. -/
lemma strictMonoOn_squaredBohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (squaredBohrRogosinskiRadiusFn M N) (Ico 0 1) := by
  have heq : squaredBohrRogosinskiRadiusFn M N = fun r ↦
      (radialUpperFn M r) ^ 2 + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (squaredBohrRogosinskiRadiusFn_eq M N)
  rw [heq]
  refine strictMonoOn_add_two_mul_tail hM hN fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_
  have hlt1 := strictMonoOn_radialUpperFn hM hr₁ hr₂ hlt
  have hnn1 := radialUpperFn_nonneg hM hr₁.1 hr₁.2
  nlinarith

private lemma tendsto_squaredBohrRogosinskiRadiusFn_one (M : ℝ) (N : ℕ) :
    Tendsto (squaredBohrRogosinskiRadiusFn M N) (𝓝[<] 1)
      (𝓝 ((1 + 2 * M) ^ 2 + 2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))) -
        (1 + 2 * M * (1 - 2 * Real.log 2)))) := by
  have heq : squaredBohrRogosinskiRadiusFn M N = fun r ↦
      (radialUpperFn M r) ^ 2 + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (squaredBohrRogosinskiRadiusFn_eq M N)
  rw [heq]
  exact (((tendsto_radialUpperFn_one M).pow 2).add
    (tendsto_const_nhds.mul (tendsto_tailLogSumFn_one N))).sub tendsto_const_nhds

private lemma exists_unique_root_squaredBohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) {N : ℕ} (hN : 2 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, squaredBohrRogosinskiRadiusFn M N r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_pos (continuousOn_squaredBohrRogosinskiRadiusFn M N)
    (strictMonoOn_squaredBohrRogosinskiRadiusFn hM hN) ?_ ?_
    (tendsto_squaredBohrRogosinskiRadiusFn_one M N)
  · rw [squaredBohrRogosinskiRadiusFn_zero]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have hpos1 : 0 < 1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      tendsto_tailLogSumFn_one_pos hN
    have h1 : (1 + 2 * M) ^ 2 - (1 + 2 * M * (1 - 2 * Real.log 2)) =
        2 * M * (1 + 2 * M + 2 * Real.log 2) := by ring
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith

/-- The squared Bohr–Rogosinski radius $r_N(M)$, defined as the infimum of roots of
`squaredBohrRogosinskiRadiusFn M N` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$). -/
noncomputable def squaredBohrRogosinskiRadius (M : ℝ) (N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | squaredBohrRogosinskiRadiusFn M N r = 0}

lemma squaredBohrRogosinskiRadius_def (M : ℝ) (N : ℕ) :
    squaredBohrRogosinskiRadius M N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | squaredBohrRogosinskiRadiusFn M N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `squaredBohrRogosinskiRadius M N` as a root
of `squaredBohrRogosinskiRadiusFn M N` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and
$N \ge 2$. -/
lemma squaredBohrRogosinskiRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {N : ℕ} (hN : 2 ≤ N) :
    squaredBohrRogosinskiRadius M N ∈ Ioo (0 : ℝ) 1 ∧
      squaredBohrRogosinskiRadiusFn M N (squaredBohrRogosinskiRadius M N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, squaredBohrRogosinskiRadiusFn M N r = 0 →
        r = squaredBohrRogosinskiRadius M N :=
  sInf_root_eq_unique (exists_unique_root_squaredBohrRogosinskiRadiusFn hM hM_lt hN)

/-- Squared Bohr–Rogosinski inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$ and $N \ge 2$, then
$\|f z\|^2 + \sum_{k=0}^\infty (\|a_{k+N}\| + \|b_{k+N}\|) \|z\|^{k+N} \le
d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_N(M)$. -/
theorem theorem_2_4 {M : ℝ} (hM_lt : M < criticalMUpper) {N : ℕ} (hN : 2 ≤ N)
    {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ squaredBohrRogosinskiRadius M N) :
    ‖f z‖ ^ 2 + (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) *
      ‖z‖ ^ (k + N)) ≤ distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := squaredBohrRogosinskiRadius_spec hf.pos hM_lt hN
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hnorm : ‖f z‖ ≤ radialUpperFn M ‖z‖ := hf.norm_le hz_ball
  have hsq : ‖f z‖ ^ 2 ≤ (radialUpperFn M ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have htail := hf.tail_coeff_sum_le_of_mem_ball hN hz_ball
  have hle0 : squaredBohrRogosinskiRadiusFn M N ‖z‖ ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_squaredBohrRogosinskiRadiusFn hf.pos hN) hr_mem hFr
      (norm_nonneg z) hz
  rw [squaredBohrRogosinskiRadiusFn_eq] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `squaredBohrRogosinskiRadius M N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$ and
$N \ge 2$: when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at $r_N(M)$ and
exceeds $d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_N(M), 1)$; when
$M > \frac{1}{2\ln 2}$, `extremalFunction M` satisfies strict inequality at $r_N(M)$. -/
theorem theorem_2_4_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {N : ℕ} (hN : 2 ≤ N) :
    (M ≤ criticalMUnivalent →
      let rstar := squaredBohrRogosinskiRadius M N
      (‖extremalFunction M (rstar : ℂ)‖ ^ 2 +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          ‖extremalFunction M (r : ℂ)‖ ^ 2 +
            (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N))) ∧
    (criticalMUnivalent < M →
      let rstar := squaredBohrRogosinskiRadius M N
      ‖extremalFunction M (rstar : ℂ)‖ ^ 2 +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := squaredBohrRogosinskiRadius_spec hM hM_lt hN
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ‖extremalFunction M (r : ℂ)‖ ^ 2 +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N)) =
        (radialUpperFn M r) ^ 2 + 2 * M * tailLogSumFn N r := fun hr0 hr1 ↦ by
    rw [norm_extremalFunction_ofReal hM hr0 hr1, tsum_tail_extremalFunction hM hN hr0 hr1]
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      rw [squaredBohrRogosinskiRadiusFn_eq] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : squaredBohrRogosinskiRadiusFn M N (squaredBohrRogosinskiRadius M N) <
          squaredBohrRogosinskiRadiusFn M N r :=
        strictMonoOn_squaredBohrRogosinskiRadiusFn hM hN ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr, squaredBohrRogosinskiRadiusFn_eq] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    rw [squaredBohrRogosinskiRadiusFn_eq] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

/-! ### Power-Argument Bohr–Rogosinski Radius -/

/-- Radial equation function for the power-argument Bohr–Rogosinski inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_3(r) = r^m - 1 + 2M\bigl(r^m + r - 1 + (1 - r^m)\ln(1 - r^m) + (1 - r)\ln(1 - r) -
\sum_{n=2}^{N-1} \frac{r^n}{n(n-1)} + 2\ln 2\bigr)$. -/
noncomputable def powerArgBohrRogosinskiRadiusFn (M : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  r ^ m - 1 + 2 * M *
    (r ^ m + r - 1 + (1 - r ^ m) * Real.log (1 - r ^ m) + (1 - r) * Real.log (1 - r) -
      ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + 2 * Real.log 2)

lemma powerArgBohrRogosinskiRadiusFn_def (M : ℝ) (m N : ℕ) (r : ℝ) :
    powerArgBohrRogosinskiRadiusFn M m N r =
      r ^ m - 1 + 2 * M *
        (r ^ m + r - 1 + (1 - r ^ m) * Real.log (1 - r ^ m) + (1 - r) * Real.log (1 - r) -
          ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + 2 * Real.log 2) := rfl

private lemma powerArgBohrRogosinskiRadiusFn_eq (M : ℝ) (m N : ℕ) (r : ℝ) :
    powerArgBohrRogosinskiRadiusFn M m N r =
      radialUpperFn M (r ^ m) + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  rw [powerArgBohrRogosinskiRadiusFn, radialUpperFn_def, tailLogSumFn_def]
  ring

private lemma powerArgBohrRogosinskiRadiusFn_zero (M : ℝ) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    powerArgBohrRogosinskiRadiusFn M m N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  rw [powerArgBohrRogosinskiRadiusFn_eq, zero_pow (by omega), radialUpperFn_zero, tailLogSumFn_zero]
  ring

private lemma continuousOn_powerArgBohrRogosinskiRadiusFn (M : ℝ) (m N : ℕ) :
    ContinuousOn (powerArgBohrRogosinskiRadiusFn M m N) (Ico 0 1) := by
  have heq : EqOn (powerArgBohrRogosinskiRadiusFn M m N)
      (fun r ↦ radialUpperFn M (r ^ m) + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2))) (Ico 0 1) :=
    fun r _ ↦ powerArgBohrRogosinskiRadiusFn_eq M m N r
  have hc1 : ContinuousOn (fun r : ℝ ↦ radialUpperFn M (r ^ m)) (Ico 0 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using continuousOn_const
    · exact (continuousOn_radialUpperFn M).comp (continuous_pow m).continuousOn fun r hr ↦
        ⟨pow_nonneg hr.1 _, pow_lt_one₀ hr.1 hr.2 hm_pos.ne'⟩
  exact (hc1.add (continuousOn_const.mul (continuousOn_tailLogSumFn N))).sub continuousOn_const
    |>.congr heq

private lemma strictMonoOn_powerArgBohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (powerArgBohrRogosinskiRadiusFn M m N) (Ico 0 1) := by
  have heq : powerArgBohrRogosinskiRadiusFn M m N = fun r ↦
      radialUpperFn M (r ^ m) + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (powerArgBohrRogosinskiRadiusFn_eq M m N)
  rw [heq]
  refine strictMonoOn_add_two_mul_tail hM hN fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_
  have hpow_lt : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ hlt hr₁.1 (by omega)
  have h1 : r₁ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₁.1 _, pow_lt_one₀ hr₁.1 hr₁.2 (by omega)⟩
  have h2 : r₂ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₂.1 _, pow_lt_one₀ hr₂.1 hr₂.2 (by omega)⟩
  exact strictMonoOn_radialUpperFn hM h1 h2 hpow_lt

private lemma tendsto_powerArgBohrRogosinskiRadiusFn_one (M : ℝ) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Tendsto (powerArgBohrRogosinskiRadiusFn M m N) (𝓝[<] 1)
      (𝓝 (2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * M * (2 * Real.log 2))) := by
  have heq : powerArgBohrRogosinskiRadiusFn M m N = fun r ↦
      radialUpperFn M (r ^ m) + 2 * M * tailLogSumFn N r -
        (1 + 2 * M * (1 - 2 * Real.log 2)) :=
    funext (powerArgBohrRogosinskiRadiusFn_eq M m N)
  rw [heq]
  have hpow_tend : Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_pow m).tendsto 1).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact pow_lt_one₀ hr.1.le hr.2 (by omega)
  have hlim1 : Tendsto (fun r : ℝ ↦ radialUpperFn M (r ^ m)) (𝓝[<] 1) (𝓝 (1 + 2 * M)) :=
    (tendsto_radialUpperFn_one M).comp hpow_tend
  have hlim2 : Tendsto (fun r : ℝ ↦ 2 * M * tailLogSumFn N r) (𝓝[<] 1)
      (𝓝 (2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1))))) :=
    tendsto_const_nhds.mul (tendsto_tailLogSumFn_one N)
  have hlim3 := (hlim1.add hlim2).sub (tendsto_const_nhds (x := 1 + 2 * M * (1 - 2 * Real.log 2)))
  have hlim_eq : (1 + 2 * M) + 2 * M *
      (1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) -
      (1 + 2 * M * (1 - 2 * Real.log 2)) =
      2 * M * (1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) +
        2 * M * (2 * Real.log 2) := by
    ring
  exact hlim_eq ▸ hlim3

private lemma exists_unique_root_powerArgBohrRogosinskiRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 2 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, powerArgBohrRogosinskiRadiusFn M m N r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_pos
    (continuousOn_powerArgBohrRogosinskiRadiusFn M m N)
    (strictMonoOn_powerArgBohrRogosinskiRadiusFn hM hm hN) ?_ ?_
    (tendsto_powerArgBohrRogosinskiRadiusFn_one M hm N)
  · rw [powerArgBohrRogosinskiRadiusFn_zero M hm]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have hpos1 : 0 < 1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      tendsto_tailLogSumFn_one_pos hN
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity

/-- The power-argument Bohr–Rogosinski radius $r_{m, N}(M)$, defined as the infimum of roots of
`powerArgBohrRogosinskiRadiusFn M m N` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$, $m \ge 1$, and $N \ge 2$). -/
noncomputable def powerArgBohrRogosinskiRadius (M : ℝ) (m N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | powerArgBohrRogosinskiRadiusFn M m N r = 0}

lemma powerArgBohrRogosinskiRadius_def (M : ℝ) (m N : ℕ) :
    powerArgBohrRogosinskiRadius M m N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | powerArgBohrRogosinskiRadiusFn M m N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `powerArgBohrRogosinskiRadius M m N` as a
root of `powerArgBohrRogosinskiRadiusFn M m N` on $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$, $m \ge 1$, and $N \ge 2$. -/
lemma powerArgBohrRogosinskiRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 2 ≤ N) :
    powerArgBohrRogosinskiRadius M m N ∈ Ioo (0 : ℝ) 1 ∧
      powerArgBohrRogosinskiRadiusFn M m N (powerArgBohrRogosinskiRadius M m N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, powerArgBohrRogosinskiRadiusFn M m N r = 0 →
        r = powerArgBohrRogosinskiRadius M m N :=
  sInf_root_eq_unique (exists_unique_root_powerArgBohrRogosinskiRadiusFn hM hM_lt hm hN)

/-- Full harmonic power-argument Bohr–Rogosinski inequality for
$f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if $M < \frac{1}{2(2\ln 2 - 1)}$, $m \ge 1$, and $N \ge 2$,
then $\|f(z^m)\| + \sum_{k=0}^\infty (\|a_{k+N}\| + \|b_{k+N}\|) \|z\|^{k+N} \le
d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_{m, N}(M)$. -/
theorem theorem_2_7 {M : ℝ} (hM_lt : M < criticalMUpper) {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (hN : 2 ≤ N) {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ powerArgBohrRogosinskiRadius M m N) :
    ‖f (z ^ m)‖ + (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) *
      ‖z‖ ^ (k + N)) ≤ distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := powerArgBohrRogosinskiRadius_spec hf.pos hM_lt hm hN
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hzm_ball : z ^ m ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  have hnorm : ‖f (z ^ m)‖ ≤ radialUpperFn M (‖z‖ ^ m) := by
    have h1 := hf.norm_le hzm_ball
    rw [radialUpperFn_def]
    simpa [norm_pow] using h1
  have htail := hf.tail_coeff_sum_le_of_mem_ball hN hz_ball
  have hle0 : powerArgBohrRogosinskiRadiusFn M m N ‖z‖ ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_powerArgBohrRogosinskiRadiusFn hf.pos hm hN) hr_mem hFr
      (norm_nonneg z) hz
  rw [powerArgBohrRogosinskiRadiusFn_eq] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Analytic-tail power-argument Bohr–Rogosinski inequality for
$f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if $M < \frac{1}{2(2\ln 2 - 1)}$, $m \ge 1$, and
$N \ge 2$, then $\|f(z^m)\| + \sum_{k=0}^\infty \|a_{k+N}\| \|z\|^{k+N} \le
d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_{m, N}(M)$. -/
theorem theorem_2_7_analyticTail {M : ℝ} (hM_lt : M < criticalMUpper) {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (hN : 2 ≤ N) {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ powerArgBohrRogosinskiRadius M m N) :
    ‖f (z ^ m)‖ + (∑' k : ℕ, ‖analyticCoeff f (k + N)‖ * ‖z‖ ^ (k + N)) ≤
      distFromOriginToFrontier f := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt (powerArgBohrRogosinskiRadius_spec hf.pos hM_lt hm hN).1.2
  have hs_all := summable_norm_analyticCoeff_add_norm_coanalyticCoeff_mul_pow f
    (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz1)
  have hs_rhs : Summable fun k : ℕ ↦
      (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * ‖z‖ ^ (k + N) :=
    (summable_nat_add_iff N).mpr hs_all
  have hs_lhs : Summable fun k : ℕ ↦ ‖analyticCoeff f (k + N)‖ * ‖z‖ ^ (k + N) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg (coanalyticCoeff f (k + N))))
        (pow_nonneg (norm_nonneg z) (k + N))) hs_rhs
  have hle : (∑' k : ℕ, ‖analyticCoeff f (k + N)‖ * ‖z‖ ^ (k + N)) ≤
      ∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * ‖z‖ ^ (k + N) :=
    hs_lhs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg (coanalyticCoeff f (k + N))))
      (pow_nonneg (norm_nonneg z) (k + N))) hs_rhs
  linarith [theorem_2_7 hM_lt hm hN hf hz]

/-- Sharpness of `powerArgBohrRogosinskiRadius M m N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$,
$m \ge 1$, and $N \ge 2$: when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at
$r_{m, N}(M)$ and exceeds $d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_{m, N}(M), 1)$; when
$M > \frac{1}{2\ln 2}$, `extremalFunction M` satisfies strict inequality at $r_{m, N}(M)$. -/
theorem theorem_2_7_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 2 ≤ N) :
    (M ≤ criticalMUnivalent →
      let rstar := powerArgBohrRogosinskiRadius M m N
      (‖extremalFunction M ((rstar : ℂ) ^ m)‖ +
        (∑' k : ℕ, ‖analyticCoeff (extremalFunction M) (k + N)‖ * rstar ^ (k + N)) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          ‖extremalFunction M ((r : ℂ) ^ m)‖ +
            (∑' k : ℕ, ‖analyticCoeff (extremalFunction M) (k + N)‖ * r ^ (k + N))) ∧
    (criticalMUnivalent < M →
      let rstar := powerArgBohrRogosinskiRadius M m N
      ‖extremalFunction M ((rstar : ℂ) ^ m)‖ +
        (∑' k : ℕ, ‖analyticCoeff (extremalFunction M) (k + N)‖ * rstar ^ (k + N)) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := powerArgBohrRogosinskiRadius_spec hM hM_lt hm hN
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ‖extremalFunction M ((r : ℂ) ^ m)‖ +
        (∑' k : ℕ, ‖analyticCoeff (extremalFunction M) (k + N)‖ * r ^ (k + N)) =
        radialUpperFn M (r ^ m) + 2 * M * tailLogSumFn N r := fun {r} hr0 hr1 ↦ by
    have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 _
    have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    have hnorm : ‖extremalFunction M ((r : ℂ) ^ m)‖ = radialUpperFn M (r ^ m) := by
      rw [← Complex.ofReal_pow, norm_extremalFunction_ofReal hM hrm0 hrm1]
    have htail : (∑' k : ℕ, ‖analyticCoeff (extremalFunction M) (k + N)‖ * r ^ (k + N)) =
        2 * M * tailLogSumFn N r := by
      rw [← tsum_tail_extremalFunction hM hN hr0 hr1]
      refine tsum_congr fun k ↦ ?_
      rw [coanalyticCoeff_extremalFunction, norm_zero, add_zero]
    rw [hnorm, htail]
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      rw [powerArgBohrRogosinskiRadiusFn_eq] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : powerArgBohrRogosinskiRadiusFn M m N (powerArgBohrRogosinskiRadius M m N) <
          powerArgBohrRogosinskiRadiusFn M m N r :=
        strictMonoOn_powerArgBohrRogosinskiRadiusFn hM hm hN ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr, powerArgBohrRogosinskiRadiusFn_eq] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    rw [powerArgBohrRogosinskiRadiusFn_eq] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

end Papers.arxiv_2012_07837
