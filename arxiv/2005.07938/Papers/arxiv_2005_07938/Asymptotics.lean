module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_07938.CoverageExact

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# High-Dimensional Weak-Covering Asymptotics and Ratio Theorem for $\mathbb{D}_{n, \delta}$

Asymptotic coverage phase transition for $\mathbb{D}_{n, \delta}$ at radii $r = \alpha \sqrt{d}$
and fixed normalized radii $R = n^{1/d} r / (2 \sqrt{d})$, unique minimization of the asymptotic
normalized $(1 - \gamma)$-covering radius $\alpha_*(\delta) = \frac{1}{2}\sqrt{1/3 + (2\delta-1)^2}$
at $\delta = 1/2$, the asymptotic ratio
$R_{1 - \gamma}(\mathbb{D}_{n, 1/2}) / R_1(\mathbb{D}_{n, 1/2}) \to 1 / \sqrt{3}$ supporting "do
not try to cover the vertices", and a concrete high-dimensional check at $d = 500$, $\delta = 1/2$,
$\gamma = 1/1000$, formalizing Section 3.5, Section 4.1 (asymptotic remark), and Appendix C
(Lemma 4 and Theorem 4) of Jack Noonan and Anatoly Zhigljavsky, *Efficient quantization and weak
covering of high dimensional cubes*, `arXiv:2005.07938` (`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.asymptoticAlpha`, `Papers.arxiv_2005_07938.asymptoticAlpha_pos`,
  `Papers.arxiv_2005_07938.asymptoticAlpha_half`,
  `Papers.arxiv_2005_07938.asymptoticAlpha_half_le`,
  `Papers.arxiv_2005_07938.asymptoticAlpha_eq_half_iff`,
  `Papers.arxiv_2005_07938.asymptoticAlpha_half_lt_of_ne`,
  `Papers.arxiv_2005_07938.isLeast_asymptoticAlpha_Icc`.
- `Papers.arxiv_2005_07938.tendsto_ballCubeFraction_constVec_mul_sqrt`,
  `Papers.arxiv_2005_07938.tendsto_cubeCoverage_halfCubeDesign_mul_sqrt`,
  `Papers.arxiv_2005_07938.tendsto_voronoiCoverageRatio_halfCubeDesign_zero_mul_sqrt`,
  `Papers.arxiv_2005_07938.normRadius_halfCube_mul_sqrt`,
  `Papers.arxiv_2005_07938.tendsto_cubeCoverage_halfCubeDesign_of_normRadius`.
- `Papers.arxiv_2005_07938.tendsto_weakCoverageRadius_halfCubeDesign_div_sqrt`,
  `Papers.arxiv_2005_07938.tendsto_normWeakCoverageRadius_halfCubeDesign`,
  `Papers.arxiv_2005_07938.tendsto_normWeakCoverageRadius_halfCubeDesign_half`,
  `Papers.arxiv_2005_07938.tendsto_normWeakCoverageRadius_zero_halfCubeDesign`,
  `Papers.arxiv_2005_07938.tendsto_normWeakCoverageRadius_half_div_full`,
  `Papers.arxiv_2005_07938.tendsto_weakCoverageRadius_half_div_full`.
- `Papers.arxiv_2005_07938.weakCoverageRadius_pos`,
  `Papers.arxiv_2005_07938.one_sub_ballCubeFraction_le_var_div_sq`,
  `Papers.arxiv_2005_07938.exists_weakCoverage_halfCubeDesign_500_witness`.

## Source correspondence

- Appendix C Lemma 4: `asymptoticAlpha`,
  `tendsto_ballCubeFraction_constVec_mul_sqrt`, `tendsto_cubeCoverage_halfCubeDesign_mul_sqrt`,
  `tendsto_voronoiCoverageRatio_halfCubeDesign_zero_mul_sqrt`.
- Section 3.5 & Section 4.1: `asymptoticAlpha_half`, `asymptoticAlpha_half_le`,
  `asymptoticAlpha_eq_half_iff`, `isLeast_asymptoticAlpha_Icc`, `normRadius_halfCube_mul_sqrt`,
  `tendsto_cubeCoverage_halfCubeDesign_of_normRadius`,
  `tendsto_weakCoverageRadius_halfCubeDesign_div_sqrt`,
  `tendsto_normWeakCoverageRadius_halfCubeDesign`,
  `tendsto_normWeakCoverageRadius_halfCubeDesign_half`,
  `tendsto_normWeakCoverageRadius_zero_halfCubeDesign`,
  `tendsto_normWeakCoverageRadius_half_div_full`, `tendsto_weakCoverageRadius_half_div_full`,
  `exists_weakCoverage_halfCubeDesign_500_witness`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2005_07938

/-! ### 1. Asymptotic Threshold $\alpha_*(\delta)$ and Unique Minimum at $\delta = 1/2$ -/

/-- Asymptotic normalized $(1 - \gamma)$-covering threshold
$\alpha_*(\delta) = \frac{1}{2} \sqrt{1/3 + (2\delta - 1)^2}$ for $\mathbb{D}_{n, \delta}$. -/
noncomputable def asymptoticAlpha (δ : ℝ) : ℝ := (1 / 2) * √(1 / 3 + (2 * δ - 1) ^ 2)

lemma asymptoticAlpha_def (δ : ℝ) :
    asymptoticAlpha δ = (1 / 2) * √(1 / 3 + (2 * δ - 1) ^ 2) := by rfl

/-- For every $\delta \in \mathbb{R}$, $\alpha_*(\delta)$ is strictly positive. -/
theorem asymptoticAlpha_pos (δ : ℝ) : 0 < asymptoticAlpha δ := by
  rw [asymptoticAlpha_def]; positivity

/-- Evaluation at $\delta = 1/2$: $\alpha_*(1/2) = \frac{1}{2\sqrt{3}}$. -/
theorem asymptoticAlpha_half : asymptoticAlpha (1 / 2) = 1 / (2 * √3) := by
  rw [asymptoticAlpha_def, show (2 * (1 / 2 : ℝ) - 1) ^ 2 = 0 by ring, add_zero,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

/-- Global lower bound $\alpha_*(1/2) \le \alpha_*(\delta)$ for all $\delta \in \mathbb{R}$. -/
theorem asymptoticAlpha_half_le (δ : ℝ) : asymptoticAlpha (1 / 2) ≤ asymptoticAlpha δ := by
  rw [asymptoticAlpha_def, asymptoticAlpha_def]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * δ - 1)])) (by norm_num)

/-- The minimum value $\alpha_*(1/2)$ is attained uniquely at $\delta = 1/2$. -/
theorem asymptoticAlpha_eq_half_iff {δ : ℝ} :
    asymptoticAlpha δ = asymptoticAlpha (1 / 2) ↔ δ = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [asymptoticAlpha_def, asymptoticAlpha_def,
    show (2 * (1 / 2 : ℝ) - 1) ^ 2 = 0 by ring, add_zero] at h
  have hsq : √(1 / 3 + (2 * δ - 1) ^ 2) ^ 2 = √(1 / 3 : ℝ) ^ 2 :=
    congrArg (· ^ 2) (by linarith : √(1 / 3 + (2 * δ - 1) ^ 2) = √(1 / 3 : ℝ))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  linarith [sq_eq_zero_iff.mp (by linarith : (2 * δ - 1) ^ 2 = 0)]

/-- Strict global minimality: $\alpha_*(1/2) < \alpha_*(\delta)$ whenever $\delta \ne 1/2$. -/
theorem asymptoticAlpha_half_lt_of_ne {δ : ℝ} (hδ : δ ≠ 1 / 2) :
    asymptoticAlpha (1 / 2) < asymptoticAlpha δ :=
  lt_of_le_of_ne (asymptoticAlpha_half_le δ) fun h ↦ hδ (asymptoticAlpha_eq_half_iff.mp h.symm)

/-- Over $\delta \in [0, 1]$, $\alpha_*(\delta)$ has least value $\frac{1}{2\sqrt{3}}$, attained at
$\delta = 1/2$. -/
theorem isLeast_asymptoticAlpha_Icc :
    IsLeast (asymptoticAlpha '' Set.Icc (0 : ℝ) 1) (1 / (2 * √3)) :=
  ⟨⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, asymptoticAlpha_half⟩,
    by rintro _ ⟨δ, -, rfl⟩; exact asymptoticAlpha_half ▸ asymptoticAlpha_half_le δ⟩

/-! ### 2. High-Dimensional Phase Transition of Coverage and Jump Limit in Normalized Radius -/

private lemma tendsto_ballCubeFraction_splitCenter_all (a b α : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ ballCubeFraction (splitCenter d a b) (2 * (α * √(d : ℝ))))
      Filter.atTop (nhds (if α < (1 / 2) * √(1 / 3 + b ^ 2) then 0
        else if α = (1 / 2) * √(1 / 3 + b ^ 2) then 1 / 2 else 1)) := by
  rcases le_or_gt 0 α with hα | hα
  · exact tendsto_ballCubeFraction_splitCenter a b hα
  · rw [ite_eq_left (hα.trans (by positivity))]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
    have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact (ballCubeFraction_of_neg _ (by nlinarith)).symm

/-- High-dimensional phase-transition limit of $C_{d, \boldsymbol{2\delta - 1}, 2 \alpha \sqrt{d}}$
for any $\delta, \alpha \in \mathbb{R}$. -/
theorem tendsto_ballCubeFraction_constVec_mul_sqrt (δ α : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦ ballCubeFraction (constVec d (2 * δ - 1)) (2 * (α * √(d : ℝ))))
      Filter.atTop (nhds (if α < asymptoticAlpha δ then 0
        else if α = asymptoticAlpha δ then 1 / 2 else 1)) := by
  simpa only [splitCenter_same, asymptoticAlpha_def] using
    tendsto_ballCubeFraction_splitCenter_all (2 * δ - 1) (2 * δ - 1) α

/-- High-dimensional phase-transition limit of $C_d(\mathbb{D}_{n, \delta}, \alpha \sqrt{d})$ for
$\delta \ge 0$ and $\alpha \in \mathbb{R}$: the covered proportion converges to $0$, $1/2$, or $1$
according to whether $\alpha$ is less than, equal to, or greater than $\alpha_*(\delta)$. -/
theorem tendsto_cubeCoverage_halfCubeDesign_mul_sqrt {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ)))
      Filter.atTop (nhds (if α < asymptoticAlpha δ then 0
        else if α = asymptoticAlpha δ then 1 / 2 else 1)) := by
  let L : ℝ := if α < asymptoticAlpha δ then 0 else if α = asymptoticAlpha δ then 1 / 2 else 1
  have h1 := tendsto_ballCubeFraction_constVec_mul_sqrt δ α
  have h2 : Filter.Tendsto
      (fun d : ℕ ↦ ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1)) (2 * (α * √(d : ℝ))))
      Filter.atTop (nhds L) := by
    have h := tendsto_ballCubeFraction_splitCenter_all (2 * δ + 1) (2 * δ - 1) α
    rwa [← asymptoticAlpha_def] at h
  have hlow_lim : Filter.Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) *
      (ballCubeFraction (constVec d (2 * δ - 1)) (2 * (α * √(d : ℝ))) +
        ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1)) (2 * (α * √(d : ℝ)))))
      Filter.atTop (nhds L) := by
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.add h2)
    rwa [show (1 / 2 : ℝ) * (L + L) = L by ring] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim h1
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      (cubeCoverage_halfCubeDesign_bounds hd hδ (α * √(d : ℝ))).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      (cubeCoverage_halfCubeDesign_bounds hd hδ (α * √(d : ℝ))).2⟩)

/-- High-dimensional phase-transition limit of the single-cell Voronoi coverage ratio
$V_{d, \boldsymbol{\delta}, \alpha \sqrt{d}}$ for $\delta \ge 0$ and $\alpha \in \mathbb{R}$. -/
theorem tendsto_voronoiCoverageRatio_halfCubeDesign_zero_mul_sqrt {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ voronoiCoverageRatio (halfCubeDesign d δ) 0 (α * √(d : ℝ)))
      Filter.atTop (nhds (if α < asymptoticAlpha δ then 0
        else if α = asymptoticAlpha δ then 1 / 2 else 1)) :=
  (tendsto_cubeCoverage_halfCubeDesign_mul_sqrt hδ α).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦
      (voronoiCoverageRatio_halfCubeDesign_zero_eq_cubeCoverage hd δ (α * √(d : ℝ))).symm⟩)

private lemma halfCube_rpow_mul_two_rpow {d : ℕ} (hd : 1 ≤ d) :
    ((2 ^ (d - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.mul_rpow (by positivity) zero_le_two, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_add, pow_one],
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hd_pos.ne', Real.rpow_one]

private lemma tendsto_two_rpow_one_div_nat :
    Filter.Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun d : ℕ ↦ Real.log 2 * ((1 : ℝ) / (d : ℝ)))
      Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul h1
  simpa only [Function.comp_def, Real.exp_zero, Real.rpow_def_of_pos zero_lt_two] using
    (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hinv

private lemma tendsto_halfCube_normFactor :
    Filter.Tendsto (fun d : ℕ ↦ ((2 ^ (d - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) / 2)
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun d : ℕ ↦ ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹)
      Filter.atTop (nhds 1) := by simpa using tendsto_two_rpow_one_div_nat.inv₀ one_ne_zero
  refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
  have hprod := halfCube_rpow_mul_two_rpow hd
  have hpos : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≠ 0 := by positivity
  field_simp [hpos]; linarith

/-- For $d \ge 1$ and $n = 2^{d-1}$, the radius $r_d(R) = 2^{1/d} R \sqrt{d}$ satisfies
`normRadius d (2 ^ (d - 1)) (r_d(R)) = R`. -/
theorem normRadius_halfCube_mul_sqrt {d : ℕ} (hd : 1 ≤ d) (R : ℝ) :
    normRadius d (2 ^ (d - 1)) ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * R * √(d : ℝ)) = R := by
  have hsqrt_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  rw [normRadius_def, show ((2 ^ (d - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
      ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * R * √(d : ℝ)) =
      (((2 ^ (d - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
        R * √(d : ℝ) by ring, halfCube_rpow_mul_two_rpow hd]
  field_simp [hsqrt_ne]

private lemma two_rpow_two_div_sub_one_mul_le {d : ℕ} (hd : 4 ≤ d) :
    0 ≤ ((2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) - 1) * (d : ℝ) ∧
      ((2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) - 1) * (d : ℝ) ≤ 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp 1])
  let u : ℝ := Real.log 2 * ((2 : ℝ) / (d : ℝ))
  have hu_nn : 0 ≤ u := mul_nonneg (Real.log_nonneg one_le_two) (by positivity)
  have hu_half : u ≤ 1 / 2 := by dsimp [u]; rw [← mul_div_assoc, div_le_iff₀ hd_pos]; nlinarith
  have hexp_prod : (1 - u) * Real.exp u ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, show -u + 1 = 1 - u by ring] at h1
  have hexp_sub_le : Real.exp u - 1 ≤ 2 * u := by nlinarith [Real.exp_nonneg u]
  refine ⟨mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hd_pos.le, ?_⟩
  rw [Real.rpow_def_of_pos zero_lt_two]
  calc
    (Real.exp u - 1) * (d : ℝ) ≤ (2 * u) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_sub_le hd_pos.le
    _ = 4 * Real.log 2 := by dsimp [u]; field_simp [hd_pos.ne']; ring
    _ ≤ 4 := by linarith

private lemma tendsto_ballCubeFraction_splitCenter_critical_normRadius (a b : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦ ballCubeFraction (splitCenter d a b)
        (2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ((1 / 2 : ℝ) * √(1 / 3 + b ^ 2)) * √(d : ℝ))))
      Filter.atTop (nhds (1 / 2)) := by
  let θ : ℝ := (1 / 2 : ℝ) * √(1 / 3 + b ^ 2)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  let r (d : ℕ) : ℝ := 2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * θ * √(d : ℝ))
  let M : ℝ := max ((2 * |a| + 4 / 3) ^ 3) ((2 * |b| + 4 / 3) ^ 3)
  let C : ℝ := 27 * (4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * M
  have hbe_zero : Filter.Tendsto (fun d : ℕ ↦ ballCubeFraction (splitCenter d a b) (r d) -
      ballCubeNormalApprox (splitCenter d a b) (r d)) Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ d in Filter.atTop, |ballCubeFraction (splitCenter d a b) (r d) -
        ballCubeNormalApprox (splitCenter d a b) (r d)| ≤ C / √(d : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hbe := abs_ballCubeFraction_sub_ballCubeNormalApprox_le hd (splitCenter d a b)
        (r := r d) (mul_nonneg zero_le_two (by positivity))
      have hvar_rpow : (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) ≤
          ((4 / 45 : ℝ) * (d : ℝ)) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [ballCubeVar_def]; linarith [sq_nonneg ‖splitCenter d a b‖]) (by norm_num)
      have hsum_le : ∑ j : Fin d, ∫ u, |(u - (splitCenter d a b).ofLp j) ^ 2 -
          (((splitCenter d a b).ofLp j) ^ 2 + 1 / 3)| ^ 3 ∂uniformIntervalMeasure ≤
          (d : ℝ) * M := by
        calc ∑ j : Fin d, _ ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun j _ ↦
            (integral_abs_sub_sq_sub_mean_pow_three_le ((splitCenter d a b).ofLp j)).trans (by
              rw [splitCenter_ofLp]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
          _ = (d : ℝ) * M := by simp
      have hpow_d : (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) = (√(d : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd_pos.le]
        conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; norm_num
      have hbv_nn : 0 ≤ 27 * (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by rw [ballCubeVar_def]; positivity) _)
      calc |ballCubeFraction (splitCenter d a b) (r d) -
            ballCubeNormalApprox (splitCenter d a b) (r d)|
          ≤ 27 * (ballCubeVar (splitCenter d a b)) ^ (-(3 / 2 : ℝ)) * ((d : ℝ) * M) :=
          hbe.trans (mul_le_mul_of_nonneg_left hsum_le hbv_nn)
        _ ≤ 27 * ((4 / 45 : ℝ) * (d : ℝ)) ^ (-(3 / 2 : ℝ)) * ((d : ℝ) * M) := by gcongr
        _ = C / √(d : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hd_pos.le,
            show 27 * ((4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))) * ((d : ℝ) * M) =
              27 * (4 / 45 : ℝ) ^ (-(3 / 2 : ℝ)) * M * ((d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ)) by
                ring,
            hpow_d, ← div_eq_mul_inv]
    have hC : Filter.Tendsto (fun d : ℕ ↦ C / √(d : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hC
  let v : ℝ := b ^ 2 + 1 / 15
  have hv_pos : 0 < v := by dsimp [v]; positivity
  let K : ℝ := √3 * (4 * (1 / 3 + b ^ 2) + |b ^ 2 - a ^ 2|)
  have hscore_zero : Filter.Tendsto
      (fun d : ℕ ↦ ballCubeStdScore (splitCenter d a b) (r d)) Filter.atTop (nhds 0) := by
    have h4θ : 4 * θ ^ 2 = 1 / 3 + b ^ 2 := by
      dsimp [θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hbnd : ∀ᶠ d in Filter.atTop, |ballCubeStdScore (splitCenter d a b) (r d)| ≤
        K / (2 * √((d : ℝ) * v + (a ^ 2 - b ^ 2))) := by
      refine Filter.eventually_atTop.mpr ⟨max 4 (Nat.ceil (|a ^ 2 - b ^ 2| / v) + 1), fun d hd ↦ ?_⟩
      have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hd_ceil : |a ^ 2 - b ^ 2| / v < (d : ℝ) :=
        (Nat.le_ceil _).trans_lt
          (by exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans hd))
      have hden_pos : 0 < (d : ℝ) * v + (a ^ 2 - b ^ 2) := by
        linarith [(div_lt_iff₀ hv_pos).mp hd_ceil, neg_abs_le (a ^ 2 - b ^ 2)]
      have hrsq : (r d) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (1 / 3 + b ^ 2) * (d : ℝ) := by
        dsimp only [r]
        have hrpow_sq :
            ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; norm_num; ring
        rw [mul_pow, mul_pow, mul_pow, hrpow_sq, Real.sq_sqrt hd_pos.le]
        linear_combination ((2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (d : ℝ)) * h4θ
      obtain ⟨hdiff_nn, hdiff_le⟩ := two_rpow_two_div_sub_one_mul_le hd4
      rw [ballCubeStdScore_def, norm_splitCenter_sq hd1, hrsq,
        show (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (1 / 3 + b ^ 2) * (d : ℝ) -
            (a ^ 2 + ((d : ℝ) - 1) * b ^ 2) - (d : ℝ) / 3 =
          (((2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) - 1) * (d : ℝ)) * (1 / 3 + b ^ 2) + (b ^ 2 - a ^ 2) by
            ring,
        show a ^ 2 + ((d : ℝ) - 1) * b ^ 2 + (d : ℝ) / 15 = (d : ℝ) * v + (a ^ 2 - b ^ 2) by
          dsimp [v]; ring,
        abs_div, abs_of_pos (by positivity : 0 < 2 * √((d : ℝ) * v + (a ^ 2 - b ^ 2)))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Real.sqrt_nonneg 3)
      rw [abs_of_nonneg (mul_nonneg hdiff_nn (by positivity))]; gcongr
    have hK_zero : Filter.Tendsto (fun d : ℕ ↦ K / (2 * √((d : ℝ) * v + (a ^ 2 - b ^ 2))))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const hv_pos).atTop_add
          tendsto_const_nhds)).const_mul_atTop zero_lt_two)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hK_zero
  have hnorm_lim : Filter.Tendsto
      (fun d : ℕ ↦ ballCubeNormalApprox (splitCenter d a b) (r d)) Filter.atTop (nhds (1 / 2)) := by
    simp_rw [ballCubeNormalApprox_def]
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt).tendsto
      |>.comp hscore_zero
  simpa only [zero_add, sub_add_cancel, r, θ] using hbe_zero.add hnorm_lim

/-- **Normalized-radius jump-function convergence**: for fixed $\delta \ge 0$ and fixed normalized
radius $R \in \mathbb{R}$ (so $r_d(R) = 2^{1/d} R \sqrt{d}$ satisfies
`normRadius d (2 ^ (d - 1)) (r_d(R)) = R`), $C_d(\mathbb{D}_{n, \delta}, r_d(R))$ converges as
$d \to \infty$ to $0$ if $R < \alpha_*(\delta)$, to $1/2$ if $R = \alpha_*(\delta)$, and to $1$ if
$R > \alpha_*(\delta)$. -/
theorem tendsto_cubeCoverage_halfCubeDesign_of_normRadius {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦
        cubeCoverage (halfCubeDesign d δ) ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * R * √(d : ℝ)))
      Filter.atTop (nhds (if R < asymptoticAlpha δ then 0
        else if R = asymptoticAlpha δ then 1 / 2 else 1)) := by
  let r (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * R * √(d : ℝ)
  rcases lt_trichotomy R (asymptoticAlpha δ) with hlt | rfl | hgt
  · rw [ite_eq_left hlt]
    rcases lt_or_ge R 0 with hR_neg | hR_nn
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
      have hpos1 : 0 < (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
      have hpos2 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      exact (cubeCoverage_of_neg _
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos1 hR_neg) hpos2)).symm
    · let α : ℝ := (R + asymptoticAlpha δ) / 2
      have hRα : R < α := by dsimp [α]; linarith
      have hα_lt : α < asymptoticAlpha δ := by dsimp [α]; linarith
      have hprod_lim : Filter.Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * R)
          Filter.atTop (nhds R) := by
        simpa using tendsto_two_rpow_one_div_nat.mul tendsto_const_nhds
      have hev_le : ∀ᶠ d in Filter.atTop,
          cubeCoverage (halfCubeDesign d δ) (r d) ≤
            cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ)) :=
        (hprod_lim.eventually (gt_mem_nhds hRα)).mono fun d hd_lt ↦
          monotone_cubeCoverage _ (mul_le_mul_of_nonneg_right hd_lt.le (Real.sqrt_nonneg _))
      have hlim_up : Filter.Tendsto
          (fun d : ℕ ↦ cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ))) Filter.atTop (nhds 0) := by
        have h := tendsto_cubeCoverage_halfCubeDesign_mul_sqrt hδ α
        rwa [ite_eq_left hα_lt] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up
        (Filter.Eventually.of_forall fun _ ↦ cubeCoverage_nonneg _ _) hev_le
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have h1 : Filter.Tendsto (fun d : ℕ ↦ ballCubeFraction (constVec d (2 * δ - 1))
        (2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * asymptoticAlpha δ * √(d : ℝ))))
        Filter.atTop (nhds (1 / 2)) := by
      simpa only [splitCenter_same, ← asymptoticAlpha_def] using
        tendsto_ballCubeFraction_splitCenter_critical_normRadius (2 * δ - 1) (2 * δ - 1)
    have h2 : Filter.Tendsto (fun d : ℕ ↦ ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1))
        (2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * asymptoticAlpha δ * √(d : ℝ))))
        Filter.atTop (nhds (1 / 2)) := by
      simpa only [← asymptoticAlpha_def] using
        tendsto_ballCubeFraction_splitCenter_critical_normRadius (2 * δ + 1) (2 * δ - 1)
    have hlow_lim : Filter.Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) *
        (ballCubeFraction (constVec d (2 * δ - 1))
          (2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * asymptoticAlpha δ * √(d : ℝ))) +
          ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1))
            (2 * ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * asymptoticAlpha δ * √(d : ℝ)))))
        Filter.atTop (nhds (1 / 2)) := by
      have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.add h2)
      rwa [show (1 / 2 : ℝ) * (1 / 2 + 1 / 2) = 1 / 2 by norm_num] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim h1
      (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (cubeCoverage_halfCubeDesign_bounds hd hδ _).1⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (cubeCoverage_halfCubeDesign_bounds hd hδ _).2⟩)
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne']
    let α : ℝ := (asymptoticAlpha δ + R) / 2
    have hα_gt : asymptoticAlpha δ < α := by dsimp [α]; linarith
    have hαR : α < R := by dsimp [α]; linarith
    have hR_pos : 0 < R := (asymptoticAlpha_pos δ).trans hgt
    have hev_ge : ∀ᶠ d in Filter.atTop,
        cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ)) ≤
          cubeCoverage (halfCubeDesign d δ) (r d) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun d _ ↦ monotone_cubeCoverage _ ?_⟩
      have h1 : 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow one_le_two (by positivity)
      dsimp [r]; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
    have hlim_lo : Filter.Tendsto
        (fun d : ℕ ↦ cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ))) Filter.atTop (nhds 1) := by
      have h := tendsto_cubeCoverage_halfCubeDesign_mul_sqrt hδ α
      rwa [ite_eq_right (not_lt.mpr hα_gt.le), ite_eq_right hα_gt.ne'] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hev_ge
      (Filter.Eventually.of_forall fun _ ↦ cubeCoverage_le_one _ _)

/-! ### 3. High-Dimensional Weak-Covering Radii and Asymptotic Ratio $1 / \sqrt{3}$ -/

/-- For any $\delta \ge 0$ and $\gamma \in (0, 1)$,
$r_{1 - \gamma}(\mathbb{D}_{n, \delta}) / \sqrt{d} \to \alpha_*(\delta)$ as $d \to \infty$. -/
theorem tendsto_weakCoverageRadius_halfCubeDesign_div_sqrt {δ γ : ℝ} (hδ : 0 ≤ δ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun d : ℕ ↦ weakCoverageRadius (halfCubeDesign d δ) γ / √(d : ℝ))
      Filter.atTop (nhds (asymptoticAlpha δ)) := by
  obtain ⟨hγ0, hγ1⟩ := Set.mem_Ioo.mp hγ
  have hγ_Icc : γ ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨hγ0.le, hγ1.le⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let α : ℝ := (a + asymptoticAlpha δ) / 2
    have haα : a < α := by dsimp [α]; linarith
    have hα_lt : α < asymptoticAlpha δ := by dsimp [α]; linarith
    rcases lt_or_ge α 0 with hα_neg | hα_nn
    · exact Filter.Eventually.of_forall fun d ↦ by
        linarith [div_nonneg (weakCoverageRadius_nonneg (halfCubeDesign d δ) γ)
          (Real.sqrt_nonneg (d : ℝ))]
    · have hcov_zero : Filter.Tendsto
          (fun d : ℕ ↦ cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ))) Filter.atTop (nhds 0) := by
        have h := tendsto_cubeCoverage_halfCubeDesign_mul_sqrt hδ α
        rwa [ite_eq_left hα_lt] at h
      refine ((hcov_zero.eventually (gt_mem_nhds (sub_pos.mpr hγ1))).and
        (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono fun d ⟨hcov_lt, hd⟩ ↦ ?_
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have hgt : α * √(d : ℝ) < weakCoverageRadius (halfCubeDesign d δ) γ := by
        by_contra hnot
        linarith [(weakCoverageRadius_le_iff_le_cubeCoverage hd (halfCubeDesign d δ) hγ_Icc
          (mul_nonneg hα_nn hsqrt_pos.le)).mp (not_lt.mp hnot)]
      exact haα.trans ((lt_div_iff₀ hsqrt_pos).mpr hgt)
  · let α : ℝ := (asymptoticAlpha δ + b) / 2
    have hα_gt : asymptoticAlpha δ < α := by dsimp [α]; linarith
    have hαb : α < b := by dsimp [α]; linarith
    have hα_pos : 0 < α := (asymptoticAlpha_pos δ).trans hα_gt
    have hcov_one : Filter.Tendsto
        (fun d : ℕ ↦ cubeCoverage (halfCubeDesign d δ) (α * √(d : ℝ))) Filter.atTop (nhds 1) := by
      have h := tendsto_cubeCoverage_halfCubeDesign_mul_sqrt hδ α
      rwa [ite_eq_right (not_lt.mpr hα_gt.le), ite_eq_right hα_gt.ne'] at h
    refine ((hcov_one.eventually (lt_mem_nhds (by linarith : 1 - γ < 1))).and
      (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono fun d ⟨hcov_gt, hd⟩ ↦ ?_
    have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact ((div_le_iff₀ hsqrt_pos).mpr
      ((weakCoverageRadius_le_iff_le_cubeCoverage hd (halfCubeDesign d δ) hγ_Icc
        (mul_nonneg hα_pos.le hsqrt_pos.le)).mpr hcov_gt.le)).trans_lt hαb

/-- For any $\delta \ge 0$ and $\gamma \in (0, 1)$, the renormalized $(1 - \gamma)$-covering radius
$R_{1 - \gamma}(\mathbb{D}_{n, \delta})$ converges as $d \to \infty$ to $\alpha_*(\delta)$. -/
theorem tendsto_normWeakCoverageRadius_halfCubeDesign {δ γ : ℝ} (hδ : 0 ≤ δ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun d : ℕ ↦ normWeakCoverageRadius (halfCubeDesign d δ) γ)
      Filter.atTop (nhds (asymptoticAlpha δ)) := by
  have hprod := tendsto_halfCube_normFactor.mul
    (tendsto_weakCoverageRadius_halfCubeDesign_div_sqrt hδ hγ)
  rw [one_mul] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun d _ ↦ ?_⟩)
  dsimp only; rw [normWeakCoverageRadius_def, normRadius_def]; ring

/-- At the optimal parameter $\delta = 1/2$, for any $\gamma \in (0, 1)$,
$R_{1 - \gamma}(\mathbb{D}_{n, 1/2}) \to \frac{1}{2\sqrt{3}}$ as $d \to \infty$. -/
theorem tendsto_normWeakCoverageRadius_halfCubeDesign_half {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun d : ℕ ↦ normWeakCoverageRadius (halfCubeDesign d (1 / 2)) γ)
      Filter.atTop (nhds (1 / (2 * √3))) :=
  asymptoticAlpha_half ▸ tendsto_normWeakCoverageRadius_halfCubeDesign (by norm_num) hγ

/-- For any $\delta \ge 0$, the renormalized full-covering radius $R_1(\mathbb{D}_{n, \delta})$
converges as $d \to \infty$ to $\max(1 - \delta, \delta)$. -/
theorem tendsto_normWeakCoverageRadius_zero_halfCubeDesign {δ : ℝ} (hδ : 0 ≤ δ) :
    Filter.Tendsto (fun d : ℕ ↦ normWeakCoverageRadius (halfCubeDesign d δ) 0)
      Filter.atTop (nhds (if δ ≤ 1 / 2 then 1 - δ else δ)) := by
  have hprod := tendsto_halfCube_normFactor.mul (tendsto_weakCoverageRadius_zero_div_sqrt hδ)
  rw [one_mul] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun d _ ↦ ?_⟩)
  dsimp only; rw [normWeakCoverageRadius_def, normRadius_def]; ring

/-- **Asymptotic weak-to-full normalized radius ratio**: for any $\gamma \in (0, 1)$,
$R_{1 - \gamma}(\mathbb{D}_{n, 1/2}) / R_1(\mathbb{D}_{n, 1/2}) \to 1 / \sqrt{3}$ as
$d \to \infty$. -/
theorem tendsto_normWeakCoverageRadius_half_div_full {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun d : ℕ ↦ normWeakCoverageRadius (halfCubeDesign d (1 / 2)) γ /
        normWeakCoverageRadius (halfCubeDesign d (1 / 2)) 0)
      Filter.atTop (nhds (1 / √3)) := by
  have hden : Filter.Tendsto (fun d : ℕ ↦ normWeakCoverageRadius (halfCubeDesign d (1 / 2)) 0)
      Filter.atTop (nhds (1 / 2)) := by
    have h := tendsto_normWeakCoverageRadius_zero_halfCubeDesign (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h; exact h
  have hdiv := (tendsto_normWeakCoverageRadius_halfCubeDesign_half hγ).div hden (by norm_num)
  rwa [show (1 / (2 * √3)) / (1 / 2 : ℝ) = 1 / √3 by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']] at hdiv

/-- **Asymptotic weak-to-full unnormalized radius ratio**: for any $\gamma \in (0, 1)$,
$r_{1 - \gamma}(\mathbb{D}_{n, 1/2}) / r_1(\mathbb{D}_{n, 1/2}) \to 1 / \sqrt{3}$ as
$d \to \infty$. -/
theorem tendsto_weakCoverageRadius_half_div_full {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun d : ℕ ↦ weakCoverageRadius (halfCubeDesign d (1 / 2)) γ /
        weakCoverageRadius (halfCubeDesign d (1 / 2)) 0)
      Filter.atTop (nhds (1 / √3)) := by
  have hnum : Filter.Tendsto
      (fun d : ℕ ↦ weakCoverageRadius (halfCubeDesign d (1 / 2)) γ / √(d : ℝ))
      Filter.atTop (nhds (1 / (2 * √3))) :=
    asymptoticAlpha_half ▸ tendsto_weakCoverageRadius_halfCubeDesign_div_sqrt (by norm_num) hγ
  have hden : Filter.Tendsto
      (fun d : ℕ ↦ weakCoverageRadius (halfCubeDesign d (1 / 2)) 0 / √(d : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have h := tendsto_weakCoverageRadius_zero_div_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h; exact h
  have hdiv := hnum.div hden (by norm_num)
  rw [show (1 / (2 * √3)) / (1 / 2 : ℝ) = 1 / √3 by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']] at hdiv
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne' _ _

/-! ### 4. Intended-Domain Concrete High-Dimensional Non-Vacuity ($d = 500$, $\gamma = 1/1000$) -/

/-- For $d \ge 1$, $n \ge 1$, and $\gamma \in [0, 1)$, the $(1 - \gamma)$-covering radius
$r_{1 - \gamma}(\mathbb{Z}_n)$ is strictly positive. -/
theorem weakCoverageRadius_pos {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < weakCoverageRadius Z γ := by
  refine lt_of_le_of_ne (weakCoverageRadius_nonneg Z γ) fun hzero ↦ ?_
  have hcov := cubeCoverage_weakCoverageRadius hd Z (Set.mem_Icc.mpr ⟨hγ₀, hγ₁.le⟩)
  rw [← hzero, cubeCoverage_nonpos_of_pos_dim hd Z le_rfl] at hcov; linarith

/-- Chebyshev upper bound on the uncovered tail $1 - C_{d, z, r}$ when $r \ge 0$ and
$\mu_{d, z} < r^2$: $1 - C_{d, z, r} \le \sigma_{d, z}^2 / (r^2 - \mu_{d, z})^2$. -/
theorem one_sub_ballCubeFraction_le_var_div_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) (hmean : ballCubeMean z < r ^ 2) :
    1 - ballCubeFraction z r ≤ ballCubeVar z / (r ^ 2 - ballCubeMean z) ^ 2 := by
  let P := uniformCubeMeasure d
  let ε : ℝ := (r ^ 2 - ballCubeMean z) ^ 2
  have hgap : 0 < r ^ 2 - ballCubeMean z := sub_pos.mpr hmean
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (‖u - z‖ ^ 2 - ballCubeMean z) ^ 2
  have hmeas_ball : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u - z‖ ≤ r} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hcompl : 1 - ballCubeFraction z r = P.real {u | ‖u - z‖ ≤ r}ᶜ := by
    rw [ballCubeFraction_eq_prob_norm_le, Measure.real, Measure.real,
      prob_compl_eq_one_sub hmeas_ball,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hsub : {u : EuclideanSpace ℝ (Fin d) | ‖u - z‖ ≤ r}ᶜ ⊆ {u | ε ≤ f u} := fun u hu ↦ by
    have hlt : r < ‖u - z‖ := not_le.mp hu
    have hsq : r ^ 2 < ‖u - z‖ ^ 2 := (sq_lt_sq₀ hr (hr.trans_lt hlt).le).mpr hlt
    exact pow_le_pow_left₀ hgap.le (by linarith) 2
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun u ↦ sq_nonneg (‖u - z‖ ^ 2 - ballCubeMean z))
    (integrable_uniformCubeMeasure_of_continuous (by fun_prop)) ε
  rw [centralMoment_two_norm_sub_sq_uniformCubeMeasure] at hmarkov
  rw [hcompl]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((le_div_iff₀ (sq_pos_of_pos hgap)).mpr (by linarith))

/-- Concrete high-dimensional intended-domain verification at $d = 500$, $\delta = 1/2$, and
$\gamma = 1/1000$ ($0.999$-coverage of $[-1, 1]^{500}$ by $\mathbb{D}_{2^{499}, 1/2}$): the design
is injective and pointed-Voronoi-congruent, there exists a covering radius $r \in (0, 10]$
achieving exact $0.999$-coverage, and
$0 < r_{0.999}(\mathbb{D}_{2^{499}, 1/2}) \le 10 < 11 < r_1(\mathbb{D}_{2^{499}, 1/2})$. -/
theorem exists_weakCoverage_halfCubeDesign_500_witness :
    ∃ r : ℝ,
      Function.Injective (halfCubeDesign 500 (1 / 2)) ∧
      IsPointedVoronoiCongruent (halfCubeDesign 500 (1 / 2)) ∧
      IsWeakCoverage (halfCubeDesign 500 (1 / 2)) r (1 / 1000) ∧
      0 < r ∧ r ≤ 10 ∧
      0 < weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000) ∧
      weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000) ≤ 10 ∧
      11 < weakCoverageRadius (halfCubeDesign 500 (1 / 2)) 0 ∧
      weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000) <
        weakCoverageRadius (halfCubeDesign 500 (1 / 2)) 0 := by
  have hd : 1 ≤ (500 : ℕ) := by omega
  have h1 : 1 - ballCubeFraction (constVec 500 (2 * (1 / 2 : ℝ) - 1)) (2 * 10) < 1 / 1000 := by
    have hmean : ballCubeMean (constVec 500 (2 * (1 / 2 : ℝ) - 1)) = 500 / 3 := by
      rw [ballCubeMean_def, norm_constVec_sq]; norm_num
    have hvar : ballCubeVar (constVec 500 (2 * (1 / 2 : ℝ) - 1)) = 400 / 9 := by
      rw [ballCubeVar_def, norm_constVec_sq]; norm_num
    refine (one_sub_ballCubeFraction_le_var_div_sq _ (by norm_num)
      (by rw [hmean]; norm_num)).trans_lt ?_
    rw [hmean, hvar]; norm_num
  have h2 : 1 - ballCubeFraction (splitCenter 500 (2 * (1 / 2 : ℝ) + 1) (2 * (1 / 2 : ℝ) - 1))
      (2 * 10) < 1 / 1000 := by
    have hmean : ballCubeMean (splitCenter 500 (2 * (1 / 2 : ℝ) + 1) (2 * (1 / 2 : ℝ) - 1)) =
        512 / 3 := by rw [ballCubeMean_def, norm_splitCenter_sq hd]; norm_num
    have hvar : ballCubeVar (splitCenter 500 (2 * (1 / 2 : ℝ) + 1) (2 * (1 / 2 : ℝ) - 1)) =
        448 / 9 := by rw [ballCubeVar_def, norm_splitCenter_sq hd]; norm_num
    refine (one_sub_ballCubeFraction_le_var_div_sq _ (by norm_num)
      (by rw [hmean]; norm_num)).trans_lt ?_
    rw [hmean, hvar]; norm_num
  have hcov_ge : 1 - (1 / 1000 : ℝ) ≤ cubeCoverage (halfCubeDesign 500 (1 / 2)) 10 := by
    have hlo := (cubeCoverage_halfCubeDesign_bounds hd (by norm_num : (0 : ℝ) ≤ 1 / 2) 10).1
    linarith
  have hr_le : weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000) ≤ 10 :=
    (weakCoverageRadius_le_iff_le_cubeCoverage hd (halfCubeDesign 500 (1 / 2))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 10)).mpr hcov_ge
  have hr0_gt : 11 < weakCoverageRadius (halfCubeDesign 500 (1 / 2)) 0 := by
    rw [weakCoverageRadius_zero_halfCubeDesign_half hd, lt_div_iff₀ zero_lt_two,
      Real.lt_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 < weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000) :=
    weakCoverageRadius_pos hd (halfCubeDesign 500 (1 / 2)) (by norm_num) (by norm_num)
  exact ⟨weakCoverageRadius (halfCubeDesign 500 (1 / 2)) (1 / 1000),
    injective_halfCubeDesign hd (by norm_num), isPointedVoronoiCongruent_halfCubeDesign 500 (1 / 2),
    isWeakCoverage_iff.mpr
      (cubeCoverage_weakCoverageRadius hd (halfCubeDesign 500 (1 / 2)) ⟨by norm_num, by norm_num⟩),
    hr_pos, hr_le, hr_pos, hr_le, hr0_gt, by linarith⟩

end Papers.arxiv_2005_07938
end
