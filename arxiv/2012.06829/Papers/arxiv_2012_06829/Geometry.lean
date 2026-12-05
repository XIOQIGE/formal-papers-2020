module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Bohr radius for certain close-to-convex harmonic mappings", arXiv:2012.06829
   (v1), https://arxiv.org/abs/2012.06829. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06829.GrowthAndExtremal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Boundary Distance and Harmonic Subdisk Area for $\mathcal{P}_{\mathcal{H}}^0(\alpha)$

This module establishes the geometric ingredients needed by the Bohr and Bohr–Rogosinski theorems
of Ahamed–Allu–Halder for the close-to-convex harmonic class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$:

1. **Boundary distance $d(f(0), \partial f(\mathbb{D}))$**: openness of $f(\mathbb{D})$ via
   Invariance of Domain, nonemptiness of $\partial f(\mathbb{D})$ via circle $L^2$ Parseval bounds,
   the universal Koebe-type lower bound `distLowerBound α ≤ boundaryDist h g` (Eq. `(3.3)`), and
   sharpness `boundaryDist (extremalAnalytic α) 0 = distLowerBound α` (Eq. `(3.7)`).
2. **Geometric harmonic subdisk area $S_r = \mathrm{Area}(f(\mathbb{D}_r))$**: change-of-variables
   identification of the planar Lebesgue measure `(volume (harmonicMap h g '' ball 0 r)).toReal`
   with `Complex.discSubdiskArea h r - Complex.discSubdiskArea g r`, its exact Parseval series
   $\pi (r^2 + \sum_{n=2}^\infty n(|a_n|^2 - |b_n|^2) r^{2n})$, the sharp upper bound
   $S_r / \pi \le r^2 - 4(1 - \alpha)^2 (r^2 + \ln(1 - r^2))$, and exact attainment at $f_\alpha$.

## Main declarations

* `Papers.arxiv_2012_06829.boundaryDist`: Euclidean boundary distance
  $d(f(0), \partial f(\mathbb{D})) = \mathrm{infDist}(f(0), \partial(f(\mathbb{D})))$.
* `Papers.arxiv_2012_06829.IsInClassPH0.isOpen_image_ball`,
  `Papers.arxiv_2012_06829.IsInClassPH0.frontier_image_ball_nonempty`: topological regularity
  of the image domain $f(\mathbb{D})$.
* `Papers.arxiv_2012_06829.IsInClassPH0.distLowerBound_le_boundaryDist`,
  `Papers.arxiv_2012_06829.IsInClassPH0.boundaryDist_pos`,
  `Papers.arxiv_2012_06829.boundaryDist_extremalAnalytic`: Koebe boundary-distance lower bound
  and sharpness at $f_\alpha$.
* `Papers.arxiv_2012_06829.harmonicSubdiskArea`: planar Lebesgue area
  `(volume (harmonicMap h g '' ball 0 r)).toReal` of $f(\mathbb{D}_r)$.
* `Papers.arxiv_2012_06829.IsInClassPH0.harmonicSubdiskArea_eq_sub_discSubdiskArea`,
  `Papers.arxiv_2012_06829.IsInClassPH0.harmonicSubdiskArea_div_pi_eq_tsum`,
  `Papers.arxiv_2012_06829.IsInClassPH0.harmonicSubdiskArea_div_pi_le`,
  `Papers.arxiv_2012_06829.harmonicSubdiskArea_extremalAnalytic_div_pi`: exact area formula,
  sharp area upper bound, and attainment at $f_\alpha$.

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`).

* Section 6 (`e-3.3`, `e-3.7`): `boundaryDist`, `IsInClassPH0.distLowerBound_le_boundaryDist`,
  `boundaryDist_extremalAnalytic`.
* Section 3 / Section 6 (subdisk area $S_r$ in `th-2.13` and `cor-3.4`): `harmonicSubdiskArea`,
  `IsInClassPH0.harmonicSubdiskArea_eq_sub_discSubdiskArea`,
  `IsInClassPH0.harmonicSubdiskArea_div_pi_eq_tsum`,
  `IsInClassPH0.harmonicSubdiskArea_div_pi_le`,
  `harmonicSubdiskArea_extremalAnalytic_div_pi`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2012_06829

/-! ### Circle Parseval Identity and Nonemptiness of $\partial f(\mathbb{D})$ -/

section BoundaryDistance

variable {α : ℝ} {h g : ℂ → ℂ}

/-- Euclidean distance $d(f(0), \partial f(\mathbb{D}))$ from the origin image $f(0)$ to the
topological frontier $\partial (f(\mathbb{D}))$. -/
noncomputable def boundaryDist (h g : ℂ → ℂ) : ℝ :=
  Metric.infDist (harmonicMap h g 0) (frontier (harmonicMap h g '' ball (0 : ℂ) 1))

/-- Definitional expansion of `boundaryDist`. -/
theorem boundaryDist_def (h g : ℂ → ℂ) :
    boundaryDist h g =
      Metric.infDist (harmonicMap h g 0) (frontier (harmonicMap h g '' ball (0 : ℂ) 1)) := by rfl

/-- For every $f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, the image
$f(\mathbb{D})$ is open in $\mathbb{C}$. -/
theorem IsInClassPH0.isOpen_image_ball (hf : IsInClassPH0 α h g) :
    IsOpen (harmonicMap h g '' ball (0 : ℂ) 1) :=
  isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    hf.continuousOn_harmonicMap hf.injOn_ball rfl

/-- Orthogonality of trigonometric monomials $e^{i(n-m)\theta}$ on $[0, 2\pi]$. -/
private lemma circle_monomial_integral (m n : ℕ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) * Complex.exp ((θ : ℂ) * Complex.I) ^ n) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  have hfun : ∀ θ : ℝ,
      star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) * Complex.exp ((θ : ℂ) * Complex.I) ^ n =
        Complex.exp ((((n : ℂ) - (m : ℂ)) * Complex.I) * (θ : ℂ)) := fun θ ↦ by
    rw [Complex.star_def, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hfun]
  split_ifs with hmn
  · subst hmn
    simp [sub_self, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul]
  · have hc : (((n : ℂ) - (m : ℂ)) * Complex.I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hmn))) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp ((((n : ℂ) - (m : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : (((n : ℂ) - (m : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (m : ℤ))
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- Circle $L^2$ Parseval identity on $|z| = \rho < 1$ for a holomorphic function on
$\mathbb{D}$. -/
private lemma circle_l2_eq_tsum {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero φ k‖ ^ 2 * ρ ^ (2 * k) := by
  let c : ℕ → ℂ := Complex.taylorCoeffAtZero φ
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ k ∈ Finset.range N, c k * z ^ k
  have hsum_r : Summable fun k : ℕ ↦ ‖c k‖ * ρ ^ k :=
    Complex.summable_norm_taylorCoeffAtZero_mul_pow hφ (by rwa [abs_of_nonneg hρ0])
  set M : ℝ := ∑' k : ℕ, ‖c k‖ * ρ ^ k
  have hz_norm : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := fun θ ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hS_bound : ∀ N : ℕ, ∀ θ : ℝ,
      ‖S N ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤ M ^ 2 := fun N θ ↦ by
    have hle : ‖S N ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul, norm_pow, hz_norm]).trans
          (hsum_r.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 k))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlim_int : Tendsto (fun N : ℕ ↦
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖S N ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖φ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) := by
    have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le h02]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun N ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
      (integrableOn_const (by simp [ENNReal.mul_eq_top]))
      (fun N ↦ Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_bound N θ)
      (Eventually.of_forall fun θ ↦ ?_)
    have hmem : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]; exact hρ1
    exact ((Complex.hasSum_taylorCoeffAtZero_mul_pow hφ hmem).tendsto_sum_nat.norm).pow 2
  have hint_S : ∀ N : ℕ,
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖S N ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
        ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * ρ ^ (2 * k) := fun N ↦ by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [inv_mul_eq_iff_eq_mul₀ h2pi]
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ θ : ℝ,
        Complex.ofReal (‖S N ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (star (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
              (star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) *
                Complex.exp ((θ : ℂ) * Complex.I) ^ n) := fun θ ↦ by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
      simp only [S, star_sum, star_mul', star_pow, mul_pow, Complex.star_def,
        Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    simp_rw [hpt, intervalIntegral.integral_of_le h02]
    have hint_mon : ∀ m n : ℕ, IntegrableOn
        (fun θ : ℝ ↦ (star (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
          (star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) *
            Complex.exp ((θ : ℂ) * Complex.I) ^ n)) (Ioc 0 (2 * Real.pi)) volume := fun m n ↦
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_mon m n]
    have hinner : ∀ m ∈ Finset.range N,
        (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∑ n ∈ Finset.range N,
          (star (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
            (star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) *
              Complex.exp ((θ : ℂ) * Complex.I) ^ n)) =
          ((2 * Real.pi : ℝ) : ℂ) * (((‖c m‖ ^ 2 * ρ ^ (2 * m) : ℝ) : ℂ)) := fun m hm ↦ by
      rw [integral_finsetSum _ fun n _ ↦ hint_mon m n]
      have hterm_eq : ∀ n ∈ Finset.range N,
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (star (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
              (star (Complex.exp ((θ : ℂ) * Complex.I) ^ m) *
                Complex.exp ((θ : ℂ) * Complex.I) ^ n)) =
            (star (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
              if m = n then (2 * Real.pi : ℂ) else 0 := fun n _ ↦ by
        rw [← intervalIntegral.integral_of_le h02, intervalIntegral.integral_const_mul,
          circle_monomial_integral]
      rw [Finset.sum_congr rfl hterm_eq]
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, hm]
      rw [Complex.star_def, Complex.conj_mul', ← pow_add, ← two_mul]
      push_cast; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast; ring
  have hlim_scaled := hlim_int.const_mul (2 * Real.pi)⁻¹
  simp_rw [hint_S] at hlim_scaled
  exact tendsto_nhds_unique hlim_scaled
    (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hφ
      (by rwa [abs_of_nonneg hρ0])).hasSum.tendsto_sum_nat

/-- Telescoping series $\sum_{n=0}^\infty \frac{1}{(n+1)(n+2)} = 1$. -/
private lemma hasSum_inv_succ_mul_succ :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    have hterm : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    simp_rw [hterm]
    have ht := Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N
    convert ht using 1
    · refine Finset.sum_congr rfl fun n _ ↦ by push_cast; ring_nf
    · simp
  simp_rw [hsum]
  have ht0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub ht0

/-- For every $f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, the topological
frontier $\partial (f(\mathbb{D}))$ is nonempty. -/
theorem IsInClassPH0.frontier_image_ball_nonempty (hf : IsInClassPH0 α h g) :
    (frontier (harmonicMap h g '' ball (0 : ℂ) 1)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hV_open : IsOpen (harmonicMap h g '' ball (0 : ℂ) 1) := hf.isOpen_image_ball
  have hV_closed : IsClosed (harmonicMap h g '' ball (0 : ℂ) 1) := by
    rw [← frontier_subset_iff_isClosed, hempty]
    exact empty_subset _
  have hV_univ : harmonicMap h g '' ball (0 : ℂ) 1 = Set.univ :=
    IsClopen.eq_univ ⟨hV_closed, hV_open⟩ ⟨harmonicMap h g 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
  let e : ball (0 : ℂ) 1 → ℂ := (ball (0 : ℂ) 1).domRestrict (harmonicMap h g)
  have he_open : IsOpenEmbedding e :=
    isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      hf.continuousOn_harmonicMap hf.injOn_ball rfl
  have he_surj : Function.Surjective e := by
    intro w
    have hw : w ∈ harmonicMap h g '' ball (0 : ℂ) 1 := by rw [hV_univ]; trivial
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨⟨z, hz⟩, rfl⟩
  let eHomeo : ball (0 : ℂ) 1 ≃ₜ ℂ :=
    (Equiv.ofBijective e ⟨he_open.injective, he_surj⟩).toHomeomorphOfIsInducing he_open.isInducing
  let Ksub : Set (ball (0 : ℂ) 1) := eHomeo ⁻¹' closedBall (0 : ℂ) 5
  have hKsub_compact : IsCompact Ksub :=
    eHomeo.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) 5)
  let K : Set ℂ := Subtype.val '' Ksub
  have hK_compact : IsCompact K := hKsub_compact.image continuous_subtype_val
  have hK_nonempty : K.Nonempty := by
    refine ⟨0, ⟨⟨0, mem_ball_self zero_lt_one⟩, ?_, rfl⟩⟩
    change harmonicMap h g 0 ∈ closedBall (0 : ℂ) 5
    rw [hf.harmonicMap_zero, mem_closedBall_zero_iff, norm_zero]
    norm_num
  obtain ⟨zmax, hzmax_K, hzmax⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty continuous_norm.continuousOn
  have hzmax_lt : ‖zmax‖ < 1 := by
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := hzmax_K
    exact mem_ball_zero_iff.mp hz
  set ρ : ℝ := (‖zmax‖ + 1) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg zmax]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ_gt : ‖zmax‖ < ρ := by dsimp only [ρ]; linarith
  have hgt5 : ∀ θ : ℝ,
      (5 : ℝ) < ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    intro θ
    set z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = ρ := by
      rw [norm_mul, Complex.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hρ1
    by_contra hle
    push Not at hle
    have hz_K : z ∈ K := by
      refine ⟨⟨z, hz_ball⟩, ?_, rfl⟩
      change harmonicMap h g z ∈ closedBall (0 : ℂ) 5
      rwa [mem_closedBall_zero_iff]
    have hmax : ‖z‖ ≤ ‖zmax‖ := hzmax hz_K
    linarith
  have hlow25 : (25 : ℝ) ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hcont_f : Continuous fun θ : ℝ ↦
        ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
      have hmap : Continuous fun θ : ℝ ↦ (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by fun_prop
      have hcomp : Continuous fun θ : ℝ ↦
          harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        hf.continuousOn_harmonicMap.comp_continuous hmap fun θ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
      exact hcomp.norm.pow 2
    have hint_le : ∫ _ in (0 : ℝ)..2 * Real.pi, (25 : ℝ) ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
      intervalIntegral.integral_mono_on h02 intervalIntegrable_const
        (hcont_f.intervalIntegrable _ _) fun θ _ ↦ by nlinarith [hgt5 θ]
    have hconst : (2 * Real.pi)⁻¹ * ∫ _ in (0 : ℝ)..2 * Real.pi, (25 : ℝ) = 25 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ h2pi_pos.ne']
    rw [← hconst]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
  have hsum_h : ∑' k : ℕ, ‖Complex.taylorCoeffAtZero h k‖ ^ 2 * ρ ^ (2 * k) ≤ 5 := by
    have hs := Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf.differentiableOn_h
      (by rwa [abs_of_nonneg hρ0.le])
    have hsplit : ∑' k : ℕ, ‖Complex.taylorCoeffAtZero h k‖ ^ 2 * ρ ^ (2 * k) =
        ρ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2)) := by
      rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
      simp [hf.taylorCoeffAtZero_h_zero, hf.taylorCoeffAtZero_h_one]
    rw [hsplit]
    have h1a : 1 - α ≤ 1 := by linarith [hf.alpha_nonneg]
    have hdom := hasSum_inv_succ_mul_succ.mul_left 4
    have htail : ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2)) ≤ 4 := by
      have hst : Summable fun n : ℕ ↦
          ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2)) :=
        (summable_nat_add_iff 2).mpr hs
      refine (hst.tsum_le_tsum (fun n ↦ ?_) hdom.summable).trans_eq (by rw [hdom.tsum_eq]; ring)
      have hc : ‖Complex.taylorCoeffAtZero h (n + 2)‖ ≤ 2 / ((n : ℝ) + 2) := by
        have hle := hf.norm_taylorCoeff_h_le (n := n + 2) (by omega)
        push_cast at hle
        exact hle.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hpow : ρ ^ (2 * (n + 2)) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      have hsq : ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 ≤ 4 / (((n : ℝ) + 2) ^ 2) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        rw [div_pow] at h2
        linarith
      have hden : (4 : ℝ) / (((n : ℝ) + 2) ^ 2) ≤ 4 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      calc ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2))
          ≤ ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ ≤ 4 / (((n : ℝ) + 2) ^ 2) := by linarith
        _ ≤ 4 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := hden
    nlinarith [sq_nonneg ρ]
  have hsum_g : ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g k‖ ^ 2 * ρ ^ (2 * k) ≤ 4 := by
    have hs := Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf.differentiableOn_g
      (by rwa [abs_of_nonneg hρ0.le])
    have hsplit : ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g k‖ ^ 2 * ρ ^ (2 * k) =
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2)) := by
      rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
      simp [hf.taylorCoeffAtZero_g_zero, hf.taylorCoeffAtZero_g_one]
    rw [hsplit]
    have hdom := hasSum_inv_succ_mul_succ.mul_left 4
    have hst : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2)) :=
      (summable_nat_add_iff 2).mpr hs
    refine (hst.tsum_le_tsum (fun n ↦ ?_) hdom.summable).trans_eq (by rw [hdom.tsum_eq]; ring)
    have hc : ‖Complex.taylorCoeffAtZero g (n + 2)‖ ≤ 2 / ((n : ℝ) + 2) := by
      have hle := hf.norm_taylorCoeff_g_le (n := n + 2) (by omega)
      push_cast at hle
      exact hle.trans (div_le_div_of_nonneg_right (by linarith [hf.alpha_nonneg]) (by positivity))
    have hpow : ρ ^ (2 * (n + 2)) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hsq : ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 ≤ 4 / (((n : ℝ) + 2) ^ 2) := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      rw [div_pow] at h2
      linarith
    have hden : (4 : ℝ) / (((n : ℝ) + 2) ^ 2) ≤ 4 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    calc ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 2))
        ≤ ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ ≤ 4 / (((n : ℝ) + 2) ^ 2) := by linarith
      _ ≤ 4 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := hden
  have hup18 : (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤ 18 := by
    have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hmap : Continuous fun θ : ℝ ↦ (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by fun_prop
    have hball : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
    have hch : Continuous fun θ : ℝ ↦ ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
      (hf.differentiableOn_h.continuousOn.comp_continuous hmap hball).norm.pow 2
    have hcg : Continuous fun θ : ℝ ↦ ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
      (hf.differentiableOn_g.continuousOn.comp_continuous hmap hball).norm.pow 2
    have hcf : Continuous fun θ : ℝ ↦
        ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
      (hf.continuousOn_harmonicMap.comp_continuous hmap hball).norm.pow 2
    have hint_le : ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (2 * ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
            2 * ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
      intervalIntegral.integral_mono_on h02 (hcf.intervalIntegrable _ _)
        (((continuous_const.mul hch).add (continuous_const.mul hcg)).intervalIntegrable _ _)
        fun θ _ ↦ by
          have htri := norm_add_le (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (starRingEnd ℂ (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
          rw [Complex.norm_conj] at htri
          rw [harmonicMap_apply]
          nlinarith [norm_nonneg (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))),
            norm_nonneg (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))),
            norm_nonneg (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              starRingEnd ℂ (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))),
            sq_nonneg (‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
              ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)]
    have hadd : (∫ θ in (0 : ℝ)..2 * Real.pi,
          (2 * ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
            2 * ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) =
        2 * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
          2 * (∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
      have h1 := intervalIntegral.integral_add (μ := volume)
        (f := fun θ : ℝ ↦ 2 * ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
        (g := fun θ : ℝ ↦ 2 * ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
        ((continuous_const.mul hch).intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul hcg).intervalIntegrable 0 (2 * Real.pi))
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hadd] at hint_le
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
    have hpar_h := circle_l2_eq_tsum hf.differentiableOn_h hρ0.le hρ1
    have hpar_g := circle_l2_eq_tsum hf.differentiableOn_g hρ0.le hρ1
    calc (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖harmonicMap h g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
        ≤ 2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
          2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by linarith
      _ ≤ 2 * 5 + 2 * 4 := by rw [hpar_h, hpar_g]; linarith
      _ = 18 := by norm_num
  linarith

/-- Koebe-type boundary-distance lower bound: for every
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$,
$1 + 2(1 - \alpha)(\ln 2 - 1) \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem IsInClassPH0.distLowerBound_le_boundaryDist (hf : IsInClassPH0 α h g) :
    distLowerBound α ≤ boundaryDist h g := by
  have hle_s : ∀ s ∈ Ioo (0 : ℝ) 1,
      s + 2 * (1 - α) * (Real.log (1 + s) - s) ≤ boundaryDist h g := by
    rintro s ⟨hs0, hs1⟩
    set R : ℝ := s + 2 * (1 - α) * (Real.log (1 + s) - s)
    have hball_sub : ball (harmonicMap h g 0) R ⊆ harmonicMap h g '' ball (0 : ℂ) 1 := by
      refine (Complex.ball_subset_image_ball_of_continuousOn_of_injOn hs0
        (hf.continuousOn_harmonicMap.mono (closedBall_subset_ball hs1))
        (hf.injOn_ball.mono (ball_subset_ball hs1.le)) fun z hz ↦ ?_).trans
        (image_mono (ball_subset_ball hs1.le))
      rw [mem_sphere_zero_iff_norm] at hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hs1
      rw [hf.harmonicMap_zero, sub_zero]
      simpa [R, hz] using hf.lower_bound_le_norm_harmonicMap hz_ball
    rw [boundaryDist_def]
    refine (Metric.le_infDist hf.frontier_image_ball_nonempty).mpr fun w hw ↦ ?_
    have hw_not_mem : w ∉ harmonicMap h g '' ball (0 : ℂ) 1 := by
      intro hmem
      have hinter : w ∈ interior (harmonicMap h g '' ball (0 : ℂ) 1) := by
        rwa [hf.isOpen_image_ball.interior_eq]
      exact hw.2 hinter
    have hw_not_ball : w ∉ ball (harmonicMap h g 0) R := fun hmem ↦ hw_not_mem (hball_sub hmem)
    rw [mem_ball, not_lt, dist_comm] at hw_not_ball
    exact hw_not_ball
  have htend : Tendsto (fun s : ℝ ↦ s + 2 * (1 - α) * (Real.log (1 + s) - s))
      (𝓝[<] 1) (𝓝 (distLowerBound α)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s + 2 * (1 - α) * (Real.log (1 + s) - s)) 1 := by
      refine continuousAt_id.add (continuousAt_const.mul ?_)
      exact ((continuousAt_const.add continuousAt_id).log (by norm_num)).sub continuousAt_id
    have hval : (1 : ℝ) + 2 * (1 - α) * (Real.log (1 + 1) - 1) = distLowerBound α := by
      rw [distLowerBound_def]; norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle_s)

/-- Strict positivity of the boundary distance $d(f(0), \partial f(\mathbb{D})) > 0$ for every
$f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$. -/
theorem IsInClassPH0.boundaryDist_pos (hf : IsInClassPH0 α h g) :
    0 < boundaryDist h g :=
  lt_of_lt_of_le (distLowerBound_pos hf.alpha_nonneg) hf.distLowerBound_le_boundaryDist

/-- **Exact boundary distance of the extremal mapping (Eq. `(3.7)`)**: for `0 ≤ α < 1`,
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D})) = 1 + 2(1 - \alpha)(\ln 2 - 1)$. -/
theorem boundaryDist_extremalAnalytic {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    boundaryDist (extremalAnalytic α) 0 = distLowerBound α := by
  have hf := isInClassPH0_extremalAnalytic hα0 hα1
  refine le_antisymm ?_ hf.distLowerBound_le_boundaryDist
  set w₀ : ℂ := -((distLowerBound α : ℝ) : ℂ)
  have htend : Tendsto (fun t : ℝ ↦ harmonicMap (extremalAnalytic α) 0 (-(t : ℂ)))
      (𝓝[<] 1) (𝓝 w₀) := by
    have hfun : ∀ᶠ t : ℝ in 𝓝[<] 1,
        harmonicMap (extremalAnalytic α) 0 (-(t : ℂ)) =
          -((t + 2 * (1 - α) * (Real.log (1 + t) - t) : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [harmonicMap_zero_right, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
        extremalAnalytic_ofReal α (by linarith [ht.1]), sub_neg_eq_add]
      push_cast; ring
    refine Tendsto.congr' (EventuallyEq.symm hfun) ?_
    have hreal : Tendsto (fun t : ℝ ↦ t + 2 * (1 - α) * (Real.log (1 + t) - t))
        (𝓝[<] 1) (𝓝 (distLowerBound α)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t + 2 * (1 - α) * (Real.log (1 + t) - t)) 1 := by
        refine continuousAt_id.add (continuousAt_const.mul ?_)
        exact ((continuousAt_const.add continuousAt_id).log (by norm_num)).sub continuousAt_id
      have hval : (1 : ℝ) + 2 * (1 - α) * (Real.log (1 + 1) - 1) = distLowerBound α := by
        rw [distLowerBound_def]; norm_num
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).neg
  have hw₀_cl : w₀ ∈ closure (harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) 1) := by
    have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    refine ⟨-(t : ℂ), ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg ht.1.le]
    exact ht.2
  have hw₀_not_mem : w₀ ∉ harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) 1 := by
    rintro ⟨z₀, hz₀, hz₀_eq⟩
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    set r : ℝ := (‖z₀‖ + 1) / 2
    have hr0 : ‖z₀‖ < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hU_open : IsOpen (harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) r) :=
      isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        (hf.continuousOn_harmonicMap.mono (ball_subset_ball hr1.le))
        (hf.injOn_ball.mono (ball_subset_ball hr1.le)) rfl
    have hw₀_U : w₀ ∈ harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) r :=
      ⟨z₀, mem_ball_zero_iff.mpr hr0, hz₀_eq⟩
    have hev_U : ∀ᶠ t : ℝ in 𝓝[<] 1,
        harmonicMap (extremalAnalytic α) 0 (-(t : ℂ)) ∈
          harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) r :=
      htend.eventually (hU_open.mem_nhds hw₀_U)
    have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
    obtain ⟨t, ht_U, ht_Ioo⟩ := (hev_U.and (Ioo_mem_nhdsLT hr1)).exists
    obtain ⟨u, hu_r, hu_eq⟩ := ht_U
    have hu_ball : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hu_r
    have ht_ball : -(t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg,
        Complex.norm_of_nonneg (by linarith [norm_nonneg z₀, ht_Ioo.1])]
      exact ht_Ioo.2
    have htu : u = -(t : ℂ) := hf.injOn_ball hu_ball ht_ball hu_eq
    have hu_norm : ‖u‖ < r := mem_ball_zero_iff.mp hu_r
    rw [htu, norm_neg, Complex.norm_of_nonneg (by linarith [norm_nonneg z₀, ht_Ioo.1])] at hu_norm
    linarith [ht_Ioo.1]
  have hw₀_fr : w₀ ∈ frontier (harmonicMap (extremalAnalytic α) 0 '' ball (0 : ℂ) 1) := by
    refine ⟨hw₀_cl, ?_⟩
    rwa [hf.isOpen_image_ball.interior_eq]
  calc boundaryDist (extremalAnalytic α) 0
      ≤ dist (harmonicMap (extremalAnalytic α) 0 0) w₀ := Metric.infDist_le_dist_of_mem hw₀_fr
    _ = distLowerBound α := by
        rw [hf.harmonicMap_zero, dist_zero_left, norm_neg,
          Complex.norm_of_nonneg (distLowerBound_pos hα0).le]

end BoundaryDistance

/-! ### Geometric Harmonic Subdisk Area $S_r$ -/

section SubdiskArea

variable {α : ℝ} {h g : ℂ → ℂ}

/-- Geometric planar area $S_r = \mathrm{Area}(f(\mathbb{D}_r))$ of the image of
`Metric.ball (0 : ℂ) r` under the harmonic mapping $f = h + \overline{g}$, defined as the
planar Lebesgue measure `(volume (harmonicMap h g '' Metric.ball 0 r)).toReal`. -/
noncomputable def harmonicSubdiskArea (h g : ℂ → ℂ) (r : ℝ) : ℝ :=
  (volume (harmonicMap h g '' ball (0 : ℂ) r)).toReal

/-- Definitional expansion of `harmonicSubdiskArea`. -/
theorem harmonicSubdiskArea_def (h g : ℂ → ℂ) (r : ℝ) :
    harmonicSubdiskArea h g r = (volume (harmonicMap h g '' ball (0 : ℂ) r)).toReal := by rfl

/-- Nonnegativity of `harmonicSubdiskArea h g r`. -/
theorem harmonicSubdiskArea_nonneg (h g : ℂ → ℂ) (r : ℝ) :
    0 ≤ harmonicSubdiskArea h g r :=
  ENNReal.toReal_nonneg

/-- Real Fréchet derivative of $f = h + \overline{g}$ at a point of $\mathbb{D}$ where $h, g$ are
holomorphic, with real determinant equal to the complex Jacobian $|h'(z)|^2 - |g'(z)|^2$. -/
private lemma hasFDerivAt_harmonicMap_det (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    let L : ℂ →L[ℝ] ℂ :=
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ) +
        Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ)
    HasFDerivAt (harmonicMap h g) L z ∧ L.det = Complex.complexJacobian (harmonicMap h g) z := by
  have hh : HasDerivAt h (deriv h z) z :=
    (hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg : HasDerivAt g (deriv g z) z :=
    (hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hfh := hh.hasFDerivAt.restrictScalars ℝ
  have hfg := Complex.conjCLE.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  have hfun : harmonicMap h g = h + (Complex.conjCLE : ℂ → ℂ) ∘ g := by
    ext w; simp [harmonicMap_apply]
  refine ⟨hfun ▸ hfh.add hfg, ?_⟩
  rw [harmonicMap_def, ContinuousLinearMap.det, LinearMap.det_complex,
    Complex.complexJacobian_add_conj hh.differentiableAt hg.differentiableAt]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', LinearMap.add_apply, Function.comp_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
    Complex.conjCLE_apply, map_mul, Complex.conj_I,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **Harmonic area formula**: for $f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$
and $r < 1$, the geometric area of $f(\mathbb{D}_r)$ equals
`Complex.discSubdiskArea h r - Complex.discSubdiskArea g r`. -/
theorem IsInClassPH0.harmonicSubdiskArea_eq_sub_discSubdiskArea (hf : IsInClassPH0 α h g)
    {r : ℝ} (hr1 : r < 1) :
    harmonicSubdiskArea h g r = Complex.discSubdiskArea h r - Complex.discSubdiskArea g r := by
  let L : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ) +
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ)
  have hfd : ∀ z ∈ ball (0 : ℂ) r, HasFDerivWithinAt (harmonicMap h g) (L z) (ball 0 r) z :=
    fun z hz ↦ (hasFDerivAt_harmonicMap_det hf (ball_subset_ball hr1.le hz)).1.hasFDerivWithinAt
  have hvol : volume (harmonicMap h g '' ball (0 : ℂ) r) =
      ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image₀ volume isOpen_ball.nullMeasurableSet hfd
      (hf.injOn_ball.mono (ball_subset_ball hr1.le))]
    refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
    have hdet := (hasFDerivAt_harmonicMap_det hf hz1).2
    have hpos := hf.complexJacobian_pos hz1
    have hdh : DifferentiableAt ℂ h z :=
      hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz1)
    have hdg : DifferentiableAt ℂ g z :=
      hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz1)
    rw [hdet, abs_of_pos hpos, harmonicMap_def, Complex.complexJacobian_add_conj hdh hdg]
  have hint_h := Complex.integrableOn_norm_deriv_sq_ball hf.differentiableOn_h hr1
  have hint_g := Complex.integrableOn_norm_deriv_sq_ball hf.differentiableOn_g hr1
  have hint_diff : IntegrableOn (fun z : ℂ ↦ ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2) (ball 0 r) :=
    hint_h.sub hint_g
  have hnn : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), 0 ≤ ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
    have hpos := hf.complexJacobian_pos hz1
    have hdh : DifferentiableAt ℂ h z :=
      hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz1)
    have hdg : DifferentiableAt ℂ g z :=
      hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz1)
    rw [harmonicMap_def, Complex.complexJacobian_add_conj hdh hdg] at hpos
    exact hpos.le
  rw [harmonicSubdiskArea_def, hvol, ← ofReal_integral_eq_lintegral_ofReal hint_diff hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_sub hint_h hint_g,
    ← Complex.discSubdiskArea_def, ← Complex.discSubdiskArea_def]

/-- **Exact Parseval series formula for $S_r / \pi$**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $0 \le r < 1$,
$S_r / \pi = r^2 + \sum_{n=2}^\infty n (|a_n|^2 - |b_n|^2) r^{2n}$. -/
theorem IsInClassPH0.harmonicSubdiskArea_div_pi_eq_tsum (hf : IsInClassPH0 α h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea h g r / Real.pi =
      r ^ 2 + ∑' n : ℕ,
        (n + 2 : ℝ) *
          (‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
            ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) := by
  rw [hf.harmonicSubdiskArea_eq_sub_discSubdiskArea hr1, sub_div,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hf.differentiableOn_h hr0 hr1,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hf.differentiableOn_g hr0 hr1]
  have hsh := Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hf.differentiableOn_h
    (by rwa [abs_of_nonneg hr0])
  have hsg := Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hf.differentiableOn_g
    (by rwa [abs_of_nonneg hr0])
  rw [hsh.tsum_eq_zero_add, hsg.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, hf.taylorCoeffAtZero_h_one, hf.taylorCoeffAtZero_g_one,
    norm_one, norm_zero, one_pow, zero_pow two_ne_zero, one_mul, mul_one, mul_zero, zero_mul,
    zero_add]
  have hsh' := (summable_nat_add_iff 1).mpr hsh
  have hsg' := (summable_nat_add_iff 1).mpr hsg
  have hsub := hsh'.tsum_sub hsg'
  have hcongr : (∑' n : ℕ,
      ((((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffAtZero h (n + 1 + 1)‖ ^ 2 *
          r ^ (2 * (n + 1 + 1)) -
        (((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffAtZero g (n + 1 + 1)‖ ^ 2 *
          r ^ (2 * (n + 1 + 1)))) =
      ∑' n : ℕ, (n + 2 : ℝ) *
        (‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
          ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) := by
    refine tsum_congr fun n ↦ ?_
    push_cast; ring
  linarith [hsub, hcongr]

/-- **Sharp upper bound on the harmonic subdisk area $S_r / \pi$**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $0 \le r < 1$,
$S_r / \pi \le r^2 - 4(1 - \alpha)^2 (r^2 + \ln(1 - r^2))$. -/
theorem IsInClassPH0.harmonicSubdiskArea_div_pi_le (hf : IsInClassPH0 α h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea h g r / Real.pi ≤
      r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2)) := by
  rw [hf.harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1]
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 two_ne_zero
  have hdom : HasSum (fun n : ℕ ↦ 4 * (1 - α) ^ 2 * ((r ^ 2) ^ (n + 2) / (n + 2 : ℝ)))
      (4 * (1 - α) ^ 2 * (-(r ^ 2 + Real.log (1 - r ^ 2)))) :=
    (hasSum_pow_div_add_two hr2).mul_left (4 * (1 - α) ^ 2)
  have hsh := (summable_nat_add_iff 2).mpr
    (Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hf.differentiableOn_h
      (by rwa [abs_of_nonneg hr0]))
  have hsg := (summable_nat_add_iff 2).mpr
    (Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hf.differentiableOn_g
      (by rwa [abs_of_nonneg hr0]))
  have hsum_term : Summable fun n : ℕ ↦
      (n + 2 : ℝ) * (‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
        ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) :=
    (hsh.sub hsg).congr fun n ↦ by push_cast; ring
  have hle : ∑' n : ℕ, (n + 2 : ℝ) * (‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
        ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) ≤
      4 * (1 - α) ^ 2 * (-(r ^ 2 + Real.log (1 - r ^ 2))) := by
    refine (hsum_term.tsum_le_tsum (fun n ↦ ?_) hdom.summable).trans_eq hdom.tsum_eq
    have hc : ‖Complex.taylorCoeffAtZero h (n + 2)‖ ≤ 2 * (1 - α) / (n + 2 : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hf.norm_taylorCoeff_h_le (n := n + 2) (by omega)
    have hsq : ‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
          ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2 ≤
        (2 * (1 - α) / (n + 2 : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      linarith [sq_nonneg ‖Complex.taylorCoeffAtZero g (n + 2)‖]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpow : r ^ (2 * (n + 2)) = (r ^ 2) ^ (n + 2) := by rw [pow_mul]
    calc (n + 2 : ℝ) * (‖Complex.taylorCoeffAtZero h (n + 2)‖ ^ 2 -
            ‖Complex.taylorCoeffAtZero g (n + 2)‖ ^ 2) * r ^ (2 * (n + 2))
        ≤ (n + 2 : ℝ) * (2 * (1 - α) / (n + 2 : ℝ)) ^ 2 * r ^ (2 * (n + 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq hpos.le) (pow_nonneg hr0 _)
      _ = 4 * (1 - α) ^ 2 * ((r ^ 2) ^ (n + 2) / (n + 2 : ℝ)) := by
          rw [hpow]; field_simp [hpos.ne']; ring
  linarith

/-- **Exact subdisk area of the extremal mapping $f_\alpha$**: for `0 ≤ α < 1` and `0 ≤ r < 1`,
$S_r(f_\alpha) / \pi = r^2 - 4(1 - \alpha)^2 (r^2 + \ln(1 - r^2))$. -/
theorem harmonicSubdiskArea_extremalAnalytic_div_pi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea (extremalAnalytic α) 0 r / Real.pi =
      r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2)) := by
  have hf := isInClassPH0_extremalAnalytic hα0 hα1
  rw [hf.harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1]
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 two_ne_zero
  have hdom : HasSum (fun n : ℕ ↦ 4 * (1 - α) ^ 2 * ((r ^ 2) ^ (n + 2) / (n + 2 : ℝ)))
      (4 * (1 - α) ^ 2 * (-(r ^ 2 + Real.log (1 - r ^ 2)))) :=
    (hasSum_pow_div_add_two hr2).mul_left (4 * (1 - α) ^ 2)
  have hcongr : (∑' n : ℕ, (n + 2 : ℝ) *
      (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ ^ 2 -
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖ ^ 2) * r ^ (2 * (n + 2))) =
      ∑' n : ℕ, 4 * (1 - α) ^ 2 * ((r ^ 2) ^ (n + 2) / (n + 2 : ℝ)) := by
    refine tsum_congr fun n ↦ ?_
    have hc := norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 (n := n + 2) (by omega)
    have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2) = 0 := by
      simp [Complex.taylorCoeffAtZero_def]
    rw [hc, h0, norm_zero, zero_pow two_ne_zero, sub_zero, pow_mul]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    push_cast
    field_simp [hpos.ne']; ring
  rw [hcongr, hdom.tsum_eq]
  ring

end SubdiskArea

end Papers.arxiv_2012_06829
