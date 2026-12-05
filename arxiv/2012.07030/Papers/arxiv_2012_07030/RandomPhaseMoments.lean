module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
   Systems with Direct Links", arXiv:2012.07030 (v1), https://arxiv.org/abs/2012.07030. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07030.SpecialCases
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Random Phase-Shift Measure and Exact Beam-Gain Expectations (Section III, Corollary 4)

This module formalizes the canonical i.i.d. uniform random phase-shift product probability
measure $\theta_1, \dots, \theta_N \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(0, 2\pi]$
(`randomPhaseMeasure`), integer Fourier mode orthogonality, exact second- and fourth-order moments
of the RIS LoS beam-gain function $f_k(\mathbf{\Phi}(\theta))$, and the exact expectations of
`signalTerm`, `interferenceTerm`, and `noiseTerm` used in the proof of Corollary 4 (line 255)
of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang, *"Statistical CSI-based Design for
Reconfigurable Intelligent Surface-aided Massive MIMO Systems with Direct Links"*
(`arXiv:2012.07030v1`).

## Main declarations

- `randomPhaseMeasure`, `isProbabilityMeasure_randomPhaseMeasure`,
  `continuous_losBeamGain_risConfigMatrix`
- `integral_exp_int_mul_I_uniformMeasure`, `integral_exp_sum_int_mul_I_randomPhaseMeasure`
- `integral_star_losBeamGain_mul_randomPhaseMeasure`,
  `integral_losBeamGain_sq_randomPhaseMeasure`,
  `integral_re_losBeamGain_cross_randomPhaseMeasure`,
  `integral_losBeamGain_sq_mul_sq_randomPhaseMeasure`,
  `integral_losBeamGain_four_randomPhaseMeasure`
- `avgSignalTerm`, `avgInterferenceTerm`, `avgNoiseTerm`,
  `integral_signalTerm_randomPhaseMeasure`, `integral_noiseTerm_randomPhaseMeasure`,
  `integral_interferenceTerm_randomPhaseMeasure`

## Source correspondence

- Section III, Corollary 4 proof (line 255): `randomPhaseMeasure`, `avgSignalTerm`,
  `avgInterferenceTerm`, `avgNoiseTerm`, `integral_losBeamGain_sq_randomPhaseMeasure`,
  `integral_losBeamGain_four_randomPhaseMeasure`,
  `integral_losBeamGain_sq_mul_sq_randomPhaseMeasure`, `integral_signalTerm_randomPhaseMeasure`,
  `integral_noiseTerm_randomPhaseMeasure`, `integral_interferenceTerm_randomPhaseMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2012_07030

/-! ### 1. Random Phase-Shift Measure and Fourier Orthogonality -/

section RandomPhaseMeasure

variable {M N K : ℕ}

/-- Canonical product probability measure for i.i.d. uniform random RIS phase shifts
$\theta_1, \dots, \theta_N \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(0, 2\pi]$ on
$\mathrm{Fin}\ N \to \mathbb{R}$. -/
def randomPhaseMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)

theorem randomPhaseMeasure_def (N : ℕ) :
    randomPhaseMeasure N =
      Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by rfl

instance isProbabilityMeasure_randomPhaseMeasure (N : ℕ) :
    IsProbabilityMeasure (randomPhaseMeasure N) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  rw [randomPhaseMeasure_def]; infer_instance

/-- Orthogonality of integer Fourier modes on $\mathrm{Unif}(0, 2\pi]$:
$$\int_0^{2\pi} e^{j k x}\,\frac{\mathrm{d}x}{2\pi} =
\begin{cases} 1 & \text{if } k = 0, \\ 0 & \text{if } k \neq 0. \end{cases}$$ -/
theorem integral_exp_int_mul_I_uniformMeasure (k : ℤ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
        ∂(TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) =
      if k = 0 then 1 else 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrew : (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; congr 1; push_cast; ring
  rw [hrew, ← MeasureTheory.charFun_apply_real]
  by_cases hk : k = 0
  · subst hk
    simp [TauCeti.Probability.charFun_uniformMeasure_zero h2pi]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      TauCeti.Probability.charFun_uniformMeasure h2pi (Int.cast_ne_zero.mpr hk)]
    push_cast
    have hexp : Complex.exp (Complex.I * (2 * (Real.pi : ℂ)) * (k : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2
      ring
    rw [hexp, mul_zero, zero_mul, Complex.exp_zero, sub_self, zero_div]

/-- Orthogonality of multivariate integer Fourier modes under `randomPhaseMeasure N`:
for any integer weight vector $m : \mathrm{Fin}\ N \to \mathbb{Z}$,
$\mathbb{E}_{\theta}[\exp(j \sum_{n=1}^N m_n \theta_n)] = \delta_{m, 0}$. -/
theorem integral_exp_sum_int_mul_I_randomPhaseMeasure (m : Fin N → ℤ) :
    ∫ θ : Fin N → ℝ, Complex.exp (∑ n : Fin N, Complex.I * (m n : ℂ) * (θ n : ℂ))
        ∂(randomPhaseMeasure N) =
      if m = 0 then 1 else 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  simp_rw [Complex.exp_sum]
  rw [randomPhaseMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (fun n (x : ℝ) ↦ Complex.exp (Complex.I * (m n : ℂ) * (x : ℂ)))]
  simp_rw [integral_exp_int_mul_I_uniformMeasure]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    obtain ⟨n, hn⟩ : ∃ n, m n ≠ 0 := by by_contra! h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [hn])

private lemma integrable_exp_sum_int_mul_I_randomPhaseMeasure (m : Fin N → ℤ) :
    Integrable (fun θ : Fin N → ℝ ↦
      Complex.exp (∑ n : Fin N, Complex.I * (m n : ℂ) * (θ n : ℂ)))
      (randomPhaseMeasure N) := by
  have hcont : Continuous (fun θ : Fin N → ℝ ↦
      Complex.exp (∑ n : Fin N, Complex.I * (m n : ℂ) * (θ n : ℂ))) :=
    Complex.continuous_exp.comp (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply n)))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hrew : (∑ n : Fin N, Complex.I * (m n : ℂ) * (θ n : ℂ)) =
      (((∑ n : Fin N, (m n : ℝ) * θ n : ℝ) : ℂ) * Complex.I) := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma exp_pair_eq_exp_sum (n₁ n₂ : Fin N) (θ : Fin N → ℝ) :
    star (Complex.exp (Complex.I * (θ n₁ : ℂ))) * Complex.exp (Complex.I * (θ n₂ : ℂ)) =
      Complex.exp (∑ n : Fin N, Complex.I *
        (((if n = n₂ then 1 else 0) - (if n = n₁ then 1 else 0) : ℤ) : ℂ) * (θ n : ℂ)) := by
  rw [star_exp_I_mul_ofReal, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma integral_exp_pair_randomPhaseMeasure (n₁ n₂ : Fin N) :
    ∫ θ : Fin N → ℝ,
        star (Complex.exp (Complex.I * (θ n₁ : ℂ))) * Complex.exp (Complex.I * (θ n₂ : ℂ))
        ∂(randomPhaseMeasure N) =
      if n₁ = n₂ then 1 else 0 := by
  simp_rw [exp_pair_eq_exp_sum]
  rw [integral_exp_sum_int_mul_I_randomPhaseMeasure]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; have h := congrFun h1 n₂; simp [Ne.symm h2] at h
  · exfalso; apply h1; subst h3; ext n; simp
  · rfl

private lemma losBeamGain_risConfigMatrix_expand (aNt hbark : Fin N → ℂ) (θ : Fin N → ℝ) :
    losBeamGain aNt hbark (risConfigMatrix θ) =
      ∑ n : Fin N, (star (aNt n) * hbark n) * Complex.exp (Complex.I * (θ n : ℂ)) := by
  simp only [losBeamGain_risConfigMatrix_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Continuity of $\theta \mapsto f_k(\mathbf{\Phi}(\theta))$ in the phase-shift vector
$\theta \in \mathbb{R}^N$. -/
theorem continuous_losBeamGain_risConfigMatrix (aNt hbark : Fin N → ℂ) :
    Continuous (fun θ : Fin N → ℝ ↦ losBeamGain aNt hbark (risConfigMatrix θ)) := by
  simp_rw [losBeamGain_risConfigMatrix_expand]
  exact continuous_finsetSum _ fun n _ ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply n))))

private lemma hasAllLp_losBeamGain_risConfigMatrix (aNt hbark : Fin N → ℂ) :
    HasAllLp (fun θ : Fin N → ℝ ↦ losBeamGain aNt hbark (risConfigMatrix θ))
      (randomPhaseMeasure N) := by
  simp_rw [losBeamGain_risConfigMatrix_expand]
  refine hasAllLp_finset_sum Finset.univ fun n _ ↦
    (hasAllLp_const _).mul (HasAllLp.of_forall fun p ↦ ?_)
  refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply n)))).aestronglyMeasurable
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

end RandomPhaseMeasure

/-! ### 2. Second- and Fourth-Order Beam-Gain Moments under Random Phases -/

section RandomPhaseBeamMoments

variable {M N K : ℕ}

/-- Exact second-order cross-correlation
$\mathbb{E}_{\theta}[\overline{f_k(\mathbf{\Phi}(\theta))} f_i(\mathbf{\Phi}(\theta))] =
\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i$ under `randomPhaseMeasure N`. -/
theorem integral_star_losBeamGain_mul_randomPhaseMeasure {aNt : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hbark hbari : Fin N → ℂ) :
    ∫ θ : Fin N → ℝ,
        star (losBeamGain aNt hbark (risConfigMatrix θ)) *
          losBeamGain aNt hbari (risConfigMatrix θ) ∂(randomPhaseMeasure N) =
      hermInner hbark hbari := by
  let u (n : Fin N) : ℂ := star (aNt n) * hbark n
  let v (n : Fin N) : ℂ := star (aNt n) * hbari n
  have hrew (θ : Fin N → ℝ) :
      star (losBeamGain aNt hbark (risConfigMatrix θ)) *
          losBeamGain aNt hbari (risConfigMatrix θ) =
        ∑ n₁ : Fin N, ∑ n₂ : Fin N, (star (u n₁) * v n₂) *
          (star (Complex.exp (Complex.I * (θ n₁ : ℂ))) *
            Complex.exp (Complex.I * (θ n₂ : ℂ))) := by
    rw [losBeamGain_risConfigMatrix_expand, losBeamGain_risConfigMatrix_expand,
      star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    dsimp only [u, v]; rw [star_mul]; ring
  have hint (n₁ n₂ : Fin N) : Integrable (fun θ : Fin N → ℝ ↦
      (star (u n₁) * v n₂) *
        (star (Complex.exp (Complex.I * (θ n₁ : ℂ))) *
          Complex.exp (Complex.I * (θ n₂ : ℂ)))) (randomPhaseMeasure N) := by
    simp_rw [exp_pair_eq_exp_sum]
    exact (integrable_exp_sum_int_mul_I_randomPhaseMeasure _).const_mul _
  simp_rw [hrew]
  rw [integral_finsetSum _ fun n₁ _ ↦ integrable_finsetSum _ fun n₂ _ ↦ hint n₁ n₂]
  have hrow (n₁ : Fin N) :
      ∫ θ : Fin N → ℝ, (∑ n₂ : Fin N, (star (u n₁) * v n₂) *
        (star (Complex.exp (Complex.I * (θ n₁ : ℂ))) *
          Complex.exp (Complex.I * (θ n₂ : ℂ)))) ∂(randomPhaseMeasure N) =
      star (hbark n₁) * hbari n₁ := by
    rw [integral_finsetSum _ fun n₂ _ ↦ hint n₁ n₂]
    simp only [integral_const_mul, integral_exp_pair_randomPhaseMeasure, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, u, v, star_mul, star_star]
    have hnorm : aNt n₁ * star (aNt n₁) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', haNt n₁]; norm_num
    calc (star (hbark n₁) * aNt n₁) * (star (aNt n₁) * hbari n₁)
        = (aNt n₁ * star (aNt n₁)) * (star (hbark n₁) * hbari n₁) := by ring
      _ = star (hbark n₁) * hbari n₁ := by rw [hnorm, one_mul]
  simp_rw [hrow, hermInner_apply]

private lemma integral_re_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) :
    (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

/-- Exact expectation $\mathbb{E}_{\theta}[|f_k(\mathbf{\Phi}(\theta))|^2] = N$ under
`randomPhaseMeasure N` when $|a_{N,t}(n)| = 1$ and $\lVert \bar{\mathbf{h}}_k \rVert^2 = N$. -/
theorem integral_losBeamGain_sq_randomPhaseMeasure {aNt hbark : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : vecNormSq hbark = (N : ℝ)) :
    ∫ θ : Fin N → ℝ, ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2
        ∂(randomPhaseMeasure N) = (N : ℝ) := by
  have hre : (fun θ : Fin N → ℝ ↦ ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2) =
      fun θ ↦ (star (losBeamGain aNt hbark (risConfigMatrix θ)) *
        losBeamGain aNt hbark (risConfigMatrix θ)).re := by
    ext θ; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint := ((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).star.mul
    (hasAllLp_losBeamGain_risConfigMatrix aNt hbark)).integrable
  rw [hre, integral_re_eq hint,
    integral_star_losBeamGain_mul_randomPhaseMeasure haNt hbark hbark,
    hermInner_self_eq_vecNormSq, hhbark, Complex.ofReal_re]

/-- Exact expectation $\mathbb{E}_{\theta}[\mathrm{Re}\{f_k^H(\mathbf{\Phi}(\theta))
f_i(\mathbf{\Phi}(\theta)) \bar{\mathbf{h}}_i^H \bar{\mathbf{h}}_k\}] =
|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2$ under `randomPhaseMeasure N`. -/
theorem integral_re_losBeamGain_cross_randomPhaseMeasure {aNt : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hbark hbari : Fin N → ℂ) :
    ∫ θ : Fin N → ℝ,
        (star (losBeamGain aNt hbark (risConfigMatrix θ)) *
          losBeamGain aNt hbari (risConfigMatrix θ) *
          star (hermInner hbark hbari)).re ∂(randomPhaseMeasure N) =
      ‖hermInner hbark hbari‖ ^ 2 := by
  have hint := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).star.mul
    (hasAllLp_losBeamGain_risConfigMatrix aNt hbari)).mul
    (hasAllLp_const (star (hermInner hbark hbari)))).integrable
  rw [integral_re_eq hint, integral_mul_const,
    integral_star_losBeamGain_mul_randomPhaseMeasure haNt hbark hbari,
    mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma exp_quad_eq_exp_sum (n₁ n₂ n₃ n₄ : Fin N) (θ : Fin N → ℝ) :
    (star (Complex.exp (Complex.I * (θ n₁ : ℂ))) * Complex.exp (Complex.I * (θ n₂ : ℂ))) *
      (star (Complex.exp (Complex.I * (θ n₃ : ℂ))) * Complex.exp (Complex.I * (θ n₄ : ℂ))) =
      Complex.exp (∑ n : Fin N, Complex.I *
        (((if n = n₂ then 1 else 0) + (if n = n₄ then 1 else 0) -
          (if n = n₁ then 1 else 0) - (if n = n₃ then 1 else 0) : ℤ) : ℂ) * (θ n : ℂ)) := by
  rw [star_exp_I_mul_ofReal, star_exp_I_mul_ofReal, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma quad_weight_eq_zero_iff (n₁ n₂ n₃ n₄ : Fin N) :
    (fun n : Fin N ↦ (if n = n₂ then (1 : ℤ) else 0) + (if n = n₄ then 1 else 0) -
        (if n = n₁ then 1 else 0) - (if n = n₃ then 1 else 0)) = 0 ↔
      if n₁ = n₂ then n₃ = n₄ else (n₁ = n₄ ∧ n₂ = n₃) := by
  by_cases h12 : n₁ = n₂
  · subst h12
    simp only [↓reduceIte]
    constructor
    · intro h; have h4 := congrFun h n₄; by_contra h34; simp [Ne.symm h34] at h4
    · intro h34; subst h34; ext n; simp
  · simp only [h12, ↓reduceIte]
    constructor
    · intro h
      have h1 := congrFun h n₁
      have h2 := congrFun h n₂
      have h14 : n₁ = n₄ := by
        by_contra hne
        have : (if n₁ = n₂ then (1 : ℤ) else 0) + (if n₁ = n₄ then 1 else 0) -
            (if n₁ = n₁ then 1 else 0) - (if n₁ = n₃ then 1 else 0) ≤ -1 := by
          simp only [h12, hne, ↓reduceIte]; split_ifs <;> omega
        rw [h1] at this; norm_num at this
      have h23 : n₂ = n₃ := by
        by_contra hne
        have : (if n₂ = n₂ then (1 : ℤ) else 0) + (if n₂ = n₄ then 1 else 0) -
            (if n₂ = n₁ then 1 else 0) - (if n₂ = n₃ then 1 else 0) ≥ 1 := by
          simp only [Ne.symm h12, hne, ↓reduceIte]; split_ifs <;> omega
        rw [h2] at this; norm_num at this
      exact ⟨h14, h23⟩
    · rintro ⟨rfl, rfl⟩; ext n; simp

private lemma integral_exp_quad_randomPhaseMeasure (n₁ n₂ n₃ n₄ : Fin N) :
    ∫ θ : Fin N → ℝ,
        (star (Complex.exp (Complex.I * (θ n₁ : ℂ))) * Complex.exp (Complex.I * (θ n₂ : ℂ))) *
          (star (Complex.exp (Complex.I * (θ n₃ : ℂ))) * Complex.exp (Complex.I * (θ n₄ : ℂ)))
        ∂(randomPhaseMeasure N) =
      if n₁ = n₂ then (if n₃ = n₄ then 1 else 0)
      else (if n₁ = n₄ ∧ n₂ = n₃ then 1 else 0) := by
  simp_rw [exp_quad_eq_exp_sum]
  rw [integral_exp_sum_int_mul_I_randomPhaseMeasure]
  have hiff := quad_weight_eq_zero_iff n₁ n₂ n₃ n₄
  split_ifs with hm h12 h34 h14 <;>
    first | rfl | (exfalso; rw [hiff] at hm; simp_all)

/-- Exact fourth-order product expectation $\mathbb{E}_{\theta}[|f_k(\mathbf{\Phi}(\theta))|^2
|f_i(\mathbf{\Phi}(\theta))|^2] = N^2 + |\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2 - N$
under `randomPhaseMeasure N` when $|a_{N,t}(n)| = |\bar{h}_k(n)| = |\bar{h}_i(n)| = 1$. -/
theorem integral_losBeamGain_sq_mul_sq_randomPhaseMeasure {aNt hbark hbari : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : ∀ n, ‖hbark n‖ = 1) (hhbari : ∀ n, ‖hbari n‖ = 1) :
    ∫ θ : Fin N → ℝ,
        ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
          ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2 ∂(randomPhaseMeasure N) =
      (N : ℝ) ^ 2 + ‖hermInner hbark hbari‖ ^ 2 - (N : ℝ) := by
  let u (n : Fin N) : ℂ := star (aNt n) * hbark n
  let v (n : Fin N) : ℂ := star (aNt n) * hbari n
  have hu (n : Fin N) : star (u n) * u n = 1 := by
    have hnu : ‖u n‖ = 1 := by
      dsimp only [u]; rw [norm_mul, norm_star, haNt n, hhbark n, mul_one]
    rw [Complex.star_def, Complex.conj_mul', hnu]; norm_num
  have hv (n : Fin N) : star (v n) * v n = 1 := by
    have hnv : ‖v n‖ = 1 := by
      dsimp only [v]; rw [norm_mul, norm_star, haNt n, hhbari n, mul_one]
    rw [Complex.star_def, Complex.conj_mul', hnv]; norm_num
  have huv_entry (n : Fin N) : star (u n) * v n = star (hbark n) * hbari n := by
    dsimp only [u, v]; rw [star_mul, star_star]
    have ha : aNt n * star (aNt n) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', haNt n]; norm_num
    calc (star (hbark n) * aNt n) * (star (aNt n) * hbari n)
        = (aNt n * star (aNt n)) * (star (hbark n) * hbari n) := by ring
      _ = star (hbark n) * hbari n := by rw [ha, one_mul]
  have hvu_entry (n : Fin N) : u n * star (v n) = hbark n * star (hbari n) := by
    simpa only [star_mul, star_star, mul_comm] using congrArg star (huv_entry n)
  let q (n₁ n₂ n₃ n₄ : Fin N) (θ : Fin N → ℝ) : ℂ :=
    (star (u n₁) * u n₂ * star (v n₃) * v n₄) *
      ((star (Complex.exp (Complex.I * (θ n₁ : ℂ))) * Complex.exp (Complex.I * (θ n₂ : ℂ))) *
        (star (Complex.exp (Complex.I * (θ n₃ : ℂ))) * Complex.exp (Complex.I * (θ n₄ : ℂ))))
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hrew (θ : Fin N → ℝ) :
      ((‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
        ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ := by
    have hfk : losBeamGain aNt hbark (risConfigMatrix θ) =
        ∑ n : Fin N, u n * Complex.exp (Complex.I * (θ n : ℂ)) :=
      losBeamGain_risConfigMatrix_expand aNt hbark θ
    have hfi : losBeamGain aNt hbari (risConfigMatrix θ) =
        ∑ n : Fin N, v n * Complex.exp (Complex.I * (θ n : ℂ)) :=
      losBeamGain_risConfigMatrix_expand aNt hbari θ
    rw [Complex.ofReal_mul, hnorm_sq, hnorm_sq, hfk, hfi]
    simp only [star_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₄ _ ↦ ?_
    dsimp only [q]; simp only [star_mul]; ring
  have hint (n₁ n₂ n₃ n₄ : Fin N) : Integrable (q n₁ n₂ n₃ n₄) (randomPhaseMeasure N) := by
    dsimp only [q]; simp_rw [exp_quad_eq_exp_sum]
    exact (integrable_exp_sum_int_mul_I_randomPhaseMeasure _).const_mul _
  have hre : (fun θ : Fin N → ℝ ↦
      ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
        ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2) =
      fun θ ↦ (∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ).re := by
    ext θ; rw [← hrew θ, Complex.ofReal_re]
  have hintSum : Integrable (fun θ : Fin N → ℝ ↦
      ∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ)
      (randomPhaseMeasure N) :=
    integrable_finsetSum _ fun n₁ _ ↦ integrable_finsetSum _ fun n₂ _ ↦
      integrable_finsetSum _ fun n₃ _ ↦ integrable_finsetSum _ fun n₄ _ ↦ hint n₁ n₂ n₃ n₄
  rw [hre, integral_re_eq hintSum]
  have hval : ∫ θ : Fin N → ℝ,
      (∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ)
      ∂(randomPhaseMeasure N) =
      (((N : ℝ) ^ 2 + ‖hermInner hbark hbari‖ ^ 2 - (N : ℝ) : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun n₁ _ ↦ integrable_finsetSum _ fun n₂ _ ↦
      integrable_finsetSum _ fun n₃ _ ↦ integrable_finsetSum _ fun n₄ _ ↦ hint n₁ n₂ n₃ n₄]
    have hrow (n₁ : Fin N) :
        ∫ θ : Fin N → ℝ, (∑ n₂ : Fin N, ∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ)
          ∂(randomPhaseMeasure N) =
        (N : ℂ) + (star (hbark n₁) * hbari n₁) * star (hermInner hbark hbari) - 1 := by
      rw [integral_finsetSum _ fun n₂ _ ↦ integrable_finsetSum _ fun n₃ _ ↦
        integrable_finsetSum _ fun n₄ _ ↦ hint n₁ n₂ n₃ n₄]
      have hcol (n₂ : Fin N) :
          ∫ θ : Fin N → ℝ, (∑ n₃ : Fin N, ∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ)
            ∂(randomPhaseMeasure N) =
          if n₁ = n₂ then (N : ℂ)
          else (star (hbark n₁) * hbari n₁) * (hbark n₂ * star (hbari n₂)) := by
        rw [integral_finsetSum _ fun n₃ _ ↦ integrable_finsetSum _ fun n₄ _ ↦ hint n₁ n₂ n₃ n₄]
        by_cases h12 : n₁ = n₂
        · subst h12
          simp only [↓reduceIte]
          have h3 (n₃ : Fin N) : ∫ θ : Fin N → ℝ, (∑ n₄ : Fin N, q n₁ n₁ n₃ n₄ θ)
              ∂(randomPhaseMeasure N) = 1 := by
            rw [integral_finsetSum _ fun n₄ _ ↦ hint n₁ n₁ n₃ n₄]
            simp only [q, integral_const_mul, integral_exp_quad_randomPhaseMeasure, ↓reduceIte,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              hu n₁, one_mul, hv n₃]
          simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        · simp only [h12, ↓reduceIte]
          have h3 (n₃ : Fin N) : ∫ θ : Fin N → ℝ, (∑ n₄ : Fin N, q n₁ n₂ n₃ n₄ θ)
              ∂(randomPhaseMeasure N) =
              if n₂ = n₃ then (star (hbark n₁) * hbari n₁) * (hbark n₂ * star (hbari n₂))
              else 0 := by
            rw [integral_finsetSum _ fun n₄ _ ↦ hint n₁ n₂ n₃ n₄]
            simp only [q, integral_const_mul, integral_exp_quad_randomPhaseMeasure, h12, ↓reduceIte]
            by_cases h23 : n₂ = n₃
            · subst h23
              simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
              calc star (u n₁) * u n₂ * star (v n₂) * v n₁
                  = (star (u n₁) * v n₁) * (u n₂ * star (v n₂)) := by ring
                _ = (star (hbark n₁) * hbari n₁) * (hbark n₂ * star (hbari n₂)) := by
                  rw [huv_entry, hvu_entry]
            · simp [h23]
          simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hcol]
      have hsplit (n₂ : Fin N) :
          (if n₁ = n₂ then (N : ℂ)
            else (star (hbark n₁) * hbari n₁) * (hbark n₂ * star (hbari n₂))) =
          (if n₁ = n₂ then (N : ℂ) - 1 else 0) +
            (star (hbark n₁) * hbari n₁) * (hbark n₂ * star (hbari n₂)) := by
        by_cases h12 : n₁ = n₂
        · subst h12
          simp only [↓reduceIte]
          have h1 : (star (hbark n₁) * hbari n₁) * (hbark n₁ * star (hbari n₁)) = 1 := by
            calc (star (hbark n₁) * hbari n₁) * (hbark n₁ * star (hbari n₁))
                = (star (hbark n₁) * hbark n₁) * (star (hbari n₁) * hbari n₁) := by ring
              _ = 1 := by
                rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul', hhbark n₁, hhbari n₁]
                norm_num
          rw [h1]; ring
        · simp [h12]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      have hconj : (∑ x : Fin N, hbark x * star (hbari x)) = star (hermInner hbark hbari) := by
        simp [hermInner_apply, star_sum, mul_comm]
      rw [hconj]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← hermInner_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm : hermInner hbark hbari * star (hermInner hbark hbari) =
        ((‖hermInner hbark hbari‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hnorm_sq]
    rw [hnorm]; push_cast; ring
  rw [hval, Complex.ofReal_re]

/-- Exact fourth moment $\mathbb{E}_{\theta}[|f_k(\mathbf{\Phi}(\theta))|^4] = 2 N^2 - N$
under `randomPhaseMeasure N` when $|a_{N,t}(n)| = |\bar{h}_k(n)| = 1$ for all $n$. -/
theorem integral_losBeamGain_four_randomPhaseMeasure {aNt hbark : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : ∀ n, ‖hbark n‖ = 1) :
    ∫ θ : Fin N → ℝ, ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 4
        ∂(randomPhaseMeasure N) = 2 * (N : ℝ) ^ 2 - (N : ℝ) := by
  have hpow : (fun θ : Fin N → ℝ ↦ ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 4) =
      fun θ ↦ ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
        ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 := by ext θ; ring
  have hnorm : vecNormSq hbark = (N : ℝ) := by simp [vecNormSq_apply, hhbark]
  rw [hpow, integral_losBeamGain_sq_mul_sq_randomPhaseMeasure haNt hhbark hhbark,
    hermInner_self_eq_vecNormSq, hnorm, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  ring

end RandomPhaseBeamMoments

/-! ### 3. Random-Phase Expectations of Closed-Form Moment Terms -/

section RandomPhaseTermExpectations

variable {M N K : ℕ}

/-- Random-phase averaged desired-signal moment $\mathbb{E}_{\theta}[E_k^{(\mathrm{signal})}]$
in the proof of Section III, Corollary 4 (line 255). -/
def avgSignalTerm (M N : ℕ) (ck δ εk γk : ℝ) : ℝ :=
  (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * (2 * (N : ℝ) ^ 2 - (N : ℝ)) +
    2 * ck * (M : ℝ) * δ * εk * (N : ℝ) *
      (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
        2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
    ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
      (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
    ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 * (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
    ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) * (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
    γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ))

theorem avgSignalTerm_def (M N : ℕ) (ck δ εk γk : ℝ) :
    avgSignalTerm M N ck δ εk γk =
      (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * (2 * (N : ℝ) ^ 2 - (N : ℝ)) +
        2 * ck * (M : ℝ) * δ * εk * (N : ℝ) *
          (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
        ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 * (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
          (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
        γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ)) := by rfl

/-- Random-phase averaged multi-user interference moment $\mathbb{E}_{\theta}[I_{ki}]$
in the proof of Section III, Corollary 4 (line 255). -/
def avgInterferenceTerm (M N : ℕ) (ck ci δ εk εi γk γi : ℝ) (hbarkInnerHbari : ℂ) : ℝ :=
  (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ((N : ℝ) ^ 2 + ‖hbarkInnerHbari‖ ^ 2 - (N : ℝ)) +
    (M : ℝ) * ck * δ * εk * (N : ℝ) *
      (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
    (M : ℝ) * ci * δ * εi * (N : ℝ) *
      (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
    (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
      ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
    (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
    (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
    2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
    (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk)

theorem avgInterferenceTerm_def (M N : ℕ) (ck ci δ εk εi γk γi : ℝ)
    (hbarkInnerHbari : ℂ) :
    avgInterferenceTerm M N ck ci δ εk εi γk γi hbarkInnerHbari =
      (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ((N : ℝ) ^ 2 + ‖hbarkInnerHbari‖ ^ 2 - (N : ℝ)) +
        (M : ℝ) * ck * δ * εk * (N : ℝ) *
          (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
        (M : ℝ) * ci * δ * εi * (N : ℝ) *
          (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
        (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
          ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
        (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
        (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
        2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
        (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) +
          ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk) := by rfl

/-- Random-phase averaged noise moment $\mathbb{E}_{\theta}[E_k^{(\mathrm{noise})}]$
in the proof of Section III, Corollary 4 (line 255). -/
def avgNoiseTerm (M N : ℕ) (ck δ εk γk : ℝ) : ℝ :=
  (M : ℝ) * (ck * δ * εk * (N : ℝ) + ck * (δ + εk + 1) * (N : ℝ) + γk)

theorem avgNoiseTerm_def (M N : ℕ) (ck δ εk γk : ℝ) :
    avgNoiseTerm M N ck δ εk γk =
      (M : ℝ) * (ck * δ * εk * (N : ℝ) + ck * (δ + εk + 1) * (N : ℝ) + γk) := by rfl

private lemma integral_linear_comb_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (c₁ c₂ c₀ : ℝ) :
    (∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₀) ∂μ) =
      c₁ * (∫ ω, f₁ ω ∂μ) + c₂ * (∫ ω, f₂ ω ∂μ) + c₀ := by
  have h12 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω) μ :=
    (hf₁.const_mul c₁).add (hf₂.const_mul c₂)
  rw [integral_add h12 (integrable_const c₀),
    integral_add (hf₁.const_mul c₁) (hf₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma integral_linear_comb_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hf₃ : Integrable f₃ μ) (hf₄ : Integrable f₄ μ) (c₁ c₂ c₃ c₄ c₀ : ℝ) :
    (∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₀) ∂μ) =
      c₁ * (∫ ω, f₁ ω ∂μ) + c₂ * (∫ ω, f₂ ω ∂μ) +
        c₃ * (∫ ω, f₃ ω ∂μ) + c₄ * (∫ ω, f₄ ω ∂μ) + c₀ := by
  have h12 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω) μ :=
    (hf₁.const_mul c₁).add (hf₂.const_mul c₂)
  have h123 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) μ :=
    h12.add (hf₃.const_mul c₃)
  have h1234 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω) μ :=
    h123.add (hf₄.const_mul c₄)
  rw [integral_add h1234 (integrable_const c₀), integral_add h123 (hf₄.const_mul c₄),
    integral_add h12 (hf₃.const_mul c₃), integral_add (hf₁.const_mul c₁) (hf₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- Exact expectation of `signalTerm` under `randomPhaseMeasure N`. -/
theorem integral_signalTerm_randomPhaseMeasure (M : ℕ) (ck δ εk γk : ℝ)
    {aNt hbark : Fin N → ℂ} (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : ∀ n, ‖hbark n‖ = 1) :
    ∫ θ : Fin N → ℝ,
        signalTerm M N ck δ εk γk (losBeamGain aNt hbark (risConfigMatrix θ))
        ∂(randomPhaseMeasure N) =
      avgSignalTerm M N ck δ εk γk := by
  have hnorm : vecNormSq hbark = (N : ℝ) := by simp [vecNormSq_apply, hhbark]
  have h2 := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).norm).pow 2).integrable
  have h4 := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).norm).pow 4).integrable
  simp only [signalTerm_def, avgSignalTerm_def]
  have hrew (θ : Fin N → ℝ) :
      (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 4 +
        2 * ck * (M : ℝ) * δ * εk * ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
          (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
        ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 * (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
          (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
        γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ)) =
      ((M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2) * ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 4 +
        (2 * ck * (M : ℝ) * δ * εk *
          (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1))) *
          ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 +
        (ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 * (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
          (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
        γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ))) := by ring
  simp_rw [hrew]
  rw [integral_linear_comb_two h4 h2,
    integral_losBeamGain_four_randomPhaseMeasure haNt hhbark,
    integral_losBeamGain_sq_randomPhaseMeasure haNt hnorm]
  ring

/-- Exact expectation of `noiseTerm` under `randomPhaseMeasure N`. -/
theorem integral_noiseTerm_randomPhaseMeasure (M : ℕ) (ck δ εk γk : ℝ)
    {aNt hbark : Fin N → ℂ} (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : ∀ n, ‖hbark n‖ = 1) :
    ∫ θ : Fin N → ℝ,
        noiseTerm M N ck δ εk γk (losBeamGain aNt hbark (risConfigMatrix θ))
        ∂(randomPhaseMeasure N) =
      avgNoiseTerm M N ck δ εk γk := by
  have hnorm : vecNormSq hbark = (N : ℝ) := by simp [vecNormSq_apply, hhbark]
  have h2 := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).norm).pow 2).integrable
  simp only [noiseTerm_def, avgNoiseTerm_def, add_assoc]
  rw [integral_const_mul, integral_add (h2.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_losBeamGain_sq_randomPhaseMeasure haNt hnorm]

/-- Exact expectation of `interferenceTerm` under `randomPhaseMeasure N`. -/
theorem integral_interferenceTerm_randomPhaseMeasure (M : ℕ) (ck ci δ εk εi γk γi : ℝ)
    {aNt hbark hbari : Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbark : ∀ n, ‖hbark n‖ = 1) (hhbari : ∀ n, ‖hbari n‖ = 1) :
    ∫ θ : Fin N → ℝ,
        interferenceTerm M N ck ci δ εk εi γk γi
          (losBeamGain aNt hbark (risConfigMatrix θ))
          (losBeamGain aNt hbari (risConfigMatrix θ))
          (hermInner hbark hbari)
        ∂(randomPhaseMeasure N) =
      avgInterferenceTerm M N ck ci δ εk εi γk γi (hermInner hbark hbari) := by
  have hnormk : vecNormSq hbark = (N : ℝ) := by simp [vecNormSq_apply, hhbark]
  have hnormi : vecNormSq hbari = (N : ℝ) := by simp [vecNormSq_apply, hhbari]
  have h2k := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).norm).pow 2).integrable
  have h2i := (((hasAllLp_losBeamGain_risConfigMatrix aNt hbari).norm).pow 2).integrable
  have h2ki := ((((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).norm).pow 2).mul
    (((hasAllLp_losBeamGain_risConfigMatrix aNt hbari).norm).pow 2)).integrable
  have hre := ((((hasAllLp_losBeamGain_risConfigMatrix aNt hbark).star.mul
    (hasAllLp_losBeamGain_risConfigMatrix aNt hbari)).mul
    (hasAllLp_const (star (hermInner hbark hbari)))).re).integrable
  simp only [interferenceTerm_def, avgInterferenceTerm_def]
  let C₁ := (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi
  let C₂ := (M : ℝ) * ck * δ * εk *
    (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi)
  let C₃ := (M : ℝ) * ci * δ * εi *
    (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk)
  let C₄ := 2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi
  let C₀ := (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
      ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
    (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
    (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hermInner hbark hbari‖ ^ 2 +
    (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk)
  have hrew (θ : Fin N → ℝ) :
      (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi *
          ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
          ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2 +
        (M : ℝ) * ck * δ * εk * ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
          (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
        (M : ℝ) * ci * δ * εi * ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2 *
          (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
        (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
          ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
        (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
        (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hermInner hbark hbari‖ ^ 2 +
        2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi *
          (star (losBeamGain aNt hbark (risConfigMatrix θ)) *
            losBeamGain aNt hbari (risConfigMatrix θ) *
            star (hermInner hbark hbari)).re +
        (M : ℝ) *
          (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk) =
      C₁ * (‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 *
          ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2) +
        C₂ * ‖losBeamGain aNt hbark (risConfigMatrix θ)‖ ^ 2 +
        C₃ * ‖losBeamGain aNt hbari (risConfigMatrix θ)‖ ^ 2 +
        C₄ * (star (losBeamGain aNt hbark (risConfigMatrix θ)) *
          losBeamGain aNt hbari (risConfigMatrix θ) *
          star (hermInner hbark hbari)).re + C₀ := by
    dsimp only [C₁, C₂, C₃, C₄, C₀]; ring
  simp_rw [hrew]
  rw [integral_linear_comb_four h2ki h2k h2i hre,
    integral_losBeamGain_sq_mul_sq_randomPhaseMeasure haNt hhbark hhbari,
    integral_losBeamGain_sq_randomPhaseMeasure haNt hnormk,
    integral_losBeamGain_sq_randomPhaseMeasure haNt hnormi,
    integral_re_losBeamGain_cross_randomPhaseMeasure haNt hbark hbari]
  dsimp only [C₁, C₂, C₃, C₄, C₀]; ring

end RandomPhaseTermExpectations

end Papers.arxiv_2012_07030
