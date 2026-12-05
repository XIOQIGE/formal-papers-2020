module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2004_07598.Defs

import Mathlib.Probability.Moments.SubGaussian

/-!
# Independent Bernoulli Sampling and Fourier Concentration on `ZMod N`

This module formalizes the independent Bernoulli sampling and Fourier concentration arguments in
W. T. Gowers, *A uniform set with fewer than expected arithmetic progressions of length 4*
(`arXiv:2004.07598v2`):

1. **Product Bernoulli sampling model on `ZMod N`**:
   for a marginal probability profile `p : ZMod N → unitInterval`, `sampledSet` extracts the
   random subset $\{x \in \mathbb{Z}_N \mid \omega(x) = \mathrm{true}\}$ from a Boolean outcome
   $\omega : \mathbb{Z}_N \to \mathrm{Bool}$, and `bernoulliProdMeasure p` is the product
   probability measure
   $\bigotimes_{x \in \mathbb{Z}_N} \mathrm{Ber}(\mathrm{true}, \mathrm{false}, p(x))$.
2. **Hoeffding concentration for cyclic Fourier coefficients**:
   splitting $\widehat{A}(r) - \widehat{P}(r)$ into real and imaginary parts and applying the
   two-sided Hoeffding inequality to each part yields the tail bound
   $\mathbb{P}(\|\widehat{A}(r) - \widehat{P}(r)\| \ge t N^{-1/2}) \le 4 e^{-t^2}$
   (`measureReal_norm_setDftCoeff_sub_ge_le`) and a union bound over all $r \in \mathbb{Z}_N$
   (`measureReal_exists_norm_setDftCoeff_sub_gt_le`).
3. **Expected 4-AP density and Markov existence theorem**:
   for every step $d \in \mathbb{Z}_N$ with $2d \neq 0$ and $3d \neq 0$, the four points
   $x, x + d, x + 2d, x + 3d$ are pairwise distinct, so the expected product of indicators equals
   $p(x)p(x+d)p(x+2d)p(x+3d)$. Accounting for the at most $4$ torsion steps ($2d = 0$ or $3d = 0$)
   gives $\mathbb{E}[\mathrm{expectAP4Set}(A)] \le \mathrm{expectAP4}(p) + 4/N$
   (`integral_expectAP4Set_le`, sharpened to $+ 1/N$ when $\gcd(N, 6) = 1$). Combining this
   expectation bound with Markov's inequality and the Fourier union bound yields a deterministic
   subset $A \subseteq \mathbb{Z}_N$ simultaneously close to $P$ in Fourier norm and having small
   4-AP density (`exists_sampledSet_fourier_close_and_expectAP4_le`).

## Main declarations

* `sampledSet`, `bernoulliProdMeasure`: independent Bernoulli random subset model on `ZMod N`.
* `measureReal_norm_setDftCoeff_sub_ge_le`, `measureReal_exists_norm_setDftCoeff_sub_gt_le`:
  per-frequency and uniform Hoeffding concentration bounds for
  `setDftCoeff (sampledSet ω) r - dftCoeff p r`.
* `integral_expectAP4Set_le`, `integral_expectAP4Set_le_of_coprime_six`: upper bounds
  on the expected 4-AP density of a Bernoulli-sampled subset of `ZMod N`.
* `exists_sampledSet_fourier_close_and_expectAP4_le`: existence of a subset
  `A : Finset (ZMod N)` simultaneously satisfying the uniform Fourier deviation bound and the 4-AP
  upper bound.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, lines 469–475 (independent Bernoulli sampling of $A \subseteq \mathbb{Z}_N$):
    `sampledSet`, `bernoulliProdMeasure`.
  - Section 2, lines 476–489 (tail bound on $|\widehat{A}(r) - \widehat{P}(r)|$ and union bound
    over $r \in \mathbb{Z}_N$): `measureReal_norm_setDftCoeff_sub_ge_le`,
    `measureReal_exists_norm_setDftCoeff_sub_gt_le`.
  - Section 2, lines 491–502 (expectation of 4-AP density and Markov's inequality):
    `integral_expectAP4Set_le`, `integral_expectAP4Set_le_of_coprime_six`,
    `exists_sampledSet_fourier_close_and_expectAP4_le`.
-/

public section

open scoped BigOperators Finset unitInterval ZMod

namespace Papers.arxiv_2004_07598

open ZMod MeasureTheory ProbabilityTheory

/-! ### Product Bernoulli Sampling Model on `ZMod N` -/

section SamplingModel

/-- Subset of `ZMod N` determined by a Boolean sample `ω : ZMod N → Bool`. -/
def sampledSet {N : ℕ} [NeZero N] (ω : ZMod N → Bool) : Finset (ZMod N) :=
  Finset.univ.filter fun x ↦ ω x = true

/-- Definitional formula for `sampledSet`. -/
theorem sampledSet_def {N : ℕ} [NeZero N] (ω : ZMod N → Bool) :
    sampledSet ω = Finset.univ.filter (fun x ↦ ω x = true) := by
  rfl

/-- Membership characterization for `sampledSet`. -/
@[simp, grind =]
theorem mem_sampledSet_iff {N : ℕ} [NeZero N] {ω : ZMod N → Bool} {x : ZMod N} :
    x ∈ sampledSet ω ↔ ω x = true := by
  simp [sampledSet_def]

/-- Pointwise indicator formula for `sampledSet`. -/
theorem indicator_sampledSet_eq {N : ℕ} [NeZero N] (ω : ZMod N → Bool) (x : ZMod N) :
    ((sampledSet ω : Set (ZMod N)).indicator (1 : ZMod N → ℝ) x) = if ω x then 1 else 0 := by
  by_cases hx : ω x = true
  · have hmem : x ∈ (sampledSet ω : Set (ZMod N)) := Finset.mem_coe.mpr (mem_sampledSet_iff.mpr hx)
    simp [hmem, hx]
  · have hnot : x ∉ (sampledSet ω : Set (ZMod N)) :=
      fun h ↦ hx (mem_sampledSet_iff.mp (Finset.mem_coe.mp h))
    simp [hnot, hx]

/-- Independent Bernoulli product probability measure on `ZMod N → Bool` with marginal success
probabilities `p : ZMod N → unitInterval`. -/
noncomputable def bernoulliProdMeasure {N : ℕ} [NeZero N] (p : ZMod N → unitInterval) :
    Measure (ZMod N → Bool) :=
  Measure.pi fun x : ZMod N ↦ bernoulliMeasure true false (p x)

/-- Definitional formula for `bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_def {N : ℕ} [NeZero N] (p : ZMod N → unitInterval) :
    bernoulliProdMeasure p = Measure.pi fun x : ZMod N ↦ bernoulliMeasure true false (p x) := by
  rfl

/-- `bernoulliProdMeasure p` is a probability measure on `ZMod N → Bool`. -/
instance isProbabilityMeasure_bernoulliProdMeasure {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) :
    IsProbabilityMeasure (bernoulliProdMeasure p) := by
  rw [bernoulliProdMeasure_def]
  infer_instance

end SamplingModel

/-! ### Hoeffding Concentration for Cyclic Fourier Coefficients -/

section FourierConcentration

private lemma bernoulli_coord_centered_integral {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) (u : ZMod N → ℝ) (x : ZMod N) :
    ∫ ω : ZMod N → Bool, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * u x ∂
      bernoulliProdMeasure p = 0 := by
  let f : Bool → ℝ := fun b ↦ ((if b then (1 : ℝ) else 0) - (p x : ℝ)) * u x
  have hmeas : AEStronglyMeasurable f (bernoulliMeasure true false (p x)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [bernoulliProdMeasure_def]
  change ∫ ω : ZMod N → Bool, f (ω x) ∂
      (Measure.pi fun k : ZMod N ↦ bernoulliMeasure true false (p k)) = 0
  rw [MeasureTheory.integral_comp_eval hmeas, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [f, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

private lemma measureReal_fintype_sum_ge_le_of_mem_Icc {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z P) {a b : ι → ℝ}
    (hmeas : ∀ j : ι, AEMeasurable (Z j) P)
    (hmean : ∀ j : ι, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j : ι, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ j : ι, Z j ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let c : ι → NNReal := fun j ↦ (‖b j - a j‖₊ / 2) ^ 2
  have hsubG : ∀ j ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (Z j) (c j) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas j) (hbdd j) (hmean j)
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep hsubG ht).trans_eq ?_
  have hc : 2 * ((∑ j : ι, c j : NNReal) : ℝ) = (∑ j : ι, (b j - a j) ^ 2) / 2 := by
    have hterm : ∀ j, (c j : ℝ) = (b j - a j) ^ 2 / 4 := fun j ↦ by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, div_pow, sq_abs]
      norm_num
    rw [NNReal.coe_sum]
    simp_rw [hterm, ← Finset.sum_div]
    ring
  congr 1
  rw [hc]
  ring

private lemma measureReal_abs_fintype_sum_ge_le_of_mem_Icc {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z P) {a b : ι → ℝ}
    (hmeas : ∀ j : ι, AEMeasurable (Z j) P)
    (hmean : ∀ j : ι, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j : ι, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j : ι, Z j ω|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_upper := measureReal_fintype_sum_ge_le_of_mem_Icc h_indep hmeas hmean hbdd ht
  have hneg_indep : iIndepFun (fun j ω ↦ -Z j ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hneg_meas : ∀ j : ι, AEMeasurable (fun ω ↦ -Z j ω) P := fun j ↦ (hmeas j).neg
  have hneg_mean : ∀ j : ι, ∫ ω, -Z j ω ∂P = 0 := fun j ↦ by
    rw [integral_neg, hmean j, neg_zero]
  have hneg_bdd : ∀ j : ι, ∀ᵐ ω ∂P, (-Z j ω) ∈ Set.Icc (-b j) (-a j) := fun j ↦ by
    filter_upwards [hbdd j] with ω ⟨ha, hb⟩
    exact ⟨neg_le_neg hb, neg_le_neg ha⟩
  have h_lower := measureReal_fintype_sum_ge_le_of_mem_Icc hneg_indep hneg_meas hneg_mean
    hneg_bdd ht
  have hdenom : ∑ j : ι, (-a j - -b j) ^ 2 = ∑ j : ι, (b j - a j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdenom] at h_lower
  have hsub : {ω | t ≤ |∑ j : ι, Z j ω|} ⊆
      {ω | t ≤ ∑ j : ι, Z j ω} ∪ {ω | t ≤ ∑ j : ι, -Z j ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib] at hω ⊢
    exact le_abs.mp hω
  calc
    P.real {ω | t ≤ |∑ j : ι, Z j ω|}
      ≤ P.real ({ω | t ≤ ∑ j : ι, Z j ω} ∪ {ω | t ≤ ∑ j : ι, -Z j ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ j : ι, Z j ω} + P.real {ω | t ≤ ∑ j : ι, -Z j ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) +
          Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) := add_le_add h_upper h_lower
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) := by ring

private lemma measureReal_abs_sum_bernoulli_ge_le {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) (u : ZMod N → ℝ)
    (hu : ∀ x : ZMod N, |u x| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (bernoulliProdMeasure p).real
        {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * u x|} ≤
      2 * Real.exp (-2 * s ^ 2 / (N : ℝ)) := by
  let Z : ZMod N → (ZMod N → Bool) → ℝ :=
    fun x ω ↦ ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * u x
  let a : ZMod N → ℝ := fun x ↦ min (-(p x : ℝ) * u x) ((1 - (p x : ℝ)) * u x)
  let b : ZMod N → ℝ := fun x ↦ max (-(p x : ℝ) * u x) ((1 - (p x : ℝ)) * u x)
  have hindep : iIndepFun Z (bernoulliProdMeasure p) := by
    rw [bernoulliProdMeasure_def]
    exact iIndepFun_pi
      (X := fun x (c : Bool) ↦ ((if c then (1 : ℝ) else 0) - (p x : ℝ)) * u x)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmeas : ∀ x : ZMod N, AEMeasurable (Z x) (bernoulliProdMeasure p) := fun x ↦ by
    have hZ_eq : Z x =
        (fun c : Bool ↦ ((if c then (1 : ℝ) else 0) - (p x : ℝ)) * u x) ∘
          (fun ω : ZMod N → Bool ↦ ω x) := rfl
    rw [hZ_eq]
    exact (Measurable.of_discrete.comp (measurable_pi_apply x)).aemeasurable
  have hmean : ∀ x : ZMod N, ∫ ω, Z x ω ∂bernoulliProdMeasure p = 0 :=
    fun x ↦ bernoulli_coord_centered_integral p u x
  have hbdd : ∀ x : ZMod N, ∀ᵐ ω ∂bernoulliProdMeasure p, Z x ω ∈ Set.Icc (a x) (b x) := fun x ↦ by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    cases hωx : ω x
    · simp only [Z, a, b, hωx, Bool.false_eq_true, ↓reduceIte, zero_sub, Set.mem_Icc]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · simp only [Z, a, b, hωx, ↓reduceIte, Set.mem_Icc]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hsq : ∀ x : ZMod N, (b x - a x) ^ 2 = (u x) ^ 2 := fun x ↦ by
    dsimp only [a, b]
    rcases le_total (-(p x : ℝ) * u x) ((1 - (p x : ℝ)) * u x) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; ring
    · rw [max_eq_left hle, min_eq_right hle]; ring
  have hdenom_le : ∑ x : ZMod N, (b x - a x) ^ 2 ≤ (N : ℝ) := by
    calc
      ∑ x : ZMod N, (b x - a x) ^ 2 = ∑ x : ZMod N, (u x) ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ hsq x
      _ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [sq_le_one_iff_abs_le_one]
        exact hu x
      _ = (N : ℝ) := by simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hsum0 : ∑ x : ZMod N, (b x - a x) ^ 2 = 0
  · by_cases hs0 : s = 0
    · rw [hs0]
      calc
        (bernoulliProdMeasure p).real
            {ω | (0 : ℝ) ≤ |∑ x : ZMod N, Z x ω|}
          ≤ (bernoulliProdMeasure p).real (Set.univ : Set (ZMod N → Bool)) :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
        _ ≤ 2 * Real.exp (-2 * 0 ^ 2 / (N : ℝ)) := by norm_num
    · have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hu_zero : ∀ x : ZMod N, u x = 0 := by
        intro x
        have hnonneg : ∀ y ∈ (Finset.univ : Finset (ZMod N)), 0 ≤ (b y - a y) ^ 2 :=
          fun y _ ↦ sq_nonneg _
        have hx0 : (b x - a x) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 x (Finset.mem_univ x)
        rw [hsq x] at hx0
        exact sq_eq_zero_iff.mp hx0
      have hempty : {ω | s ≤ |∑ x : ZMod N, Z x ω|} = ∅ := by
        ext ω
        simp [Z, hu_zero, hpos]
      rw [hempty, measureReal_empty]
      positivity
  · have hhoef :=
      measureReal_abs_fintype_sum_ge_le_of_mem_Icc hindep hmeas hmean hbdd hs
    have hsum_pos : 0 < ∑ x : ZMod N, (b x - a x) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ sq_nonneg _) (Ne.symm hsum0)
    refine hhoef.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hinv : (N : ℝ)⁻¹ ≤ (∑ x : ZMod N, (b x - a x) ^ 2)⁻¹ :=
      inv_anti₀ hsum_pos hdenom_le
    have hmul : 2 * s ^ 2 * (N : ℝ)⁻¹ ≤ 2 * s ^ 2 * (∑ x : ZMod N, (b x - a x) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hneg : -(2 * s ^ 2 * (∑ x : ZMod N, (b x - a x) ^ 2)⁻¹) ≤ -(2 * s ^ 2 * (N : ℝ)⁻¹) :=
      neg_le_neg hmul
    simpa only [div_eq_mul_inv, neg_mul] using hneg

private lemma setDftCoeff_sub_re_im {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) (ω : ZMod N → Bool) (r : ZMod N) :
    (setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r).re =
        (N : ℝ)⁻¹ *
          ∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) *
            (stdAddChar (-(r * x))).re ∧
      (setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r).im =
        (N : ℝ)⁻¹ *
          ∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) *
            (stdAddChar (-(r * x))).im := by
  have hdiff :
      setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r =
        ((N : ℂ)⁻¹) *
          ∑ x : ZMod N,
            ((((if ω x then (1 : ℝ) else 0) - (p x : ℝ) : ℝ) : ℂ) * stdAddChar (-(r * x))) := by
    rw [setDftCoeff_eq_dftCoeff_ofReal, dftCoeff_apply, dftCoeff_apply,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ZMod.card,
      ← sub_div, ← Finset.sum_sub_distrib, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [indicator_sampledSet_eq, Complex.ofReal_sub, sub_mul]
  rw [hdiff]
  have hinv_re : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : ((N : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  constructor
  · rw [Complex.mul_re, hinv_re, hinv_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [Complex.mul_im, hinv_re, hinv_im, zero_mul, add_zero, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Per-frequency Hoeffding concentration bound for the cyclic Fourier coefficients of an
independently Bernoulli-sampled subset `sampledSet ω` with marginal probabilities
`p : ZMod N → unitInterval`: for every `r : ZMod N` and `t ≥ 0`,
`μ.real {ω | t * N ^ (-1 / 2) ≤ ‖setDftCoeff (sampledSet ω) r - dftCoeff p r‖}` is at most
`4 * exp (-t ^ 2)`. -/
theorem measureReal_norm_setDftCoeff_sub_ge_le {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) (r : ZMod N) {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliProdMeasure p).real
        {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} ≤
      4 * Real.exp (-(t ^ 2)) := by
  let uRe : ZMod N → ℝ := fun x ↦ (stdAddChar (-(r * x))).re
  let uIm : ZMod N → ℝ := fun x ↦ (stdAddChar (-(r * x))).im
  let s : ℝ := t * Real.sqrt (N : ℝ) / Real.sqrt 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs_nonneg : 0 ≤ s := by positivity
  have huRe : ∀ x : ZMod N, |uRe x| ≤ 1 := fun x ↦ by
    calc
      |uRe x| ≤ ‖stdAddChar (-(r * x))‖ := Complex.abs_re_le_norm _
      _ = 1 := (stdAddChar (N := N)).norm_apply _
  have huIm : ∀ x : ZMod N, |uIm x| ≤ 1 := fun x ↦ by
    calc
      |uIm x| ≤ ‖stdAddChar (-(r * x))‖ := Complex.abs_im_le_norm _
      _ = 1 := (stdAddChar (N := N)).norm_apply _
  have hsub :
      {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} ⊆
        {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uRe x|} ∪
        {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uIm x|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    set z : ℂ := setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r
    have hre_im := setDftCoeff_sub_re_im p ω r
    have hsq_rpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    have hz_sq : t ^ 2 * (N : ℝ)⁻¹ ≤ z.re ^ 2 + z.im ^ 2 := by
      have hnonneg : 0 ≤ t * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hnorm_sq : (t * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ hnonneg hω 2
      rw [mul_pow, hsq_rpow, Complex.sq_norm, Complex.normSq_apply] at hnorm_sq
      linarith
    have hs_sq : s ^ 2 = t ^ 2 * (N : ℝ) / 2 := by
      dsimp only [s]
      rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcases : (t ^ 2 * (N : ℝ)⁻¹) / 2 ≤ z.re ^ 2 ∨ (t ^ 2 * (N : ℝ)⁻¹) / 2 ≤ z.im ^ 2 := by
      by_contra hboth
      push Not at hboth
      linarith
    have hscale : ∀ (S : ℝ), (t ^ 2 * (N : ℝ)⁻¹) / 2 ≤ ((N : ℝ)⁻¹ * S) ^ 2 → s ≤ |S| := by
      intro S hS
      have hS_sq : s ^ 2 ≤ |S| ^ 2 := by
        rw [sq_abs, hs_sq]
        have hN_sq_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
        have hmul := mul_le_mul_of_nonneg_left hS hN_sq_pos.le
        have h1 : (N : ℝ) ^ 2 * ((t ^ 2 * (N : ℝ)⁻¹) / 2) = t ^ 2 * (N : ℝ) / 2 := by
          field_simp
        have h2 : (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * S) ^ 2 = S ^ 2 := by
          field_simp
        linarith
      nlinarith [hs_nonneg, abs_nonneg S]
    rcases hcases with hre | him
    · left
      exact hscale _ (by simpa only [z, uRe, ← hre_im.1] using hre)
    · right
      exact hscale _ (by simpa only [z, uIm, ← hre_im.2] using him)
  have hexp : -2 * s ^ 2 / (N : ℝ) = -(t ^ 2) := by
    dsimp only [s]
    rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hRe := measureReal_abs_sum_bernoulli_ge_le p uRe huRe hs_nonneg
  have hIm := measureReal_abs_sum_bernoulli_ge_le p uIm huIm hs_nonneg
  rw [hexp] at hRe hIm
  calc
    (bernoulliProdMeasure p).real
        {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖}
      ≤ (bernoulliProdMeasure p).real
          ({ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uRe x|} ∪
            {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uIm x|}) :=
        measureReal_mono hsub
    _ ≤ (bernoulliProdMeasure p).real
          {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uRe x|} +
        (bernoulliProdMeasure p).real
          {ω | s ≤ |∑ x : ZMod N, ((if ω x then (1 : ℝ) else 0) - (p x : ℝ)) * uIm x|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(t ^ 2)) + 2 * Real.exp (-(t ^ 2)) := add_le_add hRe hIm
    _ = 4 * Real.exp (-(t ^ 2)) := by ring

/-- Uniform union bound over all frequencies `r : ZMod N`: for every `p : ZMod N → unitInterval`
and `t ≥ 0`,
`μ.real {ω | ∃ r, t * N ^ (-1 / 2) < ‖setDftCoeff (sampledSet ω) r - dftCoeff p r‖}` is at most
`4 * N * exp (-t ^ 2)`. -/
theorem measureReal_exists_norm_setDftCoeff_sub_gt_le {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliProdMeasure p).real
        {ω | ∃ r : ZMod N, t * (N : ℝ) ^ (-(1 / 2 : ℝ)) <
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} ≤
      4 * (N : ℝ) * Real.exp (-(t ^ 2)) := by
  have hsub :
      {ω | ∃ r : ZMod N, t * (N : ℝ) ^ (-(1 / 2 : ℝ)) <
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} ⊆
        ⋃ r : ZMod N, {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨r, hr⟩
    exact ⟨r, le_of_lt hr⟩
  calc
    (bernoulliProdMeasure p).real
        {ω | ∃ r : ZMod N, t * (N : ℝ) ^ (-(1 / 2 : ℝ)) <
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖}
      ≤ (bernoulliProdMeasure p).real
          (⋃ r : ZMod N, {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖}) :=
        measureReal_mono hsub
    _ ≤ ∑ r : ZMod N, (bernoulliProdMeasure p).real
          {ω | t * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ ((p x : ℝ) : ℂ)) r‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : ZMod N, 4 * Real.exp (-(t ^ 2)) :=
        Finset.sum_le_sum fun r _ ↦ measureReal_norm_setDftCoeff_sub_ge_le p r ht
    _ = 4 * (N : ℝ) * Real.exp (-(t ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

end FourierConcentration

/-! ### Expected 4-AP Density and Markov Existence Theorem -/

section AP4ExpectationAndMarkov

private lemma integral_bernoulliProd_finset_prod {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) (S : Finset (ZMod N)) :
    ∫ ω : ZMod N → Bool, (∏ x ∈ S, if ω x then (1 : ℝ) else 0) ∂bernoulliProdMeasure p =
      ∏ x ∈ S, (p x : ℝ) := by
  let g : ZMod N → Bool → ℝ := fun x b ↦ if x ∈ S then (if b then (1 : ℝ) else 0) else 1
  have hprod_eq : ∀ ω : ZMod N → Bool,
      (∏ x ∈ S, if ω x then (1 : ℝ) else 0) = ∏ x : ZMod N, g x (ω x) := by
    intro ω
    rw [← Finset.prod_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [g, hx]]
    refine Finset.prod_congr rfl fun x hx ↦ by simp [g, hx]
  simp_rw [hprod_eq]
  rw [bernoulliProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  have hcoord : ∀ x : ZMod N,
      ∫ b : Bool, g x b ∂bernoulliMeasure true false (p x) =
        if x ∈ S then (p x : ℝ) else 1 := by
    intro x
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    by_cases hx : x ∈ S <;> simp [g, hx]
  simp_rw [hcoord]
  rw [← Finset.prod_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [hx]]
  refine Finset.prod_congr rfl fun x hx ↦ by simp [hx]

private lemma integral_bernoulliProd_four_distinct {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) {x₀ x₁ x₂ x₃ : ZMod N}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∫ ω : ZMod N → Bool,
        (if ω x₀ then (1 : ℝ) else 0) * (if ω x₁ then 1 else 0) *
          (if ω x₂ then 1 else 0) * (if ω x₃ then 1 else 0) ∂bernoulliProdMeasure p =
      (p x₀ : ℝ) * (p x₁ : ℝ) * (p x₂ : ℝ) * (p x₃ : ℝ) := by
  let S : Finset (ZMod N) := {x₀, x₁, x₂, x₃}
  have hS_prod : ∀ (f : ZMod N → ℝ),
      ∏ x ∈ S, f x = f x₀ * f x₁ * f x₂ * f x₃ := by
    intro f
    have hx0 : x₀ ∉ ({x₁, x₂, x₃} : Finset (ZMod N)) := by simp [h01, h02, h03]
    have hx1 : x₁ ∉ ({x₂, x₃} : Finset (ZMod N)) := by simp [h12, h13]
    have hx2 : x₂ ∉ ({x₃} : Finset (ZMod N)) := by simp [h23]
    dsimp only [S]
    rw [Finset.prod_insert hx0, Finset.prod_insert hx1, Finset.prod_insert hx2,
      Finset.prod_singleton]
    ring
  have hfun :
      (fun ω : ZMod N → Bool ↦
          (if ω x₀ then (1 : ℝ) else 0) * (if ω x₁ then 1 else 0) *
            (if ω x₂ then 1 else 0) * (if ω x₃ then 1 else 0)) =
        fun ω ↦ ∏ x ∈ S, if ω x then (1 : ℝ) else 0 := by
    ext ω
    exact (hS_prod fun x ↦ if ω x then (1 : ℝ) else 0).symm
  rw [hfun, integral_bernoulliProd_finset_prod, hS_prod fun x ↦ (p x : ℝ)]

private lemma card_mul_eq_zero_le {N : ℕ} [NeZero N] (k : ℕ) (hk : 0 < k) :
    #(Finset.univ.filter fun d : ZMod N ↦ (k : ZMod N) * d = 0) ≤ k := by
  have hN : 0 < N := NeZero.pos N
  let g : ℕ := Nat.gcd k N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N hk
  have hg_le_k : g ≤ k := Nat.gcd_le_left N hk
  have hdiv : g ∣ N := Nat.gcd_dvd_right k N
  let q : ℕ := N / g
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN hdiv) hg_pos
  have hsub :
      (Finset.univ.filter fun d : ZMod N ↦ (k : ZMod N) * d = 0) ⊆
        (Finset.range g).image fun j : ℕ ↦ ((j * q : ℕ) : ZMod N) := by
    intro d hd
    have hkd : (k : ZMod N) * d = 0 := (Finset.mem_filter.mp hd).2
    have hcast : ((k * d.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hkd]
    have hdvd : N ∣ k * d.val := (ZMod.natCast_eq_zero_iff (k * d.val) N).mp hcast
    have hq_dvd : q ∣ d.val := by
      set v : ℕ := d.val
      have hkq : g * q = N := Nat.mul_div_cancel' hdiv
      have hk_eq : k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)).symm
      have hcop : Nat.Coprime q (k / g) := by
        simpa only [q, g] using (Nat.coprime_div_gcd_div_gcd hg_pos).symm
      have hdvd' : q ∣ (k / g) * v := by
        have h1 : g * q ∣ g * ((k / g) * v) := by
          rw [hkq, ← mul_assoc, ← hk_eq]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      exact hcop.dvd_of_dvd_mul_left hdvd'
    rcases hq_dvd with ⟨j, hj⟩
    have hj_lt : j < g := by
      have hd_lt : d.val < N := ZMod.val_lt d
      have hN_eq : N = g * q := (Nat.mul_div_cancel' hdiv).symm
      have hlt : j * q < g * q := by
        rw [← hN_eq, mul_comm j q, ← hj]
        exact hd_lt
      exact lt_of_mul_lt_mul_right hlt (Nat.zero_le q)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [mul_comm j q, ← hj, ZMod.natCast_zmod_val]
  calc
    #(Finset.univ.filter fun d : ZMod N ↦ (k : ZMod N) * d = 0)
      ≤ #((Finset.range g).image fun j : ℕ ↦ ((j * q : ℕ) : ZMod N)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range g) := Finset.card_image_le
    _ = g := Finset.card_range g
    _ ≤ k := hg_le_k

private lemma card_torsion_two_or_three_le {N : ℕ} [NeZero N] :
    #(Finset.univ.filter fun d : ZMod N ↦ (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) ≤ 4 := by
  let S2 : Finset (ZMod N) := Finset.univ.filter fun d : ZMod N ↦ (2 : ZMod N) * d = 0
  let S3 : Finset (ZMod N) := Finset.univ.filter fun d : ZMod N ↦ (3 : ZMod N) * d = 0
  have hunion :
      (Finset.univ.filter fun d : ZMod N ↦ (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) =
        S2 ∪ S3 := by
    ext d
    simp [S2, S3]
  have h0 : (0 : ZMod N) ∈ S2 ∩ S3 := by simp [S2, S3]
  have hinter_ge : 1 ≤ #(S2 ∩ S3) := Finset.one_le_card.mpr ⟨0, h0⟩
  have h2 : #S2 ≤ 2 := by simpa [S2] using card_mul_eq_zero_le (N := N) 2 (by norm_num)
  have h3 : #S3 ≤ 3 := by simpa [S3] using card_mul_eq_zero_le (N := N) 3 (by norm_num)
  have hcard := Finset.card_union_add_card_inter S2 S3
  rw [hunion]
  omega

private lemma integral_expectAP4Set_le_add_bad_card {N : ℕ} [NeZero N]
    (p : ZMod N → unitInterval) :
    ∫ ω : ZMod N → Bool, expectAP4Set (sampledSet ω) ∂bernoulliProdMeasure p ≤
      expectAP4 (fun x ↦ (p x : ℝ)) +
        (#(Finset.univ.filter fun d : ZMod N ↦
            (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) : ℝ) / (N : ℝ) := by
  let μ : Measure (ZMod N → Bool) := bernoulliProdMeasure p
  let bad : Finset (ZMod N) :=
    Finset.univ.filter fun d : ZMod N ↦ (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0
  let ap4B : (ZMod N → Bool) → ZMod N → ZMod N → ℝ := fun ω d x ↦
    (if ω x then (1 : ℝ) else 0) * (if ω (x + d) then 1 else 0) *
      (if ω (x + 2 * d) then 1 else 0) * (if ω (x + 3 * d) then 1 else 0)
  let ap4P : ZMod N → ZMod N → ℝ := fun d x ↦
    (p x : ℝ) * (p (x + d) : ℝ) * (p (x + 2 * d) : ℝ) * (p (x + 3 * d) : ℝ)
  have hexpect_eq : ∀ ω : ZMod N → Bool,
      expectAP4Set (sampledSet ω) = ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ d : ZMod N, ∑ x : ZMod N,
        ap4B ω d x := by
    intro ω
    rw [expectAP4Set_eq_expectAP4, expectAP4_apply]
    simp_rw [indicator_sampledSet_eq, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul]
    rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
  simp_rw [hexpect_eq]
  change ∫ ω, ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ d : ZMod N, ∑ x : ZMod N, ap4B ω d x ∂μ ≤ _
  rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hinner : ∀ d : ZMod N,
      ∫ ω, (∑ x : ZMod N, ap4B ω d x) ∂μ = ∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ :=
    fun _ ↦ integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  simp_rw [hinner]
  have hgood_term : ∀ d : ZMod N, d ∉ bad →
      (∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ) = ∑ x : ZMod N, ap4P d x := by
    intro d hd
    have hnot : ¬ ((2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) := by simpa [bad] using hd
    push Not at hnot
    obtain ⟨h2d, h3d⟩ := hnot
    have hd0 : d ≠ 0 := fun h ↦ h2d (by simp [h])
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine integral_bernoulliProd_four_distinct p ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact hd0 (by linear_combination -h)
    · intro h; exact h2d (by linear_combination -h)
    · intro h; exact h3d (by linear_combination -h)
    · intro h; exact hd0 (by linear_combination -h)
    · intro h; exact h2d (by linear_combination -h)
    · intro h; exact hd0 (by linear_combination -h)
  have hbad_term : ∀ d : ZMod N, (∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ) ≤ (N : ℝ) := fun d ↦ by
    calc
      ∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hle1 : ∀ ω : ZMod N → Bool, ap4B ω d x ≤ 1 := fun ω ↦ by
          dsimp only [ap4B]
          cases ω x <;> cases ω (x + d) <;> cases ω (x + 2 * d) <;> cases ω (x + 3 * d) <;>
            norm_num
        calc
          ∫ ω, ap4B ω d x ∂μ ≤ ∫ _ω : ZMod N → Bool, (1 : ℝ) ∂μ :=
            integral_mono Integrable.of_finite (integrable_const 1) hle1
          _ = 1 := by simp [μ]
      _ = (N : ℝ) := by simp
  have hterm_le : ∀ d : ZMod N,
      (∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ) ≤
        (∑ x : ZMod N, ap4P d x) + if d ∈ bad then (N : ℝ) else 0 := by
    intro d
    by_cases hd : d ∈ bad
    · rw [ite_eq_left hd]
      have hnonneg : 0 ≤ ∑ x : ZMod N, ap4P d x := Finset.sum_nonneg fun x _ ↦ by
        have h0 := (p x).2.1; have h1 := (p (x + d)).2.1
        have h2 := (p (x + 2 * d)).2.1; have h3 := (p (x + 3 * d)).2.1
        dsimp only [ap4P]; positivity
      linarith [hbad_term d]
    · rw [ite_eq_right hd, add_zero, hgood_term d hd]
  have hsum_le :
      (∑ d : ZMod N, ∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ) ≤
        (∑ d : ZMod N, ∑ x : ZMod N, ap4P d x) + (#bad : ℝ) * (N : ℝ) := by
    calc
      ∑ d : ZMod N, ∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ
        ≤ ∑ d : ZMod N, ((∑ x : ZMod N, ap4P d x) + if d ∈ bad then (N : ℝ) else 0) :=
          Finset.sum_le_sum fun d _ ↦ hterm_le d
      _ = (∑ d : ZMod N, ∑ x : ZMod N, ap4P d x) + ∑ d : ZMod N, if d ∈ bad then (N : ℝ) else 0 :=
          Finset.sum_add_distrib
      _ = (∑ d : ZMod N, ∑ x : ZMod N, ap4P d x) + (#bad : ℝ) * (N : ℝ) := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact congrArg (fun s : Finset (ZMod N) ↦ (#s : ℝ)) (by ext d; simp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hexpP :
      expectAP4 (fun x ↦ (p x : ℝ)) =
        ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ d : ZMod N, ∑ x : ZMod N, ap4P d x := by
    rw [expectAP4_apply]
    simp_rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul]
    rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
  calc
    ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ d : ZMod N, ∑ x : ZMod N, ∫ ω, ap4B ω d x ∂μ
      ≤ ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
          ((∑ d : ZMod N, ∑ x : ZMod N, ap4P d x) + (#bad : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = expectAP4 (fun x ↦ (p x : ℝ)) + (#bad : ℝ) / (N : ℝ) := by
        rw [mul_add, ← hexpP]
        congr 1
        field_simp

/-- Expected 4-AP density bound for an independently Bernoulli-sampled subset of `ZMod N`:
accounting for the at most `4` torsion steps `d` with `2 * d = 0` or `3 * d = 0`,
`∫ ω, expectAP4Set (sampledSet ω) ∂(bernoulliProdMeasure p) ≤ expectAP4 p + 4 / N`. -/
theorem integral_expectAP4Set_le {N : ℕ} [NeZero N] (p : ZMod N → unitInterval) :
    ∫ ω : ZMod N → Bool, expectAP4Set (sampledSet ω) ∂bernoulliProdMeasure p ≤
      expectAP4 (fun x ↦ (p x : ℝ)) + 4 / (N : ℝ) := by
  have hcard :
      (#(Finset.univ.filter fun d : ZMod N ↦
          (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) : ℝ) ≤ 4 := by
    exact_mod_cast card_torsion_two_or_three_le (N := N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (integral_expectAP4Set_le_add_bad_card p).trans ?_
  gcongr

/-- Sharpened expected 4-AP density bound when `Nat.Coprime N 6`: only `d = 0` fails to produce
four distinct progression points, giving `+ 1 / N`. -/
theorem integral_expectAP4Set_le_of_coprime_six {N : ℕ} [NeZero N]
    (hcop : Nat.Coprime N 6) (p : ZMod N → unitInterval) :
    ∫ ω : ZMod N → Bool, expectAP4Set (sampledSet ω) ∂bernoulliProdMeasure p ≤
      expectAP4 (fun x ↦ (p x : ℝ)) + 1 / (N : ℝ) := by
  have hcop2 : Nat.Coprime 2 N := (hcop.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
  have hcop3 : Nat.Coprime 3 N := (hcop.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm
  have hbad_eq :
      (Finset.univ.filter fun d : ZMod N ↦ (2 : ZMod N) * d = 0 ∨ (3 : ZMod N) * d = 0) =
        {0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (h2 | h3)
      · have hcast : ((2 * d.val : ℕ) : ZMod N) = 0 := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h2]
        have hdvd : N ∣ d.val :=
          hcop2.symm.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff (2 * d.val) N).mp hcast)
        have hdval0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt d)
        simpa [hdval0] using (ZMod.natCast_zmod_val d).symm
      · have hcast : ((3 * d.val : ℕ) : ZMod N) = 0 := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h3]
        have hdvd : N ∣ d.val :=
          hcop3.symm.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff (3 * d.val) N).mp hcast)
        have hdval0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt d)
        simpa [hdval0] using (ZMod.natCast_zmod_val d).symm
    · intro h
      left
      simp [h]
  simpa [hbad_eq] using integral_expectAP4Set_le_add_bad_card p

/-- Existence of a deterministic subset `A : Finset (ZMod N)` simultaneously approximating a
`[0, 1]`-valued weight `P : ZMod N → ℝ` uniformly in Fourier norm and maintaining a small 4-AP
density, obtained by independent Bernoulli sampling, Hoeffding's inequality, and Markov's
inequality. -/
theorem exists_sampledSet_fourier_close_and_expectAP4_le {N : ℕ} [NeZero N]
    (P : ZMod N → ℝ) (hP : ∀ x : ZMod N, P x ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c)
    (hAP4 : expectAP4 P ≤ 1 / 16 - c)
    (hN_ap4 : 4 / (N : ℝ) ≤ c / 4)
    (hN_fourier : 4 * (N : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ 2) < 4 * c) :
    ∃ A : Finset (ZMod N),
      (∀ r : ZMod N,
        ‖setDftCoeff A r - dftCoeff (fun x ↦ (P x : ℂ)) r‖ ≤
          (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (N : ℝ)) ∧
      expectAP4Set A ≤ 1 / 16 - c / 2 := by
  let p : ZMod N → unitInterval := fun x ↦ ⟨P x, hP x⟩
  let μ : Measure (ZMod N → Bool) := bernoulliProdMeasure p
  have hp_coe : (fun x : ZMod N ↦ (p x : ℝ)) = P := rfl
  let E_good : Set (ZMod N → Bool) := {ω | expectAP4Set (sampledSet ω) ≤ 1 / 16 - c / 2}
  let E_bad : Set (ZMod N → Bool) := {ω | 1 / 16 - c / 2 < expectAP4Set (sampledSet ω)}
  let E_fourier : Set (ZMod N → Bool) :=
    {ω | ∃ r : ZMod N, Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) <
      ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ (P x : ℂ)) r‖}
  have hE_good_meas : MeasurableSet E_good := MeasurableSet.of_discrete
  have hE_bad_meas : MeasurableSet E_bad := MeasurableSet.of_discrete
  have hE_bad_compl : E_bad = E_goodᶜ := by
    ext ω
    simp [E_bad, E_good]
  have hint_le : ∫ ω, expectAP4Set (sampledSet ω) ∂μ ≤ 1 / 16 - 3 * c / 4 := by
    have h1 := integral_expectAP4Set_le p
    rw [hp_coe] at h1
    linarith
  have hmarkov : (1 / 16 - c / 2) * μ.real E_bad ≤ ∫ ω, expectAP4Set (sampledSet ω) ∂μ := by
    have hpt : ∀ ω : ZMod N → Bool,
        E_bad.indicator (fun _ ↦ (1 / 16 - c / 2 : ℝ)) ω ≤ expectAP4Set (sampledSet ω) := by
      intro ω
      by_cases hω : ω ∈ E_bad
      · rw [Set.indicator_of_mem hω]
        exact le_of_lt hω
      · rw [Set.indicator_of_notMem hω]
        exact expectAP4Set_nonneg (sampledSet ω)
    calc
      (1 / 16 - c / 2) * μ.real E_bad
        = ∫ ω, E_bad.indicator (fun _ ↦ (1 / 16 - c / 2 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const _ hE_bad_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, expectAP4Set (sampledSet ω) ∂μ :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hcompl_real : μ.real E_bad = 1 - μ.real E_good := by
    rw [hE_bad_compl, probReal_compl_eq_one_sub hE_good_meas]
  have hgood_ge : 4 * c ≤ μ.real E_good := by
    rw [hcompl_real] at hmarkov
    have hmu_nonneg : 0 ≤ μ.real E_good := measureReal_nonneg
    have hmul_ge : c / 4 ≤ (1 / 16 - c / 2) * μ.real E_good := by linarith
    have hle_sixteenth : (1 / 16 - c / 2) * μ.real E_good ≤ (1 / 16) * μ.real E_good :=
      mul_le_mul_of_nonneg_right (by linarith) hmu_nonneg
    linarith
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
    exact Real.log_nonneg hN1
  have hfourier_lt : μ.real E_fourier < 4 * c := by
    have hbd := measureReal_exists_norm_setDftCoeff_sub_gt_le p hlog_nonneg
    exact hbd.trans_lt hN_fourier
  have hdiff_nonempty : (E_good \ E_fourier).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : μ.real E_good ≤ μ.real E_fourier := measureReal_mono hempty
    linarith
  rcases hdiff_nonempty with ⟨ω, hω_good, hω_not_fourier⟩
  refine ⟨sampledSet ω, ?_, hω_good⟩
  intro r
  have hnot_gt :
      ¬ (Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) <
          ‖setDftCoeff (sampledSet ω) r - dftCoeff (fun x ↦ (P x : ℂ)) r‖) :=
    fun h ↦ hω_not_fourier ⟨r, h⟩
  linarith [not_lt.mp hnot_gt, mul_comm (Real.log (N : ℝ)) ((N : ℝ) ^ (-(1 / 2 : ℝ)))]

end AP4ExpectationAndMarkov

end Papers.arxiv_2004_07598
