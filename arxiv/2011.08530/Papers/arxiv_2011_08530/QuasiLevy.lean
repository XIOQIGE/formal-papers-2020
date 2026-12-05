module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Berger, Alexander Lindner, "A
   Cramér–Wold device for infinite divisibility of Zd-valued distributions", arXiv:2011.08530,
   https://arxiv.org/abs/2011.08530, DOI: https://doi.org/10.3150/21-bej1386. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import PaperLib.Probability.Distributions.InfinitelyDivisible.SignedLevy
public import PaperLib.Probability.Distributions.InfinitelyDivisible.WeakClosure
public import Papers.arxiv_2011_08530.Basic

import PaperLib.Analysis.Fourier.WienerLogarithm

/-!
# Quasi-Infinite Divisibility and Signed Lévy Representation on $\mathbb{Z}^d$

Formalization of Section 3 (`namespace Papers.arxiv_2011_08530`) of Berger and Lindner, *A
Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued distributions*
(`main.tex`, `arXiv:2011.08530`):

1. **Compound Poisson distributions supported in $\mathbb{Z}^d \setminus \{0\}$**
   (`IsNonzeroIntCompoundPoisson`): definition via `TauCeti.Probability.compoundPoissonMeasure`,
   infinite divisibility, zero-free characteristic function, and exact equivalence with the integral
   exponential formula
   $\widehat{\mu}(z) = \exp(\int (e^{i \langle z, x \rangle} - 1)\, \lambda \sigma(\mathrm{d}x))$.
2. **Signed Lévy–Khintchine representation and 4-way equivalence**
   (`charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice`,
   `charFun_eq_exp_vectorMeasure_integral_iff`, `tfae_charFun_ne_zero_of_intLattice`,
   `tfae_charFun_map_intVec_ne_zero`): dimension-free unique existence of the integer drift
   $k \in \mathbb{Z}^d$ and finite signed measure $\nu$ supported in $\mathbb{Z}^d \setminus \{0\}$
   for every $\mathbb{Z}^d$-supported probability law with zero-free characteristic function,
   together with the 4-way `List.TFAE` equivalence between non-vanishing $\widehat{\mu}$, the signed
   Lévy representation, shifted quotients of compound Poisson laws supported in
   $\mathbb{Z}^d \setminus \{0\}$, and quotients of infinitely divisible characteristic functions.
3. **Quasi-infinite divisibility criterion and separating witnesses on $\mathbb{R}^2$**
   (`IsQuasiInfinitelyDivisible`, `isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice`,
   `twoPointQuasiIDFinTwo`, `bernoulliHalfFinTwo`): equivalence between quasi-infinite divisibility
   and zero-free characteristic functions for all $\mathbb{Z}^d$-supported probability
   distributions, illustrated on `EuclideanSpace ℝ (Fin 2)` by an active quasi-infinitely divisible
   $\mathbb{Z}^2$ witness that is not infinitely divisible and a $\mathbb{Z}^2$ witness whose
   characteristic function vanishes.

## Main declarations

* `IsNonzeroIntCompoundPoisson`, `isNonzeroIntCompoundPoisson_iff_charFun`,
  `IsNonzeroIntCompoundPoisson.isProbabilityMeasure`,
  `IsNonzeroIntCompoundPoisson.isInfinitelyDivisible`,
  `IsNonzeroIntCompoundPoisson.charFun_ne_zero`.
* `charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice`,
  `charFun_eq_exp_vectorMeasure_integral_iff`,
  `tfae_charFun_ne_zero_of_intLattice`, `tfae_charFun_map_intVec_ne_zero`.
* `IsQuasiInfinitelyDivisible`,
  `isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice`,
  `twoPointQuasiIDFinTwo`, `isQuasiInfinitelyDivisible_twoPointQuasiIDFinTwo`,
  `not_isInfinitelyDivisible_twoPointQuasiIDFinTwo`,
  `bernoulliHalfFinTwo`, `not_isQuasiInfinitelyDivisible_bernoulliHalfFinTwo`.

## Source correspondence

* `main.tex`:
  * Section 3, Proposition 3.1: `DiscreteConvolution.memWienerAlgebra_of_exp_eq`
    and `DiscreteConvolution.memWienerAlgebra_distinguishedLog` (in
    `PaperLib.Analysis.Fourier.WienerLogarithm`).
  * Section 3, p. 3, line 215 (compound Poisson distributions supported in
    $\mathbb{Z}^d \setminus \{0\}$): `IsNonzeroIntCompoundPoisson`,
    `isNonzeroIntCompoundPoisson_def`, `isNonzeroIntCompoundPoisson_iff`,
    `IsNonzeroIntCompoundPoisson.isProbabilityMeasure`,
    `IsNonzeroIntCompoundPoisson.isInfinitelyDivisible`,
    `IsNonzeroIntCompoundPoisson.charFun_ne_zero`, `isNonzeroIntCompoundPoisson_iff_charFun`.
  * Section 3, Theorem 3.2:
    `charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice`,
    `charFun_eq_exp_vectorMeasure_integral_iff`, `tfae_charFun_ne_zero_of_intLattice`,
    `tfae_charFun_map_intVec_ne_zero`.
  * Section 3, Remark 3.3:
    `IsQuasiInfinitelyDivisible`, `isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice`,
    `twoPointQuasiIDFinTwo`, `isQuasiInfinitelyDivisible_twoPointQuasiIDFinTwo`,
    `not_isInfinitelyDivisible_twoPointQuasiIDFinTwo`, `bernoulliHalfFinTwo`,
    `not_isQuasiInfinitelyDivisible_bernoulliHalfFinTwo`.

## Formalization Notes

In `main.tex`, line 233 (proof of Theorem 3.2, `(iii) → (iv)`), the
prose writes `choosing μ₃ = δ_k * μ₁ and μ₄ = μ₃`, which is a harmless typographical slip for
`μ₄ = μ₂` in the stated conclusion `μ̂(z) = μ̂₃(z) / μ̂₄(z)`. Theorem 3.2's statement itself holds
verbatim with zero modifications.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace MeasureTheory NNReal

namespace Papers.arxiv_2011_08530

/-! ### 1. Compound Poisson Distributions Supported in $\mathbb{Z}^d \setminus \{0\}$ -/

section NonzeroIntCompoundPoisson

variable {d : ℕ}

/-- A measure `μ` on `EuclideanSpace ℝ (Fin d)` is a **compound Poisson distribution with jump size
distribution supported in $\mathbb{Z}^d \setminus \{0\}$** if `μ = compoundPoissonMeasure r σ` for
some jump rate `r > 0` and probability measure `σ` with `σ.support ⊆ nonzeroIntLattice d`. -/
def IsNonzeroIntCompoundPoisson (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (r : ℝ≥0) (σ : Measure (EuclideanSpace ℝ (Fin d))),
    0 < r ∧ IsProbabilityMeasure σ ∧ σ.support ⊆ nonzeroIntLattice d ∧
      μ = TauCeti.Probability.compoundPoissonMeasure r σ

/-- Definitional equation for `IsNonzeroIntCompoundPoisson`. -/
theorem isNonzeroIntCompoundPoisson_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsNonzeroIntCompoundPoisson μ =
      ∃ (r : ℝ≥0) (σ : Measure (EuclideanSpace ℝ (Fin d))),
        0 < r ∧ IsProbabilityMeasure σ ∧ σ.support ⊆ nonzeroIntLattice d ∧
          μ = TauCeti.Probability.compoundPoissonMeasure r σ := by
  rfl

/-- Existential characterization of `IsNonzeroIntCompoundPoisson` in terms of a positive jump rate
`r : ℝ≥0` and a jump probability measure `σ` supported in `nonzeroIntLattice d`. -/
@[simp, grind =]
theorem isNonzeroIntCompoundPoisson_iff {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsNonzeroIntCompoundPoisson μ ↔
      ∃ (r : ℝ≥0) (σ : Measure (EuclideanSpace ℝ (Fin d))),
        0 < r ∧ IsProbabilityMeasure σ ∧ σ.support ⊆ nonzeroIntLattice d ∧
          μ = TauCeti.Probability.compoundPoissonMeasure r σ :=
  Iff.rfl

/-- Every `IsNonzeroIntCompoundPoisson` distribution is a probability measure. -/
theorem IsNonzeroIntCompoundPoisson.isProbabilityMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsNonzeroIntCompoundPoisson μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨r, σ, _, hσ, _, rfl⟩ := hμ
  exact TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure r σ

/-- Every `IsNonzeroIntCompoundPoisson` distribution is infinitely divisible. -/
theorem IsNonzeroIntCompoundPoisson.isInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsNonzeroIntCompoundPoisson μ) :
    IsInfinitelyDivisible μ := by
  obtain ⟨r, σ, _, hσ, _, rfl⟩ := hμ
  exact isInfinitelyDivisible_compoundPoissonMeasure r σ

/-- The characteristic function of an `IsNonzeroIntCompoundPoisson` distribution vanishes nowhere.
-/
theorem IsNonzeroIntCompoundPoisson.charFun_ne_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsNonzeroIntCompoundPoisson μ)
    (z : EuclideanSpace ℝ (Fin d)) : charFun μ z ≠ 0 :=
  hμ.isInfinitelyDivisible.charFun_ne_zero z

private theorem charFun_compoundPoissonMeasure_eq_exp_smul_integral (r : ℝ≥0)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure σ]
    (z : EuclideanSpace ℝ (Fin d)) :
    charFun (TauCeti.Probability.compoundPoissonMeasure r σ) z =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
        ∂(ENNReal.ofReal (r : ℝ) • σ)) := by
  rw [TauCeti.Probability.charFun_compoundPoissonMeasure r σ z]
  congr 1
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ))) σ := by
    simpa only [real_inner_comm z, mul_comm Complex.I] using
      (TauCeti.integrable_exp_inner_mul_I (μ := σ) z)
  have hcf : ∫ x, Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) ∂σ = charFun σ z := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm, mul_comm]
  rw [integral_smul_measure, ENNReal.toReal_ofReal r.coe_nonneg,
    integral_sub hint (integrable_const 1), hcf, integral_const, probReal_univ, one_smul,
    Complex.real_smul]

/-- **Characteristic-function characterization of `IsNonzeroIntCompoundPoisson`**: `μ` is a compound
Poisson distribution with jump size distribution supported in $\mathbb{Z}^d \setminus \{0\}$ if and
only if `μ` is a probability measure whose characteristic function has the form
`z ↦ exp (∫ x, (exp (I * ⟪z, x⟫) - 1) ∂(ENNReal.ofReal lam • σ))` for some `lam > 0` and
probability measure `σ` with `σ.support ⊆ nonzeroIntLattice d`. -/
theorem isNonzeroIntCompoundPoisson_iff_charFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsNonzeroIntCompoundPoisson μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (lam : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin d))),
          0 < lam ∧ IsProbabilityMeasure σ ∧ σ.support ⊆ nonzeroIntLattice d ∧
            ∀ z : EuclideanSpace ℝ (Fin d),
              charFun μ z = Complex.exp
                (∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
                  ∂(ENNReal.ofReal lam • σ)) := by
  constructor
  · intro hμ
    have hprob := hμ.isProbabilityMeasure
    obtain ⟨r, σ, hr, hσ, hsupp, rfl⟩ := hμ
    exact ⟨hprob, (r : ℝ), σ, NNReal.coe_pos.mpr hr, hσ, hsupp,
      charFun_compoundPoissonMeasure_eq_exp_smul_integral r σ⟩
  · rintro ⟨hμ_prob, lam, σ, hlam, hσ, hsupp, hchar⟩
    let r : ℝ≥0 := Real.toNNReal lam
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr hlam
    have hr_coe : (r : ℝ) = lam := Real.coe_toNNReal lam hlam.le
    refine ⟨r, σ, hr_pos, hσ, hsupp, ?_⟩
    let _ : IsProbabilityMeasure (TauCeti.Probability.compoundPoissonMeasure r σ) :=
      TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure r σ
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    rw [hchar z, charFun_compoundPoissonMeasure_eq_exp_smul_integral r σ z, hr_coe]

end NonzeroIntCompoundPoisson

/-! ### 2. Signed Lévy–Khintchine Representation and 4-Way Equivalence -/

section DiscreteRepresentation

variable {d : ℕ}

/-- **Unique signed Lévy–Khintchine representation for zero-free $\mathbb{Z}^d$-supported
distributions**: for any probability measure `μ` on `EuclideanSpace ℝ (Fin d)` (`d : ℕ` arbitrary,
including `d = 0`) with `μ.support ⊆ intLattice d`, `charFun μ` vanishes nowhere on
`EuclideanSpace ℝ (Fin d)` if and only if there exists a unique pair `(k, ν)` consisting of an
integer drift vector `k : Fin d → ℤ` and a finite signed measure `ν` with
`ν.variation.support ⊆ nonzeroIntLattice d` such that
`charFun μ z = exp (signedFiniteLevyExponent (intVec k) ν z)` for all `z`. -/
theorem charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    (∀ z : EuclideanSpace ℝ (Fin d), charFun μ z ≠ 0) ↔
      ∃! p : (Fin d → ℤ) × SignedMeasure (EuclideanSpace ℝ (Fin d)),
        p.2.variation.support ⊆ nonzeroIntLattice d ∧
          ∀ z : EuclideanSpace ℝ (Fin d),
            charFun μ z =
              Complex.exp (signedFiniteLevyExponent (DiscreteConvolution.intVec p.1) p.2 z) := by
  constructor
  · intro hne
    have hnull : μ (intLattice d)ᶜ = 0 := (support_subset_intLattice_iff μ).mp hμ
    have hf_wiener : DiscreteConvolution.MemWienerAlgebra (charFun μ) :=
      DiscreteConvolution.memWienerAlgebra_iff.mpr
        ⟨intLatticeLpOne μ, (funext (charFun_eq_torusFourierEval_intLatticeLpOne hnull)).symm⟩
    have hf0 : charFun μ 0 = 1 := by simp
    have hsym : ∀ z : EuclideanSpace ℝ (Fin d), charFun μ (-z) = starRingEnd ℂ (charFun μ z) :=
      charFun_neg
    obtain ⟨⟨k, c⟩, ⟨hc0, hdecomp⟩, _⟩ :=
      DiscreteConvolution.existsUnique_winding_and_wiener_of_zeroFree hf_wiener hf0 hne
    dsimp only at hc0 hdecomp
    have him : ∀ n : Fin d → ℤ, (c.ofConv n).im = 0 :=
      DiscreteConvolution.im_ofConv_eq_zero_of_distinguishedLog_eq hf_wiener hf0 hne hsym hdecomp
    let ν : SignedMeasure (EuclideanSpace ℝ (Fin d)) := signedMeasureOfRealEll1 c
    have hν_supp : ν.variation.support ⊆ nonzeroIntLattice d :=
      support_variation_signedMeasureOfRealEll1_subset c
    have hchar : ∀ z : EuclideanSpace ℝ (Fin d),
        charFun μ z = Complex.exp (signedFiniteLevyExponent (DiscreteConvolution.intVec k) ν z) :=
      fun z ↦ by
        have hexp_eq : signedFiniteLevyExponent (DiscreteConvolution.intVec k) ν z =
            PaperLib.Complex.continuousLog (charFun μ) z := by
          rw [signedFiniteLevyExponent_def, integral_exp_sub_one_signedMeasureOfRealEll1 him z,
            hc0, sub_zero, ← hdecomp z]
        rw [hexp_eq, PaperLib.Complex.exp_continuousLog hf_wiener.continuous hne z]
    refine ⟨(k, ν), ⟨hν_supp, hchar⟩, ?_⟩
    rintro ⟨k', ν'⟩ ⟨hν'_supp, hchar'⟩
    dsimp only at hν'_supp hchar'
    have hν0 : ν {0} = 0 := signedMeasureOfRealEll1_singleton_zero c
    have hν'0 : ν' {0} = 0 :=
      signedMeasure_singleton_zero_of_variation_compl_nonzeroIntLattice
        ((variation_support_subset_nonzeroIntLattice_iff ν').mp hν'_supp)
    obtain ⟨hk_vec, hν_eq⟩ := eq_of_exp_signedFiniteLevyExponent_eq hν'0 hν0
      fun z ↦ (hchar' z).symm.trans (hchar z)
    exact Prod.ext (DiscreteConvolution.intVec_injective hk_vec) hν_eq
  · rintro ⟨⟨k, ν⟩, ⟨_, hchar⟩, _⟩ z
    dsimp only at hchar
    rw [hchar z]
    exact Complex.exp_ne_zero _

/-- Equivalence between the Jordan-difference form `signedFiniteLevyExponent (intVec k) ν z` and the
explicit scalar vector-measure integral against `VectorMeasure.scalarMeasureOfReal ν`. -/
theorem charFun_eq_exp_vectorMeasure_integral_iff
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (k : Fin d → ℤ)
    (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    (∀ z : EuclideanSpace ℝ (Fin d),
      charFun μ z =
        Complex.exp (signedFiniteLevyExponent (DiscreteConvolution.intVec k) ν z)) ↔
      ∀ z : EuclideanSpace ℝ (Fin d),
        charFun μ z = Complex.exp
          (Complex.I * (⟪DiscreteConvolution.intVec k, z⟫_ℝ : ℂ) +
            ∫ᵛ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
              ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal ν]) :=
  forall_congr' fun z ↦ by rw [signedFiniteLevyExponent_eq_vectorMeasure_integral]

private theorem isNonzeroIntCompoundPoisson_add_dirac {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ρ] (hρ : ρ (nonzeroIntLattice d)ᶜ = 0)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : e₀ ∈ nonzeroIntLattice d) :
    IsNonzeroIntCompoundPoisson (compoundPoissonSemigroup (ρ + Measure.dirac e₀) 1) := by
  let ρ' : Measure (EuclideanSpace ℝ (Fin d)) := ρ + Measure.dirac e₀
  have hρ'_ne_zero : ρ' Set.univ ≠ 0 := by simp [ρ']
  have hρ'_ne_top : ρ' Set.univ ≠ ⊤ := measure_ne_top ρ' Set.univ
  let r : ℝ≥0 := (ρ' Set.univ).toNNReal
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hρ'_ne_zero hρ'_ne_top
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.cond ρ' Set.univ
  have hσ_prob : IsProbabilityMeasure σ := cond_isProbabilityMeasure hρ'_ne_zero
  have hσ_supp : σ.support ⊆ nonzeroIntLattice d := by
    rw [support_subset_nonzeroIntLattice_iff]
    have hρ'_compl : ρ' (nonzeroIntLattice d)ᶜ = 0 := by
      dsimp only [ρ']
      rw [add_apply, hρ, zero_add, Measure.dirac_apply' _ measurableSet_nonzeroIntLattice.compl,
        Set.indicator_of_notMem (not_not.mpr he₀)]
    dsimp only [σ, ProbabilityTheory.cond]
    rw [Measure.restrict_univ, smul_apply, hρ'_compl, smul_zero]
  refine ⟨r, σ, hr_pos, hσ_prob, hσ_supp, ?_⟩
  rw [compoundPoissonSemigroup_def, mul_one]

private theorem charFun_compoundPoissonSemigroup_add_dirac
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
    (e₀ z : EuclideanSpace ℝ (Fin d)) :
    charFun (compoundPoissonSemigroup (ρ + Measure.dirac e₀) 1) z =
      Complex.exp
        ((∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ρ) +
          (Complex.exp (Complex.I * (⟪z, e₀⟫_ℝ : ℂ)) - 1)) := by
  rw [charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul]
  congr 1
  have hint_ρ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪x, z⟫_ℝ * Complex.I) - 1) ρ :=
    (TauCeti.integrable_exp_inner_mul_I (μ := ρ) z).sub (integrable_const 1)
  have hint_δ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪x, z⟫_ℝ * Complex.I) - 1) (Measure.dirac e₀) :=
    (TauCeti.integrable_exp_inner_mul_I (μ := Measure.dirac e₀) z).sub (integrable_const 1)
  rw [integral_add_measure hint_ρ hint_δ, integral_dirac]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm, mul_comm]
  · rw [real_inner_comm, mul_comm]

/-- **Four-way characterization of zero-free $\mathbb{Z}^d$-supported probability distributions**:
for `d ≥ 1` (`[NeZero d]`) and any probability measure `μ` on `EuclideanSpace ℝ (Fin d)` with
`μ.support ⊆ intLattice d`, the following are equivalent:
1. `charFun μ` has no zeros on `EuclideanSpace ℝ (Fin d)`;
2. `charFun μ` admits a finite signed Lévy–Khintchine representation with drift `intVec k` and
   signed jump measure `ν` supported in `nonzeroIntLattice d`;
3. `charFun μ z = exp (I * ⟪intVec k, z⟫) * (charFun μ₁ z / charFun μ₂ z)` for `k : Fin d → ℤ` and
   two compound Poisson distributions `μ₁, μ₂` with jump laws supported in `nonzeroIntLattice d`;
4. `charFun μ` is the pointwise quotient of the characteristic functions of two infinitely divisible
   distributions on `EuclideanSpace ℝ (Fin d)`. -/
theorem tfae_charFun_ne_zero_of_intLattice [NeZero d]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    List.TFAE
      [∀ z : EuclideanSpace ℝ (Fin d), charFun μ z ≠ 0,
       ∃ (k : Fin d → ℤ) (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))),
         ν.variation.support ⊆ nonzeroIntLattice d ∧
           ∀ z : EuclideanSpace ℝ (Fin d),
             charFun μ z =
               Complex.exp (signedFiniteLevyExponent (DiscreteConvolution.intVec k) ν z),
       ∃ (k : Fin d → ℤ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))),
         IsNonzeroIntCompoundPoisson μ₁ ∧ IsNonzeroIntCompoundPoisson μ₂ ∧
           ∀ z : EuclideanSpace ℝ (Fin d),
             charFun μ z = Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, z⟫_ℝ : ℂ)) *
               (charFun μ₁ z / charFun μ₂ z),
       ∃ μ₃ μ₄ : Measure (EuclideanSpace ℝ (Fin d)),
         IsInfinitelyDivisible μ₃ ∧ IsInfinitelyDivisible μ₄ ∧
           ∀ z : EuclideanSpace ℝ (Fin d), charFun μ z = charFun μ₃ z / charFun μ₄ z] := by
  tfae_have 1 → 2 := fun hne ↦ by
    obtain ⟨⟨k, ν⟩, ⟨hsupp, hchar⟩, _⟩ :=
      (charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice hμ).mp hne
    exact ⟨k, ν, hsupp, hchar⟩
  tfae_have 2 → 3 := by
    rintro ⟨k, ν, hsupp, hchar⟩
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := DiscreteConvolution.intVec (Pi.single i₀ 1)
    have he₀ : e₀ ∈ nonzeroIntLattice d := by
      rw [intVec_mem_nonzeroIntLattice_iff]
      intro h0
      have hi := congr_fun h0 i₀
      simp at hi
    have hν_compl : ν.variation (nonzeroIntLattice d)ᶜ = 0 :=
      (variation_support_subset_nonzeroIntLattice_iff ν).mp hsupp
    let μ₁ : Measure (EuclideanSpace ℝ (Fin d)) :=
      compoundPoissonSemigroup (ν.toJordanDecomposition.posPart + Measure.dirac e₀) 1
    let μ₂ : Measure (EuclideanSpace ℝ (Fin d)) :=
      compoundPoissonSemigroup (ν.toJordanDecomposition.negPart + Measure.dirac e₀) 1
    have hμ₁ : IsNonzeroIntCompoundPoisson μ₁ :=
      isNonzeroIntCompoundPoisson_add_dirac
        (posPart_compl_nonzeroIntLattice_of_variation hν_compl) he₀
    have hμ₂ : IsNonzeroIntCompoundPoisson μ₂ :=
      isNonzeroIntCompoundPoisson_add_dirac
        (negPart_compl_nonzeroIntLattice_of_variation hν_compl) he₀
    refine ⟨k, μ₁, μ₂, hμ₁, hμ₂, fun z ↦ ?_⟩
    rw [hchar z]
    dsimp only [μ₁, μ₂]
    rw [charFun_compoundPoissonSemigroup_add_dirac, charFun_compoundPoissonSemigroup_add_dirac,
      ← Complex.exp_sub, ← Complex.exp_add, signedFiniteLevyExponent_def]
    congr 1
    ring
  tfae_have 3 → 4 := by
    rintro ⟨k, μ₁, μ₂, h₁, h₂, hchar⟩
    let _ : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure
    let μ₃ : Measure (EuclideanSpace ℝ (Fin d)) :=
      Measure.dirac (DiscreteConvolution.intVec k) ∗ μ₁
    refine ⟨μ₃, μ₂, (isInfinitelyDivisible_dirac _).conv h₁.isInfinitelyDivisible,
      h₂.isInfinitelyDivisible, fun z ↦ ?_⟩
    rw [hchar z]
    dsimp only [μ₃]
    rw [charFun_conv, charFun_dirac, mul_comm _ Complex.I, mul_div_assoc]
  tfae_have 4 → 1 := by
    rintro ⟨μ₃, μ₄, h₃, h₄, hchar⟩ z
    rw [hchar z]
    exact div_ne_zero (h₃.charFun_ne_zero z) (h₄.charFun_ne_zero z)
  tfae_finish

/-- Native `(Fin d → ℤ)` specialization of `tfae_charFun_ne_zero_of_intLattice` (`[NeZero d]`) for
the pushforward `μ₀.map intVec` of any probability measure `μ₀ : Measure (Fin d → ℤ)`. -/
theorem tfae_charFun_map_intVec_ne_zero [NeZero d] (μ₀ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ₀] :
    List.TFAE
      [∀ z : EuclideanSpace ℝ (Fin d), charFun (μ₀.map DiscreteConvolution.intVec) z ≠ 0,
       ∃ (k : Fin d → ℤ) (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))),
         ν.variation.support ⊆ nonzeroIntLattice d ∧
           ∀ z : EuclideanSpace ℝ (Fin d),
             charFun (μ₀.map DiscreteConvolution.intVec) z =
               Complex.exp (signedFiniteLevyExponent (DiscreteConvolution.intVec k) ν z),
       ∃ (k : Fin d → ℤ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))),
         IsNonzeroIntCompoundPoisson μ₁ ∧ IsNonzeroIntCompoundPoisson μ₂ ∧
           ∀ z : EuclideanSpace ℝ (Fin d),
             charFun (μ₀.map DiscreteConvolution.intVec) z =
               Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, z⟫_ℝ : ℂ)) *
                 (charFun μ₁ z / charFun μ₂ z),
       ∃ μ₃ μ₄ : Measure (EuclideanSpace ℝ (Fin d)),
         IsInfinitelyDivisible μ₃ ∧ IsInfinitelyDivisible μ₄ ∧
           ∀ z : EuclideanSpace ℝ (Fin d),
             charFun (μ₀.map DiscreteConvolution.intVec) z = charFun μ₃ z / charFun μ₄ z] := by
  have hm : Measurable (DiscreteConvolution.intVec (d := d)) := measurable_of_countable _
  let _ : IsProbabilityMeasure (μ₀.map DiscreteConvolution.intVec) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsupp : (μ₀.map DiscreteConvolution.intVec).support ⊆ intLattice d := by
    rw [support_subset_intLattice_iff, Measure.map_apply hm measurableSet_intLattice.compl]
    have hpre : DiscreteConvolution.intVec ⁻¹' (intLattice d)ᶜ = ∅ := by
      ext k
      simp
    rw [hpre, measure_empty]
  exact tfae_charFun_ne_zero_of_intLattice hsupp

end DiscreteRepresentation

/-! ### 3. Quasi-Infinite Divisibility Criterion and Separating `Fin 2` Witnesses -/

section QuasiIDAndWitnesses

/-- Following Remark 3.3, a probability measure `μ` on a real inner product
space `E` is **quasi-infinitely divisible** if there exist infinitely divisible probability
measures `μ₁, μ₂` on `E` such that `charFun μ z = charFun μ₁ z / charFun μ₂ z` for all `z : E`. -/
def IsQuasiInfinitelyDivisible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ μ₁ μ₂ : Measure E,
      IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧
        ∀ z : E, charFun μ z = charFun μ₁ z / charFun μ₂ z

/-- Definitional equation for `IsQuasiInfinitelyDivisible`. -/
theorem isQuasiInfinitelyDivisible_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    IsQuasiInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ μ₁ μ₂ : Measure E,
          IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧
            ∀ z : E, charFun μ z = charFun μ₁ z / charFun μ₂ z := Iff.rfl

@[simp, grind =]
theorem isQuasiInfinitelyDivisible_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} :
    IsQuasiInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∃ μ₁ μ₂ : Measure E,
          IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧
            ∀ z : E, charFun μ z = charFun μ₁ z / charFun μ₂ z := Iff.rfl

/-- Every quasi-infinitely divisible measure is a probability measure. -/
theorem IsQuasiInfinitelyDivisible.isProbabilityMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
    (h : IsQuasiInfinitelyDivisible μ) : IsProbabilityMeasure μ := h.1

/-- Every infinitely divisible distribution on `E` is quasi-infinitely divisible (taking
`μ₁ = μ` and `μ₂ = δ_0`). -/
theorem isQuasiInfinitelyDivisible_of_isInfinitelyDivisible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E] [OpensMeasurableSpace E]
    {μ : Measure E} (h : IsInfinitelyDivisible μ) : IsQuasiInfinitelyDivisible μ :=
  ⟨h.isProbabilityMeasure, μ, Measure.dirac 0, h, isInfinitelyDivisible_dirac_zero, fun z ↦ by
    simp [charFun_dirac]⟩

/-- The characteristic function of a quasi-infinitely divisible distribution on a second-countable
Borel real inner product space vanishes nowhere. -/
theorem IsQuasiInfinitelyDivisible.charFun_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} (h : IsQuasiInfinitelyDivisible μ) (z : E) : charFun μ z ≠ 0 := by
  obtain ⟨_, μ₁, μ₂, h₁, h₂, hdiv⟩ := h
  rw [hdiv z]
  exact div_ne_zero (h₁.charFun_ne_zero z) (h₂.charFun_ne_zero z)

/-- Every probability measure whose characteristic function equals
`exp (signedFiniteLevyExponent γ ν z)` is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {γ : E} {ν : SignedMeasure E}
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ν z)) :
    IsQuasiInfinitelyDivisible μ :=
  ⟨inferInstance, exists_isInfinitelyDivisible_charFun_eq_div_of_signedFiniteLevyExponent hchar⟩

/-- **Quasi-infinite divisibility criterion on $\mathbb{Z}^d$**: for any probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` (`d : ℕ` arbitrary) with `μ.support ⊆ intLattice d`, `μ` is
quasi-infinitely divisible if and only if `charFun μ` has no zeros on `EuclideanSpace ℝ (Fin d)`. -/
theorem isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    IsQuasiInfinitelyDivisible μ ↔ ∀ z : EuclideanSpace ℝ (Fin d), charFun μ z ≠ 0 := by
  refine ⟨fun h z ↦ h.charFun_ne_zero z, fun hne ↦ ?_⟩
  obtain ⟨⟨k, ν⟩, ⟨_, hchar⟩, _⟩ :=
    (charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice hμ).mp hne
  exact isQuasiInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent hchar

/-- Two-dimensional lattice pushforward `(3 / 4) • δ_(0, 0) + (1 / 4) • δ_(0, 2)` of
`twoPointQuasiID` along `y ↦ WithLp.toLp 2 ![0, y]` into `EuclideanSpace ℝ (Fin 2)`. -/
def twoPointQuasiIDFinTwo : Measure (EuclideanSpace ℝ (Fin 2)) :=
  twoPointQuasiID.map (fun y : ℝ ↦ WithLp.toLp 2 ![0, y])

/-- Definitional equation for `twoPointQuasiIDFinTwo`. -/
theorem twoPointQuasiIDFinTwo_def :
    twoPointQuasiIDFinTwo = twoPointQuasiID.map (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]) := by
  rfl

private theorem continuous_embedSecondCoord :
    Continuous (fun y : ℝ ↦ (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))) := by
  have heq : (fun y : ℝ ↦ (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))) =
      fun y ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext y i
    fin_cases i <;> simp
  rw [heq]
  exact continuous_id.smul continuous_const

/-- `twoPointQuasiIDFinTwo` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_twoPointQuasiIDFinTwo :
    IsProbabilityMeasure twoPointQuasiIDFinTwo :=
  (Measure.isProbabilityMeasure_map_iff continuous_embedSecondCoord.measurable.aemeasurable).mpr
    inferInstance

/-- `twoPointQuasiIDFinTwo` is supported in `intLattice 2`. -/
theorem support_twoPointQuasiIDFinTwo_subset_intLattice :
    twoPointQuasiIDFinTwo.support ⊆ intLattice 2 := by
  rw [support_subset_intLattice_iff, twoPointQuasiIDFinTwo_def,
    Measure.map_apply continuous_embedSecondCoord.measurable measurableSet_intLattice.compl,
    twoPointQuasiID_def, add_apply, smul_apply, smul_apply]
  have h0 : (WithLp.toLp 2 ![0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ intLattice 2 := by
    refine mem_intLattice_iff.mpr ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp
  have h2 : (WithLp.toLp 2 ![0, (2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ intLattice 2 := by
    refine mem_intLattice_iff.mpr ⟨![0, 2], ?_⟩
    ext i
    fin_cases i <;> simp
  have hm : MeasurableSet ((fun y : ℝ ↦ (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
      (intLattice 2)ᶜ) :=
    measurableSet_intLattice.compl.preimage continuous_embedSecondCoord.measurable
  rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem (by simp [h0]), Set.indicator_of_notMem (by simp [h2])]
  simp

/-- Characteristic function of `twoPointQuasiIDFinTwo` at `z : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem charFun_twoPointQuasiIDFinTwo (z : EuclideanSpace ℝ (Fin 2)) :
    charFun twoPointQuasiIDFinTwo z = charFun twoPointQuasiID (z 1) := by
  rw [twoPointQuasiIDFinTwo_def, charFun_apply, charFun_apply_real,
    integral_map continuous_embedSecondCoord.measurable.aemeasurable
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, mul_zero, zero_add, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]

/-- The characteristic function of `twoPointQuasiIDFinTwo` vanishes nowhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem charFun_twoPointQuasiIDFinTwo_ne_zero (z : EuclideanSpace ℝ (Fin 2)) :
    charFun twoPointQuasiIDFinTwo z ≠ 0 := by
  rw [charFun_twoPointQuasiIDFinTwo]
  exact charFun_twoPointQuasiID_ne_zero (z 1)

/-- **Positive witness on `Fin 2`**: `twoPointQuasiIDFinTwo` is quasi-infinitely divisible (hence
satisfies all four conditions of `tfae_charFun_ne_zero_of_intLattice`). -/
theorem isQuasiInfinitelyDivisible_twoPointQuasiIDFinTwo :
    IsQuasiInfinitelyDivisible twoPointQuasiIDFinTwo :=
  (isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice
    support_twoPointQuasiIDFinTwo_subset_intLattice).mpr charFun_twoPointQuasiIDFinTwo_ne_zero

/-- **Separating witness on `Fin 2`**: `twoPointQuasiIDFinTwo` is NOT infinitely divisible. -/
theorem not_isInfinitelyDivisible_twoPointQuasiIDFinTwo :
    ¬ IsInfinitelyDivisible twoPointQuasiIDFinTwo := by
  intro hid
  have hproj := hid.map_inner (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hmap_eq : twoPointQuasiIDFinTwo.map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) =
      twoPointQuasiID := by
    have hproj_meas : Measurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) := by
      fun_prop
    rw [twoPointQuasiIDFinTwo_def,
      Measure.map_map hproj_meas continuous_embedSecondCoord.measurable]
    have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) ∘
        fun y : ℝ ↦ (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))) = id := by
      ext y
      simp [EuclideanSpace.inner_single_left]
    rw [hcomp, Measure.map_id]
  rw [hmap_eq] at hproj
  exact not_isInfinitelyDivisible_twoPointQuasiID hproj

/-- Symmetric two-point $\mathbb{Z}^2$-supported Bernoulli law
`(1 / 2) • δ_(0, 0) + (1 / 2) • δ_(1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def bernoulliHalfFinTwo : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (DiscreteConvolution.intVec ![1, 0])

/-- Definitional equation for `bernoulliHalfFinTwo`. -/
theorem bernoulliHalfFinTwo_def :
    bernoulliHalfFinTwo =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (DiscreteConvolution.intVec ![1, 0]) := by
  rfl

/-- `bernoulliHalfFinTwo` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_bernoulliHalfFinTwo : IsProbabilityMeasure bernoulliHalfFinTwo where
  measure_univ := by
    rw [bernoulliHalfFinTwo_def, add_apply, smul_apply, smul_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- `bernoulliHalfFinTwo` is supported in `intLattice 2`. -/
theorem support_bernoulliHalfFinTwo_subset_intLattice :
    bernoulliHalfFinTwo.support ⊆ intLattice 2 := by
  rw [support_subset_intLattice_iff, bernoulliHalfFinTwo_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_intLattice.compl,
    Measure.dirac_apply' _ measurableSet_intLattice.compl,
    Set.indicator_of_notMem (not_not.mpr zero_mem_intLattice),
    Set.indicator_of_notMem (not_not.mpr (intVec_mem_intLattice _))]
  simp

/-- The characteristic function of `bernoulliHalfFinTwo` vanishes at `(π, 0)`. -/
theorem charFun_bernoulliHalfFinTwo_pi_zero :
    charFun bernoulliHalfFinTwo (WithLp.toLp 2 ![Real.pi, 0]) = 0 := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (⟪x, z₀⟫_ℝ * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (TauCeti.integrable_exp_inner_mul_I z₀).smul_measure (by norm_num)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (⟪x, z₀⟫_ℝ * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (DiscreteConvolution.intVec ![1, 0])) :=
    (TauCeti.integrable_exp_inner_mul_I z₀).smul_measure (by norm_num)
  rw [bernoulliHalfFinTwo_def, charFun_apply, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hin : ⟪DiscreteConvolution.intVec ![1, 0], z₀⟫_ℝ = Real.pi := by
    rw [DiscreteConvolution.inner_intVec, Fin.sum_univ_two]
    simp [z₀]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, hin,
    Complex.exp_pi_mul_I, Complex.real_smul, Complex.real_smul, hhalf]
  ring

/-- **Negative witness on `Fin 2`**: `bernoulliHalfFinTwo` is supported in `intLattice 2` yet is
NOT quasi-infinitely divisible because its characteristic function vanishes at `(π, 0)`. -/
theorem not_isQuasiInfinitelyDivisible_bernoulliHalfFinTwo :
    ¬ IsQuasiInfinitelyDivisible bernoulliHalfFinTwo := fun hq ↦
  hq.charFun_ne_zero (WithLp.toLp 2 ![Real.pi, 0]) charFun_bernoulliHalfFinTwo_pi_zero

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` showing that `IsNonzeroIntCompoundPoisson` is
satisfiable. -/
theorem exists_isNonzeroIntCompoundPoisson_finTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), IsNonzeroIntCompoundPoisson μ := by
  have htfae := tfae_charFun_ne_zero_of_intLattice support_twoPointQuasiIDFinTwo_subset_intLattice
  obtain ⟨_, μ₁, _, hμ₁, _, _⟩ := (htfae.out 1 3).mp charFun_twoPointQuasiIDFinTwo_ne_zero
  exact ⟨μ₁, hμ₁⟩

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: `bernoulliHalfFinTwo` does not satisfy
`IsNonzeroIntCompoundPoisson`. -/
theorem not_isNonzeroIntCompoundPoisson_bernoulliHalfFinTwo :
    ¬ IsNonzeroIntCompoundPoisson bernoulliHalfFinTwo := fun hcp ↦
  hcp.charFun_ne_zero (WithLp.toLp 2 ![Real.pi, 0]) charFun_bernoulliHalfFinTwo_pi_zero

end QuasiIDAndWitnesses

end Papers.arxiv_2011_08530

end
