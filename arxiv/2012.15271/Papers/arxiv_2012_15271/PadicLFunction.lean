module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Knospe, "A note on regularized
   Bernoulli distributions and p-adic Dirichlet expansions", arXiv:2012.15271
   (arXiv:2012.15271v1), https://arxiv.org/abs/2012.15271v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.BernoulliDistribution
public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import PaperLib.NumberTheory.Padics.KubotaLeopoldt
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2012_15271.AlternatingMeasure
public import Papers.arxiv_2012_15271.Characters
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Pseudomeasure

/-!
# Kubota--Leopoldt $p$-adic $L$-Functions: Mellin Representation and Special Values

This module defines the Kubota--Leopoldt $p$-adic $L$-function $L_p(s, \chi)$ for a Dirichlet
character $\chi$ modulo $p^m$ ($m \ge 0$, $p > 2$) via `AbstractMeasure.kubotaLeopoldtZeta p`
and proves the Mellin-transform representation and generalized Bernoulli special-value
interpolation from Section 1 of Heiko Knospe, *"A note on regularized Bernoulli distributions
and $p$-adic Dirichlet expansions"* (`arXiv:2012.15271v1`).

## Main declarations

* `Papers.arxiv_2012_15271.padicLFunction`,
  `Papers.arxiv_2012_15271.padicLFunctionPadic`,
  `Papers.arxiv_2012_15271.padicLFunction_changeLevel`: Kubota--Leopoldt $p$-adic $L$-function
  $L_p(s, \chi)$ for all $m \ge 0$ and its level-change invariance.
* `Papers.arxiv_2012_15271.mellinIntegrand`,
  `Papers.arxiv_2012_15271.padicLFunction_mellin_mul`,
  `Papers.arxiv_2012_15271.padicLFunction_mellin_eq`: regularized Bernoulli Mellin-transform
  identities in cleared-denominator and divided forms for all $m \ge 0$.
* `Papers.arxiv_2012_15271.teichmullerTwist`,
  `Papers.arxiv_2012_15271.padicLFunction_one_sub_nat`,
  `Papers.arxiv_2012_15271.padicLFunction_one_sub_nat_level`,
  `Papers.arxiv_2012_15271.padicLFunction_one_sub_nat_of_twist_eq_one`: special-value
  interpolation at $s = 1 - k$ ($k \ge 1$) in unified primitive-character, prime-power-level, and
  trivial-twist forms.

## Source correspondence

- `Bernoulli-p-adic-Dirichlet.tex` (`arXiv:2012.15271v1`,
  Section 1, lines 97–100):
  - Unnumbered Mellin display on line 98 (citing Washington, Theorem 12.2):
    `padicLFunction`, `mellinIntegrand`, `padicLFunction_mellin_mul`, `padicLFunction_mellin_eq`.
  - Unnumbered interpolation display on line 100 (citing Washington, Theorem 5.11):
    `teichmullerTwist`, `padicLFunction_one_sub_nat`, `padicLFunction_one_sub_nat_level`,
    `padicLFunction_one_sub_nat_of_twist_eq_one`.

## Formalization Notes

- For torsion choices such as $c = -1$ ($c \neq 1$, $p \nmid c$), the prefactor
  $1 - \chi(c)\langle c \rangle^{1-s}$ vanishes identically when $\chi(-1) = 1$ (see
  `README.md#formalization-notes`,
  item 2, and `erratum_sec1_c_neg_one_vanishes_denominator` in `DirichletExpansion.lean`).
  `padicLFunction_mellin_mul` states the unconditional cleared-denominator identity, and
  `padicLFunction_mellin_eq` adds the sharp nonvanishing hypothesis
  $1 - \chi(c)\langle c \rangle^{1-s} \neq 0$.
-/

public section

open Filter Topology ContinuousMap
open scoped AbstractMeasure

namespace Papers.arxiv_2012_15271

/-! ### 1. Definition and Mellin transform representation -/

section MellinTransform

/-- The Kubota--Leopoldt $p$-adic $L$-function $L_p(s, \chi) \in K$ for an odd prime $p \neq 2$,
a Dirichlet character $\chi$ modulo $p^m$ ($m \ge 0$), and $s \in \mathbb{Z}_p$, defined via
evaluation of `AbstractMeasure.kubotaLeopoldtZeta p` at `weightCharacter p hp2 χ s` for
$(\chi, s) \neq (1, 1)$ (and $0$ at the simple pole $(\chi, s) = (1, 1)$). -/
noncomputable def padicLFunction (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) : K := by
  classical
  exact if h : χ = 1 ∧ s = 1 then 0
    else (weightCharacter p hp2 χ s).extendedPseudoCharacterEval
      (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
      (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
      (fun h1 ↦ h ((weightCharacter_eq_one_iff hp2 χ s).mp h1))
      (AbstractMeasure.kubotaLeopoldtZeta p)

/-- Extension of $s \mapsto L_p(s, \chi)$ to $\mathbb{Q}_p$ (supported on the closed unit disc
$\mathbb{Z}_p = \{s \in \mathbb{Q}_p : \|s\|_p \le 1\}$) for analyticity and meromorphicity
statements. -/
noncomputable def padicLFunctionPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℚ_[p]) : K :=
  if hs : ‖s‖ ≤ 1 then padicLFunction p hp2 χ ⟨s, hs⟩ else 0

/-- Agreement of `padicLFunctionPadic` with `padicLFunction` on $\mathbb{Z}_p \subset \mathbb{Q}_p$.
-/
theorem padicLFunctionPadic_coe {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) :
    padicLFunctionPadic p hp2 χ (s : ℚ_[p]) = padicLFunction p hp2 χ s := by
  unfold padicLFunctionPadic
  split_ifs with hs
  · rfl
  · exact (hs (PadicInt.norm_le_one s)).elim

/-- Clearing-factor identity for `kubotaLeopoldtNumerator` at an arbitrary unit
$g \in \mathbb{Z}_p^\times$:
$$(1 - \psi_{\chi, s}(g)) L_p(s, \chi) = -\psi_{\chi, s}(\lambda_g)$$
for every $(\chi, s) \neq (1, 1)$. -/
theorem one_sub_weightCharacter_unit_mul_padicLFunction {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (hne : ¬ (χ = 1 ∧ s = 1)) (g : ℤ_[p]ˣ) :
    (1 - weightCharacter p hp2 χ s g) * padicLFunction p hp2 χ s =
      -((weightCharacter p hp2 χ s).extendedCharacterRingHom
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator g)) := by
  unfold padicLFunction
  classical
  split_ifs
  have hspec := (weightCharacter p hp2 χ s).extendedPseudoCharacterEval_spec
    (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
    (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
    (fun h1 ↦ hne ((weightCharacter_eq_one_iff hp2 χ s).mp h1))
    g (AbstractMeasure.kubotaLeopoldtZeta p)
  rw [AbstractMeasure.numerator_kubotaLeopoldtZeta] at hspec
  rw [← hspec]
  ring

/-- `padicLFunction` is invariant under `DirichletCharacter.changeLevel` along
$p^{m_1} \mid p^{m_2}$. -/
theorem padicLFunction_changeLevel {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m₁)) (s : ℤ_[p]) :
    padicLFunction p hp2 (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ) s =
      padicLFunction p hp2 χ s := by
  have : NeZero (p ^ m₂) := ⟨pow_ne_zero m₂ (Fact.out : p.Prime).ne_zero⟩
  have h1_iff :
      DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ = 1 ↔ χ = 1 :=
    DirichletCharacter.changeLevel_eq_one_iff (Nat.pow_dvd_pow p hm)
  by_cases hs : χ = 1 ∧ s = 1
  · rcases hs with ⟨rfl, rfl⟩
    have hchg : DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm)
        (1 : DirichletCharacter K (p ^ m₁)) = 1 := map_one _
    rw [hchg]
    unfold padicLFunction
    simp
  · have hs' : ¬ (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ = 1 ∧ s = 1) :=
      fun h ↦ hs ⟨h1_iff.mp h.1, h.2⟩
    have hw_ne : weightCharacter p hp2 χ s ≠ 1 :=
      fun h1 ↦ hs ((weightCharacter_eq_one_iff hp2 χ s).mp h1)
    have hex : ∃ g : ℤ_[p]ˣ, weightCharacter p hp2 χ s g ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hw_ne (ContinuousMonoidHom.ext hall)
    obtain ⟨g, hg⟩ := hex
    have hsub_ne : 1 - weightCharacter p hp2 χ s g ≠ 0 := sub_ne_zero.mpr hg.symm
    have hrel₁ := one_sub_weightCharacter_unit_mul_padicLFunction hp2 χ s hs g
    have hrel₂ := one_sub_weightCharacter_unit_mul_padicLFunction hp2
      (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm) χ) s hs' g
    rw [weightCharacter_changeLevel hp2 hm χ s] at hrel₂
    exact mul_left_cancel₀ hsub_ne (hrel₂.trans hrel₁.symm)

/-- Clearing-factor identity for the Mellin transform of `kubotaLeopoldtNumerator`:
$$(1 - \psi_{\chi, s}(c)) L_p(s, \chi) = -\psi_{\chi, s}(\lambda_c)$$
for every $c \in \mathbb{Z}$ with $p \nmid c$ and every $(\chi, s) \neq (1, 1)$. -/
theorem one_sub_weightCharacter_mul_padicLFunction {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (hne : ¬ (χ = 1 ∧ s = 1))
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (1 - weightCharacter p hp2 χ s (PadicInt.intUnit hc)) * padicLFunction p hp2 χ s =
      -((weightCharacter p hp2 χ s).extendedCharacterRingHom
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit hc))) :=
  one_sub_weightCharacter_unit_mul_padicLFunction hp2 χ s hne (PadicInt.intUnit hc)

/-- The continuous integrand $a \mapsto \chi(a)\omega(a)^{-1}\langle a \rangle^{-s}$ extended by
zero off $\mathbb{Z}_p^\times$, for any Dirichlet character $\chi$ modulo $p^m$ ($m \ge 0$). -/
noncomputable def mellinIntegrand (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) : C(ℤ_[p], K) :=
  let ω : DirichletCharacter K (p ^ 1) := teichmullerCharLevelOne p hp2 K
  zeroExtendClopen K (PadicInt.unitsClopen p)
    ((⟨fun u : ℤ_[p]ˣ ↦ liftDirichletChar χ u * (liftDirichletChar ω u)⁻¹ * principalPow p u (-s),
      (((liftDirichletChar χ).continuous.mul
        ((liftDirichletChar ω).continuous.inv₀ fun u ↦ by
          change liftDirichletChar ω u ≠ 0
          rw [liftDirichletChar_apply]
          exact ((Units.isUnit _).map ω).ne_zero)).mul
        (continuous_principalPow hp2 (-s)))⟩ : C(ℤ_[p]ˣ, K)).comp
      (PadicInt.unitsHomeomorphIsUnit p).symm)

/-- Regularized Bernoulli Mellin-transform identity in cleared-denominator form:
$$(1 - \chi(c)\langle c \rangle^{1-s}) L_p(s, \chi)
  = -\int_{\mathbb{Z}_p^\times} \chi\omega^{-1}(a)\langle a \rangle^{-s} \, dE_{1,c}(a)$$
for every $c \in \mathbb{Z}$ with $p \nmid c$, every $m \ge 0$, and every $(\chi, s) \neq (1, 1)$.
-/
theorem padicLFunction_mellin_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (hne : ¬ (χ = 1 ∧ s = 1))
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (1 - liftDirichletChar χ (PadicInt.intUnit hc) *
        principalPow p (PadicInt.intUnit hc) (1 - s)) *
      padicLFunction p hp2 χ s =
    -(AbstractMeasure.extendCoefficients
      (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
      (PadicInt.bernoulliRegMeasure p hp2 1 c hc)
      (mellinIntegrand p hp2 χ s)) := by
  have h1 := one_sub_weightCharacter_mul_padicLFunction hp2 χ s hne hc
  rw [weightCharacter_apply] at h1
  rw [h1]
  congr 1
  rw [ContinuousMonoidHom.extendedCharacterRingHom_apply,
    AbstractMeasure.kubotaLeopoldtNumerator_def,
    ← PadicInt.bernoulliRegMeasure_one_eq_mazur hp2 c hc]
  let ω : DirichletCharacter K (p ^ 1) := teichmullerCharLevelOne p hp2 K
  let g : C(ℤ_[p]ˣ, K) :=
    ⟨fun u : ℤ_[p]ˣ ↦ liftDirichletChar χ u * (liftDirichletChar ω u)⁻¹ * principalPow p u (-s),
      (((liftDirichletChar χ).continuous.mul
        ((liftDirichletChar ω).continuous.inv₀ fun u ↦ by
          change liftDirichletChar ω u ≠ 0
          rw [liftDirichletChar_apply]
          exact ((Units.isUnit _).map ω).ne_zero)).mul
        (continuous_principalPow hp2 (-s)))⟩
  have hstep := extendCoefficients_restrictUnits_inverseWeight (TauCeti.padicIntAlgebraMap p K)
    TauCeti.norm_padicIntAlgebraMap_le_one TauCeti.continuous_padicIntAlgebraMap
    (PadicInt.bernoulliRegMeasure p hp2 1 c hc) g
  have hunit :
      (⟨fun u : ℤ_[p]ˣ ↦ TauCeti.padicIntAlgebraMap p K (u : ℤ_[p]) * g u,
        (TauCeti.continuous_padicIntAlgebraMap.comp Units.continuous_val).mul g.continuous⟩ :
          C(ℤ_[p]ˣ, K)) =
      (weightCharacter p hp2 χ s : C(ℤ_[p]ˣ, K)) := by
    ext u
    dsimp only [g, ω, ContinuousMap.coe_mk]
    rw [weightCharacter_eq_teichmuller_twist hp2 χ s u]
    ring
  rw [hunit] at hstep
  exact hstep

/-- Divided Mellin-transform formula for $L_p(s, \chi)$ ($m \ge 0$): whenever
$1 - \chi(c)\langle c \rangle^{1-s} \neq 0$,
$$L_p(s, \chi) = \frac{-1}{1 - \chi(c)\langle c \rangle^{1-s}}
  \int_{\mathbb{Z}_p^\times} \chi\omega^{-1}(a)\langle a \rangle^{-s} \, dE_{1,c}(a).$$ -/
theorem padicLFunction_mellin_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p])
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (hdenom : 1 - liftDirichletChar χ (PadicInt.intUnit hc) *
      principalPow p (PadicInt.intUnit hc) (1 - s) ≠ 0) :
    padicLFunction p hp2 χ s =
      (-(1 - liftDirichletChar χ (PadicInt.intUnit hc) *
        principalPow p (PadicInt.intUnit hc) (1 - s))⁻¹) *
      AbstractMeasure.extendCoefficients
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (PadicInt.bernoulliRegMeasure p hp2 1 c hc)
        (mellinIntegrand p hp2 χ s) := by
  have hne : ¬ (χ = 1 ∧ s = 1) := by
    rintro ⟨rfl, rfl⟩
    apply hdenom
    rw [liftDirichletChar_one, sub_self, principalPow_zero, mul_one, sub_self]
  have hmellin := padicLFunction_mellin_mul hp2 χ s hne hc
  apply mul_left_cancel₀ hdenom
  rw [hmellin]
  set d : K :=
    1 - liftDirichletChar χ (PadicInt.intUnit hc) * principalPow p (PadicInt.intUnit hc) (1 - s)
  calc
    -(AbstractMeasure.extendCoefficients
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (PadicInt.bernoulliRegMeasure p hp2 1 c hc)
        (mellinIntegrand p hp2 χ s)) =
      -(d * d⁻¹) *
        AbstractMeasure.extendCoefficients
          (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
          (PadicInt.bernoulliRegMeasure p hp2 1 c hc)
          (mellinIntegrand p hp2 χ s) := by
      rw [mul_inv_cancel₀ hdenom, neg_one_mul]
    _ = d * (-d⁻¹ *
          AbstractMeasure.extendCoefficients
            (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
            (PadicInt.bernoulliRegMeasure p hp2 1 c hc)
            (mellinIntegrand p hp2 χ s)) := by ring

end MellinTransform

/-! ### 2. Special-value interpolation at $s = 1 - k$, $k \ge 1$ -/

section SpecialValues

private lemma algebraMap_rat_eq_padic_comp {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra ℚ K] (q : ℚ) :
    algebraMap ℚ K q = algebraMap ℚ_[p] K (algebraMap ℚ ℚ_[p] q) :=
  DFunLike.congr_fun
    (RingHom.ext_rat (algebraMap ℚ K) ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p]))) q

private lemma algebraMap_rat_eq_ratCast {K : Type*} [DivisionRing K] [CharZero K] [Algebra ℚ K]
    (q : ℚ) : algebraMap ℚ K q = (q : K) :=
  DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ K) (Rat.castHom K)) q

private lemma ne_one_sub_nat {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K : Type*} [CommMonoidWithZero K]
    (χ : DirichletCharacter K (p ^ m)) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (χ = 1 ∧ (1 - (k : ℤ_[p]) : ℤ_[p]) = 1) := by
  rintro ⟨_, hs1⟩
  have hk0 : (k : ℤ_[p]) = 0 := sub_eq_self.mp hs1
  have hkq : (k : ℚ_[p]) = 0 := by exact_mod_cast hk0
  have hknat : k = 0 := Nat.cast_eq_zero.mp hkq
  omega

private lemma sum_bernoulliDist_mul_char_eq_generalizedBernoulli {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) {K : Type*} [NormedField K] [Algebra ℚ K]
    (η : DirichletCharacter K (p ^ m)) (k : ℕ) :
    ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) =
      η.generalizedBernoulli k := by
  rw [DirichletCharacter.generalizedBernoulli_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a = 0
  · subst ha
    have hnonunit : ¬ IsUnit (0 : ZMod (p ^ m)) := by
      rw [isUnit_zero_iff]
      have hgt : 1 < p ^ m := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
      have : Nontrivial (ZMod (p ^ m)) := ZMod.nontrivial_iff.mpr hgt.ne'
      exact zero_ne_one
    rw [MulChar.map_nonunit η hnonunit, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim, PadicInt.bernoulliDist_def, map_mul,
      ← mul_assoc, mul_comm (η a), mul_assoc]
    congr 1
    push_cast
    rw [zpow_mul, zpow_natCast]

private lemma sum_bernoulliDist_mul_one_eq_bernoulli {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) {K : Type*} [NormedField K] [CharZero K] [Algebra ℚ K] {k : ℕ} (hk : 1 ≤ k) :
    ∑ a : ZMod (p ^ m),
        (1 : DirichletCharacter K (p ^ m)) a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) =
      (1 - (p : K) ^ (k - 1)) * (_root_.bernoulli k : K) := by
  have htot :
      ∑ a : ZMod (p ^ m), algebraMap ℚ K (PadicInt.bernoulliDist p k m a) =
        (_root_.bernoulli k : K) := by
    rw [← map_sum]
    have hsum0 := PadicInt.sum_bernoulliDist_of_le p k (Nat.zero_le m) (0 : ZMod (p ^ 0))
    have huniv : Finset.univ.filter (fun b : ZMod (p ^ m) ↦
        ZMod.castHom (pow_dvd_pow p (Nat.zero_le m)) (ZMod (p ^ 0)) b = 0) = Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    rw [huniv, PadicInt.bernoulliDist_zero_level] at hsum0
    rw [hsum0, algebraMap_rat_eq_ratCast]
  have hnonunit :
      ∑ a : ZMod (p ^ m),
        (if IsUnit a then (0 : K) else algebraMap ℚ K (PadicInt.bernoulliDist p k m a)) =
      (p : K) ^ (k - 1) * (_root_.bernoulli k : K) := by
    have h0 : ∑ a : ZMod (p ^ m),
        (if IsUnit a then (0 : K) else algebraMap ℚ K (PadicInt.bernoulliDist p k m a)) =
        ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ m) ↦
          ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 1)) a = 0),
          algebraMap ℚ K (PadicInt.bernoulliDist p k m a) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hiff : IsUnit a ↔ ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 1)) a ≠ 0 := by
        rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime, Ne, ZMod.castHom_apply,
          ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, pow_one,
          Nat.coprime_pow_right_iff (by omega : 0 < m), Nat.coprime_comm]
        exact (Fact.out : p.Prime).coprime_iff_not_dvd
      by_cases hu : IsUnit a
      · have hne : ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 1)) a ≠ 0 := hiff.mp hu
        simp only [hu, ↓reduceIte, hne]
      · have h0' : ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 1)) a = 0 := by
          by_contra hne
          exact hu (hiff.mpr hne)
        simp only [hu, ↓reduceIte, h0']
    rw [h0, ← map_sum]
    have hsum1 := PadicInt.sum_bernoulliDist_of_le p k hm (0 : ZMod (p ^ 1))
    rw [hsum1, PadicInt.bernoulliDist_def]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, pow_one,
      map_mul, map_zpow₀, map_natCast, one_mul, Nat.cast_one]
    rw [← Nat.cast_one (R := ℤ), ← Int.ofNat_sub hk, zpow_natCast, algebraMap_rat_eq_ratCast]
  have hadd :
      (∑ a : ZMod (p ^ m),
        (1 : DirichletCharacter K (p ^ m)) a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a)) +
      (∑ a : ZMod (p ^ m),
        (if IsUnit a then (0 : K) else algebraMap ℚ K (PadicInt.bernoulliDist p k m a))) =
      ∑ a : ZMod (p ^ m), algebraMap ℚ K (PadicInt.bernoulliDist p k m a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hu : IsUnit a
    · simp [MulChar.one_apply hu, hu]
    · simp [MulChar.map_nonunit _ hu, hu]
  rw [htot, hnonunit] at hadd
  calc
    ∑ a : ZMod (p ^ m),
        (1 : DirichletCharacter K (p ^ m)) a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) =
      (_root_.bernoulli k : K) - (p : K) ^ (k - 1) * (_root_.bernoulli k : K) :=
      eq_sub_of_add_eq hadd
    _ = (1 - (p : K) ^ (k - 1)) * (_root_.bernoulli k : K) := by ring

private lemma extendCoefficients_bernoulliRegMeasure_char {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [Algebra ℚ K]
    (η : DirichletCharacter K (p ^ m)) (k : ℕ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    AbstractMeasure.extendCoefficients
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (PadicInt.bernoulliRegMeasure p hp2 k c hc)
        (zeroExtendClopen K (PadicInt.unitsClopen p)
          ((liftDirichletChar η : C(ℤ_[p]ˣ, K)).comp (PadicInt.unitsHomeomorphIsUnit p).symm)) =
      (1 - liftDirichletChar η (PadicInt.intUnit hc) * (c : K) ^ k) *
        ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) := by
  let ν : D(ℤ_[p], K) :=
    AbstractMeasure.extendCoefficients
      (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
      (PadicInt.bernoulliRegMeasure p hp2 k c hc)
  let f : C(ℤ_[p], K) :=
    zeroExtendClopen K (PadicInt.unitsClopen p)
      ((liftDirichletChar η : C(ℤ_[p]ˣ, K)).comp (PadicInt.unitsHomeomorphIsUnit p).symm)
  have hf_eq : f = ∑ a : ZMod (p ^ m),
      η a • fiberIndicator ⟨PadicInt.toZModPow m, PadicInt.continuous_toZModPow m⟩ a := by
    ext x
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, fiberIndicator_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (PadicInt.toZModPow m x)]
    · simp only [↓reduceIte]
      by_cases hx : x ∈ PadicInt.unitsClopen p
      · have hunit_x : IsUnit x := (PadicInt.mem_unitsClopen p).mp hx
        have hsymm : (PadicInt.unitsHomeomorphIsUnit p).symm ⟨x, hx⟩ = hunit_x.unit := by
          apply Units.ext
          rw [PadicInt.unitsHomeomorphIsUnit_symm_apply]
          exact IsUnit.unit_spec hunit_x
        have hmod : ((PadicInt.unitsToZModPow m hunit_x.unit : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            PadicInt.toZModPow m x := by
          rw [PadicInt.coe_unitsToZModPow_apply, IsUnit.unit_spec]
        dsimp only [f]
        rw [zeroExtendClopen_apply_mem _ _ hx, ContinuousMap.comp_apply]
        change liftDirichletChar η ((PadicInt.unitsHomeomorphIsUnit p).symm ⟨x, hx⟩) =
          η (PadicInt.toZModPow m x)
        rw [hsymm, liftDirichletChar_apply, hmod]
      · dsimp only [f]
        rw [zeroExtendClopen_apply_not_mem _ _ hx]
        have hnotunit : ¬ IsUnit (PadicInt.toZModPow m x) := by
          intro hu
          rw [PadicInt.mem_unitsClopen, PadicInt.isUnit_iff] at hx
          have hdvd : (p : ℤ_[p]) ∣ x :=
            (PadicInt.norm_lt_one_iff_dvd x).mp (lt_of_le_of_ne (PadicInt.norm_le_one x) hx)
          have hp_dvd_val : p ∣ (PadicInt.toZModPow m x).val := by
            have h0 : PadicInt.toZModPow 1 x = 0 := by
              have hmap := map_dvd (PadicInt.toZModPow 1) hdvd
              have hp0 : PadicInt.toZModPow 1 (p : ℤ_[p]) = 0 := by
                rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
              rw [hp0, zero_dvd_iff] at hmap
              exact hmap
            have hcast := PadicInt.cast_toZModPow 1 m hm x
            rw [h0, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, pow_one] at hcast
            exact hcast
          rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow m x), ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < m), Nat.coprime_comm] at hu
          exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hu) hp_dvd_val
        exact (MulChar.map_nonunit η hnotunit).symm
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hsum_reg : ν f =
      ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliRegDist p k c m a) := by
    rw [hf_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    dsimp only [ν]
    rw [← AbstractMeasure.finiteProjection_apply,
      AbstractMeasure.finiteProjection_extendCoefficients,
      Finsupp.mapRange_apply, AbstractMeasure.finiteProjection_apply,
      TauCeti.padicIntAlgebraMap_apply, PadicInt.coe_bernoulliRegMeasure_fiberIndicator,
      algebraMap_rat_eq_padic_comp (p := p)]
    rfl
  rw [hsum_reg]
  let uc : (ZMod (p ^ m))ˣ := PadicInt.unitsToZModPow m (PadicInt.intUnit hc)
  have huc_val : (uc : ZMod (p ^ m)) = (c : ZMod (p ^ m)) := by
    dsimp only [uc]
    rw [PadicInt.coe_unitsToZModPow_apply, PadicInt.val_intUnit]
    simp [PadicInt.toZModPow]
  have hinv_uc : Ring.inverse (c : ZMod (p ^ m)) = ((uc⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
    rw [← huc_val, Ring.inverse_unit]
  have hreindex :
      (∑ a : ZMod (p ^ m),
        η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m (Ring.inverse (c : ZMod (p ^ m)) * a))) =
      liftDirichletChar η (PadicInt.intUnit hc) *
        ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Units.mulLeft uc⁻¹) _ _ fun a ↦ ?_
    simp only [Units.mulLeft_apply, hinv_uc, map_mul, liftDirichletChar_apply]
    dsimp only [uc]
    rw [← mul_assoc, ← mul_assoc (η _), ← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one, one_mul]
  calc
    ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliRegDist p k c m a) =
      (∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a)) -
        (c : K) ^ k *
          (∑ a : ZMod (p ^ m),
            η a * algebraMap ℚ K
              (PadicInt.bernoulliDist p k m (Ring.inverse (c : ZMod (p ^ m)) * a))) := by
      simp only [PadicInt.bernoulliRegDist_def, map_sub, map_mul, map_pow, map_intCast, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun a _ ↦ by ring)
    _ = (1 - liftDirichletChar η (PadicInt.intUnit hc) * (c : K) ^ k) *
          ∑ a : ZMod (p ^ m), η a * algebraMap ℚ K (PadicInt.bernoulliDist p k m a) := by
      rw [hreindex]
      ring

private lemma oneAddP_not_dvd (p : ℕ) [Fact p.Prime] : ¬ (p : ℤ) ∣ (1 + (p : ℤ)) := by
  intro hdvd
  have h1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_refl (p : ℤ))).mp hdvd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  omega

private lemma intUnit_oneAddP_eq (p : ℕ) [Fact p.Prime] :
    PadicInt.intUnit (oneAddP_not_dvd p) = AbstractMeasure.oneAddPUnit p := by
  apply Units.ext
  rw [PadicInt.val_intUnit, AbstractMeasure.val_oneAddPUnit]
  push_cast
  ring

private lemma one_sub_weightCharacter_oneAddP_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) {k : ℕ} (hk : 1 ≤ k) :
    1 - weightCharacter p hp2 χ (1 - (k : ℤ_[p])) (AbstractMeasure.oneAddPUnit p) ≠ 0 := by
  intro h0
  have h1 : weightCharacter p hp2 χ (1 - (k : ℤ_[p])) (AbstractMeasure.oneAddPUnit p) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hc_mem : AbstractMeasure.oneAddPUnit p ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_iff_norm]
    have hval : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
      rw [AbstractMeasure.val_oneAddPUnit]
      ring
    rw [hval]
    simp
  have hc_prin : principalUnit p (AbstractMeasure.oneAddPUnit p) = AbstractMeasure.oneAddPUnit p :=
    principalUnit_of_mem_unitsPrincipal_one hc_mem
  have hc_ord : (PadicInt.unitsToZModPow m (AbstractMeasure.oneAddPUnit p)) ^ (p ^ m) = 1 := by
    have hpow_mem : (AbstractMeasure.oneAddPUnit p) ^ (p ^ m) ∈ TauCeti.unitsPrincipal p m :=
      TauCeti.unitsPrincipal_antitone p (by omega : m ≤ 1 + m)
        (TauCeti.pow_pow_mem_unitsPrincipal (p := p) zero_lt_one hc_mem m)
    rw [← map_pow, TauCeti.unitsToZModPow_eq_one_iff]
    exact hpow_mem
  rw [weightCharacter_apply, sub_sub_cancel, principalPow_natCast hp2, hc_prin] at h1
  have hpow := congrArg (fun x : K ↦ x ^ (p ^ m)) h1
  rw [mul_pow, one_pow] at hpow
  have hchi_pow : (liftDirichletChar χ (AbstractMeasure.oneAddPUnit p)) ^ (p ^ m) = 1 := by
    rw [liftDirichletChar_apply, ← map_pow, ← Units.val_pow_eq_pow_val, hc_ord,
      Units.val_one, map_one]
  rw [hchi_pow, one_mul, ← pow_mul] at hpow
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  have hval_q :
      TauCeti.padicIntAlgebraMap p K ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) =
        algebraMap ℚ K (1 + (p : ℚ)) := by
    rw [TauCeti.padicIntAlgebraMap_apply, AbstractMeasure.val_oneAddPUnit,
      algebraMap_rat_eq_padic_comp (p := p)]
    push_cast
    rfl
  rw [hval_q, ← map_pow, ← map_one (algebraMap ℚ K)] at hpow
  have hq : (1 + (p : ℚ)) ^ (k * p ^ m) = 1 := (algebraMap ℚ K).injective hpow
  have hpos : 0 < k * p ^ m := Nat.mul_pos hk (pow_pos (Fact.out : p.Prime).pos m)
  have hp_q : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgt : (1 : ℚ) < (1 + (p : ℚ)) ^ (k * p ^ m) :=
    one_lt_pow₀ (by linarith) hpos.ne'
  exact hgt.ne' hq

private lemma liftDirichletChar_inv_pow {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K : Type*} [NormedField K] (ω : DirichletCharacter K (p ^ m)) (k : ℕ)
    (u : ℤ_[p]ˣ) :
    liftDirichletChar (ω⁻¹ ^ k) u = (liftDirichletChar ω u)⁻¹ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [liftDirichletChar_one]
  · rw [liftDirichletChar_apply, MulChar.pow_apply' _ hk, ← liftDirichletChar_apply,
      liftDirichletChar_inv_apply]

/-- The twisted Dirichlet character $\chi \omega^{-k}$ at the common modulus $p^{\max(m, 1)}$
for any prime-power level $m \ge 0$. -/
@[expose] noncomputable def teichmullerTwist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (k : ℕ) : DirichletCharacter K (p ^ max m 1) :=
  DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) χ *
    (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_right m 1))
      (teichmullerCharLevelOne p hp2 K))⁻¹ ^ k

/-- Unfolding of `teichmullerTwist`. -/
theorem teichmullerTwist_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (k : ℕ) :
    teichmullerTwist p hp2 χ k =
      DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) χ *
        (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_right m 1))
          (teichmullerCharLevelOne p hp2 K))⁻¹ ^ k :=
  rfl

private lemma oneAddP_weightCharacter_factor_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (k : ℕ) (hc : ¬ (p : ℤ) ∣ (1 + (p : ℤ))) :
    liftDirichletChar (teichmullerTwist p hp2 χ k) (PadicInt.intUnit hc) *
      ((1 + (p : ℤ) : ℤ) : K) ^ k =
    weightCharacter p hp2
      (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) χ)
      (1 - (k : ℤ_[p])) (PadicInt.intUnit hc) := by
  have h1p_mem : AbstractMeasure.oneAddPUnit p ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_iff_norm]
    have hval : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
      rw [AbstractMeasure.val_oneAddPUnit]
      ring
    rw [hval]
    simp
  have huc : PadicInt.intUnit hc = AbstractMeasure.oneAddPUnit p := by
    apply Units.ext
    rw [PadicInt.val_intUnit, AbstractMeasure.val_oneAddPUnit]
    push_cast
    ring
  rw [huc, teichmullerTwist_def,
    weightCharacter_one_sub_nat hp2 _ k (AbstractMeasure.oneAddPUnit p),
    liftDirichletChar_mul_apply, liftDirichletChar_inv_pow,
    liftDirichletChar_changeLevel (Nat.le_max_right m 1),
    liftDirichletChar_teichmullerCharLevelOne hp2,
    teichmullerUnit_of_mem_unitsPrincipal_one h1p_mem, Units.val_one, map_one, inv_one,
    one_pow, mul_one, AbstractMeasure.val_oneAddPUnit, TauCeti.padicIntAlgebraMap_apply]
  push_cast
  rfl

/-- Prime-power-level interpolation at $s = 1 - k$ ($k \ge 1$) for every $m \ge 0$:
$$L_p(1 - k, \chi) = -\frac{B_{k, \chi \omega^{-k}}}{k},$$
where $\chi\omega^{-k} = \mathrm{teichmullerTwist}\ p\ hp2\ \chi\ k$ lives at modulus
$p^{\max(m, 1)}$. -/
theorem padicLFunction_one_sub_nat_level {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CharZero K]
    (χ : DirichletCharacter K (p ^ m)) {k : ℕ} (hk : 1 ≤ k) :
    padicLFunction p hp2 χ (1 - (k : ℤ_[p])) =
      -((teichmullerTwist p hp2 χ k).generalizedBernoulli k) / (k : K) := by
  let χ' : DirichletCharacter K (p ^ max m 1) :=
    DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) χ
  let η : DirichletCharacter K (p ^ max m 1) := teichmullerTwist p hp2 χ k
  have hm_ge : 1 ≤ max m 1 := le_max_right m 1
  have hc := oneAddP_not_dvd p
  have huc := intUnit_oneAddP_eq p
  have hdenom_ne := one_sub_weightCharacter_oneAddP_ne_zero hp2 χ' hk
  rw [← huc] at hdenom_ne
  have hmellin := one_sub_weightCharacter_mul_padicLFunction hp2 χ' (1 - (k : ℤ_[p]))
    (ne_one_sub_nat χ' hk) hc
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hweight_meas := PadicInt.bernoulliRegMeasure_eq_weight hp2 hk (1 + (p : ℤ)) hc
  have hmeas_ext := extendCoefficients_bernoulliRegMeasure_char hp2 hm_ge η k hc
  have hnum_rel :
      (k : K) * ((weightCharacter p hp2 χ' (1 - (k : ℤ_[p]))).extendedCharacterRingHom
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit hc))) =
      (1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
        (η.generalizedBernoulli k) := by
    rw [ContinuousMonoidHom.extendedCharacterRingHom_apply,
      AbstractMeasure.kubotaLeopoldtNumerator_def,
      ← PadicInt.bernoulliRegMeasure_one_eq_mazur hp2 (1 + (p : ℤ)) hc]
    let g : C(ℤ_[p]ˣ, K) :=
      ⟨fun u : ℤ_[p]ˣ ↦
        liftDirichletChar η u *
          TauCeti.padicIntAlgebraMap p K ((u : ℤ_[p]) ^ (k - 1)),
        ((liftDirichletChar η).continuous.mul
          (TauCeti.continuous_padicIntAlgebraMap.comp
            (Units.continuous_val.pow (k - 1))))⟩
    have hstep := extendCoefficients_restrictUnits_inverseWeight (TauCeti.padicIntAlgebraMap p K)
      TauCeti.norm_padicIntAlgebraMap_le_one TauCeti.continuous_padicIntAlgebraMap
      (PadicInt.bernoulliRegMeasure p hp2 1 (1 + (p : ℤ)) hc) g
    have hunit :
        (⟨fun u : ℤ_[p]ˣ ↦ TauCeti.padicIntAlgebraMap p K (u : ℤ_[p]) * g u,
          (TauCeti.continuous_padicIntAlgebraMap.comp Units.continuous_val).mul g.continuous⟩ :
            C(ℤ_[p]ˣ, K)) =
        (weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) : C(ℤ_[p]ˣ, K)) := by
      ext u
      dsimp only [g, η, χ', ContinuousMap.coe_mk]
      rw [teichmullerTwist_def, weightCharacter_one_sub_nat hp2 _ k u,
        liftDirichletChar_mul_apply, liftDirichletChar_inv_pow,
        liftDirichletChar_changeLevel (Nat.le_max_right m 1)]
      have hpow : (u : ℤ_[p]) ^ k = (u : ℤ_[p]) * (u : ℤ_[p]) ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ']
      rw [hpow, map_mul]
      ring
    rw [hunit] at hstep
    rw [hstep]
    have hw := extendCoefficients_weight (TauCeti.padicIntAlgebraMap p K)
      TauCeti.norm_padicIntAlgebraMap_le_one TauCeti.continuous_padicIntAlgebraMap
      ((k : ℤ_[p]) • ContinuousMap.id ℤ_[p] ^ (k - 1))
      (PadicInt.bernoulliRegMeasure p hp2 1 (1 + (p : ℤ)) hc)
      (zeroExtendClopen K (PadicInt.unitsClopen p)
        ((liftDirichletChar η : C(ℤ_[p]ˣ, K)).comp (PadicInt.unitsHomeomorphIsUnit p).symm))
    rw [← hweight_meas] at hw
    have hprod :
        ((⟨TauCeti.padicIntAlgebraMap p K, TauCeti.continuous_padicIntAlgebraMap⟩ :
            C(ℤ_[p], K)).comp ((k : ℤ_[p]) • ContinuousMap.id ℤ_[p] ^ (k - 1))) *
          zeroExtendClopen K (PadicInt.unitsClopen p)
            ((liftDirichletChar η : C(ℤ_[p]ˣ, K)).comp (PadicInt.unitsHomeomorphIsUnit p).symm) =
        (k : K) • zeroExtendClopen K (PadicInt.unitsClopen p)
          (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm) := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.pow_apply, ContinuousMap.id_apply, smul_eq_mul,
        map_mul, map_natCast, map_pow]
      by_cases hx : x ∈ PadicInt.unitsClopen p
      · rw [zeroExtendClopen_apply_mem _ _ hx, zeroExtendClopen_apply_mem _ _ hx,
          ContinuousMap.comp_apply, ContinuousMap.comp_apply]
        dsimp only [g, ContinuousMap.coe_mk]
        have hsymm_val :
            (((PadicInt.unitsHomeomorphIsUnit p).symm ⟨x, hx⟩ : ℤ_[p]ˣ) : ℤ_[p]) = x :=
          PadicInt.unitsHomeomorphIsUnit_symm_apply p ⟨x, hx⟩
        rw [map_pow, hsymm_val]
        ring
      · rw [zeroExtendClopen_apply_not_mem _ _ hx, zeroExtendClopen_apply_not_mem _ _ hx]
        ring
    rw [hprod, map_smul, smul_eq_mul] at hw
    rw [← hw, hmeas_ext, sum_bernoulliDist_mul_char_eq_generalizedBernoulli hm_ge η k]
    rw [oneAddP_weightCharacter_factor_eq hp2 χ k hc]
  have hmul_k :
      (1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
        ((k : K) * padicLFunction p hp2 χ' (1 - (k : ℤ_[p]))) =
      (1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
        (-(η.generalizedBernoulli k)) := by
    calc
      (1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
          ((k : K) * padicLFunction p hp2 χ' (1 - (k : ℤ_[p]))) =
        (k : K) * ((1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
          padicLFunction p hp2 χ' (1 - (k : ℤ_[p]))) := by ring
      _ = -((k : K) * ((weightCharacter p hp2 χ' (1 - (k : ℤ_[p]))).extendedCharacterRingHom
            (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
            (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit hc)))) := by
          rw [hmellin]
          ring
      _ = (1 - weightCharacter p hp2 χ' (1 - (k : ℤ_[p])) (PadicInt.intUnit hc)) *
            (-(η.generalizedBernoulli k)) := by
          rw [hnum_rel]
          ring
  have hcancel : (k : K) * padicLFunction p hp2 χ' (1 - (k : ℤ_[p])) =
      -(η.generalizedBernoulli k) :=
    mul_left_cancel₀ hdenom_ne hmul_k
  rw [← padicLFunction_changeLevel hp2 (Nat.le_max_left m 1) χ (1 - (k : ℤ_[p]))]
  exact eq_div_of_mul_eq hk_ne (by rw [mul_comm]; exact hcancel)

/-- Special-value interpolation at $s = 1 - k$ ($k \ge 1$) for trivial twist
$\chi \omega^{-k} = \mathbf{1}$ (mod $p^{\max(m, 1)}$):
$$L_p(1 - k, \chi) = -(1 - p^{k-1}) \frac{B_k}{k}.$$ -/
theorem padicLFunction_one_sub_nat_of_twist_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) {k : ℕ} (hk : 1 ≤ k)
    (hη : teichmullerTwist p hp2 χ k = 1) :
    padicLFunction p hp2 χ (1 - (k : ℤ_[p])) =
      -(1 - (p : K) ^ (k - 1)) * ((_root_.bernoulli k : K) / (k : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  have hlevel := padicLFunction_one_sub_nat_level hp2 χ hk
  rw [hη] at hlevel
  have hm_ge : 1 ≤ max m 1 := le_max_right m 1
  have hsum :
      (1 : DirichletCharacter K (p ^ max m 1)).generalizedBernoulli k =
        (1 - (p : K) ^ (k - 1)) * (_root_.bernoulli k : K) := by
    rw [← sum_bernoulliDist_mul_char_eq_generalizedBernoulli hm_ge
        (1 : DirichletCharacter K (p ^ max m 1)) k,
      sum_bernoulliDist_mul_one_eq_bernoulli hm_ge hk]
  rw [hsum] at hlevel
  rw [hlevel]
  ring

private lemma generalizedBernoulli_changeLevel_prime_pow {p : ℕ} [Fact p.Prime] {f M : ℕ}
    (hm : 1 ≤ M) (hfM : f ∣ p ^ M) [NeZero f]
    {K : Type*} [NormedField K] [CharZero K]
    (η₀ : DirichletCharacter K f) {k : ℕ} (hk : 1 ≤ k) :
    (DirichletCharacter.changeLevel hfM η₀).generalizedBernoulli k =
      (1 - η₀ p * (p : K) ^ (k - 1)) * η₀.generalizedBernoulli k := by
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  obtain ⟨r, hrM, hfr⟩ := (Nat.dvd_prime_pow Fact.out).mp hfM
  subst hfr
  cases r with
  | zero =>
    have hη₀ : η₀ = 1 := DirichletCharacter.level_one' η₀ (pow_zero p)
    subst hη₀
    have hchg : DirichletCharacter.changeLevel hfM (1 : DirichletCharacter K (p ^ 0)) = 1 :=
      map_one _
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have h1_unit : ∀ x : ZMod (p ^ 0), IsUnit x := fun x ↦ by
      rw [Subsingleton.elim x (1 : ZMod (p ^ 0))]
      exact isUnit_one
    rw [hchg, ← sum_bernoulliDist_mul_char_eq_generalizedBernoulli hm
        (1 : DirichletCharacter K (p ^ M)) k,
      sum_bernoulliDist_mul_one_eq_bernoulli hm hk,
      MulChar.one_apply (h1_unit _), one_mul]
    rw [DirichletCharacter.generalizedBernoulli_def]
    have h0_sum :
        ∑ a : ZMod (p ^ 0),
          (1 : DirichletCharacter K (p ^ 0)) a *
            algebraMap ℚ K ((Polynomial.bernoulli k).eval ((if a = 0 then p ^ 0 else a.val : ℕ) /
              (p ^ 0 : ℕ))) =
          (_root_.bernoulli' k : K) := by
      rw [Fintype.sum_subsingleton _ (0 : ZMod (p ^ 0)), MulChar.one_apply (h1_unit _), one_mul,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, pow_zero, Nat.cast_one, div_one,
        Polynomial.bernoulli_eval_one, algebraMap_rat_eq_ratCast]
    have hfac0 : ((p ^ 0 : ℕ) : ℚ) ^ ((k : ℤ) - 1) = 1 := by simp
    rw [hfac0, map_one, one_mul, h0_sum]
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [bernoulli_one, bernoulli'_one]
    · rw [bernoulli_eq_bernoulli'_of_ne_one hk1]
  | succ r' =>
    have hr_ge : 1 ≤ r' + 1 := Nat.succ_le_succ (Nat.zero_le r')
    have hp_dvd : p ∣ p ^ (r' + 1) := dvd_pow_self p (Nat.succ_ne_zero r')
    have hnotcop : ¬ IsCoprime (p : ℤ) ((p ^ (r' + 1) : ℕ) : ℤ) := by
      intro hcop
      obtain ⟨u, v, huv⟩ := hcop
      have hp_dvd_rhs : (p : ℤ) ∣ u * (p : ℤ) + v * ((p ^ (r' + 1) : ℕ) : ℤ) :=
        dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd) _)
      rw [huv] at hp_dvd_rhs
      exact (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp hp_dvd_rhs)
    have hηp : η₀ (p : ZMod (p ^ (r' + 1))) = 0 := by
      simpa using (η₀.apply_eq_zero_iff (p : ℤ)).mpr hnotcop
    rw [hηp, zero_mul, sub_zero, one_mul,
      ← sum_bernoulliDist_mul_char_eq_generalizedBernoulli hm _ k,
      ← sum_bernoulliDist_mul_char_eq_generalizedBernoulli hr_ge η₀ k]
    have hproj (a : ZMod (p ^ M)) :
        (DirichletCharacter.changeLevel hfM η₀) a =
          η₀ (ZMod.castHom (pow_dvd_pow p hrM) (ZMod (p ^ (r' + 1))) a) := by
      by_cases ha : IsUnit a
      · lift a to (ZMod (p ^ M))ˣ using ha
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := η₀) hfM a]
        rfl
      · have hnot : ¬ IsUnit (ZMod.castHom (pow_dvd_pow p hrM) (ZMod (p ^ (r' + 1))) a) := by
          intro hu
          apply ha
          rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < M)]
          rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < r' + 1)] at hu
          exact hu
        rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ hnot]
    simp_rw [hproj]
    rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.castHom (pow_dvd_pow p hrM)
        (ZMod (p ^ (r' + 1)))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsum_fiber :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (p ^ M) ↦
            ZMod.castHom (pow_dvd_pow p hrM) (ZMod (p ^ (r' + 1))) x = a),
          η₀ (ZMod.castHom (pow_dvd_pow p hrM) (ZMod (p ^ (r' + 1))) x) *
            algebraMap ℚ K (PadicInt.bernoulliDist p k M x) =
        η₀ a * ∑ x ∈ Finset.univ.filter (fun x : ZMod (p ^ M) ↦
            ZMod.castHom (pow_dvd_pow p hrM) (ZMod (p ^ (r' + 1))) x = a),
          algebraMap ℚ K (PadicInt.bernoulliDist p k M x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hsum_fiber, ← map_sum, PadicInt.sum_bernoulliDist_of_le p k hrM a]

/-- Unified primitive-character interpolation at $s = 1 - k$ ($k \ge 1$) for every $m \ge 0$:
writing $\eta_0 = (\chi \omega^{-k})^{\mathrm{prim}}$ for the primitive Dirichlet character
associated to $\chi \omega^{-k} \pmod{p^{\max(m, 1)}}$ (of conductor $f \mid p^{\max(m, 1)}$),
$$L_p(1 - k, \chi) = -\left(1 - \eta_0(p) p^{k - 1}\right)
  \frac{B_{k, \eta_0}}{k}.$$ -/
theorem padicLFunction_one_sub_nat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CharZero K]
    (χ : DirichletCharacter K (p ^ m)) {k : ℕ} (hk : 1 ≤ k) :
    padicLFunction p hp2 χ (1 - (k : ℤ_[p])) =
      let η := teichmullerTwist p hp2 χ k;
      let _ : NeZero η.conductor := ⟨η.conductor_ne_zero⟩;
      -(1 - η.primitiveCharacter p * (p : K) ^ (k - 1)) *
        (η.primitiveCharacter.generalizedBernoulli k / (k : K)) := by
  dsimp only
  let : NeZero (teichmullerTwist p hp2 χ k).conductor :=
    ⟨(teichmullerTwist p hp2 χ k).conductor_ne_zero⟩
  have hlevel := padicLFunction_one_sub_nat_level hp2 χ hk
  have hchg : (teichmullerTwist p hp2 χ k).generalizedBernoulli k =
      (1 - (teichmullerTwist p hp2 χ k).primitiveCharacter p * (p : K) ^ (k - 1)) *
        (teichmullerTwist p hp2 χ k).primitiveCharacter.generalizedBernoulli k := by
    have hfac :=
      generalizedBernoulli_changeLevel_prime_pow (p := p) (le_max_right m 1)
        (teichmullerTwist p hp2 χ k).conductor_dvd_level
        (teichmullerTwist p hp2 χ k).primitiveCharacter hk
    rwa [DirichletCharacter.changeLevel_primitiveCharacter] at hfac
  rw [hchg] at hlevel
  rw [hlevel]
  ring

end SpecialValues

end Papers.arxiv_2012_15271
