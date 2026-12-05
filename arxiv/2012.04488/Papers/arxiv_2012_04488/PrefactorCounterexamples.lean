module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.TalagrandTwoLevel
public import Papers.arxiv_2012_04488.GridAndRegularity

/-!
# Small-Deviation Prefactor-1 Counterexamples for General Distributions

This module formalizes concrete finite-support probability distributions on $[0, 1]^2$ showing
that the literal prefactor-$1$ form of the weak concentration inequality (Theorem 3.2,
`\label{thm:weak}`, lines 290–297) and the general-distribution Azuma–Hoeffding remark in the
proof of Strong Concentration (Theorem 3.3, `\label{thm:strong}`, lines 330–332 and 351–359) fail
at small deviations $t > 0$, even for i.i.d. draws of size $n = 2$ and arbitrary exponential
constants $C > 0$:

1. `weak_concentration_prefactor_one_counterexample`: for every $n \ge 2$ and $C > 0$, an
   independent product distribution on $[0, 1]^2$ with median $M = 5/4$ and $t = 1/4$ gives
   $\Pr(|C_n - M| \ge t) = 1 > \exp(-t^2 / (C n^{2/3}))$.
2. `weak_concentration_prefactor_one_iid_counterexample`: for $n = 2$ i.i.d. uniform draws from
   $\{0, (1/2, 0)\} \subseteq [0, 1]^2$ with $M = 5/4$ and $t = 1/4$,
   $\Pr(|C_2 - M| \ge t) = 1 > \exp(-t^2 / (C \cdot 2^{2/3}))$.
3. `weak_concentration_general_domain_prefactor_one_counterexample` and
   `weak_concentration_general_domain_literal_counterexample`: for general domains
   $D \subseteq \mathbb{R}^d$ and any uniform upper bound $s \ge \sum_i r_{X_i}^2$,
   refutes the literal prefactor-$1$ general-domain bound
   $\Pr(|C_n - \mathrm{Med}(C_n)| \ge t) \le \exp(-t^2 / (C s))$ for every $C > 0$ and its
   exact $C = 1$ statement $\exp(-t^2 / s)$ of Theorem 3.2 (`\label{thm:weak}`, line 292).
4. `strong_concentration_prefactor_one_iid_counterexample`: for the same $n = 2$ i.i.d.
   distribution, $\mathbb{E}[C_2] = 5/4$ and at $t = 1/4$,
   $\Pr(|C_2 - \mathbb{E}[C_2]| \ge t) = 1 > \exp(-t^2 / (C \cdot 2^{1/3}))$.

## Main declarations

* `Papers.«arxiv-2012.04488».weak_concentration_prefactor_one_counterexample`
* `Papers.«arxiv-2012.04488».weak_concentration_prefactor_one_iid_counterexample`
* `Papers.«arxiv-2012.04488».weak_concentration_general_domain_prefactor_one_counterexample`
* `Papers.«arxiv-2012.04488».weak_concentration_general_domain_literal_counterexample`
* `Papers.«arxiv-2012.04488».strong_concentration_prefactor_one_iid_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - Objective `\label{eq:objective}` (line 152), Theorem 3.2 (`\label{thm:weak}`, lines 290–297),
    and Theorem 3.3 (`\label{thm:strong}`, lines 330–332) with its general-distribution proof
    remark (lines 351–359).

## Formalization Notes

See `Papers/arxiv-2012.04488/README.md` (`## Formalization Notes`).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma norm_sub_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

private noncomputable def twoPointRef : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]

private lemma twoPointRef_mem_unitSquare : twoPointRef ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  intro i
  fin_cases i
  · change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  · change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num

private lemma norm_twoPointRef_sub_zero : ‖twoPointRef - 0‖ = 1 / 2 := by
  rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : twoPointRef 0 = 1 / 2 := rfl
  have h1 : twoPointRef 1 = 0 := rfl
  rw [h0, h1, Real.norm_of_nonneg (by norm_num), norm_zero, zero_pow (by norm_num), add_zero,
    Real.sqrt_sq (by norm_num)]

private lemma twoPointRef_ne_zero : twoPointRef ≠ 0 := by
  intro h
  have hnorm := norm_twoPointRef_sub_zero
  rw [h, sub_self, norm_zero] at hnorm
  norm_num at hnorm

private noncomputable def twoPointMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac twoPointRef

private lemma twoPointMeasure_isProbabilityMeasure : IsProbabilityMeasure twoPointMeasure :=
  ⟨by
    rw [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩

private lemma twoPointMeasure_ae_mem_unitSquare :
    ∀ᵐ x ∂twoPointMeasure, x ∈ unitSquare := by
  rw [ae_iff]
  change twoPointMeasure unitSquareᶜ = 0
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ unitSquareᶜ := fun h ↦ h zero_mem_unitSquare
  have h1 : twoPointRef ∉ unitSquareᶜ := fun h ↦ h twoPointRef_mem_unitSquare
  rw [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_unitSquare.compl,
    Measure.dirac_apply' _ measurableSet_unitSquare.compl,
    Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, mul_zero, add_zero]

private lemma twoPointMeasure_singleton (p : EuclideanSpace ℝ (Fin 2))
    (hp : p = 0 ∨ p = twoPointRef) :
    twoPointMeasure {p} = (1 / 2 : ℝ≥0∞) := by
  rw [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rcases hp with rfl | rfl
  · rw [Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr twoPointRef_ne_zero),
      Pi.one_apply, mul_one, mul_zero, add_zero]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr twoPointRef_ne_zero.symm),
      Set.indicator_of_mem (Set.mem_singleton _),
      Pi.one_apply, mul_zero, mul_one, zero_add]

private lemma facilityLocationCost_eq_one_of_const_in_unitSquare {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX0 : ∀ i j : Fin n, X i = X j)
    (hmem : ∀ i, X i ∈ unitSquare) :
    facilityLocationCost X = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [facilityLocationCost_eq_indexed]
    refine le_antisymm ?_ (one_le_indexedFacilityLocationCost Finset.univ X)
    refine (indexedFacilityLocationCost_le_of_isAdmissible Finset.univ X
      isAdmissibleFacilitySet_singleton_zero).trans ?_
    simp [indexedFacilityCost_def]
  · let z : Fin n := ⟨0, hn⟩
    rw [facilityLocationCost_eq_indexed]
    refine le_antisymm ?_ (one_le_indexedFacilityLocationCost Finset.univ X)
    refine (indexedFacilityLocationCost_le_of_isAdmissible Finset.univ X
      (isAdmissibleFacilitySet_singleton (hmem z))).trans ?_
    rw [indexedFacilityCost_def, Finset.card_singleton, Nat.cast_one]
    have hzero : ∑ i : Fin n,
        Metric.infDist (X i) (↑({X z} : Finset _) : Set _) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hX0 i z, Finset.coe_singleton, Metric.infDist_singleton, dist_self]
    linarith

private lemma facilityLocationCost_eq_three_halves_of_two_point {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} {a b : Fin n} (hab : a ≠ b)
    (ha : X a = twoPointRef) (hb : X b = 0)
    (hother : ∀ i : Fin n, i ≠ a → X i = 0) :
    facilityLocationCost X = 3 / 2 := by
  have hub : facilityLocationCost X ≤ 3 / 2 := by
    rw [facilityLocationCost_eq_indexed]
    refine (indexedFacilityLocationCost_le_of_isAdmissible Finset.univ X
      isAdmissibleFacilitySet_singleton_zero).trans_eq ?_
    rw [indexedFacilityCost_def, Finset.card_singleton, Nat.cast_one,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hrest : ∑ i ∈ Finset.univ.erase a,
        Metric.infDist (X i)
          (↑({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _) : Set _) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hother i (Finset.mem_erase.mp hi).1, Finset.coe_singleton, Metric.infDist_singleton,
        dist_self]
    rw [hrest, add_zero, Finset.coe_singleton, Metric.infDist_singleton, dist_eq_norm, ha,
      norm_twoPointRef_sub_zero]
    norm_num
  have hlb : 3 / 2 ≤ facilityLocationCost X := by
    obtain ⟨F, hF_opt⟩ := exists_isOptimalTupleFacilitySet X
    obtain ⟨hF_adm, hF_eq⟩ := isOptimalTupleFacilitySet_iff.mp hF_opt
    obtain ⟨hF_ne, _⟩ := isAdmissibleFacilitySet_iff.mp hF_adm
    rw [← hF_eq, facilityCost_def]
    by_cases hcard : 2 ≤ F.card
    · have hcardR : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      have hsum_nn : 0 ≤ ∑ i : Fin n, Metric.infDist (X i) (↑F : Set _) :=
        Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg
      linarith
    · have hcard1 : F.card = 1 := Nat.le_antisymm (by omega) hF_ne.card_pos
      obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hpair : ‖X a - f‖ + ‖X b - f‖ ≤
          ∑ i : Fin n, Metric.infDist (X i) (↑({f} : Finset _) : Set _) := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i ↦ Metric.infDist (X i) (↑({f} : Finset _) : Set _))
          hsub fun _ _ _ ↦ Metric.infDist_nonneg
        rw [Finset.coe_singleton] at hle ⊢
        rwa [Finset.sum_pair hab, Metric.infDist_singleton, Metric.infDist_singleton,
          dist_eq_norm, dist_eq_norm] at hle
      have htri : (1 / 2 : ℝ) ≤ ‖X a - f‖ + ‖X b - f‖ := by
        rw [ha, hb, ← norm_twoPointRef_sub_zero, norm_sub_rev (0 : EuclideanSpace ℝ (Fin 2)) f]
        exact norm_sub_triangle twoPointRef f 0
      rw [Finset.card_singleton, Nat.cast_one]
      linarith
  exact le_antisymm hub hlb

private lemma box_pi_measure_eq_half {n : ℕ} (hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin 2)))
    (hν_sing : ∀ p, (p = 0 ∨ p = twoPointRef) → ν {p} = (1 / 2 : ℝ≥0∞))
    (p₀ : EuclideanSpace ℝ (Fin 2)) (hp₀ : p₀ = 0 ∨ p₀ = twoPointRef)
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2))) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ0 : μ ⟨0, hn⟩ = ν) (hμ_other : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → μ i = Measure.dirac 0) :
    (Measure.pi μ).real
      (Set.univ.pi fun i : Fin n ↦ if i = ⟨0, hn⟩ then {p₀} else ({0} : Set _)) = 1 / 2 := by
  let S : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = ⟨0, hn⟩ then {p₀} else {0}
  have hpi : (Measure.pi μ) (Set.univ.pi S) =
      ∏ i : Fin n, μ i (S i) := Measure.pi_pi μ S
  have hprod : ∏ i : Fin n, μ i (S i) = (1 / 2 : ℝ≥0∞) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), μ i (S i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi).1
      have hSi : S i = {0} := by
        dsimp only [S]
        split_ifs with h
        · exact absurd h hne
        · rfl
      rw [hSi, hμ_other i hne, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
    have hS0 : S ⟨0, hn⟩ = {p₀} := by
      dsimp only [S]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    rw [hrest, mul_one, hS0, hμ0, hν_sing p₀ hp₀]
  rw [Measure.real_def, hpi, hprod, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Counterexample showing that for every sample size `n ≥ 2` and every exponent constant `C > 0`,
Theorem 3.2 (`\label{thm:weak}`) fails with prefactor `1` (`exp (-t^2 / (C n^{2/3}))`) for
general independent distributions on $[0, 1]^2$ at small `t > 0`. -/
theorem weak_concentration_prefactor_one_counterexample {n : ℕ} (hn : 2 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    ∃ (μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, ∀ᵐ x ∂μ i, x ∈ unitSquare) ∧
      ∃ M t : ℝ, 0 < t ∧
        ((Measure.pi μ).map facilityLocationCost).IsMedian M ∧
        Real.exp (-(t ^ 2) / (C * (n : ℝ) ^ (2 / 3 : ℝ))) <
          (Measure.pi μ).real {X | t ≤ |facilityLocationCost X - M|} := by
  have hn_pos : 0 < n := by omega
  let a : Fin n := ⟨0, hn_pos⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [Fin.ext_iff, a, b]
  have hν_prob : IsProbabilityMeasure twoPointMeasure := twoPointMeasure_isProbabilityMeasure
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = a then twoPointMeasure else Measure.dirac 0
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]
    split_ifs <;> infer_instance
  have hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ unitSquare := fun i ↦ by
    dsimp only [μ]
    split_ifs
    · exact twoPointMeasure_ae_mem_unitSquare
    · rw [ae_iff]
      change Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) unitSquareᶜ = 0
      have h0c : (0 : EuclideanSpace ℝ (Fin 2)) ∉ unitSquareᶜ :=
        fun h ↦ h zero_mem_unitSquare
      rw [Measure.dirac_apply' _ measurableSet_unitSquare.compl,
        Set.indicator_of_notMem h0c]
  let S₀ : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = a then {0} else {0}
  let S₁ : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = a then {twoPointRef} else {0}
  let E₀ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi S₀
  let E₁ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi S₁
  have hE₀_meas : MeasurableSet E₀ :=
    MeasurableSet.univ_pi fun i ↦ by dsimp only [S₀]; split_ifs <;> exact measurableSet_singleton _
  have hE₁_meas : MeasurableSet E₁ :=
    MeasurableSet.univ_pi fun i ↦ by dsimp only [S₁]; split_ifs <;> exact measurableSet_singleton _
  have hμ_eq : μ ⟨0, hn_pos⟩ = twoPointMeasure := by
    dsimp only [μ, a]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hμ_ne : ∀ i : Fin n, i ≠ ⟨0, hn_pos⟩ → μ i = Measure.dirac 0 := fun i hi ↦ by
    dsimp only [μ, a]
    split_ifs with h
    · exact absurd h hi
    · rfl
  have hE₀_prob : (Measure.pi μ).real E₀ = 1 / 2 :=
    box_pi_measure_eq_half hn_pos twoPointMeasure twoPointMeasure_singleton 0 (Or.inl rfl) μ
      hμ_eq hμ_ne
  have hE₁_prob : (Measure.pi μ).real E₁ = 1 / 2 :=
    box_pi_measure_eq_half hn_pos twoPointMeasure twoPointMeasure_singleton twoPointRef (Or.inr rfl)
      μ hμ_eq hμ_ne
  have hE₀_cost : ∀ X ∈ E₀, facilityLocationCost X = 1 := fun X hX ↦ by
    have hX0 : ∀ i, X i = 0 := fun i ↦ by
      have hi := hX i (Set.mem_univ i)
      dsimp only [S₀] at hi
      split_ifs at hi <;> exact Set.mem_singleton_iff.mp hi
    exact facilityLocationCost_eq_one_of_const_in_unitSquare
      (fun i j ↦ by rw [hX0 i, hX0 j]) (fun i ↦ by rw [hX0 i]; exact zero_mem_unitSquare)
  have hE₁_cost : ∀ X ∈ E₁, facilityLocationCost X = 3 / 2 := fun X hX ↦ by
    have hXa : X a = twoPointRef := by
      have hi := hX a (Set.mem_univ a)
      dsimp only [S₁] at hi
      split_ifs at hi with h
      · exact Set.mem_singleton_iff.mp hi
      · exact absurd rfl h
    have hXother : ∀ i, i ≠ a → X i = 0 := fun i hi ↦ by
      have hmem := hX i (Set.mem_univ i)
      dsimp only [S₁] at hmem
      split_ifs at hmem with h
      · exact absurd h hi
      · exact Set.mem_singleton_iff.mp hmem
    exact facilityLocationCost_eq_three_halves_of_two_point hab hXa (hXother b hab.symm) hXother
  have hM : ((Measure.pi μ).map facilityLocationCost).IsMedian (5 / 4) := by
    rw [Measure.isMedian_iff]
    constructor
    · rw [Measure.real_def,
        Measure.map_apply (measurable_facilityLocationCost n) measurableSet_Iic,
        ← Measure.real_def]
      have hsub : E₀ ⊆ facilityLocationCost ⁻¹' Set.Iic (5 / 4) := fun X hX ↦ by
        change facilityLocationCost X ≤ 5 / 4
        rw [hE₀_cost X hX]
        norm_num
      linarith [hE₀_prob, measureReal_mono (μ := Measure.pi μ) hsub]
    · rw [Measure.real_def,
        Measure.map_apply (measurable_facilityLocationCost n) measurableSet_Ici,
        ← Measure.real_def]
      have hsub : E₁ ⊆ facilityLocationCost ⁻¹' Set.Ici (5 / 4) := fun X hX ↦ by
        change 5 / 4 ≤ facilityLocationCost X
        rw [hE₁_cost X hX]
        norm_num
      linarith [hE₁_prob, measureReal_mono (μ := Measure.pi μ) hsub]
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun X h0 h1 ↦ by
    have h0a := h0 a (Set.mem_univ a)
    have h1a := h1 a (Set.mem_univ a)
    dsimp only [S₀, S₁] at h0a h1a
    split_ifs at h0a h1a with h
    · exact twoPointRef_ne_zero ((Set.mem_singleton_iff.mp h1a).symm.trans
        (Set.mem_singleton_iff.mp h0a))
    · exact absurd rfl h
  have hsub_dev : E₀ ∪ E₁ ⊆ {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} := by
    rintro X (hX | hX)
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hE₀_cost X hX]
      norm_num
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hE₁_cost X hX]
      norm_num
  have hdev_ge :
      (1 : ℝ) ≤ (Measure.pi μ).real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} := by
    calc (1 : ℝ) = (Measure.pi μ).real E₀ + (Measure.pi μ).real E₁ := by
          rw [hE₀_prob, hE₁_prob]
          norm_num
      _ = (Measure.pi μ).real (E₀ ∪ E₁) := (measureReal_union hdisj hE₁_meas).symm
      _ ≤ (Measure.pi μ).real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} :=
          measureReal_mono hsub_dev
  have hexp_lt : Real.exp (-((1 / 4 : ℝ) ^ 2) / (C * (n : ℝ) ^ (2 / 3 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hden : 0 < C * (n : ℝ) ^ (2 / 3 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hnR _)
    exact div_neg_of_neg_of_pos (by norm_num) hden
  exact ⟨μ, hprob, hsupp, 5 / 4, 1 / 4, by norm_num, hM, hexp_lt.trans_le hdev_ge⟩

/-- Counterexample showing that even for i.i.d. points on $[0, 1]^2$ (`n = 2`), the literal
prefactor-1 weak concentration inequality (`exp (-t^2 / (C 2^{2/3}))`) fails for small `t > 0`. -/
theorem weak_concentration_prefactor_one_iid_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ unitSquare) ∧
      ∃ M t : ℝ, 0 < t ∧
        ((Measure.pi (fun _ : Fin 2 ↦ ν)).map facilityLocationCost).IsMedian M ∧
        Real.exp (-(t ^ 2) / (C * (2 : ℝ) ^ (2 / 3 : ℝ))) <
          (Measure.pi (fun _ : Fin 2 ↦ ν)).real {X | t ≤ |facilityLocationCost X - M|} := by
  have hν_prob : IsProbabilityMeasure twoPointMeasure := twoPointMeasure_isProbabilityMeasure
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ twoPointMeasure
  let box : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Set (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ Set.univ.pi fun i ↦ {p i}
  have hbox_meas : ∀ p, MeasurableSet (box p) := fun p ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hbox_prob : ∀ p, (∀ i, p i = 0 ∨ p i = twoPointRef) →
      (Measure.pi μ).real (box p) = 1 / 4 := fun p hp ↦ by
    have hpi : (Measure.pi μ) (box p) = ∏ i : Fin 2, twoPointMeasure {p i} := Measure.pi_pi μ _
    rw [Measure.real_def, hpi, Fin.prod_univ_two, twoPointMeasure_singleton (p 0) (hp 0),
      twoPointMeasure_singleton (p 1) (hp 1)]
    norm_num
  let p00 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
  let p11 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![twoPointRef, twoPointRef]
  let p01 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, twoPointRef]
  let p10 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![twoPointRef, 0]
  have hbox_mem : ∀ p X, X ∈ box p → X = p := fun p X hX ↦
    funext fun i ↦ Set.mem_singleton_iff.mp (hX i (Set.mem_univ i))
  have hc00 : facilityLocationCost p00 = 1 :=
    facilityLocationCost_eq_one_of_const_in_unitSquare
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> exact zero_mem_unitSquare)
  have hc11 : facilityLocationCost p11 = 1 :=
    facilityLocationCost_eq_one_of_const_in_unitSquare
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> exact twoPointRef_mem_unitSquare)
  have hc01 : facilityLocationCost p01 = 3 / 2 :=
    facilityLocationCost_eq_three_halves_of_two_point (a := 1) (b := 0) (by decide) rfl rfl
      fun i hi ↦ by
        fin_cases i
        · rfl
        · exact absurd rfl hi
  have hc10 : facilityLocationCost p10 = 3 / 2 :=
    facilityLocationCost_eq_three_halves_of_two_point (a := 0) (b := 1) (by decide) rfl rfl
      fun i hi ↦ by
        fin_cases i
        · exact absurd rfl hi
        · rfl
  have hp_mem : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      (a = 0 ∨ a = twoPointRef) → (b = 0 ∨ b = twoPointRef) →
      ∀ i : Fin 2, ![a, b] i = 0 ∨ ![a, b] i = twoPointRef := fun a b ha hb i ↦ by
    fin_cases i
    · exact ha
    · exact hb
  have hdisj_box : ∀ p q, p ≠ q → Disjoint (box p) (box q) := fun p q hpq ↦
    Set.disjoint_left.mpr fun X hXp hXq ↦ hpq ((hbox_mem p X hXp).symm.trans (hbox_mem q X hXq))
  have hp00_ne_11 : p00 ≠ p11 := fun h ↦ twoPointRef_ne_zero (congrFun h 0).symm
  have hp01_ne_10 : p01 ≠ p10 := fun h ↦ twoPointRef_ne_zero (congrFun h 0).symm
  have hEeq_prob : (Measure.pi μ).real (box p00 ∪ box p11) = 1 / 2 := by
    rw [measureReal_union (hdisj_box p00 p11 hp00_ne_11) (hbox_meas p11),
      hbox_prob p00 (hp_mem _ _ (Or.inl rfl) (Or.inl rfl)),
      hbox_prob p11 (hp_mem _ _ (Or.inr rfl) (Or.inr rfl))]
    norm_num
  have hEne_prob : (Measure.pi μ).real (box p01 ∪ box p10) = 1 / 2 := by
    rw [measureReal_union (hdisj_box p01 p10 hp01_ne_10) (hbox_meas p10),
      hbox_prob p01 (hp_mem _ _ (Or.inl rfl) (Or.inr rfl)),
      hbox_prob p10 (hp_mem _ _ (Or.inr rfl) (Or.inl rfl))]
    norm_num
  have hM : ((Measure.pi μ).map facilityLocationCost).IsMedian (5 / 4) := by
    rw [Measure.isMedian_iff]
    constructor
    · rw [Measure.real_def,
        Measure.map_apply (measurable_facilityLocationCost 2) measurableSet_Iic,
        ← Measure.real_def]
      have hsub : box p00 ∪ box p11 ⊆ facilityLocationCost ⁻¹' Set.Iic (5 / 4) := by
        rintro X (hX | hX)
        · change facilityLocationCost X ≤ 5 / 4
          rw [hbox_mem p00 X hX, hc00]; norm_num
        · change facilityLocationCost X ≤ 5 / 4
          rw [hbox_mem p11 X hX, hc11]; norm_num
      linarith [hEeq_prob, measureReal_mono (μ := Measure.pi μ) hsub]
    · rw [Measure.real_def,
        Measure.map_apply (measurable_facilityLocationCost 2) measurableSet_Ici,
        ← Measure.real_def]
      have hsub : box p01 ∪ box p10 ⊆ facilityLocationCost ⁻¹' Set.Ici (5 / 4) := by
        rintro X (hX | hX)
        · change 5 / 4 ≤ facilityLocationCost X
          rw [hbox_mem p01 X hX, hc01]; norm_num
        · change 5 / 4 ≤ facilityLocationCost X
          rw [hbox_mem p10 X hX, hc10]; norm_num
      linarith [hEne_prob, measureReal_mono (μ := Measure.pi μ) hsub]
  have hdisj_sides : Disjoint (box p00 ∪ box p11) (box p01 ∪ box p10) := by
    refine Set.disjoint_left.mpr fun X h1 h2 ↦ ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact twoPointRef_ne_zero
        (congrFun ((hbox_mem p00 X h1).symm.trans (hbox_mem p01 X h2)) 1).symm
    · exact twoPointRef_ne_zero
        (congrFun ((hbox_mem p00 X h1).symm.trans (hbox_mem p10 X h2)) 0).symm
    · exact twoPointRef_ne_zero (congrFun ((hbox_mem p11 X h1).symm.trans (hbox_mem p01 X h2)) 0)
    · exact twoPointRef_ne_zero (congrFun ((hbox_mem p11 X h1).symm.trans (hbox_mem p10 X h2)) 1)
  have hsub_dev : (box p00 ∪ box p11) ∪ (box p01 ∪ box p10) ⊆
      {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} := by
    rintro X ((hX | hX) | (hX | hX))
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hbox_mem p00 X hX, hc00]; norm_num
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hbox_mem p11 X hX, hc11]; norm_num
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hbox_mem p01 X hX, hc01]; norm_num
    · change (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|
      rw [hbox_mem p10 X hX, hc10]; norm_num
  have hdev_ge :
      (1 : ℝ) ≤ (Measure.pi μ).real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} := by
    calc (1 : ℝ) = (Measure.pi μ).real (box p00 ∪ box p11) +
            (Measure.pi μ).real (box p01 ∪ box p10) := by
          rw [hEeq_prob, hEne_prob]; norm_num
      _ = (Measure.pi μ).real ((box p00 ∪ box p11) ∪ (box p01 ∪ box p10)) :=
          (measureReal_union hdisj_sides ((hbox_meas p01).union (hbox_meas p10))).symm
      _ ≤ (Measure.pi μ).real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - 5 / 4|} :=
          measureReal_mono hsub_dev
  have hexp_lt : Real.exp (-((1 / 4 : ℝ) ^ 2) / (C * (2 : ℝ) ^ (2 / 3 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hden : 0 < C * (2 : ℝ) ^ (2 / 3 : ℝ) :=
      mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
    exact div_neg_of_neg_of_pos (by norm_num) hden
  exact ⟨twoPointMeasure, hν_prob, twoPointMeasure_ae_mem_unitSquare, 5 / 4, 1 / 4, by norm_num,
    hM, hexp_lt.trans_le hdev_ge⟩

/-- Counterexample showing that for general domains $D \subseteq \mathbb{R}^d$ and any uniform
upper bound $s \ge \sum_{i} r_{X_i}^2$, the literal prefactor-$1$ form of Theorem 3.2
(`\label{thm:weak}`), $\Pr(|C_n - \mathrm{Med}(C_n)| \ge t) \le \exp(-t^2 / (C s))$, fails for
every constant $C > 0$ at small $t > 0$ (witnessed on $D = [0, 1]^2 \subseteq \mathbb{R}^2$ with
$n = 2$, $s = 2$, and i.i.d. draws from `{0, (1/2, 0)}`). -/
theorem weak_concentration_general_domain_prefactor_one_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (d n : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      0 < n ∧ 0 < s ∧
      (∀ X : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, X i ∈ D) →
        ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ s) ∧
      ∃ (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsProbabilityMeasure (μ i)) ∧
        (∀ i, ∀ᵐ x ∂μ i, x ∈ D) ∧
        ∃ M t : ℝ, 0 < t ∧
          ((Measure.pi μ).map (facilityLocationCostIn D)).IsMedian M ∧
          Real.exp (-(t ^ 2) / (C * s)) <
            (Measure.pi μ).real {X | t ≤ |facilityLocationCostIn D X - M|} := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hC' : 0 < C * 2 / (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  obtain ⟨ν, hν_prob, hν_supp, M, t, ht, hM, hlt⟩ :=
    weak_concentration_prefactor_one_iid_counterexample hC'
  have hEqCost : (facilityLocationCost : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ) =
      facilityLocationCostIn unitSquare := funext facilityLocationCost_eq_in
  have hs_bound : ∀ X : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, X i ∈ unitSquare) →
      ∑ i : Fin 2, (pointRadius X (X i)) ^ 2 ≤ 2 := fun X _ ↦ by
    calc ∑ i : Fin 2, (pointRadius X (X i)) ^ 2
        ≤ ∑ _i : Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnn : 0 ≤ pointRadius X (X i) := pointRadius_nonneg X (X i)
          have hle : pointRadius X (X i) ≤ 1 := pointRadius_le_one X i
          nlinarith
      _ = 2 := by simp
  have hmul : C * 2 / (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = C * 2 :=
    div_mul_cancel₀ (C * 2) hpow.ne'
  rw [hmul, hEqCost] at hlt
  rw [hEqCost] at hM
  exact ⟨2, 2, unitSquare, 2, by norm_num, by norm_num, hs_bound,
    fun _ ↦ ν, fun _ ↦ hν_prob, fun _ ↦ hν_supp, M, t, ht, hM, hlt⟩

/-- Literal specialization (`C = 1`) of
`weak_concentration_general_domain_prefactor_one_counterexample`: refutes the verbatim
prefactor-$1$ general-domain bound $\Pr(|C_n - \mathrm{Med}(C_n)| \ge t) \le e^{-t^2 / s}$
of Theorem 3.2 (`\label{thm:weak}`). -/
theorem weak_concentration_general_domain_literal_counterexample :
    ∃ (d n : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      0 < n ∧ 0 < s ∧
      (∀ X : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, X i ∈ D) →
        ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ s) ∧
      ∃ (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsProbabilityMeasure (μ i)) ∧
        (∀ i, ∀ᵐ x ∂μ i, x ∈ D) ∧
        ∃ M t : ℝ, 0 < t ∧
          ((Measure.pi μ).map (facilityLocationCostIn D)).IsMedian M ∧
          Real.exp (-(t ^ 2) / s) <
            (Measure.pi μ).real {X | t ≤ |facilityLocationCostIn D X - M|} := by
  simpa only [one_mul] using
    weak_concentration_general_domain_prefactor_one_counterexample one_pos

/-- Counterexample showing that for general i.i.d. distributions on $[0, 1]^2$ (proof of
Theorem 3.3, `\label{thm:strong}`), concentration around the expectation $\mathbb{E}[C_n]$ cannot
hold with prefactor `1` for small $t > 0$ (even for `n = 2` and any constant $C > 0$). -/
theorem strong_concentration_prefactor_one_iid_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ unitSquare) ∧
      ∃ t : ℝ, 0 < t ∧
        Real.exp (-(t ^ 2) / (C * (2 : ℝ) ^ (1 / 3 : ℝ))) <
          (Measure.pi (fun _ : Fin 2 ↦ ν)).real
            {X | t ≤ |facilityLocationCost X -
              ∫ X', facilityLocationCost X' ∂Measure.pi (fun _ : Fin 2 ↦ ν)|} := by
  have hν_prob : IsProbabilityMeasure twoPointMeasure := twoPointMeasure_isProbabilityMeasure
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin 2 ↦ twoPointMeasure)
  let box : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Set (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ Set.univ.pi fun i ↦ {p i}
  have hbox_meas : ∀ p, MeasurableSet (box p) := fun p ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hbox_real : ∀ p, (∀ i, p i = 0 ∨ p i = twoPointRef) → P.real (box p) = 1 / 4 :=
    fun p hp ↦ by
      have hpi : P (box p) = ∏ i : Fin 2, twoPointMeasure {p i} := Measure.pi_pi _ _
      rw [Measure.real_def, hpi, Fin.prod_univ_two, twoPointMeasure_singleton (p 0) (hp 0),
        twoPointMeasure_singleton (p 1) (hp 1)]
      norm_num
  let p00 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
  let p11 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![twoPointRef, twoPointRef]
  let p01 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, twoPointRef]
  let p10 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![twoPointRef, 0]
  have hp_mem : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      (a = 0 ∨ a = twoPointRef) → (b = 0 ∨ b = twoPointRef) →
      ∀ i : Fin 2, ![a, b] i = 0 ∨ ![a, b] i = twoPointRef := fun a b ha hb i ↦ by
    fin_cases i
    · exact ha
    · exact hb
  have hbox_mem : ∀ p X, X ∈ box p → X = p := fun p X hX ↦
    funext fun i ↦ Set.mem_singleton_iff.mp (hX i (Set.mem_univ i))
  have hc00 : facilityLocationCost p00 = 1 :=
    facilityLocationCost_eq_one_of_const_in_unitSquare
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> exact zero_mem_unitSquare)
  have hc11 : facilityLocationCost p11 = 1 :=
    facilityLocationCost_eq_one_of_const_in_unitSquare
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> exact twoPointRef_mem_unitSquare)
  have hc01 : facilityLocationCost p01 = 3 / 2 :=
    facilityLocationCost_eq_three_halves_of_two_point (a := 1) (b := 0) (by decide) rfl rfl
      fun i hi ↦ by
        fin_cases i
        · rfl
        · exact absurd rfl hi
  have hc10 : facilityLocationCost p10 = 3 / 2 :=
    facilityLocationCost_eq_three_halves_of_two_point (a := 0) (b := 1) (by decide) rfl rfl
      fun i hi ↦ by
        fin_cases i
        · exact absurd rfl hi
        · rfl
  have hdisj_box : ∀ p q, p ≠ q → Disjoint (box p) (box q) := fun p q hpq ↦
    Set.disjoint_left.mpr fun X hXp hXq ↦ hpq ((hbox_mem p X hXp).symm.trans (hbox_mem q X hXq))
  have hp00_11 : p00 ≠ p11 := fun h ↦ twoPointRef_ne_zero (congrFun h 0).symm
  have hp00_01 : p00 ≠ p01 := fun h ↦ twoPointRef_ne_zero (congrFun h 1).symm
  have hp00_10 : p00 ≠ p10 := fun h ↦ twoPointRef_ne_zero (congrFun h 0).symm
  have hp11_01 : p11 ≠ p01 := fun h ↦ twoPointRef_ne_zero (congrFun h 0)
  have hp11_10 : p11 ≠ p10 := fun h ↦ twoPointRef_ne_zero (congrFun h 1)
  have hp01_10 : p01 ≠ p10 := fun h ↦ twoPointRef_ne_zero (congrFun h 0).symm
  let U : Set (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    box p00 ∪ box p11 ∪ box p01 ∪ box p10
  have hU_meas : MeasurableSet U :=
    (((hbox_meas p00).union (hbox_meas p11)).union (hbox_meas p01)).union (hbox_meas p10)
  have hPU_real : P.real U = 1 := by
    have hd01 : Disjoint (box p00) (box p11) := hdisj_box p00 p11 hp00_11
    have hd2 : Disjoint (box p00 ∪ box p11) (box p01) :=
      Disjoint.union_left (hdisj_box p00 p01 hp00_01) (hdisj_box p11 p01 hp11_01)
    have hd3 : Disjoint (box p00 ∪ box p11 ∪ box p01) (box p10) :=
      Disjoint.union_left (Disjoint.union_left (hdisj_box p00 p10 hp00_10)
        (hdisj_box p11 p10 hp11_10)) (hdisj_box p01 p10 hp01_10)
    rw [show U = (box p00 ∪ box p11 ∪ box p01) ∪ box p10 by rfl,
      measureReal_union hd3 (hbox_meas p10),
      measureReal_union hd2 (hbox_meas p01),
      measureReal_union hd01 (hbox_meas p11),
      hbox_real p00 (hp_mem _ _ (Or.inl rfl) (Or.inl rfl)),
      hbox_real p11 (hp_mem _ _ (Or.inr rfl) (Or.inr rfl)),
      hbox_real p01 (hp_mem _ _ (Or.inl rfl) (Or.inr rfl)),
      hbox_real p10 (hp_mem _ _ (Or.inr rfl) (Or.inl rfl))]
    norm_num
  have hU_one : P U = 1 := by
    rwa [Measure.real_def, ENNReal.toReal_eq_one_iff] at hPU_real
  have hU_ae : ∀ᵐ X ∂P, X ∈ U := by
    rw [ae_iff]
    change P Uᶜ = 0
    rw [measure_compl hU_meas (measure_ne_top _ _), measure_univ, hU_one, tsub_self]
  let s : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun X ↦
    ((box p00).indicator (fun _ ↦ (1 : ℝ)) X + (box p11).indicator (fun _ ↦ (1 : ℝ)) X) +
      ((box p01).indicator (fun _ ↦ (3 / 2 : ℝ)) X +
        (box p10).indicator (fun _ ↦ (3 / 2 : ℝ)) X)
  have hs_ae : facilityLocationCost =ᵐ[P] s := by
    filter_upwards [hU_ae] with X hX
    have hmem_self : ∀ p, p ∈ box p := fun p _ _ ↦ Set.mem_singleton _
    rcases hX with ((h00 | h11) | h01) | h10
    · dsimp only [s]
      rw [hbox_mem p00 X h00, hc00, Set.indicator_of_mem (hmem_self p00),
        Set.indicator_of_notMem (fun h ↦ hp00_11 (hbox_mem p11 p00 h)),
        Set.indicator_of_notMem (fun h ↦ hp00_01 (hbox_mem p01 p00 h)),
        Set.indicator_of_notMem (fun h ↦ hp00_10 (hbox_mem p10 p00 h))]
      norm_num
    · dsimp only [s]
      rw [hbox_mem p11 X h11, hc11, Set.indicator_of_mem (hmem_self p11),
        Set.indicator_of_notMem (fun h ↦ hp00_11.symm (hbox_mem p00 p11 h)),
        Set.indicator_of_notMem (fun h ↦ hp11_01 (hbox_mem p01 p11 h)),
        Set.indicator_of_notMem (fun h ↦ hp11_10 (hbox_mem p10 p11 h))]
      norm_num
    · dsimp only [s]
      rw [hbox_mem p01 X h01, hc01, Set.indicator_of_mem (hmem_self p01),
        Set.indicator_of_notMem (fun h ↦ hp00_01.symm (hbox_mem p00 p01 h)),
        Set.indicator_of_notMem (fun h ↦ hp11_01.symm (hbox_mem p11 p01 h)),
        Set.indicator_of_notMem (fun h ↦ hp01_10 (hbox_mem p10 p01 h))]
      norm_num
    · dsimp only [s]
      rw [hbox_mem p10 X h10, hc10, Set.indicator_of_mem (hmem_self p10),
        Set.indicator_of_notMem (fun h ↦ hp00_10.symm (hbox_mem p00 p10 h)),
        Set.indicator_of_notMem (fun h ↦ hp11_10.symm (hbox_mem p11 p10 h)),
        Set.indicator_of_notMem (fun h ↦ hp01_10.symm (hbox_mem p01 p10 h))]
      norm_num
  have hint_box : ∀ (p : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      Integrable ((box p).indicator (fun _ ↦ c)) P := fun p c ↦
    (integrable_const c).indicator (hbox_meas p)
  have hmean : ∫ X, facilityLocationCost X ∂P = 5 / 4 := by
    have hmean1 : ∫ X, ((box p00).indicator (fun _ ↦ (1 : ℝ)) X +
        (box p11).indicator (fun _ ↦ (1 : ℝ)) X) ∂P = 1 / 2 := by
      rw [integral_add (hint_box p00 1) (hint_box p11 1),
        integral_indicator_const _ (hbox_meas p00),
        integral_indicator_const _ (hbox_meas p11),
        hbox_real p00 (hp_mem _ _ (Or.inl rfl) (Or.inl rfl)),
        hbox_real p11 (hp_mem _ _ (Or.inr rfl) (Or.inr rfl))]
      norm_num
    have hmean2 : ∫ X, ((box p01).indicator (fun _ ↦ (3 / 2 : ℝ)) X +
        (box p10).indicator (fun _ ↦ (3 / 2 : ℝ)) X) ∂P = 3 / 4 := by
      rw [integral_add (hint_box p01 (3 / 2)) (hint_box p10 (3 / 2)),
        integral_indicator_const _ (hbox_meas p01),
        integral_indicator_const _ (hbox_meas p10),
        hbox_real p01 (hp_mem _ _ (Or.inl rfl) (Or.inr rfl)),
        hbox_real p10 (hp_mem _ _ (Or.inr rfl) (Or.inl rfl))]
      norm_num
    have hint1 : Integrable (fun X ↦ (box p00).indicator (fun _ ↦ (1 : ℝ)) X +
        (box p11).indicator (fun _ ↦ (1 : ℝ)) X) P :=
      (hint_box p00 1).add (hint_box p11 1)
    have hint2 : Integrable (fun X ↦ (box p01).indicator (fun _ ↦ (3 / 2 : ℝ)) X +
        (box p10).indicator (fun _ ↦ (3 / 2 : ℝ)) X) P :=
      (hint_box p01 (3 / 2)).add (hint_box p10 (3 / 2))
    rw [integral_congr_ae hs_ae]
    change ∫ X, (fun X ↦ (box p00).indicator (fun _ ↦ (1 : ℝ)) X +
        (box p11).indicator (fun _ ↦ (1 : ℝ)) X) X +
      (fun X ↦ (box p01).indicator (fun _ ↦ (3 / 2 : ℝ)) X +
        (box p10).indicator (fun _ ↦ (3 / 2 : ℝ)) X) X ∂P = 5 / 4
    rw [integral_add hint1 hint2, hmean1, hmean2]
    norm_num
  have hsub_dev :
      U ⊆ {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X - ∫ X', facilityLocationCost X' ∂P|} := by
    intro X hX
    change (1 / 4 : ℝ) ≤ |facilityLocationCost X - ∫ X', facilityLocationCost X' ∂P|
    rw [hmean]
    rcases hX with ((h00 | h11) | h01) | h10
    · rw [hbox_mem p00 X h00, hc00]; norm_num
    · rw [hbox_mem p11 X h11, hc11]; norm_num
    · rw [hbox_mem p01 X h01, hc01]; norm_num
    · rw [hbox_mem p10 X h10, hc10]; norm_num
  have hdev_ge : (1 : ℝ) ≤ P.real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X -
      ∫ X', facilityLocationCost X' ∂P|} := by
    calc (1 : ℝ) = P.real U := hPU_real.symm
      _ ≤ P.real {X | (1 / 4 : ℝ) ≤ |facilityLocationCost X -
            ∫ X', facilityLocationCost X' ∂P|} := measureReal_mono hsub_dev
  have hexp_lt : Real.exp (-((1 / 4 : ℝ) ^ 2) / (C * (2 : ℝ) ^ (1 / 3 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hden : 0 < C * (2 : ℝ) ^ (1 / 3 : ℝ) :=
      mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
    exact div_neg_of_neg_of_pos (by norm_num) hden
  exact ⟨twoPointMeasure, hν_prob, twoPointMeasure_ae_mem_unitSquare, 1 / 4, by norm_num,
    hexp_lt.trans_le hdev_ge⟩

end Papers.arxiv_2012_04488
