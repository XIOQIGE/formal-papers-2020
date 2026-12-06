module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, "On Computing
   Multilinear Polynomials Using Multi-r-ic Depth Four Circuits", lipics-stacs-2020-47, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_47.Defs
public import Papers.lipics_stacs_2020_47.Families
public import Papers.lipics_stacs_2020_47.Theorem16
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Restrictions (Lemmas 7 & 17) and Main Lower Bound (Theorem 1)

This module formalizes the random-restriction lemmas and main theorem of Suryajith Chillara,
*On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020,
`doi:10.4230/LIPIcs.STACS.2020.47`).

## Main definitions

* `restrictionPMF`: product Bernoulli distribution over zero-restrictions `ρ : σ → Bool` keeping
  each variable alive (`true`) independently with probability `q` and setting it to zero (`false`)
  with probability `1 - q`.
* `alphaParam`, `kParam`, `muParam`, `baseVars`, `tParam`, `explicitPoly`: the explicit
  multilinear polynomial family `Q_n = P_{n, α(n), k(n)}` on `N(n) ≤ n^9` variables of degree
  `Θ((log n)^2)`.
* `pPolyCircuit`: canonical syntactically multilinear (`r = 1`) depth-four circuit computing
  `P_{n, α, k}`, used as an explicit non-vacuity witness for Theorem 1.

## Main results

* `restrictionPMF_prob_forall_true`, `restrictionPMF_prob_forall_false`: exact cylinder
  probabilities under `restrictionPMF`.
* `lemma7_random_restriction_projection`: repaired Lemma 7 (with survival probability `q ≥ p`,
  i.e., zero probability `1 - q ≤ 1 - p`), showing `f_{n, α, k}` is a variable-injective
  `p`-projection (`Cslib.Circuits.Arithmetic.IsProjection`) of `ρ(P_{n, α, k})` with probability
  at least `1 - 2^{-N₀}`.
* `lemma7_counterexample_zeroProb_ge`: compiling counterexample showing that the literal
  `"at least (1 - p)"` wording in Lemma 7 fails at zero probability `1` (`q = 0`).
* `lemma17_random_restriction_bottomSupport`: Lemma 17, showing that under survival probability
  `N^{-2γ}` a multi-`r`-ic depth-four circuit of size `≤ N^{γ μ}` reduces to bottom support `≤ μ`
  with probability at least `1 - N^{-γ μ}`.
* `theorem1_multiRic_depthFour_lowerBound_explicit`, `theorem1_multiRic_depthFour_lowerBound`:
  **Theorem 1**, proving that any syntactically multi-`r`-ic depth-four circuit (`r < n^{0.2}`)
  computing `explicitPoly F n` has size `exp(Ω((log n)^2))`.
* `theorem1_nonvacuity_witness`: unconditional joint-hypothesis non-vacuity witness for Theorem 1.
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-! ### Random Zero-Restrictions -/

section RandomRestrictions

/-- Product Bernoulli distribution on zero-restrictions `ρ : σ → Bool`, where each variable
survives (`ρ v = true`) independently with probability `q` and is zeroed (`ρ v = false`) with
probability `1 - q`. -/
@[expose] noncomputable def restrictionPMF (σ : Type*) [Fintype σ] (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (σ → Bool) :=
  Cslib.Probability.PMF.pi fun _ : σ ↦ Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩

private lemma coin_toOuterMeasure_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure {true} = ENNReal.ofReal q := by
  rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.coin_apply]
  simp

private lemma coin_toOuterMeasure_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure {false} =
      ENNReal.ofReal (1 - q) := by
  rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.coin_apply]
  simp

private lemma coin_toOuterMeasure_univ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure Set.univ = 1 := by
  have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩) Set.univ
  simpa using h

theorem restrictionPMF_prob_forall_true {σ : Type*} [Fintype σ] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset σ) :
    ((restrictionPMF σ q hq0 hq1).toOuterMeasure {ρ | ∀ v ∈ S, ρ v = true}).toReal =
      q ^ S.card := by
  classical
  let E : σ → Set Bool := fun v ↦ if v ∈ S then {true} else Set.univ
  have hset : ({ρ : σ → Bool | ∀ v ∈ S, ρ v = true}) = {ρ | ∀ v, ρ v ∈ E v} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, E]
    constructor
    · intro h v
      split_ifs with hv
      · exact h v hv
      · trivial
    · intro h v hv
      have := h v
      simp only [hv, ↓reduceIte, Set.mem_singleton_iff] at this
      exact this
  rw [hset, restrictionPMF, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
  have hprod : (∏ v : σ, (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure (E v)) =
      (ENNReal.ofReal q) ^ S.card := by
    have hterm : ∀ v : σ,
        (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure (E v) =
          if v ∈ S then ENNReal.ofReal q else 1 := by
      intro v
      dsimp only [E]
      split_ifs
      · exact coin_toOuterMeasure_true q hq0 hq1
      · exact coin_toOuterMeasure_univ q hq0 hq1
    rw [Finset.prod_congr rfl fun v _ ↦ hterm v, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter fun v : σ ↦ v ∈ S) = S := by
      ext v; simp
    rw [hfilt, Finset.prod_const]
  rw [hprod, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq0]

theorem restrictionPMF_prob_forall_false {σ : Type*} [Fintype σ] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset σ) :
    ((restrictionPMF σ q hq0 hq1).toOuterMeasure {ρ | ∀ v ∈ S, ρ v = false}).toReal =
      (1 - q) ^ S.card := by
  classical
  let E : σ → Set Bool := fun v ↦ if v ∈ S then {false} else Set.univ
  have hset : ({ρ : σ → Bool | ∀ v ∈ S, ρ v = false}) = {ρ | ∀ v, ρ v ∈ E v} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, E]
    constructor
    · intro h v
      split_ifs with hv
      · exact h v hv
      · trivial
    · intro h v hv
      have := h v
      simp only [hv, ↓reduceIte, Set.mem_singleton_iff] at this
      exact this
  rw [hset, restrictionPMF, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
  have hprod : (∏ v : σ, (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure (E v)) =
      (ENNReal.ofReal (1 - q)) ^ S.card := by
    have hterm : ∀ v : σ,
        (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure (E v) =
          if v ∈ S then ENNReal.ofReal (1 - q) else 1 := by
      intro v
      dsimp only [E]
      split_ifs
      · exact coin_toOuterMeasure_false q hq0 hq1
      · exact coin_toOuterMeasure_univ q hq0 hq1
    rw [Finset.prod_congr rfl fun v _ ↦ hterm v, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter fun v : σ ↦ v ∈ S) = S := by
      ext v; simp
    rw [hfilt, Finset.prod_const]
  rw [hprod, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

private lemma pmf_toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  have hne : ∑ i ∈ s, μ.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)
  have h1 := ENNReal.toReal_mono hne (MeasureTheory.measure_biUnion_finset_le s E)
  rwa [ENNReal.toReal_sum fun i _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)] at h1

private lemma pmf_prob_compl_ge {α : Type*} (μ : PMF α) (E : Set α) {b : ℝ}
    (hbad : (μ.toOuterMeasure E).toReal ≤ b) :
    1 - b ≤ (μ.toOuterMeasure Eᶜ).toReal := by
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E
  linarith

private lemma pmf_prob_inter_ge {α : Type*} (μ : PMF α) (A B : Set α) {a b : ℝ}
    (hA : 1 - a ≤ (μ.toOuterMeasure A).toReal) (hB : 1 - b ≤ (μ.toOuterMeasure B).toReal) :
    1 - a - b ≤ (μ.toOuterMeasure (A ∩ B)).toReal := by
  have hAc : (μ.toOuterMeasure Aᶜ).toReal ≤ a := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ A
    linarith
  have hBc : (μ.toOuterMeasure Bᶜ).toReal ≤ b := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ B
    linarith
  have hcompl : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
  have hunion : (μ.toOuterMeasure (Aᶜ ∪ Bᶜ)).toReal ≤
      (μ.toOuterMeasure Aᶜ).toReal + (μ.toOuterMeasure Bᶜ).toReal := by
    have hne : μ.toOuterMeasure Aᶜ + μ.toOuterMeasure Bᶜ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ Aᶜ,
        Cslib.Probability.PMF.toOuterMeasure_ne_top μ Bᶜ⟩
    have h1 := ENNReal.toReal_mono hne (MeasureTheory.measure_union_le Aᶜ Bᶜ)
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Aᶜ)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Bᶜ)] at h1
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ (A ∩ B)
  rw [hcompl] at hadd
  linarith

private lemma restrictAlgHom_X (F : Type*) [CommSemiring F] {σ : Type*} (ρ : σ → Bool) (v : σ) :
    DepthFourCircuit.restrictAlgHom F ρ (X v) = if ρ v then X v else 0 := by
  classical
  have hsupp : (Finsupp.single v 1).support = {v} := by
    ext w
    simp
  rw [MvPolynomial.X, DepthFourCircuit.restrictAlgHom_monomial, hsupp]
  simp

end RandomRestrictions

/-! ### Lemma 7: Random Restrictions Preserve `f_{n, α, k}` as a `p`-Projection -/

section Lemma7

/-- Deterministic step of Lemma 7: if for every base variable `x ∈ XVar n α k` there is at least
one surviving copy `j : Fin t` with `ρ (x, j) = true`, then there exists a variable-injective
projection `π : XHatVar n α k t → Option (XVar n α k)` mapping `ρ(P_{n, α, k})` to `f_{n, α, k}`,
and hence `f_{n, α, k}` is a `p`-projection (`Cslib.Circuits.Arithmetic.IsProjection`) of
`ρ(P_{n, α, k})`. -/
theorem exists_projection_of_forall_surviving (F : Type*) [CommSemiring F] {n α k t : ℕ}
    {ρ : XHatVar n α k t → Bool}
    (hsurv : ∀ x : XVar n α k, ∃ j : Fin t, ρ (x, j) = true) :
    (∃ π : XHatVar n α k t → Option (XVar n α k),
      (∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂) ∧
      DepthFourCircuit.projectAlgHom F π
        (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) = fPoly F n α k) ∧
    Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
      (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) := by
  classical
  let jStar : XVar n α k → Fin t := fun x ↦ Classical.choose (hsurv x)
  have hjStar : ∀ x : XVar n α k, ρ (x, jStar x) = true :=
    fun x ↦ Classical.choose_spec (hsurv x)
  let π : XHatVar n α k t → Option (XVar n α k) :=
    fun v ↦ if v.2 = jStar v.1 then some v.1 else none
  have hinj : ∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂ := by
    intro ⟨x₁, j₁⟩ ⟨x₂, j₂⟩ w h₁ h₂
    dsimp only [π] at h₁ h₂
    split_ifs at h₁ with hj₁
    split_ifs at h₂ with hj₂
    have hx₁ : x₁ = w := Option.some.inj h₁
    have hx₂ : x₂ = w := Option.some.inj h₂
    subst hx₁
    have hx : x₂ = x₁ := hx₂
    subst hx
    exact Prod.ext rfl (hj₁.trans hj₂.symm)
  have hcomp_id :
      ((DepthFourCircuit.projectAlgHom F π).comp
        ((DepthFourCircuit.restrictAlgHom F ρ).comp (linMap F n α k t))) = AlgHom.id F _ := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, linMap_X, map_sum]
    rw [Finset.sum_eq_single (jStar x)]
    · rw [restrictAlgHom_X, hjStar x]
      simp [π]
    · intro j _ hne
      rw [restrictAlgHom_X]
      by_cases hρ : ρ (x, j) = true
      · simp [hρ, π, hne]
      · have hρf : ρ (x, j) = false := Bool.eq_false_iff.mpr hρ
        simp [hρf]
    · intro h; exact absurd (Finset.mem_univ (jStar x)) h
  have hproj_eq :
      DepthFourCircuit.projectAlgHom F π
        (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) = fPoly F n α k := by
    have h := AlgHom.congr_fun hcomp_id (fPoly F n α k)
    simpa [pPoly_eq_linMap_fPoly] using h
  refine ⟨⟨π, hinj, hproj_eq⟩, ?_⟩
  let ρCslib : XHatVar n α k t → XVar n α k ⊕ F :=
    fun v ↦ match π v with
      | some w => Sum.inl w
      | none => Sum.inr 0
  refine ⟨ρCslib, ?_⟩
  have heq_hom : Cslib.Circuits.Arithmetic.projection ρCslib =
      DepthFourCircuit.projectAlgHom F π := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rw [Cslib.Circuits.Arithmetic.projection_X, DepthFourCircuit.projectAlgHom_X]
    dsimp only [ρCslib]
    cases π v <;> simp
  rw [heq_hom, hproj_eq]

private lemma mul_two_pow_le_self_pow {m : ℕ} (hm : 3 ≤ m) :
    m * 2 ^ m ≤ m ^ m := by
  by_cases hm3 : m = 3
  · subst hm3; norm_num
  · have hm4 : 4 ≤ m := by omega
    have h2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have : 2 ^ 2 * 2 ^ (m - 2) = 2 ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      linarith
    have hm_pow : m ^ m = m * (m * m ^ (m - 2)) := by
      have : m ^ 2 * m ^ (m - 2) = m ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hsq : m ^ 2 = m * m := sq m
      rw [← this, hsq, mul_assoc]
    rw [h2, hm_pow]
    refine Nat.mul_le_mul_left m ?_
    exact Nat.mul_le_mul hm4 (Nat.pow_le_pow_left (by omega) (m - 2))

/-- **Lemma 7 (Repaired: survival probability `q ≥ p`, i.e., zero probability `1 - q ≤ 1 - p`).**
Let `n, α, k ≥ 1`, `N₀ = |X| = k (n² + 2 α n)`, `c > 0`, `p = N₀^{-c}`, and `t ≥ N₀ ln N₀ / p`.
Under a random restriction `ρ` that sets each variable in `X̂` to zero independently with
probability `1 - q ≤ 1 - p` (survival probability `q ≥ p`), with probability at least
`1 - 2^{-N₀}` every base variable `x ∈ X` has a surviving copy, so `f_{n, α, k}` is a
variable-injective `p`-projection of `ρ(P_{n, α, k})`. -/
theorem lemma7_random_restriction_projection (F : Type*) [CommSemiring F]
    {n α k t : ℕ} {c q : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hk : 0 < k) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq_ge : (Fintype.card (XVar n α k) : ℝ) ^ (-c) ≤ q)
    (ht_ge : (Fintype.card (XVar n α k) : ℝ) * Real.log (Fintype.card (XVar n α k) : ℝ) ≤
      (t : ℝ) * (Fintype.card (XVar n α k) : ℝ) ^ (-c)) :
    1 - ((2 : ℝ) ^ Fintype.card (XVar n α k))⁻¹ ≤
      ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure
        {ρ | (∃ π : XHatVar n α k t → Option (XVar n α k),
                (∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂) ∧
                DepthFourCircuit.projectAlgHom F π
                  (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) = fPoly F n α k) ∧
              Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
                (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t))}).toReal := by
  classical
  set N₀ : ℕ := Fintype.card (XVar n α k)
  have hN₀_ge3 : 3 ≤ N₀ := by
    have hcard : N₀ = k * (n ^ 2 + 2 * α * n) := card_XVar n α k
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have h2 : 2 ≤ 2 * α * n := by nlinarith
    have h3 : 3 ≤ n ^ 2 + 2 * α * n := by omega
    have h4 : 1 * 3 ≤ k * (n ^ 2 + 2 * α * n) := Nat.mul_le_mul hk h3
    omega
  have hN₀_posR : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀_ge1R : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
  set p : ℝ := (N₀ : ℝ) ^ (-c)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hN₀_posR (-c)
  have hp_le1 : p ≤ 1 := by
    simpa [p] using Real.rpow_le_one_of_one_le_of_nonpos hN₀_ge1R (by linarith : -c ≤ 0)
  let Bad : XVar n α k → Set (XHatVar n α k t → Bool) :=
    fun x ↦ {ρ | ∀ j : Fin t, ρ (x, j) = false}
  have hbad_single : ∀ x : XVar n α k,
      ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure (Bad x)).toReal ≤
        ((N₀ : ℝ) * (2 : ℝ) ^ N₀)⁻¹ := by
    intro x
    let Sx : Finset (XHatVar n α k t) := Finset.univ.image fun j : Fin t ↦ (x, j)
    have hSx_card : Sx.card = t := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
    have hBad_eq : Bad x = {ρ | ∀ v ∈ Sx, ρ v = false} := by
      ext ρ
      simp only [Bad, Sx, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
    rw [hBad_eq, restrictionPMF_prob_forall_false hq0 hq1 Sx, hSx_card]
    have h1 : (1 - q) ^ t ≤ (1 - p) ^ t :=
      pow_le_pow_left₀ (by linarith) (by linarith) t
    have h2 : (1 - p) ^ t ≤ Real.exp (-((N₀ : ℝ) * Real.log (N₀ : ℝ))) :=
      Real.one_sub_pow_le_exp hp_le1 ht_ge
    have h3 : Real.exp (-((N₀ : ℝ) * Real.log (N₀ : ℝ))) = ((N₀ : ℝ) ^ N₀)⁻¹ := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN₀_posR]
    have h4 : ((N₀ : ℝ) ^ N₀)⁻¹ ≤ ((N₀ : ℝ) * (2 : ℝ) ^ N₀)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast mul_two_pow_le_self_pow hN₀_ge3
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact h4))
  let BadAll : Set (XHatVar n α k t → Bool) := ⋃ x ∈ (Finset.univ : Finset (XVar n α k)), Bad x
  have hbad_all :
      ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure BadAll).toReal ≤
        ((2 : ℝ) ^ N₀)⁻¹ := by
    calc
      ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure BadAll).toReal
        ≤ ∑ x ∈ (Finset.univ : Finset (XVar n α k)),
            ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure (Bad x)).toReal :=
          pmf_toOuterMeasure_biUnion_toReal_le _ _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (XVar n α k)), ((N₀ : ℝ) * (2 : ℝ) ^ N₀)⁻¹ :=
          Finset.sum_le_sum fun x _ ↦ hbad_single x
      _ = (N₀ : ℝ) * ((N₀ : ℝ) * (2 : ℝ) ^ N₀)⁻¹ := by simp [N₀]
      _ = ((2 : ℝ) ^ N₀)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hN₀_posR), one_mul]
  have hcompl_ge := pmf_prob_compl_ge (restrictionPMF (XHatVar n α k t) q hq0 hq1) BadAll hbad_all
  refine le_trans hcompl_ge ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine (restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure.mono ?_
  intro ρ hρ
  have hsurv : ∀ x : XVar n α k, ∃ j : Fin t, ρ (x, j) = true := by
    intro x
    by_contra hnone
    push Not at hnone
    apply hρ
    rw [Set.mem_iUnion₂]
    exact ⟨x, Finset.mem_univ x, fun j ↦ Bool.eq_false_iff.mpr (hnone j)⟩
  exact exists_projection_of_forall_surviving F hsurv

/-- Counterexample showing that the literal wording *"sets each variable to zero with probability
at least `(1 - p)`"* in Lemma 7 (line 149 of the source paper) fails when the zero probability is
`1` (`q = 0`): almost surely `ρ(P_{n, α, k}) = 0`, and `f_{n, α, k}` is not a projection of `0`. -/
theorem lemma7_counterexample_zeroProb_ge (F : Type*) [CommSemiring F] [Nontrivial F]
    {n α k t : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ((restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num)).toOuterMeasure
        {ρ | Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
          (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t))}).toReal = 0 := by
  classical
  have hf_ne_zero : fPoly F n α k ≠ 0 := by
    intro h0
    let ab₀ : Fin k → Fin n × Fin n := fun _ ↦ (⟨0, hn⟩, ⟨0, hn⟩)
    have hcoeff : (fPoly F n α k).coeff (fMonom n α k ab₀) = 1 := by
      rw [fPoly_eq_sum_monomial, MvPolynomial.coeff_sum, Finset.sum_eq_single ab₀]
      · simp [MvPolynomial.coeff_monomial]
      · intro ab _ hne
        have hmne : fMonom n α k ab ≠ fMonom n α k ab₀ := fun h ↦ hne (fMonom_injective n α k h)
        simp [MvPolynomial.coeff_monomial, hmne]
      · intro h; exact absurd (Finset.mem_univ ab₀) h
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact zero_ne_one hcoeff
  have hnot_proj_zero :
      ¬ Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
        (0 : MvPolynomial (XHatVar n α k t) F) := by
    rintro ⟨ρ, hρ⟩
    rw [map_zero] at hρ
    exact hf_ne_zero hρ.symm
  have hall_false :
      ((restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num)).toOuterMeasure
        {ρ | ∀ v ∈ (Finset.univ : Finset (XHatVar n α k t)), ρ v = false}).toReal = 1 := by
    rw [restrictionPMF_prob_forall_false le_rfl (by norm_num)]
    simp
  have hdisj :
      {ρ : XHatVar n α k t → Bool |
        Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
          (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t))} ⊆
      ({ρ | ∀ v ∈ (Finset.univ : Finset (XHatVar n α k t)), ρ v = false})ᶜ := by
    intro ρ hproj hfalse
    have hres_zero : DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t) = 0 := by
      have hconst : DepthFourCircuit.restrictAlgHom F ρ =
          MvPolynomial.aeval
            (fun _ : XHatVar n α k t ↦ (0 : MvPolynomial (XHatVar n α k t) F)) := by
        refine MvPolynomial.algHom_ext fun v ↦ ?_
        rw [restrictAlgHom_X, hfalse v (Finset.mem_univ v)]
        simp
      rw [hconst, pPoly_eq_linMap_fPoly]
      have hlin_zero : (MvPolynomial.aeval
          (fun _ : XHatVar n α k t ↦ (0 : MvPolynomial (XHatVar n α k t) F))).comp
          (linMap F n α k t) =
          MvPolynomial.aeval (fun _ : XVar n α k ↦ (0 : MvPolynomial (XHatVar n α k t) F)) := by
        refine MvPolynomial.algHom_ext fun x ↦ ?_
        simp [linMap_X]
      have h1 := AlgHom.congr_fun hlin_zero (fPoly F n α k)
      dsimp only [AlgHom.comp_apply] at h1
      rw [h1, fPoly_eq_sum_monomial, map_sum]
      refine Finset.sum_eq_zero fun ab _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]
      have hmem : Sum.inl (⟨0, hk⟩, (ab ⟨0, hk⟩).1, (ab ⟨0, hk⟩).2) ∈
          (fMonom n α k ab).support := by
        rw [Finsupp.mem_support_iff, fMonom_apply_inl]
        simp
      have hzero : ((fMonom n α k ab).prod fun _ e ↦
          (0 : MvPolynomial (XHatVar n α k t) F) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hmem (zero_pow (Finsupp.mem_support_iff.mp hmem))
      rw [hzero, mul_zero]
    change Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
      (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) at hproj
    rw [hres_zero] at hproj
    exact hnot_proj_zero hproj
  have hcompl0 :
      ((restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num)).toOuterMeasure
        ({ρ | ∀ v ∈ (Finset.univ : Finset (XHatVar n α k t)), ρ v = false})ᶜ).toReal = 0 := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num))
      {ρ | ∀ v ∈ (Finset.univ : Finset (XHatVar n α k t)), ρ v = false}
    linarith
  have hle :
      ((restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num)).toOuterMeasure
        {ρ | Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
          (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t))}).toReal ≤ 0 :=
    le_trans
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((restrictionPMF (XHatVar n α k t) 0 le_rfl (by norm_num)).toOuterMeasure.mono hdisj))
      (le_of_eq hcompl0)
  exact le_antisymm hle ENNReal.toReal_nonneg

end Lemma7

/-! ### Lemma 17: Random Restrictions Reduce Bottom Support to `≤ μ` -/

section Lemma17

/-- **Lemma 17.** Let `C` be a syntactically multi-`r`-ic depth-four circuit over `N = |σ| ≥ 1`
variables of size `s ≤ N^{γ μ}` with `γ > 0`. Under a random restriction `ρ` that sets each
variable to zero independently with probability `1 - N^{-2γ}` (survival probability `N^{-2γ}`),
with probability at least `1 - N^{-γ μ}` the restricted circuit `C.restrict ρ` computes `ρ(C)`,
is syntactically multi-`r`-ic, has size `C.size`, and has bottom support at most `μ`. -/
theorem lemma17_random_restriction_bottomSupport {F σ : Type*} [CommSemiring F] [Fintype σ]
    {r μ : ℕ} {γ : ℝ}
    (hN_pos : 0 < Fintype.card σ) (hγ : 0 < γ)
    (C : DepthFourCircuit F σ) (hC_ric : C.IsMultiRic r)
    (hsize : (C.size : ℝ) ≤ (Fintype.card σ : ℝ) ^ (γ * (μ : ℝ))) :
    let q : ℝ := (Fintype.card σ : ℝ) ^ (-2 * γ)
    have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq1 : q ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN_pos) (by linarith)
    1 - (Fintype.card σ : ℝ) ^ (-(γ * (μ : ℝ))) ≤
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure
        {ρ | (C.restrict ρ).HasBottomSupport μ ∧
             (C.restrict ρ).IsMultiRic r ∧
             (C.restrict ρ).size = C.size ∧
             (C.restrict ρ).eval = DepthFourCircuit.restrictAlgHom F ρ C.eval}).toReal := by
  classical
  intro q hq0 hq1
  set N : ℕ := Fintype.card σ
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let Heavy : Finset (Fin C.botCount) :=
    Finset.univ.filter fun b ↦ μ < monomialSupportCard (C.botMonom b)
  let Survive : Fin C.botCount → Set (σ → Bool) :=
    fun b ↦ {ρ | ∀ v ∈ (C.botMonom b).support, ρ v = true}
  have hsurv_le : ∀ b ∈ Heavy,
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b)).toReal ≤
        (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by
    intro b hb
    have hgt : μ < monomialSupportCard (C.botMonom b) := (Finset.mem_filter.mp hb).2
    rw [show Survive b = {ρ | ∀ v ∈ (C.botMonom b).support, ρ v = true} from rfl,
      restrictionPMF_prob_forall_true hq0 hq1 (C.botMonom b).support]
    have hpow : q ^ (C.botMonom b).support.card ≤ q ^ μ :=
      pow_le_pow_of_le_one hq0 hq1 (le_of_lt hgt)
    refine le_trans hpow ?_
    rw [show q ^ μ = ((N : ℝ) ^ (-2 * γ)) ^ (μ : ℝ) from (Real.rpow_natCast q μ).symm,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
  let BadAll : Set (σ → Bool) := ⋃ b ∈ Heavy, Survive b
  have hbad_le :
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAll).toReal ≤
        (N : ℝ) ^ (-(γ * (μ : ℝ))) := by
    calc
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAll).toReal
        ≤ ∑ b ∈ Heavy, ((restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b)).toReal :=
          pmf_toOuterMeasure_biUnion_toReal_le _ _ _
      _ ≤ ∑ _b ∈ Heavy, (N : ℝ) ^ (-2 * γ * (μ : ℝ)) :=
          Finset.sum_le_sum fun b hb ↦ hsurv_le b hb
      _ = (Heavy.card : ℝ) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by simp
      _ ≤ (C.size : ℝ) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          have h1 : Heavy.card ≤ C.botCount :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast le_trans h1 C.botCount_le_size
      _ ≤ (N : ℝ) ^ (γ * (μ : ℝ)) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) :=
          mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = (N : ℝ) ^ (-(γ * (μ : ℝ))) := by
          rw [← Real.rpow_add hN_posR]
          congr 1
          ring
  have hcompl_ge := pmf_prob_compl_ge (restrictionPMF σ q hq0 hq1) BadAll hbad_le
  refine le_trans hcompl_ge ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine (restrictionPMF σ q hq0 hq1).toOuterMeasure.mono ?_
  intro ρ hρ
  refine ⟨?_, C.isMultiRic_restrict hC_ric ρ, C.size_restrict ρ, C.eval_restrict ρ⟩
  refine C.hasBottomSupport_restrict_of_killed fun b hgt ↦ ?_
  by_contra hnone
  push Not at hnone
  apply hρ
  rw [Set.mem_iUnion₂]
  refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩, fun v hv ↦ ?_⟩
  exact Bool.eq_true_of_not_eq_false (hnone v hv)

end Lemma17

/-! ### Explicit Multilinear Polynomial Family and Theorem 1 -/

section Theorem1

/-- Parameter `α(n) = ⌊alphaTarget n⌋` for the explicit family `Q_n`. -/
@[expose] noncomputable def alphaParam (n : ℕ) : ℕ :=
  Nat.floor (alphaTarget n)

/-- Parameter `k(n) = ⌊(log n) / 200⌋` for the explicit family `Q_n`. -/
@[expose] noncomputable def kParam (n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / 200)

/-- Bottom-support threshold `μ(n) = ⌊(log n) / 50⌋` used in the random restriction of Theorem 1. -/
@[expose] noncomputable def muParam (n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / 50)

/-- Number of base variables `N₀(n) = k(n) · (n² + 2 α(n) n)` of `f_{n, α(n), k(n)}`. -/
@[expose] noncomputable def baseVars (n : ℕ) : ℕ :=
  Fintype.card (XVar n (alphaParam n) (kParam n))

/-- Copy parameter `t(n) = ⌈N₀(n)^{3/2} log N₀(n)⌉` lifting `f_{n, α(n), k(n)}` to
`Q_n = P_{n, α(n), k(n)}`. -/
@[expose] noncomputable def tParam (n : ℕ) : ℕ :=
  Nat.ceil ((baseVars n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (baseVars n : ℝ))

/-- The explicit multilinear polynomial family `Q_n = P_{n, α(n), k(n)}` of Theorem 1. -/
@[expose] noncomputable def explicitPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (XHatVar n (alphaParam n) (kParam n) (tParam n)) F :=
  pPoly F n (alphaParam n) (kParam n) (tParam n)

theorem isMultilinearPoly_explicitPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    isMultilinearPoly (explicitPoly F n) :=
  isMultilinearPoly_pPoly F n (alphaParam n) (kParam n) (tParam n)

private lemma log_le_half_sqrt_of_ge_10_12 {M : ℕ} (hM : 10 ^ 12 ≤ M) :
    Real.log (M : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log ((M : ℝ) ^ ((1 : ℝ) / 4)) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos _)
  rw [Real.log_rpow hM_pos] at h1
  have hlog_le : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have h8_le : (8 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4096 : (8 : ℝ) ^ (4 : ℝ) ≤ (M : ℝ) := by
      have : (8 : ℝ) ^ (4 : ℝ) = 4096 := by norm_num
      rw [this]
      exact_mod_cast (by omega : 4096 ≤ M)
    have hpow := Real.rpow_le_rpow (by norm_num) h4096 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  have hmul : (8 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) ≤
      (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_right h8_le (Real.rpow_nonneg (le_of_lt hM_pos) _)
  have hsqrt : (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) =
      (M : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hM_pos]
    norm_num
  rw [hsqrt] at hmul
  linarith

private lemma n_ge_of_threshold {n : ℕ} (hn : theorem16Threshold ≤ n) :
    1000000 ≤ n ∧ (100000 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hlog := log_ge_1000_of_ge_threshold hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    rw [hn0, Nat.cast_zero, Real.log_zero] at hlog
    linarith
  have hterm : (Real.log (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.log (n : ℝ) by linarith) 4
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ (Real.log (n : ℝ)) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by decide : 3 < 4))) hsum
  rw [Real.exp_log hn_pos] at hterm
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hterm
  have hL2 : (1000000 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have h2 : (100000 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have : (1000000 : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      rw [show (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hL2 (by linarith)
    linarith
  have h1 : (1000000 : ℝ) ≤ (n : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast h1, h2⟩

private lemma params_bounds {n : ℕ} (hn : theorem16Threshold ≤ n) :
    let L := Real.log (n : ℝ)
    (1000 : ℝ) ≤ L ∧
    1000000 ≤ n ∧
    (323 / 100 : ℝ) * L ≤ (alphaParam n : ℝ) ∧
    (alphaParam n : ℝ) ≤ (340 / 100 : ℝ) * L ∧
    |(alphaParam n : ℝ) - alphaTarget n| ≤ 1 ∧
    (4 / 1000 : ℝ) * L ≤ (kParam n : ℝ) ∧
    (kParam n : ℝ) ≤ (5 / 1000 : ℝ) * L ∧
    (19 / 1000 : ℝ) * L ≤ (muParam n : ℝ) ∧
    (muParam n : ℝ) ≤ (20 / 1000 : ℝ) * L ∧
    n ^ 2 ≤ baseVars n ∧
    baseVars n ≤ n ^ 3 ∧
    1 ≤ tParam n ∧
    tParam n ≤ (baseVars n) ^ 2 := by
  intro L
  have hlog : (1000 : ℝ) ≤ L := log_ge_1000_of_ge_threshold hn
  have ⟨hn_big, hlog_n⟩ := n_ge_of_threshold hn
  have ⟨hαt_lo, hαt_hi⟩ := alphaTarget_bounds hlog
  have hα_le : (alphaParam n : ℝ) ≤ alphaTarget n := Nat.floor_le (by linarith)
  have hα_gt : alphaTarget n - 1 < (alphaParam n : ℝ) := by
    have h1 : alphaTarget n < (alphaParam n : ℝ) + 1 := Nat.lt_floor_add_one (alphaTarget n)
    linarith
  have hα_close : |(alphaParam n : ℝ) - alphaTarget n| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hα_lo : (323 / 100 : ℝ) * L ≤ (alphaParam n : ℝ) := by linarith
  have hα_hi : (alphaParam n : ℝ) ≤ (340 / 100 : ℝ) * L := by linarith
  have hk_le : (kParam n : ℝ) ≤ L / 200 := Nat.floor_le (by linarith)
  have hk_gt : L / 200 - 1 < (kParam n : ℝ) := by
    have h1 : L / 200 < (kParam n : ℝ) + 1 := Nat.lt_floor_add_one (L / 200)
    linarith
  have hk_lo : (4 / 1000 : ℝ) * L ≤ (kParam n : ℝ) := by linarith
  have hk_hi : (kParam n : ℝ) ≤ (5 / 1000 : ℝ) * L := by linarith
  have hμ_le : (muParam n : ℝ) ≤ L / 50 := Nat.floor_le (by linarith)
  have hμ_gt : L / 50 - 1 < (muParam n : ℝ) := by
    have h1 : L / 50 < (muParam n : ℝ) + 1 := Nat.lt_floor_add_one (L / 50)
    linarith
  have hμ_lo : (19 / 1000 : ℝ) * L ≤ (muParam n : ℝ) := by linarith
  have hμ_hi : (muParam n : ℝ) ≤ (20 / 1000 : ℝ) * L := by linarith
  have hk_ge1 : 1 ≤ kParam n := by
    have : (1 : ℝ) ≤ (kParam n : ℝ) := by linarith
    exact_mod_cast this
  have hN₀_eq : baseVars n = kParam n * (n ^ 2 + 2 * alphaParam n * n) := card_XVar n _ _
  have hN₀_lo : n ^ 2 ≤ baseVars n := by
    rw [hN₀_eq]
    have h1 : 1 * n ^ 2 ≤ kParam n * (n ^ 2 + 2 * alphaParam n * n) :=
      Nat.mul_le_mul hk_ge1 (Nat.le_add_right _ _)
    simpa using h1
  have hN₀_hi : baseVars n ≤ n ^ 3 := by
    rw [hN₀_eq]
    have h2α_le_n : 2 * alphaParam n ≤ n := by
      have : ((2 * alphaParam n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2k_le_n : 2 * kParam n ≤ n := by
      have : ((2 * kParam n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hsum : n ^ 2 + 2 * alphaParam n * n ≤ 2 * n ^ 2 := by
      have hmul : 2 * alphaParam n * n ≤ n * n := Nat.mul_le_mul_right n h2α_le_n
      rw [sq]
      omega
    calc
      kParam n * (n ^ 2 + 2 * alphaParam n * n)
        ≤ kParam n * (2 * n ^ 2) := Nat.mul_le_mul_left _ hsum
      _ = (2 * kParam n) * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ h2k_le_n
      _ = n ^ 3 := by ring
  have hN₀_12 : 10 ^ 12 ≤ baseVars n := by
    have : (10 ^ 6) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hN₀_posR : (0 : ℝ) < (baseVars n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 1 ≤ tParam n := by
    rw [tParam]
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hlogN₀ : 0 < Real.log (baseVars n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < baseVars n))
    exact mul_pos (Real.rpow_pos_of_pos hN₀_posR _) hlogN₀
  have ht_hi : tParam n ≤ (baseVars n) ^ 2 := by
    rw [tParam, Nat.ceil_le]
    have hlog_le := log_le_half_sqrt_of_ge_10_12 hN₀_12
    have hmul : (baseVars n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (baseVars n : ℝ) ≤
        (baseVars n : ℝ) ^ ((3 : ℝ) / 2) * ((1 / 2 : ℝ) * (baseVars n : ℝ) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (le_of_lt hN₀_posR) _)
    have hpow : (baseVars n : ℝ) ^ ((3 : ℝ) / 2) * (baseVars n : ℝ) ^ ((1 : ℝ) / 2) =
        ((baseVars n : ℝ) ^ 2) := by
      rw [← Real.rpow_add hN₀_posR]
      norm_num
    have hrhs : (baseVars n : ℝ) ^ ((3 : ℝ) / 2) *
        ((1 / 2 : ℝ) * (baseVars n : ℝ) ^ ((1 : ℝ) / 2)) =
        (1 / 2 : ℝ) * (baseVars n : ℝ) ^ 2 := by
      rw [← hpow]; ring
    rw [hrhs] at hmul
    push_cast
    nlinarith [sq_nonneg (baseVars n : ℝ)]
  exact ⟨hlog, hn_big, hα_lo, hα_hi, hα_close, hk_lo, hk_hi, hμ_lo, hμ_hi,
    hN₀_lo, hN₀_hi, ht_pos, ht_hi⟩

/-- The explicit polynomial `explicitPoly F n` has polynomially many variables: `N(n) ≤ n^9`. -/
theorem card_vars_explicitPoly_le {n : ℕ} (hn : theorem16Threshold ≤ n) :
    Fintype.card (XHatVar n (alphaParam n) (kParam n) (tParam n)) ≤ n ^ 9 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hN₀_hi, _, ht_hi⟩ := params_bounds hn
  have hN_eq : Fintype.card (XHatVar n (alphaParam n) (kParam n) (tParam n)) =
      baseVars n * tParam n :=
    card_XHatVar_eq_mul n (alphaParam n) (kParam n) (tParam n)
  rw [hN_eq]
  calc
    baseVars n * tParam n ≤ baseVars n * (baseVars n) ^ 2 := Nat.mul_le_mul_left _ ht_hi
    _ = (baseVars n) ^ 3 := by ring
    _ ≤ (n ^ 3) ^ 3 := Nat.pow_le_pow_left hN₀_hi 3
    _ = n ^ 9 := by ring

/-- The explicit polynomial `explicitPoly F n` has degree `Θ((log n)^2)`:
`(1 / 50) (log n)^2 ≤ deg(Q_n) ≤ (1 / 25) (log n)^2` for all `n ≥ theorem16Threshold`. -/
theorem totalDegree_explicitPoly_bounds (F : Type*) [CommSemiring F] [Nontrivial F]
    {n : ℕ} (hn : theorem16Threshold ≤ n) :
    (1 / 50 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((explicitPoly F n).totalDegree : ℝ) ∧
      ((explicitPoly F n).totalDegree : ℝ) ≤ (1 / 25 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨hlog, hn_big, hα_lo, hα_hi, _, hk_lo, hk_hi, _, _, _, _, ht_pos, _⟩ := params_bounds hn
  have hdeg := totalDegree_pPoly (F := F) (α := alphaParam n) (k := kParam n)
    (by omega : 0 < n) ht_pos
  rw [explicitPoly, hdeg]
  push_cast
  have hL_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  constructor
  · have h1 : (646 / 100 : ℝ) * Real.log (n : ℝ) ≤ 2 * (alphaParam n : ℝ) + 1 := by linarith
    have hmul := mul_le_mul hk_lo h1 (by positivity) (by positivity)
    have hsq : (4 / 1000 : ℝ) * Real.log (n : ℝ) * ((646 / 100 : ℝ) * Real.log (n : ℝ)) =
        (2584 / 100000 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
    rw [hsq] at hmul
    nlinarith [sq_nonneg (Real.log (n : ℝ))]
  · have h1 : 2 * (alphaParam n : ℝ) + 1 ≤ 7 * Real.log (n : ℝ) := by linarith
    have hmul := mul_le_mul hk_hi h1 (by positivity) (by positivity)
    have hsq : (5 / 1000 : ℝ) * Real.log (n : ℝ) * (7 * Real.log (n : ℝ)) =
        (35 / 1000 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
    rw [hsq] at hmul
    nlinarith [sq_nonneg (Real.log (n : ℝ))]

/-- **Theorem 1 (Explicit form).** For every field `F`, every `n ≥ theorem16Threshold`, every
`r < n^{0.2}`, and every syntactically multi-`r`-ic depth-four circuit `C` over `F`
computing `explicitPoly F n`, `exp((1 / 1000) (log n)^2) ≤ C.size`. -/
theorem theorem1_multiRic_depthFour_lowerBound_explicit {F : Type*} [Field F]
    {n r : ℕ} (hn : theorem16Threshold ≤ n)
    (hr_lt : (r : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5))
    (C : DepthFourCircuit F (XHatVar n (alphaParam n) (kParam n) (tParam n)))
    (hC_ric : C.IsMultiRic r) (hC_comp : C.Computes (explicitPoly F n)) :
    Real.exp ((1 / 1000 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ (C.size : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso
    have hbot : ∀ b : Fin C.botCount, C.botMonom b = 0 := fun b ↦ by
      ext v
      exact Nat.le_zero.mp (hC_ric.1 b v)
    have hmid : ∀ j : Fin C.midCount,
        C.midPoly j = MvPolynomial.C (∑ b : Fin C.botCount, C.midWeight j b) := fun j ↦ by
      rw [DepthFourCircuit.midPoly_eq_sum]
      simp [hbot, MvPolynomial.monomial_zero']
    have htop : ∀ i : Fin C.topCount,
        C.topPoly i = MvPolynomial.C (C.topCoeff i *
          ∏ u : Fin (C.topFanin i), ∑ b : Fin C.botCount, C.midWeight (C.topInputs i u) b) :=
      fun i ↦ by
        rw [DepthFourCircuit.topPoly_eq_smul_prod]
        simp [hmid, MvPolynomial.smul_eq_C_mul]
    have heval : C.eval = MvPolynomial.C (∑ i : Fin C.topCount, C.topCoeff i *
        ∏ u : Fin (C.topFanin i), ∑ b : Fin C.botCount, C.midWeight (C.topInputs i u) b) := by
      rw [DepthFourCircuit.eval_eq_sum_topPoly]
      simp [htop]
    have hdeg0 : (explicitPoly F n).totalDegree = 0 := by
      rw [← (DepthFourCircuit.computes_iff _ _).mp hC_comp, heval, MvPolynomial.totalDegree_C]
    have hlog := log_ge_1000_of_ge_threshold hn
    have hbd := (totalDegree_explicitPoly_bounds F hn).1
    rw [hdeg0, Nat.cast_zero] at hbd
    nlinarith
  obtain ⟨hlog, hn_big, hα_lo, _, hα_close, hk_lo, _, hμ_lo, hμ_hi,
    hN₀_lo, _, ht_pos, ht_hi⟩ := params_bounds hn
  let α := alphaParam n
  let k := kParam n
  let μ := muParam n
  let t := tParam n
  let N₀ := baseVars n
  let N := Fintype.card (XHatVar n α k t)
  have hN_eq : N = N₀ * t := by
    simp only [N, N₀, baseVars, α, k, t, Fintype.card_prod, Fintype.card_fin]
  have hN₀_ge : n ^ 2 ≤ N₀ := hN₀_lo
  have hN_ge_N₀ : N₀ ≤ N := by
    rw [hN_eq]
    exact Nat.le_mul_of_pos_right N₀ ht_pos
  have hN_ge_n2 : n ^ 2 ≤ N := le_trans hN₀_ge hN_ge_N₀
  have hN_le_N₀3 : N ≤ N₀ ^ 3 := by
    rw [hN_eq]
    calc
      N₀ * t ≤ N₀ * N₀ ^ 2 := Nat.mul_le_mul_left N₀ ht_hi
      _ = N₀ ^ 3 := by ring
  have hN_pos : 0 < N := by
    have : 1000000 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_big 2
    omega
  have hN₀_pos : 0 < N₀ := by
    have : 1000000 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_big 2
    omega
  set γ : ℝ := 1 / 12
  by_cases hbig : (N : ℝ) ^ (γ * (μ : ℝ)) < (C.size : ℝ)
  · -- Large-circuit case: `C.size > N^{γ μ} ≥ n^{2 γ μ} ≥ exp((1/1000) (log n)^2)`.
    refine le_trans ?_ (le_of_lt hbig)
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : ((n : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hN_ge_n2
    have hpow : ((n : ℝ) ^ 2) ^ (γ * (μ : ℝ)) ≤ (N : ℝ) ^ (γ * (μ : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    refine le_trans ?_ hpow
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
      Real.log_pow, Nat.cast_ofNat]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (1 / 6 : ℝ) * ((19 / 1000 : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
        2 * Real.log (n : ℝ) * (γ * (μ : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hμ_lo (show (0 : ℝ) ≤ Real.log (n : ℝ) by linarith)
      have heq : 2 * Real.log (n : ℝ) * (γ * (μ : ℝ)) =
          (1 / 6 : ℝ) * ((μ : ℝ) * Real.log (n : ℝ)) := by simp only [γ]; ring
      rw [heq]
      linarith only [hmul]
    have hsq : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    have h2 : (1 / 1000 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        (1 / 6 : ℝ) * ((19 / 1000 : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) := by
      have : (1 / 6 : ℝ) * ((19 / 1000 : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) =
          (19 / 6000 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
      rw [this]
      linarith only [hsq]
    exact le_trans h2 h1
  · -- Small-circuit case: `C.size ≤ N^{γ μ}`; apply Lemma 17 + Lemma 7 + Theorem 16.
    push Not at hbig
    set q : ℝ := (N : ℝ) ^ (-2 * γ)
    have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hq1 : q ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN_pos) (by norm_num [γ])
    have hprob17 := lemma17_random_restriction_bottomSupport (r := r) (μ := μ) (γ := γ)
      hN_pos (by norm_num [γ]) C hC_ric hbig
    -- Verify survival probability `q = N^{-1/6} ≥ N₀^{-1/2} = p` for Lemma 7 (`c = 1/2`).
    have hq_ge_p : (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ q := by
      have hN₀_posR : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀_pos
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h1 : (N : ℝ) ^ ((1 / 6 : ℝ)) ≤ ((N₀ : ℝ) ^ (3 : ℝ)) ^ ((1 / 6 : ℝ)) := by
        refine Real.rpow_le_rpow (le_of_lt hN_posR) ?_ (by norm_num)
        rw [show (N₀ : ℝ) ^ (3 : ℝ) = (N₀ : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3]
        exact_mod_cast hN_le_N₀3
      rw [← Real.rpow_mul (le_of_lt hN₀_posR)] at h1
      norm_num at h1
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hN_posR _) h1
      rw [← Real.rpow_neg (le_of_lt hN₀_posR), ← Real.rpow_neg (le_of_lt hN_posR)] at hinv
      have hq_eq : q = (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
        simp only [q, γ]
        congr 1
        norm_num
      rw [hq_eq]
      exact hinv
    have ht_ge : (N₀ : ℝ) * Real.log (N₀ : ℝ) ≤ (t : ℝ) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hN₀_posR : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀_pos
      have hceil : (N₀ : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N₀ : ℝ) ≤ (t : ℝ) :=
        Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hceil
        (Real.rpow_nonneg (le_of_lt hN₀_posR) (-(1 / 2 : ℝ)))
      have hcomb : (N₀ : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) =
          (N₀ : ℝ) * Real.log (N₀ : ℝ) := by
        calc
          (N₀ : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ))
            = ((N₀ : ℝ) ^ ((3 : ℝ) / 2) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (N₀ : ℝ) := by ring
          _ = (N₀ : ℝ) ^ ((3 : ℝ) / 2 + -(1 / 2 : ℝ)) * Real.log (N₀ : ℝ) := by
              rw [Real.rpow_add hN₀_posR]
          _ = (N₀ : ℝ) * Real.log (N₀ : ℝ) := by norm_num
      rwa [hcomb] at hmul
    have hα_pos : 0 < α := by
      have : (1 : ℝ) ≤ (α : ℝ) := by linarith only [hα_lo, hlog]
      exact_mod_cast this
    have hk_pos : 0 < k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk_lo, hlog]
      exact_mod_cast this
    have hμ_pos : 0 < μ := by
      have : (1 : ℝ) ≤ (μ : ℝ) := by linarith only [hμ_lo, hlog]
      exact_mod_cast this
    have hprob7 := lemma7_random_restriction_projection F (n := n) (α := α) (k := k) (t := t)
      (c := 1 / 2) (q := q) (by omega) hα_pos hk_pos (by norm_num) hq0 hq1 hq_ge_p ht_ge
    -- Combine probabilities via union bound and extract a good restriction `ρ`.
    let A : Set (XHatVar n α k t → Bool) :=
      {ρ | (C.restrict ρ).HasBottomSupport μ ∧
           (C.restrict ρ).IsMultiRic r ∧
           (C.restrict ρ).size = C.size ∧
           (C.restrict ρ).eval = DepthFourCircuit.restrictAlgHom F ρ C.eval}
    let B : Set (XHatVar n α k t → Bool) :=
      {ρ | (∃ π : XHatVar n α k t → Option (XVar n α k),
              (∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂) ∧
              DepthFourCircuit.projectAlgHom F π
                (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t)) = fPoly F n α k) ∧
            Cslib.Circuits.Arithmetic.IsProjection (fPoly F n α k)
              (DepthFourCircuit.restrictAlgHom F ρ (pPoly F n α k t))}
    have hinter : 1 - (N : ℝ) ^ (-(γ * (μ : ℝ))) - ((2 : ℝ) ^ N₀)⁻¹ ≤
        ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure (A ∩ B)).toReal :=
      pmf_prob_inter_ge (restrictionPMF (XHatVar n α k t) q hq0 hq1) A B hprob17 hprob7
    have herr1 : (N : ℝ) ^ (-(γ * (μ : ℝ))) ≤ 1 / 4 := by
      have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
        have : 1000000 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_big 2
        exact_mod_cast (by omega : 4 ≤ N)
      have hγμ_ge1 : (1 : ℝ) ≤ γ * (μ : ℝ) := by
        have hμ19 : (19 : ℝ) ≤ (μ : ℝ) := by linarith only [hμ_lo, hlog]
        simp only [γ]; linarith only [hμ19]
      have h1 : (N : ℝ) ^ (-(γ * (μ : ℝ))) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (4 : ℝ)⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ (by norm_num) hN_ge4
      linarith only [h1, h2]
    have herr2 : ((2 : ℝ) ^ N₀)⁻¹ ≤ 1 / 8 := by
      have hN₀_ge3 : 3 ≤ N₀ := by
        have : 1000000 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_big 2
        omega
      have h2pow : (8 : ℝ) ≤ (2 : ℝ) ^ N₀ := by
        have : 2 ^ 3 ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by norm_num) hN₀_ge3
        exact_mod_cast this
      have hinv := inv_anti₀ (by norm_num) h2pow
      linarith only [hinv]
    have hpos :
        0 < ((restrictionPMF (XHatVar n α k t) q hq0 hq1).toOuterMeasure (A ∩ B)).toReal := by
      linarith only [hinter, herr1, herr2]
    obtain ⟨ρ, ⟨⟨hsupp, hric, hsize_eq, heval_eq⟩, ⟨⟨π, hinj, hproj_eq⟩, _⟩⟩, _⟩ :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ (A ∩ B)).mp hpos
    -- Apply Theorem 16 to `C' = (C.restrict ρ).project π`.
    let C' : DepthFourCircuit F (XVar n α k) := (C.restrict ρ).project π
    have hC'_ric : C'.IsMultiRic r := (C.restrict ρ).isMultiRic_project hric hinj
    have hC'_supp : C'.HasBottomSupport μ := (C.restrict ρ).hasBottomSupport_project hsupp π
    have hC'_comp : C'.Computes (fPoly F n α k) := by
      rw [DepthFourCircuit.computes_iff, DepthFourCircuit.eval_project, heval_eq,
        (DepthFourCircuit.computes_iff _ _).mp hC_comp]
      exact hproj_eq
    have hC'_size : C'.size = C.size := by
      rw [DepthFourCircuit.size_project, hsize_eq]
    have hthm16 := theorem16_lowBottomSupport_lowerBound_explicit
      (F := F) (n := n) (r := r) (α := α) (k := k) (μ := μ)
      hlog hr hk_pos hμ_pos (le_of_lt hr_lt) (by linarith only [hμ_hi]) hα_close
      C' hC'_ric hC'_supp hC'_comp
    rw [hC'_size] at hthm16
    refine le_trans (Real.exp_le_exp.mpr ?_) hthm16
    have hmul := mul_le_mul_of_nonneg_right hk_lo (show (0 : ℝ) ≤ Real.log (n : ℝ) by linarith)
    have heq : (1 / 4 : ℝ) * ((4 / 1000 : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ)) =
        (1 / 1000 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith only [hmul, heq]

/-- **Theorem 1.** There exist universal constants `c₀ > 0` and `n₀` such that for every field `F`
and every `n ≥ n₀`, the explicit multilinear polynomial `Q_n = explicitPoly F n` has at most `n^9`
(`n^{O(1)}`) variables, total degree `Θ((log n)^2)`, and every syntactically multi-`r`-ic
depth-four circuit over `F` with `r < n^{0.2}` computing `Q_n` has size at least
`exp(c₀ · (log n)^2)`. -/
theorem theorem1_multiRic_depthFour_lowerBound :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ (F : Type*) [Field F] {n : ℕ}, n₀ ≤ n →
        isMultilinearPoly (explicitPoly F n) ∧
        Fintype.card (XHatVar n (alphaParam n) (kParam n) (tParam n)) ≤ n ^ 9 ∧
        ((1 / 50 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((explicitPoly F n).totalDegree : ℝ) ∧
          ((explicitPoly F n).totalDegree : ℝ) ≤ (1 / 25 : ℝ) * (Real.log (n : ℝ)) ^ 2) ∧
        ∀ {r : ℕ}, (r : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) →
          ∀ (C : DepthFourCircuit F (XHatVar n (alphaParam n) (kParam n) (tParam n))),
            C.IsMultiRic r → C.Computes (explicitPoly F n) →
            Real.exp (c₀ * (Real.log (n : ℝ)) ^ 2) ≤ (C.size : ℝ) := by
  refine ⟨1 / 1000, theorem16Threshold, by norm_num, ?_⟩
  intro F _ n hn
  refine ⟨isMultilinearPoly_explicitPoly F n, card_vars_explicitPoly_le hn,
    totalDegree_explicitPoly_bounds F hn, ?_⟩
  intro r hr_lt C hC_ric hC_comp
  exact theorem1_multiRic_depthFour_lowerBound_explicit hn hr_lt C hC_ric hC_comp

end Theorem1

/-! ### Canonical Depth-Four Circuit for `P_{n, α, k}` and Theorem 1 Non-Vacuity Witness -/

section NonVacuity

/-- Canonical syntactically multilinear (`r = 1`) depth-four circuit computing `P_{n, α, k}`:
each bottom gate holds a single variable `X (x, u)`, each middle gate computes `∑ u, X (x, u)`,
and each top product gate multiplies the distinct middle gates of one monomial of `f_{n, α, k}`. -/
noncomputable def pPolyCircuit (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    DepthFourCircuit F (XHatVar n α k t) :=
  let eB : XHatVar n α k t ≃ Fin (Fintype.card (XHatVar n α k t)) :=
    Fintype.equivFin (XHatVar n α k t)
  let eV : XVar n α k ≃ Fin (Fintype.card (XVar n α k)) := Fintype.equivFin (XVar n α k)
  let eI : (Fin k → Fin n × Fin n) ≃ Fin (Fintype.card (Fin k → Fin n × Fin n)) :=
    Fintype.equivFin (Fin k → Fin n × Fin n)
  let S : Fin (Fintype.card (Fin k → Fin n × Fin n)) → Finset (XVar n α k) :=
    fun i ↦ (fMonom n α k (eI.symm i)).support
  let eS : (i : Fin (Fintype.card (Fin k → Fin n × Fin n))) → Fin (S i).card ≃ S i :=
    fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (S i))).symm
  { botCount := Fintype.card (XHatVar n α k t)
    botMonom := fun b ↦ Finsupp.single (eB.symm b) 1
    midCount := Fintype.card (XVar n α k)
    midWeight := fun j b ↦ if (eB.symm b).1 = eV.symm j then 1 else 0
    topCount := Fintype.card (Fin k → Fin n × Fin n)
    topCoeff := fun _ ↦ 1
    topFanin := fun i ↦ (S i).card
    topInputs := fun i u ↦ eV (eS i u).1 }

private lemma pPolyCircuit_midPoly (F : Type*) [CommSemiring F] (n α k t : ℕ)
    (j : Fin (Fintype.card (XVar n α k))) :
    (pPolyCircuit F n α k t).midPoly j =
      ∑ u : Fin t, X ((Fintype.equivFin (XVar n α k)).symm j, u) := by
  let eB := Fintype.equivFin (XHatVar n α k t)
  let eV := Fintype.equivFin (XVar n α k)
  change (∑ b : Fin (Fintype.card (XHatVar n α k t)),
      monomial (Finsupp.single (eB.symm b) 1) (if (eB.symm b).1 = eV.symm j then (1 : F) else 0)) =
    ∑ u : Fin t, X (eV.symm j, u)
  rw [Fintype.sum_equiv eB.symm _
    (fun v : XHatVar n α k t ↦
      monomial (Finsupp.single v 1) (if v.1 = eV.symm j then (1 : F) else 0))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (eV.symm j)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [MvPolynomial.X]
  · intro x _ hne
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (eV.symm j)) h

private lemma degreeOf_sum_X_pair (F : Type*) [CommSemiring F]
    {n α k t : ℕ} (x : XVar n α k) (v : XHatVar n α k t) :
    (∑ u : Fin t, (X (x, u) : MvPolynomial (XHatVar n α k t) F)).degreeOf v ≤
      if x = v.1 then 1 else 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨u, _, hmu⟩
  have hsingle : m = Finsupp.single (x, u) 1 := by
    rw [MvPolynomial.X] at hmu
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
  subst hsingle
  simp only [Finsupp.single_apply]
  split_ifs with heq hxv
  · exact le_rfl
  · exact absurd (congrArg Prod.fst heq) hxv
  · exact Nat.zero_le _
  · exact le_rfl

theorem pPolyCircuit_isMultiRic (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    (pPolyCircuit F n α k t).IsMultiRic 1 := by
  classical
  have hmid := pPolyCircuit_midPoly F n α k t
  refine ⟨?_, ?_⟩
  · unfold pPolyCircuit
    intro b v
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · change ∀ (i : Fin (Fintype.card (Fin k → Fin n × Fin n))) (v : XHatVar n α k t),
      let eV := Fintype.equivFin (XVar n α k)
      let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
      let S := (fMonom n α k (eI.symm i)).support
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      (Finset.univ.filter fun u : Fin S.card ↦
          0 < ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v).card ≤ 1 ∧
      ∑ u : Fin S.card, ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v ≤ 1
    intro i v
    dsimp only
    let eV := Fintype.equivFin (XVar n α k)
    let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
    let S := (fMonom n α k (eI.symm i)).support
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hdeg_le : ∀ u : Fin S.card,
        ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v ≤
          if (eS u).1 = v.1 then 1 else 0 := by
      intro u
      rw [hmid (eV (eS u).1)]
      have heq : (Fintype.equivFin (XVar n α k)).symm (eV (eS u).1) = (eS u).1 :=
        Equiv.symm_apply_apply eV _
      rw [heq]
      exact degreeOf_sum_X_pair F (eS u).1 v
    have hinj : Function.Injective fun u : Fin S.card ↦ (eS u).1 := fun u₁ u₂ h ↦
      eS.injective (Subtype.ext h)
    have hcard_le : (Finset.univ.filter fun u : Fin S.card ↦
        0 < ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have h1 : (eS u₁).1 = v.1 := by
        by_contra h
        have hd := hdeg_le u₁
        simp only [h, ↓reduceIte] at hd
        omega
      have h2 : (eS u₂).1 = v.1 := by
        by_contra h
        have hd := hdeg_le u₂
        simp only [h, ↓reduceIte] at hd
        omega
      exact hinj (h1.trans h2.symm)
    refine ⟨hcard_le, ?_⟩
    calc
      ∑ u : Fin S.card, ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v
        ≤ ∑ u : Fin S.card,
            if 0 < ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v then 1 else 0 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hd := hdeg_le u
          split_ifs at hd ⊢ <;> omega
      _ = (Finset.univ.filter fun u : Fin S.card ↦
            0 < ((pPolyCircuit F n α k t).midPoly (eV (eS u).1)).degreeOf v).card := by
          rw [Finset.card_filter]
      _ ≤ 1 := hcard_le

theorem pPolyCircuit_computes (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    (pPolyCircuit F n α k t).Computes (pPoly F n α k t) := by
  classical
  have hmid := pPolyCircuit_midPoly F n α k t
  rw [DepthFourCircuit.computes_iff, DepthFourCircuit.eval_eq_sum_topPoly, pPoly_eq_linMap_fPoly,
    fPoly_eq_sum_monomial, map_sum]
  let eV := Fintype.equivFin (XVar n α k)
  let eI := Fintype.equivFin (Fin k → Fin n × Fin n)
  change (∑ i : Fin (Fintype.card (Fin k → Fin n × Fin n)),
      let S := (fMonom n α k (eI.symm i)).support
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      C (1 : F) * ∏ u : Fin S.card, (pPolyCircuit F n α k t).midPoly (eV (eS u).1)) = _
  refine Fintype.sum_equiv eI.symm _ _ fun i ↦ ?_
  dsimp only
  rw [map_one, one_mul]
  let S := (fMonom n α k (eI.symm i)).support
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hprod1 :
      (∏ u : Fin S.card, (pPolyCircuit F n α k t).midPoly (eV (eS u).1)) =
        ∏ u : Fin S.card, ∑ w : Fin t, (X ((eS u).1, w) : MvPolynomial (XHatVar n α k t) F) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [hmid (eV (eS u).1)]
    have heq : (Fintype.equivFin (XVar n α k)).symm (eV (eS u).1) = (eS u).1 :=
      Equiv.symm_apply_apply eV _
    rw [heq]
  rw [hprod1]
  have hprod2 :
      (∏ u : Fin S.card, ∑ w : Fin t, (X ((eS u).1, w) : MvPolynomial (XHatVar n α k t) F)) =
        ∏ x ∈ S, ∑ w : Fin t, (X (x, w) : MvPolynomial (XHatVar n α k t) F) := by
    rw [Fintype.prod_equiv eS _
      (fun x : S ↦ ∑ w : Fin t, (X (x.1, w) : MvPolynomial (XHatVar n α k t) F)) (fun _ ↦ rfl)]
    exact Finset.prod_coe_sort S
      (fun x ↦ ∑ w : Fin t, (X (x, w) : MvPolynomial (XHatVar n α k t) F))
  rw [hprod2, linMap_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hml := isMultilinearMonom_fMonom n α k (eI.symm i) x
  have hpos : 0 < fMonom n α k (eI.symm i) x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have heq1 : fMonom n α k (eI.symm i) x = 1 := by omega
  rw [heq1, pow_one]

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1 over `ℚ`: there exist
`n ≥ theorem16Threshold`, `r = 1` with `0 < r < n^{0.2}`, and a concrete syntactically multi-`r`-ic
depth-four circuit computing `explicitPoly ℚ n`. -/
theorem theorem1_nonvacuity_witness :
    ∃ (n r : ℕ)
      (C : DepthFourCircuit ℚ (XHatVar n (alphaParam n) (kParam n) (tParam n))),
      theorem16Threshold ≤ n ∧ 0 < r ∧ (r : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) ∧
      C.IsMultiRic r ∧ C.Computes (explicitPoly ℚ n) := by
  let n : ℕ := theorem16Threshold
  have ⟨_, hn_big, _⟩ := params_bounds (n := n) le_rfl
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hr_lt : ((1 : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Nat.cast_one]
    exact Real.one_lt_rpow hn_gt1 (by norm_num)
  refine ⟨n, 1, pPolyCircuit ℚ n (alphaParam n) (kParam n) (tParam n), le_rfl, by omega, hr_lt,
    pPolyCircuit_isMultiRic ℚ n (alphaParam n) (kParam n) (tParam n),
    pPolyCircuit_computes ℚ n (alphaParam n) (kParam n) (tParam n)⟩

end NonVacuity

end Papers.lipics_stacs_2020_47
