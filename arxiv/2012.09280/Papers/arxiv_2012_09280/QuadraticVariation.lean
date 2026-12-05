module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Transform.Basic
public import Papers.arxiv_2012_09280.LargeDeviations

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Variation of the Degree Martingale Process

Formalization of Section 6 (`\label{sec:var}`) of Griffiths–Koch–Secco (`arXiv:2012.09280`):

1. **Exact conditional variance and first/second moment identities**:
   `condExp_stepIncrement_one_sub_avgDegree`,
   `condExp_stepIncrement_one_sq_sub_degreeSecondMoment`, and
   `condExp_centeredIncrement_one_sq_eq`, relating $\mathbb{E}[X_1^{\mathcal{H}}(B_i)^2 \mid
   \mathcal{F}_{i-1}]$ to the $1$-uniform degree hypergraphs `degHypergraph` and
   `degSqHypergraph`.
2. **Concentration of one-step conditional variances (`lem:var`)**:
   `condExp_centeredIncrement_one_sq_close`, bounding the probability that
   $|\mathbb{E}[X_1(B_i)^2 \mid B_{i-1}] - \sigma^2(\mathcal{H})| > \varepsilon N^{2r-2}$ for
   some $1 \le i \le m$.
3. **Coefficient Riemann-sum estimate and quadratic variation (`prop:var`)**:
   `sum_degreeProcess_coeff_sq_sub_le`, `degreeQuadVar_close`, `degreeMartingale`,
   `martingale_degreeMartingale`, and `degreeQuadVar_eq_predictableQuadVariation_degreeProcess`
   linking `H.degreeQuadVar m` to `MeasureTheory.predictableQuadVariation`.
4. **Witnesses**: `starFinFour_degreeQuadVar_witness` on `[Nontrivial]` `Fin 4`.

## Main declarations

- `Papers.«arxiv-2012.09280».condExp_stepIncrement_one_sub_avgDegree`
- `Papers.«arxiv-2012.09280».condExp_stepIncrement_one_sq_sub_degreeSecondMoment`
- `Papers.«arxiv-2012.09280».condExp_centeredIncrement_one_sq_eq`
- `Papers.«arxiv-2012.09280».condExp_centeredIncrement_one_sq_close`
- `Papers.«arxiv-2012.09280».sum_degreeProcess_coeff_sq_sub_le`
- `Papers.«arxiv-2012.09280».degreeQuadVar_close`
- `Papers.«arxiv-2012.09280».degreeMartingale`
- `Papers.«arxiv-2012.09280».martingale_degreeMartingale`
- `Papers.«arxiv-2012.09280».degreeQuadVar_eq_predictableQuadVariation_degreeProcess`
- `Papers.«arxiv-2012.09280».starFinFour_degreeQuadVar_witness`

## Source correspondence

`irreg.tex`, Section 6 (`\label{sec:var}`):
- `\label{lem:var}`: `condExp_centeredIncrement_one_sq_close`.
- `\label{prop:var}`: `degreeQuadVar_close`.

## Formalization notes

- Sec. 6 (`irreg.tex`, line 1045) writes $\mathbb{E}[X^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$ inside
  the definition of $V^{\mathcal{H}}(m)$ where $\mathbb{E}[X_1^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$
  is meant (already noted in `ExposureDefs.lean` and used in `degreeQuadVar`).
-/

public section

namespace Papers.arxiv_2012_09280

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Finset NNReal

/-! ### 1. Exact Conditional Moment Identities and Helper Bounds -/

section ConditionalMoments

private lemma measurableSingletonClass_set_qv {V : Type*} [Finite V] :
    MeasurableSingletonClass (Set V) := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨fun S ↦ ?_⟩
  let T : Finset V := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set V) = S := by ext v; simp [T]
  have heq : ({S} : Set (Set V)) = {A : Set V | (T : Set V) ⊆ A} ∩
      {A : Set V | Disjoint ((Tᶜ : Finset V) : Set V) A} := by
    rw [← hTS]; ext A
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx hT ↦ hx hT⟩,
      fun ⟨h1, h2⟩ ↦ Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvT ↦ h2 hvT hv, fun hv ↦ h1 v hv⟩⟩
  exact heq ▸ (ProbabilityTheory.measurableSet_subset_finset T).inter
    (ProbabilityTheory.measurableSet_disjoint_finset Tᶜ)

private lemma measurableSet_of_finite_set_qv {V : Type*} [Finite V] (E : Set (Set V)) :
    MeasurableSet E :=
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set_qv
  E.toFinite.measurableSet

private lemma real_map_orderingPrefix_uniformOrderingMeasure {V : Type*} [Fintype V] {m : ℕ}
    (hm : m ≤ Fintype.card V) (E : Set (Set V)) :
    (uniformOrderingMeasure V).real {ω : VertexOrdering V | (orderingPrefix ω m : Set V) ∈ E} =
      (uniformSubsetMeasure V m).real E := by
  simp only [measureReal_def]
  change ((uniformOrderingMeasure V)
      ((fun ω : VertexOrdering V ↦ (orderingPrefix ω m : Set V)) ⁻¹' E)).toReal = _
  rw [← map_orderingPrefix_uniformOrderingMeasure hm,
    Measure.map_apply Measurable.of_discrete (measurableSet_of_finite_set_qv E)]

/-- Exact identity relating $\mathbb{E}[A_1^{\mathcal{H}}(B_i) \mid B_{i-1}] - \bar{d}$ to the
uniform deviation of `H.degHypergraph` on $B_{i-1}$. -/
theorem condExp_stepIncrement_one_sub_avgDegree {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V)
    (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[H.stepIncrement 1 i | orderingFiltration V (i - 1)] ω -
        H.avgDegree =
      -H.degHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V) /
        ((Fintype.card V : ℝ) - i + 1) := by
  have hfn : H.stepIncrement 1 i = fun ω' ↦ H.degree (ω'.toEquiv ⟨i - 1, by omega⟩) :=
    funext (H.stepIncrement_one_eq_degree hi1 hiN)
  rw [hfn, condExp_orderingFiltration_step_sub hi1 hiN (fun _ x ↦ H.degree x) ω]
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hiN_sub : (Fintype.card V : ℝ) - ((i : ℝ) - 1) = (Fintype.card V : ℝ) - i + 1 := by ring
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - i + 1 := by
    have : (i : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hiN
    linarith
  have hmean : H.degHypergraph.uniformMean (i - 1) =
      (((i : ℝ) - 1) / Fintype.card V) * ∑ x : V, H.degree x := by
    rw [H.degHypergraph.uniformMean_eq (by omega : i - 1 ≤ Fintype.card V),
      Nat.descFactorial_one, Nat.descFactorial_one, H.degHypergraph_edgeWeightSum,
      Nat.cast_sub hi1, Nat.cast_one]
  rw [hiN_sub, H.avgDegree_def, H.degHypergraph.uniformDev_def,
    H.degHypergraph_inducedCount_coe, hmean]
  field_simp [hN_pos.ne', hden_pos.ne']
  ring

/-- Exact identity relating $\mathbb{E}[A_1^{\mathcal{H}}(B_i)^2 \mid B_{i-1}] - \bar{d}^{(2)}$
to the uniform deviation of `H.degSqHypergraph` on $B_{i-1}$. -/
theorem condExp_stepIncrement_one_sq_sub_degreeSecondMoment {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V)
    (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[fun ω' ↦ H.stepIncrement 1 i ω' ^ 2 |
          orderingFiltration V (i - 1)] ω - H.degreeSecondMoment =
      -H.degSqHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V) /
        ((Fintype.card V : ℝ) - i + 1) := by
  have hfn : (fun ω' ↦ H.stepIncrement 1 i ω' ^ 2) =
      fun ω' ↦ H.degree (ω'.toEquiv ⟨i - 1, by omega⟩) ^ 2 :=
    funext fun ω' ↦ by rw [H.stepIncrement_one_eq_degree hi1 hiN ω']
  rw [hfn, condExp_orderingFiltration_step_sub hi1 hiN (fun _ x ↦ H.degree x ^ 2) ω]
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hiN_sub : (Fintype.card V : ℝ) - ((i : ℝ) - 1) = (Fintype.card V : ℝ) - i + 1 := by ring
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - i + 1 := by
    have : (i : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hiN
    linarith
  have hmean : H.degSqHypergraph.uniformMean (i - 1) =
      (((i : ℝ) - 1) / Fintype.card V) * ∑ x : V, H.degree x ^ 2 := by
    rw [H.degSqHypergraph.uniformMean_eq (by omega : i - 1 ≤ Fintype.card V),
      Nat.descFactorial_one, Nat.descFactorial_one, H.degSqHypergraph_edgeWeightSum,
      Nat.cast_sub hi1, Nat.cast_one]
  rw [hiN_sub, H.degreeSecondMoment_def, H.degSqHypergraph.uniformDev_def,
    H.degSqHypergraph_inducedCount_coe, hmean]
  field_simp [hN_pos.ne', hden_pos.ne']
  ring

/-- Conditional variance identity
$\mathbb{E}[X_1(B_i)^2 \mid B_{i-1}] = \mathbb{E}[A_1(B_i)^2 \mid B_{i-1}] -
(\mathbb{E}[A_1(B_i) \mid B_{i-1}])^2$. -/
theorem condExp_centeredIncrement_one_sq_eq {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i : ℕ) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
        orderingFiltration V (i - 1)] ω =
      (uniformOrderingMeasure V)[fun ω' ↦ H.stepIncrement 1 i ω' ^ 2 |
          orderingFiltration V (i - 1)] ω -
        ((uniformOrderingMeasure V)[H.stepIncrement 1 i |
          orderingFiltration V (i - 1)] ω) ^ 2 := by
  let μ := uniformOrderingMeasure V
  let ℱ := orderingFiltration V (i - 1)
  let A : VertexOrdering V → ℝ := H.stepIncrement 1 i
  let g : VertexOrdering V → ℝ := μ[A | ℱ]
  have hsq : (fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2) =
      ((fun ω' ↦ A ω' ^ 2) - (2 : ℝ) • (g * A)) + g ^ 2 := by
    ext ω'; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.pow_apply, H.centeredIncrement_def]; ring
  have hadd := condExp_add
    (Integrable.of_finite (μ := μ) (f := (fun ω' ↦ A ω' ^ 2) - (2 : ℝ) • (g * A)))
    (Integrable.of_finite (μ := μ) (f := g ^ 2)) ℱ
  have hsub := condExp_sub (Integrable.of_finite (μ := μ) (f := fun ω' ↦ A ω' ^ 2))
    (Integrable.of_finite (μ := μ) (f := (2 : ℝ) • (g * A))) ℱ
  have hsmul := condExp_smul (2 : ℝ) (g * A) ℱ (μ := μ)
  have hmul : μ[g * A | ℱ] =ᵐ[μ] g * g :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (μ := μ) (m := ℱ))
      Integrable.of_finite Integrable.of_finite
  have hg2 : μ[g ^ 2 | ℱ] = g ^ 2 :=
    condExp_of_stronglyMeasurable ((orderingFiltration V).le (i - 1))
      ((stronglyMeasurable_condExp (μ := μ) (m := ℱ)).pow 2) Integrable.of_finite
  have hae : μ[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 | ℱ] =ᵐ[μ]
      fun ω' ↦ μ[fun ω'' ↦ A ω'' ^ 2 | ℱ] ω' - g ω' ^ 2 := by
    rw [hsq]
    filter_upwards [hadd, hsub, hsmul, hmul] with ω' ha hs hsm hm
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.pow_apply, hg2] at ha hs hsm hm ⊢
    rw [ha, hs, hsm, hm]; ring
  exact eq_of_ae_eq_uniformOrderingMeasure hae ω

private lemma avgDegree_le_pow_mul_maxSetDegree {k r : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (hr : 1 ≤ r) (hrk : r ≤ k) (hV : 1 ≤ Fintype.card V) :
    H.avgDegree ≤ (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r := by
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV
  rw [H.avgDegree_def, div_le_iff₀ hN_pos]
  calc ∑ x : V, H.degree x
      ≤ ∑ _x : V, (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r :=
        Finset.sum_le_sum fun x _ ↦ H.degree_le_pow_mul_maxSetDegree hr hrk x
    _ = (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma degreeSecondMoment_le_sq_mul_pow_maxSetDegree {k r : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (hr : 1 ≤ r) (hrk : r ≤ k) {C : ℝ}
    (hmax : H.maxSetDegree r ≤ C) (hV : 1 ≤ Fintype.card V) :
    H.degreeSecondMoment ≤ C ^ 2 * (Fintype.card V : ℝ) ^ (2 * r - 2) := by
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV
  have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
  rw [H.degreeSecondMoment_def, div_le_iff₀ hN_pos]
  calc ∑ x : V, H.degree x ^ 2
      ≤ ∑ _x : V, C ^ 2 * (Fintype.card V : ℝ) ^ (2 * r - 2) := Finset.sum_le_sum fun x _ ↦ by
        have hdx : H.degree x ≤ C * (Fintype.card V : ℝ) ^ (r - 1) :=
          (H.degree_le_pow_mul_maxSetDegree hr hrk x).trans
            ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (mul_comm _ _))
        have hsq := pow_le_pow_left₀ (H.degree_nonneg x) hdx 2
        rw [mul_pow, ← pow_mul, h2r] at hsq
        exact hsq
    _ = C ^ 2 * (Fintype.card V : ℝ) ^ (2 * r - 2) * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma maxSetDegree_one_le {k r : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (hr : 1 ≤ r) (hrk : r ≤ k) {C : ℝ}
    (hmax : H.maxSetDegree r ≤ C) :
    H.maxSetDegree 1 ≤ C * (Fintype.card V : ℝ) ^ (r - 1) := by
  have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  refine (H.maxSetDegree_le_iff (by positivity)).mpr fun R hR ↦ ?_
  exact (H.setDegree_le_pow_mul_maxSetDegree hr hrk hR).trans
    ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (mul_comm _ _))

end ConditionalMoments

/-! ### 2. Concentration of One-Step Conditional Variances (`lem:var`) -/

section LemmaVar

/-- **Conditional variance concentration (`lem:var`, Section 6)**:
for $2 \le r \le k$ and $\Delta_r(\mathcal{H}) \le C$, simultaneously for all $1 \le i \le m \le
t N$ ($t \le 1/2$), $|\mathbb{E}[X_1(B_i)^2 \mid B_{i-1}] - \sigma^2(\mathcal{H})| \le
\varepsilon N^{2r-2}$ except on an event of probability at most $4 N^2 \exp(-c t N)$. -/
theorem condExp_centeredIncrement_one_sq_close {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)
      (_hmax : H.maxSetDegree r ≤ C) {t : ℝ} (_ht : t ≤ 1 / 2) {m : ℕ}
      (_hm : (m : ℝ) ≤ t * Fintype.card V),
      (uniformOrderingMeasure V).real
          {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m,
            ε * (Fintype.card V : ℝ) ^ (2 * r - 2) <
              |(uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
                  orderingFiltration V (i - 1)] ω - H.degreeVariance|} ≤
        4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-c * t * Fintype.card V) := by
  classical
  let δ : ℝ := min (ε / (8 * C)) (Real.sqrt (ε / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hC2_pos : 0 < C ^ 2 := by positivity
  obtain ⟨c₁, hc₁, hldp₁⟩ := large_deviation_uniformSubset (k := 1) (r := 1)
    le_rfl le_rfl hC (half_pos hδ_pos)
  obtain ⟨c₂, hc₂, hldp₂⟩ := large_deviation_uniformSubset (k := 1) (r := 1)
    le_rfl le_rfl hC2_pos (by positivity : 0 < ε / 4)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {V} _ H hmax {t} ht {m} hm ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hset0 : {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 0,
        ε * N ^ (2 * r - 2) <
          |(uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
              orderingFiltration V (i - 1)] ω - H.degreeVariance|} = ∅ := by
      ext ω; simp
    rw [hset0, measureReal_empty]; positivity
  · have hV1 : 1 ≤ Fintype.card V := by
      by_contra hlt
      have hV0 : Fintype.card V = 0 := by omega
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have h0 : N = 0 := by simp [N, hV0]
      rw [h0, mul_zero] at hm
      linarith
    have hN_pos : 0 < N := Nat.cast_pos.mpr hV1
    have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hV1
    have hm_le_N2 : (m : ℝ) ≤ N / 2 := hm.trans (by nlinarith)
    have hm_le_N : m ≤ Fintype.card V := by
      have : (m : ℝ) ≤ N := by linarith
      dsimp only [N] at this
      exact_mod_cast this
    have ht_pos : 0 < t := by
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      nlinarith
    have hr1 : 1 ≤ r := by omega
    have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
    set s₁ : ℝ := (N ^ (r - 1))⁻¹
    set s₂ : ℝ := (N ^ (2 * r - 2))⁻¹
    have hs₁_pos : 0 < s₁ := inv_pos.mpr (pow_pos hN_pos _)
    have hs₂_pos : 0 < s₂ := inv_pos.mpr (pow_pos hN_pos _)
    let H₁ : WeightedUniformHypergraph 1 V := H.degHypergraph.scale s₁ hs₁_pos.le
    let H₂ : WeightedUniformHypergraph 1 V := H.degSqHypergraph.scale s₂ hs₂_pos.le
    have hmax1 : H₁.maxSetDegree 1 ≤ C := by
      rw [show H₁.maxSetDegree 1 = s₁ * H.degHypergraph.maxSetDegree 1 from
        H.degHypergraph.scale_maxSetDegree s₁ hs₁_pos.le 1, H.degHypergraph_maxSetDegree_one]
      calc s₁ * H.maxSetDegree 1
          ≤ s₁ * (C * N ^ (r - 1)) :=
            mul_le_mul_of_nonneg_left (maxSetDegree_one_le H hr1 hrk hmax) hs₁_pos.le
        _ = C := by dsimp only [s₁]; field_simp [(pow_pos hN_pos (r - 1)).ne']
    have hmax2 : H₂.maxSetDegree 1 ≤ C ^ 2 := by
      rw [show H₂.maxSetDegree 1 = s₂ * H.degSqHypergraph.maxSetDegree 1 from
        H.degSqHypergraph.scale_maxSetDegree s₂ hs₂_pos.le 1, H.degSqHypergraph_maxSetDegree_one]
      have hsq : H.maxSetDegree 1 ^ 2 ≤ (C * N ^ (r - 1)) ^ 2 :=
        pow_le_pow_left₀ (H.maxSetDegree_nonneg 1) (maxSetDegree_one_le H hr1 hrk hmax) 2
      have hsq_eq : (C * N ^ (r - 1)) ^ 2 = C ^ 2 * N ^ (2 * r - 2) := by
        rw [mul_pow, ← pow_mul, h2r]
      calc s₂ * H.maxSetDegree 1 ^ 2
          ≤ s₂ * (C ^ 2 * N ^ (2 * r - 2)) :=
            mul_le_mul_of_nonneg_left (hsq.trans_eq hsq_eq) hs₂_pos.le
        _ = C ^ 2 := by dsimp only [s₂]; field_simp [(pow_pos hN_pos (2 * r - 2)).ne']
    let E₁ : ℕ → Set (VertexOrdering V) := fun i ↦
      {ω : VertexOrdering V | (δ / 2) * N ≤ |H₁.uniformDev (i - 1) (orderingPrefix ω (i - 1))|}
    let E₂ : ℕ → Set (VertexOrdering V) := fun i ↦
      {ω : VertexOrdering V | (ε / 4) * N ≤ |H₂.uniformDev (i - 1) (orderingPrefix ω (i - 1))|}
    have hsub : {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m,
          ε * N ^ (2 * r - 2) <
            |(uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
                orderingFiltration V (i - 1)] ω - H.degreeVariance|} ⊆
        ⋃ i ∈ Finset.Icc 1 m, (E₁ i ∪ E₂ i) := by
      rintro ω ⟨i, hi, hlt⟩
      rw [Finset.mem_Icc] at hi
      have hiN : i ≤ Fintype.card V := hi.2.trans hm_le_N
      have hiN_le : (i : ℝ) ≤ N / 2 := (Nat.cast_le.mpr hi.2).trans hm_le_N2
      have hden_ge : N / 2 ≤ N - i + 1 := by linarith
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr hi, ?_⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      simp only [E₁, E₂, Set.mem_ofPred_eq, not_le] at hnot
      have h1 : |H.degHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)| <
          (δ / 2) * N ^ r := by
        have hsc := hnot.1
        rw [H.degHypergraph.scale_uniformDev, abs_mul, abs_of_pos hs₁_pos] at hsc
        dsimp only [s₁] at hsc
        rw [inv_mul_lt_iff₀ (pow_pos hN_pos (r - 1))] at hsc
        calc |H.degHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)|
            < N ^ (r - 1) * ((δ / 2) * N) := hsc
          _ = (δ / 2) * (N ^ (r - 1) * N) := by ring
          _ = (δ / 2) * N ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      have h2 : |H.degSqHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)| <
          (ε / 4) * N ^ (2 * r - 1) := by
        have hsc := hnot.2
        rw [H.degSqHypergraph.scale_uniformDev, abs_mul, abs_of_pos hs₂_pos] at hsc
        dsimp only [s₂] at hsc
        rw [inv_mul_lt_iff₀ (pow_pos hN_pos (2 * r - 2))] at hsc
        calc |H.degSqHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)|
            < N ^ (2 * r - 2) * ((ε / 4) * N) := hsc
          _ = (ε / 4) * (N ^ (2 * r - 2) * N) := by ring
          _ = (ε / 4) * N ^ (2 * r - 1) := by
              rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
      set a := (uniformOrderingMeasure V)[H.stepIncrement 1 i | orderingFiltration V (i - 1)] ω
      set b := H.avgDegree
      set a₂ := (uniformOrderingMeasure V)[fun ω' ↦ H.stepIncrement 1 i ω' ^ 2 |
        orderingFiltration V (i - 1)] ω
      set b₂ := H.degreeSecondMoment
      have hab : |a - b| ≤ δ * N ^ (r - 1) := by
        have heq := condExp_stepIncrement_one_sub_avgDegree H hi.1 hiN ω
        rw [heq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < N - i + 1)]
        refine (div_le_iff₀ (by linarith : 0 < N - i + 1)).mpr ?_
        have hNr : N ^ r = N ^ (r - 1) * N := by
          rw [← pow_succ, show r - 1 + 1 = r by omega]
        calc |H.degHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)|
            ≤ (δ / 2) * N ^ r := h1.le
          _ = (δ * N ^ (r - 1)) * (N / 2) := by rw [hNr]; ring
          _ ≤ (δ * N ^ (r - 1)) * (N - i + 1) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have ha₂b₂ : |a₂ - b₂| ≤ (ε / 2) * N ^ (2 * r - 2) := by
        have heq := condExp_stepIncrement_one_sq_sub_degreeSecondMoment H hi.1 hiN ω
        rw [heq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < N - i + 1)]
        refine (div_le_iff₀ (by linarith : 0 < N - i + 1)).mpr ?_
        have hN2r : N ^ (2 * r - 1) = N ^ (2 * r - 2) * N := by
          rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
        calc |H.degSqHypergraph.uniformDev (i - 1) (orderingPrefix ω (i - 1) : Set V)|
            ≤ (ε / 4) * N ^ (2 * r - 1) := h2.le
          _ = ((ε / 2) * N ^ (2 * r - 2)) * (N / 2) := by rw [hN2r]; ring
          _ ≤ ((ε / 2) * N ^ (2 * r - 2)) * (N - i + 1) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hb_nn : 0 ≤ b := by
        dsimp only [b]; rw [H.avgDegree_def]
        exact div_nonneg (Finset.sum_nonneg fun x _ ↦ H.degree_nonneg x) hN_pos.le
      have hb_le : b ≤ C * N ^ (r - 1) :=
        (avgDegree_le_pow_mul_maxSetDegree H hr1 hrk hV1).trans
          ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (mul_comm _ _))
      have hδ_sq : δ ^ 2 ≤ ε / 4 := by
        have h := pow_le_pow_left₀ hδ_pos.le (min_le_right (ε / (8 * C)) (Real.sqrt (ε / 4))) 2
        rwa [Real.sq_sqrt (by positivity)] at h
      have hδ_lin : 2 * C * δ ≤ ε / 4 := by
        have h := mul_le_mul_of_nonneg_left (min_le_left (ε / (8 * C)) (Real.sqrt (ε / 4)))
          (by positivity : 0 ≤ 2 * C)
        exact h.trans_eq (by field_simp [hC.ne']; ring)
      have hvar_eq : (uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
          orderingFiltration V (i - 1)] ω - H.degreeVariance = (a₂ - b₂) - (a ^ 2 - b ^ 2) := by
        rw [condExp_centeredIncrement_one_sq_eq, H.degreeVariance_eq_sub_sq]; ring
      have hsq_diff : |a ^ 2 - b ^ 2| ≤ |a - b| ^ 2 + 2 * b * |a - b| := by
        have h1 : a ^ 2 - b ^ 2 = (a - b) ^ 2 + 2 * b * (a - b) := by ring
        rw [h1]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_sq, sq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hb_nn])
      have hsq_term : |a - b| ^ 2 ≤ (ε / 4) * N ^ (2 * r - 2) := by
        calc |a - b| ^ 2 ≤ (δ * N ^ (r - 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = δ ^ 2 * N ^ (2 * r - 2) := by rw [mul_pow, ← pow_mul, h2r]
          _ ≤ (ε / 4) * N ^ (2 * r - 2) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
      have hlin_term : 2 * b * |a - b| ≤ (ε / 4) * N ^ (2 * r - 2) := by
        calc 2 * b * |a - b| ≤ 2 * (C * N ^ (r - 1)) * (δ * N ^ (r - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by norm_num)) hab
                (abs_nonneg _) (by positivity)
          _ = (2 * C * δ) * (N ^ (r - 1) * N ^ (r - 1)) := by ring
          _ = (2 * C * δ) * N ^ (2 * r - 2) := by
              rw [← pow_add, show (r - 1) + (r - 1) = 2 * r - 2 by omega]
          _ ≤ (ε / 4) * N ^ (2 * r - 2) := mul_le_mul_of_nonneg_right hδ_lin (by positivity)
      have htri : |H.degreeVariance - (uniformOrderingMeasure V)[fun ω' ↦
          H.centeredIncrement 1 i ω' ^ 2 | orderingFiltration V (i - 1)] ω| ≤
          ε * N ^ (2 * r - 2) := by
        rw [abs_sub_comm, hvar_eq]
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_sub_comm] at hlt
      linarith
    have ht0_one : (1 / 2 : ℝ) * N ^ (-(1 : ℝ) / 1) ≤ t := by
      have : (1 / 2 : ℝ) * N ^ (-(1 : ℝ) / 1) = (1 / 2 : ℝ) * N⁻¹ := by
        rw [show (-(1 : ℝ) / 1) = -1 by ring, Real.rpow_neg_one]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hm_div : 1 / N ≤ t := (div_le_iff₀ hN_pos).mpr (h1.trans hm)
      rw [this, ← one_div]
      linarith [(one_div_le_one_div_of_le (by positivity) (by linarith : N ≤ 2 * N)).trans hm_div]
    have hone_ht0 : (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ≤
        (1 : ℝ) := by
      simpa [N] using ht0_one.trans (ht.trans (by norm_num))
    have hterm : ∀ i ∈ Finset.Icc 1 m, (uniformOrderingMeasure V).real (E₁ i ∪ E₂ i) ≤
        4 * N * Real.exp (-min c₁ c₂ * t * N) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hiN : i - 1 ≤ Fintype.card V := Nat.le_trans (Nat.sub_le i 1) (hi.2.trans hm_le_N)
      have hi_le_one : ((i - 1 : ℕ) : ℝ) ≤ 1 * N := by
        rw [one_mul]; dsimp only [N]; exact_mod_cast hiN
      have hE₁ : (uniformOrderingMeasure V).real (E₁ i) ≤
          2 * N * Real.exp (-min c₁ c₂ * t * N) := by
        rw [show E₁ i = {ω : VertexOrdering V | (orderingPrefix ω (i - 1) : Set V) ∈
            {S : Set V | (δ / 2) * 1 ^ 1 * N ^ 1 ≤ |H₁.uniformDev (i - 1) S|}} by
            ext ω; simp [E₁],
          real_map_orderingPrefix_uniformOrderingMeasure hiN]
        have hb := hldp₁ hV1 H₁ hmax1 hone_ht0 le_rfl hi_le_one
        rw [Real.one_rpow, mul_one] at hb
        have hexp : Real.exp (-c₁ * N) ≤ Real.exp (-min c₁ c₂ * t * N) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : min c₁ c₂ * t ≤ c₁ * 1 :=
            mul_le_mul (min_le_left c₁ c₂) (ht.trans (by norm_num)) ht_pos.le hc₁.le
          nlinarith
        exact hb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      have hE₂ : (uniformOrderingMeasure V).real (E₂ i) ≤
          2 * N * Real.exp (-min c₁ c₂ * t * N) := by
        rw [show E₂ i = {ω : VertexOrdering V | (orderingPrefix ω (i - 1) : Set V) ∈
            {S : Set V | (ε / 4) * 1 ^ 1 * N ^ 1 ≤ |H₂.uniformDev (i - 1) S|}} by
            ext ω; simp [E₂],
          real_map_orderingPrefix_uniformOrderingMeasure hiN]
        have hb := hldp₂ hV1 H₂ hmax2 hone_ht0 le_rfl hi_le_one
        rw [Real.one_rpow, mul_one] at hb
        have hexp : Real.exp (-c₂ * N) ≤ Real.exp (-min c₁ c₂ * t * N) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : min c₁ c₂ * t ≤ c₂ * 1 :=
            mul_le_mul (min_le_right c₁ c₂) (ht.trans (by norm_num)) ht_pos.le hc₂.le
          nlinarith
        exact hb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      exact (measureReal_union_le _ _).trans (by linarith)
    calc (uniformOrderingMeasure V).real
            {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m,
              ε * N ^ (2 * r - 2) <
                |(uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
                    orderingFiltration V (i - 1)] ω - H.degreeVariance|}
        ≤ (uniformOrderingMeasure V).real (⋃ i ∈ Finset.Icc 1 m, (E₁ i ∪ E₂ i)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i ∈ Finset.Icc 1 m, (uniformOrderingMeasure V).real (E₁ i ∪ E₂ i) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 m, (4 * N * Real.exp (-min c₁ c₂ * t * N)) :=
          Finset.sum_le_sum hterm
      _ = (#(Finset.Icc 1 m) : ℝ) * (4 * N * Real.exp (-min c₁ c₂ * t * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (4 * N * Real.exp (-min c₁ c₂ * t * N)) := by
          have hcard : (#(Finset.Icc 1 m) : ℝ) ≤ N := by
            rw [Nat.card_Icc]; have : m + 1 - 1 ≤ Fintype.card V := by omega
            dsimp only [N]; exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * N ^ 2 * Real.exp (-min c₁ c₂ * t * N) := by ring

end LemmaVar

/-! ### 3. Coefficient Riemann Sum, Quadratic Variation (`prop:var`), and Martingale Link -/

section PropositionVar

private lemma sum_Icc_one_sub_prev (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

/-- Elementary telescoping Riemann-sum approximation for the squared coefficients in
`H.degreeQuadVar m` when `1 ≤ k`, `1 ≤ N`, and `(m : ℝ) / N ≤ 1 / 2`. -/
theorem sum_degreeProcess_coeff_sq_sub_le {k : ℕ} (hk : 1 ≤ k) {m N : ℕ} (hN : 1 ≤ N)
    (hm : (m : ℝ) / N ≤ 1 / 2) :
    0 ≤ (∑ i ∈ Finset.Icc 1 m,
        (((m : ℝ) / N) ^ (k - 1) * (1 - (m : ℝ) / N) / (1 - (i : ℝ) / N)) ^ 2) -
        ((m : ℝ) / N) ^ (2 * k - 1) * (1 - (m : ℝ) / N) * N ∧
      (∑ i ∈ Finset.Icc 1 m,
        (((m : ℝ) / N) ^ (k - 1) * (1 - (m : ℝ) / N) / (1 - (i : ℝ) / N)) ^ 2) -
        ((m : ℝ) / N) ^ (2 * k - 1) * (1 - (m : ℝ) / N) * N ≤
        8 * ((m : ℝ) / N) ^ (2 * k - 1) := by
  have hk_ne : 2 * k - 1 ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [hk_ne]
  · set t : ℝ := (m : ℝ) / N
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have ht_nn : 0 ≤ t := by positivity
    have h1mt_ge : 1 / 2 ≤ 1 - t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have h1mt_le : 1 - t ≤ 1 := by linarith
    let f : ℕ → ℝ := fun i ↦ (N : ℝ) / (1 - (i : ℝ) / N)
    have htel : ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) = t / (1 - t) * N := by
      rw [sum_Icc_one_sub_prev]
      simp only [f, Nat.cast_zero, zero_div, sub_zero, div_one, t]
      have hNm_ne : (N : ℝ) - m ≠ 0 := by
        have hmt : (m : ℝ) ≤ N / 2 := (div_le_iff₀ hN_pos).mp hm |>.trans (by linarith)
        linarith
      field_simp [h1mt_pos.ne', hNm_ne]
      ring
    have hterm_diff : ∀ i ∈ Finset.Icc 1 m,
        0 ≤ 1 / (1 - (i : ℝ) / N) ^ 2 - (f i - f (i - 1)) ∧
          1 / (1 - (i : ℝ) / N) ^ 2 - (f i - f (i - 1)) ≤ 8 / N := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      set a : ℝ := 1 - (i : ℝ) / N
      set b : ℝ := 1 - ((i - 1 : ℕ) : ℝ) / N
      have hi_le : (i : ℝ) / N ≤ t := div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2) hN_pos.le
      have ha_ge : 1 / 2 ≤ a := by dsimp only [a]; linarith
      have ha_pos : 0 < a := by linarith
      have hba_eq : b - a = 1 / N := by
        dsimp only [a, b]; rw [Nat.cast_sub hi.1, Nat.cast_one]
        field_simp [hN_pos.ne']; ring
      have hN_inv_pos : (0 : ℝ) < 1 / N := one_div_pos.mpr hN_pos
      have hb_ge : 1 / 2 ≤ b := by linarith
      have hb_pos : 0 < b := by linarith
      have hNba : (N : ℝ) * (b - a) = 1 := by rw [hba_eq]; field_simp [hN_pos.ne']
      have hfi : f i = (N : ℝ) / a := rfl
      have hfp : f (i - 1) = (N : ℝ) / b := rfl
      have hsub_eq : f i - f (i - 1) = 1 / (a * b) := by
        rw [hfi, hfp, div_sub_div _ _ ha_pos.ne' hb_pos.ne',
          show (N : ℝ) * b - a * N = N * (b - a) by ring, hNba]
      have hdiff_eq : 1 / a ^ 2 - (f i - f (i - 1)) = 1 / (N * a ^ 2 * b) := by
        rw [hsub_eq, eq_div_iff (by positivity)]
        calc (1 / a ^ 2 - 1 / (a * b)) * (N * a ^ 2 * b)
            = (a ^ 2 / a ^ 2) * (N * b) - ((a * b) / (a * b)) * (N * a) := by ring
          _ = N * b - N * a := by
              rw [div_self (pow_ne_zero 2 ha_pos.ne'),
                div_self (mul_ne_zero ha_pos.ne' hb_pos.ne'), one_mul, one_mul]
          _ = N * (b - a) := by ring
          _ = 1 := hNba
      rw [hdiff_eq]
      refine ⟨by positivity, ?_⟩
      have hden_ge : (N : ℝ) / 8 ≤ N * a ^ 2 * b := by
        have h1 : (1 / 8 : ℝ) ≤ a ^ 2 * b := by nlinarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    have hsum_ge : 0 ≤ (∑ i ∈ Finset.Icc 1 m, 1 / (1 - (i : ℝ) / N) ^ 2) - t / (1 - t) * N := by
      rw [← htel, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i hi ↦ (hterm_diff i hi).1
    have hsum_le : (∑ i ∈ Finset.Icc 1 m, 1 / (1 - (i : ℝ) / N) ^ 2) - t / (1 - t) * N ≤
        8 * t := by
      rw [← htel, ← Finset.sum_sub_distrib]
      calc ∑ i ∈ Finset.Icc 1 m, (1 / (1 - (i : ℝ) / N) ^ 2 - (f i - f (i - 1)))
          ≤ ∑ _i ∈ Finset.Icc 1 m, (8 / N : ℝ) := Finset.sum_le_sum fun i hi ↦ (hterm_diff i hi).2
        _ = 8 * t := by
            rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
            dsimp only [t]; ring
    have hk2 : (k - 1) * 2 = 2 * k - 2 := by omega
    have hk1 : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    have hfactor : ∑ i ∈ Finset.Icc 1 m, (t ^ (k - 1) * (1 - t) / (1 - (i : ℝ) / N)) ^ 2 =
        t ^ (2 * k - 2) * (1 - t) ^ 2 * ∑ i ∈ Finset.Icc 1 m, 1 / (1 - (i : ℝ) / N) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, mul_pow, ← pow_mul, hk2, div_eq_mul_one_div]
    have hmain_eq : t ^ (2 * k - 2) * (1 - t) ^ 2 * (t / (1 - t) * N) =
        t ^ (2 * k - 1) * (1 - t) * N := by
      have hpow : t ^ (2 * k - 2) * t = t ^ (2 * k - 1) := by rw [← pow_succ, hk1]
      calc t ^ (2 * k - 2) * (1 - t) ^ 2 * (t / (1 - t) * N)
          = (t ^ (2 * k - 2) * t) * (1 - t) * N := by field_simp [h1mt_pos.ne']
        _ = t ^ (2 * k - 1) * (1 - t) * N := by rw [hpow]
    have hdiff_factor :
        (∑ i ∈ Finset.Icc 1 m, (t ^ (k - 1) * (1 - t) / (1 - (i : ℝ) / N)) ^ 2) -
            t ^ (2 * k - 1) * (1 - t) * N =
          t ^ (2 * k - 2) * (1 - t) ^ 2 *
            ((∑ i ∈ Finset.Icc 1 m, 1 / (1 - (i : ℝ) / N) ^ 2) - t / (1 - t) * N) := by
      rw [hfactor, ← hmain_eq, mul_sub]
    rw [hdiff_factor]
    refine ⟨mul_nonneg (by positivity) hsum_ge, ?_⟩
    calc t ^ (2 * k - 2) * (1 - t) ^ 2 *
            ((∑ i ∈ Finset.Icc 1 m, 1 / (1 - (i : ℝ) / N) ^ 2) - t / (1 - t) * N)
        ≤ t ^ (2 * k - 2) * (1 - t) ^ 2 * (8 * t) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 8 * t ^ (2 * k - 1) * (1 - t) ^ 2 := by
          have hpow : t ^ (2 * k - 2) * t = t ^ (2 * k - 1) := by rw [← pow_succ, hk1]
          calc t ^ (2 * k - 2) * (1 - t) ^ 2 * (8 * t)
              = 8 * (t ^ (2 * k - 2) * t) * (1 - t) ^ 2 := by ring
            _ = 8 * t ^ (2 * k - 1) * (1 - t) ^ 2 := by rw [hpow]
      _ ≤ 8 * t ^ (2 * k - 1) * 1 := by
          gcongr; nlinarith
      _ = 8 * t ^ (2 * k - 1) := mul_one _

/-- **Quadratic variation concentration (`prop:var`, Section 6)**:
for $2 \le r \le k$ and $\Delta_r(\mathcal{H}) \le C$, if $t := m / N \le 1 / 2$, then
$|V^{\mathcal{H}}(m) - t^{2k-1}(1 - t) \sigma^2(\mathcal{H}) N| \le \varepsilon t^{2k-1} N^{2r-1}$
except on an event of probability at most $4 N^2 \exp(-c t N)$. -/
theorem degreeQuadVar_close {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)
      (_hmax : H.maxSetDegree r ≤ C) {m : ℕ} (_hm : (m : ℝ) / Fintype.card V ≤ 1 / 2),
      (uniformOrderingMeasure V).real
          {ω : VertexOrdering V |
            ε * ((m : ℝ) / Fintype.card V) ^ (2 * k - 1) * (Fintype.card V : ℝ) ^ (2 * r - 1) <
              |H.degreeQuadVar m ω -
                ((m : ℝ) / Fintype.card V) ^ (2 * k - 1) * (1 - (m : ℝ) / Fintype.card V) *
                  H.degreeVariance * Fintype.card V|} ≤
        4 * (Fintype.card V : ℝ) ^ 2 *
          Real.exp (-c * ((m : ℝ) / Fintype.card V) * Fintype.card V) := by
  obtain ⟨c₀, hc₀, hlem⟩ :=
    condExp_centeredIncrement_one_sq_close hr hrk hC (by positivity : 0 < ε / 10)
  let N₀ : ℝ := 16 * C ^ 2 / ε
  have hN₀_pos : 0 < N₀ := by positivity
  set c : ℝ := min c₀ (Real.log 2 / (N₀ / 2))
  have hc_pos : 0 < c :=
    lt_min hc₀ (div_pos (Real.log_pos (by norm_num)) (by positivity))
  refine ⟨c, hc_pos, fun {V} _ H hmax {m} hm ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  set t : ℝ := (m : ℝ) / N
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hV1
  · have hN0 : N = 0 := by simp [N, hV0]
    have ht0 : t = 0 := by simp [t, hN0]
    have hk_sub : k - 1 ≠ 0 := by omega
    have h2k_sub : 2 * k - 1 ≠ 0 := by omega
    have hqv0 : ∀ ω, H.degreeQuadVar m ω = 0 := fun ω ↦ by
      rw [H.degreeQuadVar_def]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show (m : ℝ) / Fintype.card V = 0 from ht0, hk_sub]
    have hset0 : {ω : VertexOrdering V |
        ε * t ^ (2 * k - 1) * N ^ (2 * r - 1) <
          |H.degreeQuadVar m ω - t ^ (2 * k - 1) * (1 - t) * H.degreeVariance * N|} = ∅ := by
      ext ω; simp [hqv0 ω, ht0, h2k_sub]
    rw [hset0, measureReal_empty]; positivity
  · have hN_pos : 0 < N := Nat.cast_pos.mpr hV1
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have ht0 : t = 0 := by simp [t]
      have h2k_sub : 2 * k - 1 ≠ 0 := by omega
      have hset0 : {ω : VertexOrdering V |
          ε * t ^ (2 * k - 1) * N ^ (2 * r - 1) <
            |H.degreeQuadVar 0 ω - t ^ (2 * k - 1) * (1 - t) * H.degreeVariance * N|} = ∅ := by
        ext ω; simp [H.degreeQuadVar_def, ht0, h2k_sub]
      rw [hset0, measureReal_empty]; positivity
    · have hm_le_N2 : (m : ℝ) ≤ N / 2 := (div_le_iff₀ hN_pos).mp hm |>.trans (by linarith)
      have hN2 : (2 : ℝ) ≤ N := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        linarith
      by_cases hsmall : N < N₀
      · have htN_le : t * N ≤ N₀ / 2 := by
          have : t * N = m := by dsimp only [t]; exact div_mul_cancel₀ _ hN_pos.ne'
          linarith
        have hc_exp : 1 / 2 ≤ Real.exp (-c * t * N) := by
          have hle : c * t * N ≤ Real.log 2 := by
            rw [mul_assoc]
            calc c * (t * N) ≤ (Real.log 2 / (N₀ / 2)) * (N₀ / 2) :=
                  mul_le_mul (min_le_right _ _) htN_le (by positivity) (by positivity)
              _ = Real.log 2 := by field_simp [hN₀_pos.ne']
          rw [show -c * t * N = -(c * t * N) by ring, Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _)
            ((Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by norm_num)))
        calc (uniformOrderingMeasure V).real _
            ≤ (uniformOrderingMeasure V).real Set.univ :=
              measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
          _ = 1 := probReal_univ
          _ ≤ 4 * N ^ 2 * Real.exp (-c * t * N) := by nlinarith
      · push Not at hsmall
        have hcoeff := sum_degreeProcess_coeff_sq_sub_le (by omega : 1 ≤ k) hV1 hm
        have hvar_le : H.degreeVariance ≤ C ^ 2 * N ^ (2 * r - 2) :=
          (H.degreeVariance_eq_sub_sq ▸ sub_le_self _ (sq_nonneg _)).trans
            (degreeSecondMoment_le_sq_mul_pow_maxSetDegree H (by omega) hrk hmax hV1)
        have hm_eq : (m : ℝ) ≤ t * N :=
          le_of_eq (by dsimp only [t]; exact (div_mul_cancel₀ _ hN_pos.ne').symm)
        have hsub : {ω : VertexOrdering V |
              ε * t ^ (2 * k - 1) * N ^ (2 * r - 1) <
                |H.degreeQuadVar m ω - t ^ (2 * k - 1) * (1 - t) * H.degreeVariance * N|} ⊆
            {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m,
              (ε / 10) * N ^ (2 * r - 2) <
                |(uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
                    orderingFiltration V (i - 1)] ω - H.degreeVariance|} := by
          intro ω hω
          by_contra hgood
          simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgood hω ⊢
          let coeff : ℕ → ℝ := fun i ↦
            t ^ (k - 1) * (1 - t) / (1 - (i : ℝ) / N)
          let condVar : ℕ → ℝ := fun i ↦
            (uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
              orderingFiltration V (i - 1)] ω
          have hsplit : H.degreeQuadVar m ω - t ^ (2 * k - 1) * (1 - t) * H.degreeVariance * N =
              (∑ i ∈ Finset.Icc 1 m, coeff i ^ 2 * (condVar i - H.degreeVariance)) +
                ((∑ i ∈ Finset.Icc 1 m, coeff i ^ 2) - t ^ (2 * k - 1) * (1 - t) * N) *
                  H.degreeVariance := by
            rw [H.degreeQuadVar_def]
            simp only [coeff, condVar, t, N, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          have hcoeff_sum_le : ∑ i ∈ Finset.Icc 1 m, coeff i ^ 2 ≤ 5 * t ^ (2 * k - 1) * N := by
            have ht_nn : 0 ≤ t := by positivity
            have h1mt : 1 - t ≤ 1 := by linarith
            have h8_le : 8 * t ^ (2 * k - 1) ≤ 4 * t ^ (2 * k - 1) * N := by nlinarith
            have hmain_le : t ^ (2 * k - 1) * (1 - t) * N ≤ t ^ (2 * k - 1) * N := by
              have : 0 ≤ t ^ (2 * k - 1) := by positivity
              nlinarith
            linarith [hcoeff.2]
          have hterm1 : |∑ i ∈ Finset.Icc 1 m, coeff i ^ 2 * (condVar i - H.degreeVariance)| ≤
              (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
            calc |∑ i ∈ Finset.Icc 1 m, coeff i ^ 2 * (condVar i - H.degreeVariance)|
                ≤ ∑ i ∈ Finset.Icc 1 m, |coeff i ^ 2 * (condVar i - H.degreeVariance)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i ∈ Finset.Icc 1 m, coeff i ^ 2 * ((ε / 10) * N ^ (2 * r - 2)) :=
                  Finset.sum_le_sum fun i hi ↦ by
                    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
                    exact mul_le_mul_of_nonneg_left (hgood i hi) (sq_nonneg _)
              _ = (∑ i ∈ Finset.Icc 1 m, coeff i ^ 2) * ((ε / 10) * N ^ (2 * r - 2)) := by
                  rw [← Finset.sum_mul]
              _ ≤ (5 * t ^ (2 * k - 1) * N) * ((ε / 10) * N ^ (2 * r - 2)) :=
                  mul_le_mul_of_nonneg_right hcoeff_sum_le (by positivity)
              _ = (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
                  have hpow : N * N ^ (2 * r - 2) = N ^ (2 * r - 1) := by
                    rw [mul_comm, ← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
                  calc (5 * t ^ (2 * k - 1) * N) * ((ε / 10) * N ^ (2 * r - 2))
                      = (ε / 2) * t ^ (2 * k - 1) * (N * N ^ (2 * r - 2)) := by ring
                    _ = (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by rw [hpow]
          have hterm2 :
              |((∑ i ∈ Finset.Icc 1 m, coeff i ^ 2) - t ^ (2 * k - 1) * (1 - t) * N) *
                  H.degreeVariance| ≤ (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
            rw [abs_mul, abs_of_nonneg hcoeff.1, abs_of_nonneg H.degreeVariance_nonneg]
            have hC2_le : 8 * C ^ 2 ≤ (ε / 2) * N := by
              have hmul := (div_le_iff₀ hε).mp hsmall
              linarith
            calc ((∑ i ∈ Finset.Icc 1 m, coeff i ^ 2) - t ^ (2 * k - 1) * (1 - t) * N) *
                  H.degreeVariance
                ≤ (8 * t ^ (2 * k - 1)) * (C ^ 2 * N ^ (2 * r - 2)) :=
                  mul_le_mul hcoeff.2 hvar_le H.degreeVariance_nonneg (by positivity)
              _ = (8 * C ^ 2) * t ^ (2 * k - 1) * N ^ (2 * r - 2) := by ring
              _ ≤ ((ε / 2) * N) * t ^ (2 * k - 1) * N ^ (2 * r - 2) := by gcongr
              _ = (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
                  have hpow : N * N ^ (2 * r - 2) = N ^ (2 * r - 1) := by
                    rw [mul_comm, ← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
                  calc (ε / 2) * N * t ^ (2 * k - 1) * N ^ (2 * r - 2)
                      = (ε / 2) * t ^ (2 * k - 1) * (N * N ^ (2 * r - 2)) := by ring
                    _ = (ε / 2) * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by rw [hpow]
          have htot : |H.degreeQuadVar m ω - t ^ (2 * k - 1) * (1 - t) * H.degreeVariance * N| ≤
              ε * t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
            rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
          linarith
        have hexp_le : Real.exp (-c₀ * t * N) ≤ Real.exp (-c * t * N) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : c ≤ c₀ := min_le_left _ _
          have htN_nn : 0 ≤ t * N := by positivity
          nlinarith
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans
          ((hlem H hmax hm hm_eq).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))

private lemma stronglyMeasurable_stepIncrement {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (ℓ i : ℕ) :
    StronglyMeasurable[orderingFiltration V i] (H.stepIncrement ℓ i) := by
  refine stronglyMeasurable_orderingFiltration_iff.mpr fun ω₁ ω₂ hpre ↦ ?_
  have hpre_eq : ∀ r ≤ i, orderingPrefix ω₁ r = orderingPrefix ω₂ r := fun r hr ↦ by
    ext x; simp only [mem_orderingPrefix_iff]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hpre j (hj.trans_le hr)).symm.trans hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hpre j (hj.trans_le hr)).trans hx⟩⟩
  simp only [H.stepIncrement_def, hpre_eq i le_rfl, hpre_eq (i - 1) (Nat.sub_le i 1)]

private lemma stronglyMeasurable_centeredIncrement {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (ℓ i : ℕ) :
    StronglyMeasurable[orderingFiltration V i] (H.centeredIncrement ℓ i) := by
  have h1 := stronglyMeasurable_stepIncrement H ℓ i
  have h2 := (stronglyMeasurable_condExp (μ := uniformOrderingMeasure V)
    (m := orderingFiltration V (i - 1)) (f := H.stepIncrement ℓ i)).mono
    ((orderingFiltration V).mono (Nat.sub_le i 1))
  rw [show H.centeredIncrement ℓ i =
      H.stepIncrement ℓ i -
        (uniformOrderingMeasure V)[H.stepIncrement ℓ i | orderingFiltration V (i - 1)] from
      funext (H.centeredIncrement_def ℓ i)]
  exact h1.sub h2

/-- Partial-sum martingale for `H.degreeProcess m` with fixed horizon ratio `m / |V|`:
at time `n = m`, `degreeMartingale H m m ω = H.degreeProcess m ω`. -/
noncomputable def degreeMartingale {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m n : ℕ) (ω : VertexOrdering V) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min n m),
    (((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
      (1 - (i : ℝ) / Fintype.card V)) * H.centeredIncrement 1 i ω

theorem degreeMartingale_def {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m n : ℕ) (ω : VertexOrdering V) :
    degreeMartingale H m n ω =
      ∑ i ∈ Finset.Icc 1 (min n m),
        (((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
          (1 - (i : ℝ) / Fintype.card V)) * H.centeredIncrement 1 i ω := by
  dsimp only [degreeMartingale]

@[simp] theorem degreeMartingale_zero {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (ω : VertexOrdering V) :
    degreeMartingale H m 0 ω = 0 := by
  simp [degreeMartingale_def]

@[simp] theorem degreeMartingale_self {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (ω : VertexOrdering V) :
    degreeMartingale H m m ω = H.degreeProcess m ω := by
  rw [degreeMartingale_def, min_self, H.degreeProcess_def]

theorem degreeMartingale_succ_sub {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m j : ℕ) (ω : VertexOrdering V) :
    degreeMartingale H m (j + 1) ω - degreeMartingale H m j ω =
      if j < m then
        (((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
          (1 - ((j + 1 : ℕ) : ℝ) / Fintype.card V)) * H.centeredIncrement 1 (j + 1) ω
      else 0 := by
  by_cases hjm : j < m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, degreeMartingale_def, degreeMartingale_def,
      Nat.min_eq_left hjm, Nat.min_eq_left hjm.le,
      show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), add_sub_cancel_right]
  · have hmj : m ≤ j := Nat.le_of_not_lt hjm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjm, degreeMartingale_def, degreeMartingale_def,
      Nat.min_eq_right (hmj.trans (Nat.le_succ j)), Nat.min_eq_right hmj, sub_self]

/-- The partial-sum degree process `n ↦ degreeMartingale H m n` is a martingale with respect to
`orderingFiltration V` and `uniformOrderingMeasure V`. -/
theorem martingale_degreeMartingale {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) :
    Martingale (degreeMartingale H m) (orderingFiltration V) (uniformOrderingMeasure V) := by
  have hadp : StronglyAdapted (orderingFiltration V) (degreeMartingale H m) := fun n ↦ by
    induction n with
    | zero =>
      have hz : degreeMartingale H m 0 = 0 := funext (degreeMartingale_zero H m)
      rw [hz]
      exact stronglyMeasurable_zero
    | succ j ih =>
      have heq : degreeMartingale H m (j + 1) =
          degreeMartingale H m j +
            fun ω ↦ degreeMartingale H m (j + 1) ω - degreeMartingale H m j ω := by
        ext ω; simp
      rw [heq]
      refine (ih.mono ((orderingFiltration V).mono (Nat.le_succ j))).add ?_
      by_cases hjm : j < m
      · have hfn : (fun ω ↦ degreeMartingale H m (j + 1) ω - degreeMartingale H m j ω) =
            fun ω ↦ (((m : ℝ) / Fintype.card V) ^ (k - 1) *
              (1 - (m : ℝ) / Fintype.card V) /
              (1 - ((j + 1 : ℕ) : ℝ) / Fintype.card V)) *
              H.centeredIncrement 1 (j + 1) ω := by
          ext ω; rw [degreeMartingale_succ_sub, ite_eq_left_iff.mpr fun h ↦ absurd hjm h]
        rw [hfn]
        exact (stronglyMeasurable_centeredIncrement H 1 (j + 1)).const_mul _
      · have hfn : (fun ω ↦ degreeMartingale H m (j + 1) ω - degreeMartingale H m j ω) = 0 := by
          ext ω; rw [degreeMartingale_succ_sub, ite_eq_right_iff.mpr fun h ↦ absurd h hjm]; rfl
        rw [hfn]
        exact stronglyMeasurable_zero
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun _ ↦ Integrable.of_finite) fun j ↦ ?_
  by_cases hjm : j < m
  · let c : ℝ := ((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
      (1 - ((j + 1 : ℕ) : ℝ) / Fintype.card V)
    have hdiff : degreeMartingale H m (j + 1) - degreeMartingale H m j =
        c • H.centeredIncrement 1 (j + 1) := by
      ext ω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        degreeMartingale_succ_sub H m j ω]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h]
    have hsmul := condExp_smul c (H.centeredIncrement 1 (j + 1)) (orderingFiltration V j)
      (μ := uniformOrderingMeasure V)
    rw [hdiff]
    filter_upwards [hsmul] with ω hω
    have h0 := H.condExp_centeredIncrement 1 (j + 1) ω
    rw [Nat.add_sub_cancel] at h0
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero, Pi.zero_apply] at hω ⊢
    exact hω
  · have hdiff : degreeMartingale H m (j + 1) - degreeMartingale H m j = 0 := by
      ext ω
      simp only [Pi.sub_apply, Pi.zero_apply, degreeMartingale_succ_sub H m j ω]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hjm
    rw [hdiff, condExp_zero]

/-- Exact equality between `H.degreeQuadVar m ω` and the predictable quadratic variation
`MeasureTheory.predictableQuadVariation` of `degreeMartingale H m` at horizon `m`. -/
theorem degreeQuadVar_eq_predictableQuadVariation_degreeProcess {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (ω : VertexOrdering V) :
    H.degreeQuadVar m ω =
      predictableQuadVariation (degreeMartingale H m) (orderingFiltration V)
        (uniformOrderingMeasure V) m ω := by
  rw [H.degreeQuadVar_def, predictableQuadVariation_def]
  rw [show Finset.Icc 1 m = (Finset.range m).map ⟨(· + 1), Nat.succ_injective⟩ by
      ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, hj, hij⟩ ↦ by omega⟩,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  let c : ℝ := ((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
    (1 - ((j + 1 : ℕ) : ℝ) / Fintype.card V)
  have hfn : (fun ω' ↦ ‖degreeMartingale H m (j + 1) ω' - degreeMartingale H m j ω'‖ ^ 2) =
      (c ^ 2) • fun ω' ↦ H.centeredIncrement 1 (j + 1) ω' ^ 2 := by
    ext ω'
    simp only [Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul,
      degreeMartingale_succ_sub H m j ω']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, mul_pow]
  have hsmul := condExp_smul (c ^ 2) (fun ω' ↦ H.centeredIncrement 1 (j + 1) ω' ^ 2)
    (orderingFiltration V j) (μ := uniformOrderingMeasure V)
  rw [hfn, eq_of_ae_eq_uniformOrderingMeasure hsmul ω, Pi.smul_apply, smul_eq_mul]
  rfl

end PropositionVar

/-! ### 4. `[Nontrivial]` Non-Vacuity Witness on `Fin 4` -/

section Witness

private lemma starFour_quadVar_eval :
    let H : WeightedUniformHypergraph 2 (Fin 4) :=
      WeightedUniformHypergraph.ofUniform
        (⟨{{0, 1}, {0, 2}, {0, 3}}, by decide⟩ : UniformHypergraph 2 (Fin 4))
    let ω₀ : VertexOrdering (Fin 4) := ⟨Equiv.refl (Fin 4)⟩
    let ω₁ : VertexOrdering (Fin 4) := ⟨Equiv.swap 0 1⟩
    H.degreeQuadVar 2 ω₀ = 1 / 12 ∧ H.degreeQuadVar 2 ω₁ = 11 / 36 := by
  intro H ω₀ ω₁
  have hd : ∀ x : Fin 4, H.degree x = if x = 0 then 3 else 1 := fun x ↦ by
    rw [WeightedUniformHypergraph.degree_def, WeightedUniformHypergraph.ofUniform_setDegree]
    fin_cases x <;> exact_mod_cast (by decide : #(_ : Finset _) = _)
  have havg : H.avgDegree = 3 / 2 := by
    rw [H.avgDegree_def, Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, Fintype.card_fin]; norm_num
  have hd2 : H.degreeSecondMoment = 3 := by
    rw [H.degreeSecondMoment_def, Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, Fintype.card_fin]
    norm_num
  have hvar : H.degreeVariance = 3 / 4 := by
    rw [H.degreeVariance_eq_sub_sq, havg, hd2]; norm_num
  have hpref0 : ∀ ω : VertexOrdering (Fin 4), orderingPrefix ω 0 = ∅ := fun ω ↦ by
    rw [← Finset.card_eq_zero, card_orderingPrefix]; simp
  have hce1_0 : ∀ ω : VertexOrdering (Fin 4),
      (uniformOrderingMeasure (Fin 4))[fun ω' ↦ H.centeredIncrement 1 1 ω' ^ 2 |
        orderingFiltration (Fin 4) 0] ω = 3 / 4 := fun ω ↦ by
    have h1 := condExp_stepIncrement_one_sub_avgDegree H (i := 1) (by omega) (by simp) ω
    have h2 :=
      condExp_stepIncrement_one_sq_sub_degreeSecondMoment H (i := 1) (by omega) (by simp) ω
    have hu1 : H.degHypergraph.uniformDev 0 (orderingPrefix ω 0 : Set (Fin 4)) = 0 := by
      rw [hpref0 ω, H.degHypergraph.uniformDev_def, H.degHypergraph_inducedCount_coe,
        Finset.sum_empty, H.degHypergraph.uniformMean_eq (by simp), Nat.descFactorial_one]
      simp
    have hu2 : H.degSqHypergraph.uniformDev 0 (orderingPrefix ω 0 : Set (Fin 4)) = 0 := by
      rw [hpref0 ω, H.degSqHypergraph.uniformDev_def, H.degSqHypergraph_inducedCount_coe,
        Finset.sum_empty, H.degSqHypergraph.uniformMean_eq (by simp), Nat.descFactorial_one]
      simp
    rw [hu1, neg_zero, zero_div, sub_eq_zero] at h1
    rw [hu2, neg_zero, zero_div, sub_eq_zero] at h2
    rw [condExp_centeredIncrement_one_sq_eq H 1 ω, h1, h2, havg, hd2]; norm_num
  have hpref1_0 : orderingPrefix ω₀ 1 = {0} := by
    ext x; simp only [mem_orderingPrefix_iff, Finset.mem_singleton, ω₀]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by (fin_cases j <;> simp at hj); exact hx.symm,
      fun hx ↦ ⟨0, by simp, hx.symm⟩⟩
  have hpref1_1 : orderingPrefix ω₁ 1 = {1} := by
    ext x; simp only [mem_orderingPrefix_iff, Finset.mem_singleton, ω₁]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by
        fin_cases j <;> simp at hj
        exact (Equiv.swap_apply_left (0 : Fin 4) 1 ▸ hx).symm,
      fun hx ↦ ⟨0, by simp, hx ▸ Equiv.swap_apply_left (0 : Fin 4) 1⟩⟩
  have hm1_deg : H.degHypergraph.uniformMean 1 = 3 / 2 := by
    rw [H.degHypergraph.uniformMean_eq (by simp : 1 ≤ Fintype.card (Fin 4)),
      Nat.descFactorial_one, Nat.descFactorial_one, H.degHypergraph_edgeWeightSum,
      Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, Fintype.card_fin]
    norm_num
  have hm1_sq : H.degSqHypergraph.uniformMean 1 = 3 := by
    rw [H.degSqHypergraph.uniformMean_eq (by simp : 1 ≤ Fintype.card (Fin 4)),
      Nat.descFactorial_one, Nat.descFactorial_one, H.degSqHypergraph_edgeWeightSum,
      Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, Fintype.card_fin]
    norm_num
  have hce2_0 : (uniformOrderingMeasure (Fin 4))[fun ω' ↦ H.centeredIncrement 1 2 ω' ^ 2 |
      orderingFiltration (Fin 4) 1] ω₀ = 0 := by
    have h1 := condExp_stepIncrement_one_sub_avgDegree H (i := 2) (by omega) (by simp) ω₀
    have h2 :=
      condExp_stepIncrement_one_sq_sub_degreeSecondMoment H (i := 2) (by omega) (by simp) ω₀
    rw [hpref1_0, H.degHypergraph.uniformDev_def, H.degHypergraph_inducedCount_coe,
      Finset.sum_singleton, hd 0, hm1_deg, Fintype.card_fin, havg] at h1
    rw [hpref1_0, H.degSqHypergraph.uniformDev_def, H.degSqHypergraph_inducedCount_coe,
      Finset.sum_singleton, hd 0, hm1_sq, Fintype.card_fin, hd2] at h2
    have h1' : (uniformOrderingMeasure (Fin 4))[H.stepIncrement 1 2 |
        orderingFiltration (Fin 4) 1] ω₀ = 1 := by norm_num at h1; linarith
    have h2' : (uniformOrderingMeasure (Fin 4))[fun ω' ↦ H.stepIncrement 1 2 ω' ^ 2 |
        orderingFiltration (Fin 4) 1] ω₀ = 1 := by norm_num at h2; linarith
    rw [condExp_centeredIncrement_one_sq_eq H 2 ω₀, h1', h2']; norm_num
  have hce2_1 : (uniformOrderingMeasure (Fin 4))[fun ω' ↦ H.centeredIncrement 1 2 ω' ^ 2 |
      orderingFiltration (Fin 4) 1] ω₁ = 8 / 9 := by
    have h1 := condExp_stepIncrement_one_sub_avgDegree H (i := 2) (by omega) (by simp) ω₁
    have h2 :=
      condExp_stepIncrement_one_sq_sub_degreeSecondMoment H (i := 2) (by omega) (by simp) ω₁
    rw [hpref1_1, H.degHypergraph.uniformDev_def, H.degHypergraph_inducedCount_coe,
      Finset.sum_singleton, hd 1, hm1_deg, Fintype.card_fin, havg] at h1
    rw [hpref1_1, H.degSqHypergraph.uniformDev_def, H.degSqHypergraph_inducedCount_coe,
      Finset.sum_singleton, hd 1, hm1_sq, Fintype.card_fin, hd2] at h2
    have h1' : (uniformOrderingMeasure (Fin 4))[H.stepIncrement 1 2 |
        orderingFiltration (Fin 4) 1] ω₁ = 5 / 3 := by norm_num at h1; linarith
    have h2' : (uniformOrderingMeasure (Fin 4))[fun ω' ↦ H.stepIncrement 1 2 ω' ^ 2 |
        orderingFiltration (Fin 4) 1] ω₁ = 11 / 3 := by norm_num at h2; linarith
    rw [condExp_centeredIncrement_one_sq_eq H 2 ω₁, h1', h2']; norm_num
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  constructor
  · rw [H.degreeQuadVar_def, hIcc, Finset.sum_pair (by norm_num), hce1_0 ω₀, hce2_0,
      Fintype.card_fin]
    norm_num
  · rw [H.degreeQuadVar_def, hIcc, Finset.sum_pair (by norm_num), hce1_0 ω₁, hce2_1,
      Fintype.card_fin]
    norm_num

/-- Active `[Nontrivial]` non-vacuity witness on `Fin 4`: verifies `starFinFour_active_witness`
compatibility with `degreeQuadVar_eq_predictableQuadVariation_degreeProcess`,
`martingale_degreeMartingale`, `degreeQuadVar_close` (`m = 2, r = k = 2, C = 64`), strict
positivity of `starFinFour.degreeQuadVar 2`, and non-constancy of `degreeQuadVar 2` on the
explicit $3$-star on `Fin 4` (`1 / 12 ≠ 11 / 36`). -/
theorem starFinFour_degreeQuadVar_witness :
    Nontrivial (Fin 4) ∧ Nontrivial (VertexOrdering (Fin 4)) ∧
      (∀ ω, WeightedUniformHypergraph.starFinFour.degreeQuadVar 2 ω =
        predictableQuadVariation (degreeMartingale WeightedUniformHypergraph.starFinFour 2)
          (orderingFiltration (Fin 4)) (uniformOrderingMeasure (Fin 4)) 2 ω) ∧
      Martingale (degreeMartingale WeightedUniformHypergraph.starFinFour 2)
        (orderingFiltration (Fin 4)) (uniformOrderingMeasure (Fin 4)) ∧
      (∀ ω, degreeMartingale WeightedUniformHypergraph.starFinFour 2 2 ω =
        WeightedUniformHypergraph.starFinFour.degreeProcess 2 ω) ∧
      (∀ ω, 1 / 36 ≤ WeightedUniformHypergraph.starFinFour.degreeQuadVar 2 ω) ∧
      (1 / 16 : ℝ) ≤
        ((2 : ℝ) / Fintype.card (Fin 4)) ^ (2 * 2 - 1) *
          (1 - (2 : ℝ) / Fintype.card (Fin 4)) *
          WeightedUniformHypergraph.starFinFour.degreeVariance * Fintype.card (Fin 4) ∧
      (∃ c > 0,
        (uniformOrderingMeasure (Fin 4)).real
            {ω : VertexOrdering (Fin 4) |
              1 * ((2 : ℝ) / Fintype.card (Fin 4)) ^ (2 * 2 - 1) *
                  (Fintype.card (Fin 4) : ℝ) ^ (2 * 2 - 1) <
                |WeightedUniformHypergraph.starFinFour.degreeQuadVar 2 ω -
                  ((2 : ℝ) / Fintype.card (Fin 4)) ^ (2 * 2 - 1) *
                    (1 - (2 : ℝ) / Fintype.card (Fin 4)) *
                    WeightedUniformHypergraph.starFinFour.degreeVariance *
                    Fintype.card (Fin 4)|} ≤
          4 * (Fintype.card (Fin 4) : ℝ) ^ 2 *
            Real.exp (-c * ((2 : ℝ) / Fintype.card (Fin 4)) * Fintype.card (Fin 4))) ∧
      (∃ (H : WeightedUniformHypergraph 2 (Fin 4)) (ω₀ ω₁ : VertexOrdering (Fin 4)),
        H.degreeQuadVar 2 ω₀ = 1 / 12 ∧ H.degreeQuadVar 2 ω₁ = 11 / 36 ∧
          H.degreeQuadVar 2 ω₀ ≠ H.degreeQuadVar 2 ω₁) := by
  have hnt4 : Nontrivial (Fin 4) := inferInstance
  have hntV : Nontrivial (VertexOrdering (Fin 4)) :=
    ⟨⟨⟨Equiv.refl _⟩, ⟨Equiv.swap 0 1⟩, fun h ↦ by
      have h0 := congrArg (fun ω : VertexOrdering (Fin 4) ↦ ω.toEquiv 0) h
      change Equiv.refl (Fin 4) 0 = Equiv.swap (0 : Fin 4) 1 0 at h0
      rw [Equiv.refl_apply, Equiv.swap_apply_left] at h0
      exact absurd h0 (by decide)⟩⟩
  have hmax : WeightedUniformHypergraph.starFinFour.maxSetDegree 2 ≤ 64 :=
    WeightedUniformHypergraph.starFinFour_active_witness.1
  have hvar : 1 / 4 ≤ WeightedUniformHypergraph.starFinFour.degreeVariance := by
    have hv := WeightedUniformHypergraph.starFinFour_active_witness.2.1
    rw [Fintype.card_fin] at hv; norm_num at hv; exact hv
  have hm_le : (2 : ℝ) / Fintype.card (Fin 4) ≤ 1 / 2 := by rw [Fintype.card_fin]; norm_num
  obtain ⟨c, hc, hclose⟩ := degreeQuadVar_close (k := 2) (r := 2) le_rfl le_rfl
    (C := 64) (ε := 1) (by norm_num) (by norm_num)
  have hlow : ∀ ω : VertexOrdering (Fin 4),
      1 / 36 ≤ WeightedUniformHypergraph.starFinFour.degreeQuadVar 2 ω := fun ω ↦ by
    have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    have hpref0 : orderingPrefix ω 0 = ∅ := by
      rw [← Finset.card_eq_zero, card_orderingPrefix]; simp
    have h1 := condExp_stepIncrement_one_sub_avgDegree WeightedUniformHypergraph.starFinFour
      (i := 1) (by omega) (by simp) ω
    have h2 := condExp_stepIncrement_one_sq_sub_degreeSecondMoment
      WeightedUniformHypergraph.starFinFour (i := 1) (by omega) (by simp) ω
    have hu1 : WeightedUniformHypergraph.starFinFour.degHypergraph.uniformDev 0
        (orderingPrefix ω 0 : Set (Fin 4)) = 0 := by
      rw [hpref0, WeightedUniformHypergraph.uniformDev_def,
        WeightedUniformHypergraph.degHypergraph_inducedCount_coe, Finset.sum_empty,
        WeightedUniformHypergraph.starFinFour.degHypergraph.uniformMean_eq (by simp),
        Nat.descFactorial_one]
      simp
    have hu2 : WeightedUniformHypergraph.starFinFour.degSqHypergraph.uniformDev 0
        (orderingPrefix ω 0 : Set (Fin 4)) = 0 := by
      rw [hpref0, WeightedUniformHypergraph.uniformDev_def,
        WeightedUniformHypergraph.degSqHypergraph_inducedCount_coe, Finset.sum_empty,
        WeightedUniformHypergraph.starFinFour.degSqHypergraph.uniformMean_eq (by simp),
        Nat.descFactorial_one]
      simp
    rw [hu1, neg_zero, zero_div, sub_eq_zero] at h1
    rw [hu2, neg_zero, zero_div, sub_eq_zero] at h2
    have hce1 : (uniformOrderingMeasure (Fin 4))[fun ω' ↦
        WeightedUniformHypergraph.starFinFour.centeredIncrement 1 1 ω' ^ 2 |
        orderingFiltration (Fin 4) 0] ω =
        WeightedUniformHypergraph.starFinFour.degreeVariance := by
      rw [condExp_centeredIncrement_one_sq_eq _ 1 ω, h1, h2,
        WeightedUniformHypergraph.degreeVariance_eq_sub_sq]
    have hce2_nn : 0 ≤ (uniformOrderingMeasure (Fin 4))[fun ω' ↦
        WeightedUniformHypergraph.starFinFour.centeredIncrement 1 2 ω' ^ 2 |
        orderingFiltration (Fin 4) 1] ω := by
      have hae : (0 : VertexOrdering (Fin 4) → ℝ) ≤ᵐ[uniformOrderingMeasure (Fin 4)]
          (uniformOrderingMeasure (Fin 4))[fun ω' ↦
            WeightedUniformHypergraph.starFinFour.centeredIncrement 1 2 ω' ^ 2 |
            orderingFiltration (Fin 4) 1] :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      by_contra hlt
      have hbad := ae_iff.mp hae
      simp only [Pi.zero_apply] at hbad
      have hmem : ω ∈ {ω' | ¬ (0 : ℝ) ≤ (uniformOrderingMeasure (Fin 4))[fun ω'' ↦
          WeightedUniformHypergraph.starFinFour.centeredIncrement 1 2 ω'' ^ 2 |
          orderingFiltration (Fin 4) 1] ω'} := hlt
      have hle := measure_mono (μ := uniformOrderingMeasure (Fin 4))
        (Set.singleton_subset_iff.mpr hmem)
      rw [hbad, nonpos_iff_eq_zero, uniformOrderingMeasure_singleton] at hle
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hle
    rw [WeightedUniformHypergraph.degreeQuadVar_def, hIcc, Finset.sum_pair (by norm_num),
      hce1, Fintype.card_fin]
    have hcoeff1 :
        ((((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ (2 - 1) *
            (1 - ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) /
            (1 - ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) ^ 2 = 1 / 9 := by norm_num
    have hce2_nn' : 0 ≤ (uniformOrderingMeasure (Fin 4))[fun ω' ↦
        WeightedUniformHypergraph.starFinFour.centeredIncrement 1 2 ω' ^ 2 |
        orderingFiltration (Fin 4) (2 - 1)] ω := hce2_nn
    rw [hcoeff1]
    nlinarith [sq_nonneg ((((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ (2 - 1) *
      (1 - ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) / (1 - ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)))]
  obtain ⟨hstar0, hstar1⟩ := starFour_quadVar_eval
  refine ⟨hnt4, hntV,
    fun ω ↦ degreeQuadVar_eq_predictableQuadVariation_degreeProcess _ 2 ω,
    martingale_degreeMartingale _ 2, fun ω ↦ degreeMartingale_self _ 2 ω, hlow,
    by rw [Fintype.card_fin]; nlinarith,
    ⟨c, hc, hclose WeightedUniformHypergraph.starFinFour hmax hm_le⟩,
    ⟨WeightedUniformHypergraph.ofUniform (⟨{{0, 1}, {0, 2}, {0, 3}}, by decide⟩ :
      UniformHypergraph 2 (Fin 4)), ⟨Equiv.refl (Fin 4)⟩, ⟨Equiv.swap 0 1⟩,
      hstar0, hstar1, by norm_num [hstar0, hstar1]⟩⟩

end Witness

end Papers.arxiv_2012_09280
