module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.PoissonMoments
public import Papers.arxiv_2008_10097.PoissonTower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Poisson Backward Peeling (`lmm:poisson_approximation`)

Formalization of the recursive backward peeling expectation bounds (`lmm:poisson_approximation`,
`eq:s_constant`, `eq:s_little_o_1`) from Yihong Wu, Jiaming Xu, and Sophie H. Yu,
*Testing correlation of unlabeled random graphs* (`arXiv:2008.10097v4`,
`main.tex`), building on `PoissonMoments` (`lmm:exp_poisson`,
`lmm:fact`) and `PoissonTower` (the recursive tower `peelingM` and Claims `(C1)`–`(C5)`).

## Main declarations

- `integrable_poissonPeelingIntegrand`
- `integral_poissonPeelingIntegrand_le`
- `isBigO_integral_poissonPeelingIntegrand`
- `tendsto_integral_poissonPeelingIntegrand_one`

## Source correspondence

- `lmm:poisson_approximation` (`eq:s_constant`, `eq:s_little_o_1`, `main.tex` lines 10242–10251,
  10530–10667):
  `integrable_poissonPeelingIntegrand`,
  `integral_poissonPeelingIntegrand_le`,
  `isBigO_integral_poissonPeelingIntegrand`,
  `tendsto_integral_poissonPeelingIntegrand_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Asymptotics ENNReal Nat NNReal

namespace Papers.arxiv_2008_10097

/-! #### Block sums, backward peeling recursion (`C6`), and main theorems -/

private def blockSum (K a b : ℕ) (z : Fin K → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ a < i.val + 1 ∧ i.val + 1 ≤ b), z i

private noncomputable def blockRate (K a b : ℕ) : ℝ≥0 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ a < i.val + 1 ∧ i.val + 1 ≤ b), ((i.val + 1 : ℝ≥0)⁻¹)

private lemma blockRate_coe_eq (K a b : ℕ) (hab : a ≤ b) :
    ((blockRate K a b : ℝ≥0) : ℝ) = (harmonic (min b K) : ℝ) - (harmonic (min a K) : ℝ) := by
  dsimp [blockRate]
  rw [NNReal.coe_sum, harmonic_sub_eq_sum_Ico (min_le_min_right K hab)]
  refine Finset.sum_bij (fun (i : Fin K) _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
    have hjK : j < K := lt_of_lt_of_le h2 (min_le_right _ _)
    exact ⟨⟨j, hjK⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
  · intro _ _; simp [Nat.cast_add, Nat.cast_one]

private lemma blockSum_split (K a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (z : Fin K → ℕ) :
    blockSum K a b z + blockSum K b c z = blockSum K a c z := by
  dsimp [blockSum]
  rw [← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega

private lemma blockSum_eq_sum_univ {K b : ℕ} (hKb : K ≤ b) (z : Fin K → ℕ) :
    blockSum K 0 b z = ∑ i : Fin K, z i := by
  dsimp [blockSum]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

private lemma lintegral_split_block {K a b : ℕ} (F : (Fin K → ℕ) → ℕ → ℝ≥0∞)
    (hF_dep : ∀ z₁ z₂ : Fin K → ℕ,
      (∀ i : Fin K, ¬ (a < i.val + 1 ∧ i.val + 1 ≤ b) → z₁ i = z₂ i) →
      ∀ x, F z₁ x = F z₂ x) :
    ∫⁻ z, F z (blockSum K a b z) ∂(peelingPoissonMeasure K) =
      ∫⁻ z, ∫⁻ x, F z x ∂(poissonMeasure (blockRate K a b)) ∂(peelingPoissonMeasure K) := by
  let p : Fin K → Prop := fun i ↦ a < i.val + 1 ∧ i.val + 1 ≤ b
  let μ : Fin K → Measure ℕ := fun j ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K ↦ ℕ) p
  have hmp : MeasurePreserving e (peelingPoissonMeasure K)
      ((Measure.pi fun i : {i // p i} ↦ μ i).prod (Measure.pi fun i : {i // ¬ p i} ↦ μ i)) := by
    rw [peelingPoissonMeasure_def]; exact measurePreserving_piEquivPiSubtypeProd μ p
  let μ₁ := Measure.pi fun i : {i // p i} ↦ μ i
  let μ₂ := Measure.pi fun i : {i // ¬ p i} ↦ μ i
  let g : ({i // ¬ p i} → ℕ) → ℕ → ℝ≥0∞ := fun y x ↦ F (e.symm (fun _ ↦ 0, y)) x
  have hF_eq : ∀ z : Fin K → ℕ, ∀ x, F z x = g (e z).2 x := fun z x ↦
    hF_dep z (e.symm (fun _ ↦ 0, (e z).2)) (fun i hi ↦ by
      have hp : ¬ p i := hi
      simp [e, hp]) x
  have hB_eq : ∀ z : Fin K → ℕ, blockSum K a b z = ∑ i : {i // p i}, (e z).1 i := fun z ↦ by
    dsimp [blockSum, e]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by injection h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hrate_eq : blockRate K a b = ∑ i : {i // p i}, ((i.val.val + 1 : ℝ≥0)⁻¹) := by
    dsimp [blockRate]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by injection h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_mp : MeasurePreserving (fun w : {i // p i} → ℕ ↦ ∑ i, w i) μ₁
      (poissonMeasure (blockRate K a b)) := by
    refine ⟨Measurable.of_discrete, ?_⟩
    rw [hrate_eq]
    exact TauCeti.Probability.map_sum_pi_poissonMeasure
      (fun i : {i // p i} ↦ ((i.val.val + 1 : ℝ≥0)⁻¹))
  have h1 : ∫⁻ z, F z (blockSum K a b z) ∂(peelingPoissonMeasure K) =
      ∫⁻ w, ∫⁻ y, g y (∑ i, w i) ∂μ₂ ∂μ₁ := by
    have hc : ∫⁻ z, F z (blockSum K a b z) ∂(peelingPoissonMeasure K) =
        ∫⁻ z, g (e z).2 (∑ i, (e z).1 i) ∂(peelingPoissonMeasure K) :=
      lintegral_congr fun z ↦ by rw [hF_eq, hB_eq]
    rw [hc, hmp.lintegral_comp (f := fun q : ({i // p i} → ℕ) × ({i // ¬ p i} → ℕ) ↦
        g q.2 (∑ i, q.1 i)) Measurable.of_discrete,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
  have h2 : ∫⁻ z, ∫⁻ x, F z x ∂(poissonMeasure (blockRate K a b)) ∂(peelingPoissonMeasure K) =
      ∫⁻ y, ∫⁻ x, g y x ∂(poissonMeasure (blockRate K a b)) ∂μ₂ := by
    have hc : ∫⁻ z, ∫⁻ x, F z x ∂(poissonMeasure (blockRate K a b)) ∂(peelingPoissonMeasure K) =
        ∫⁻ z, ∫⁻ x, g (e z).2 x ∂(poissonMeasure (blockRate K a b)) ∂(peelingPoissonMeasure K) :=
      lintegral_congr fun z ↦ lintegral_congr fun x ↦ hF_eq z x
    rw [hc, hmp.lintegral_comp (f := fun q : ({i // p i} → ℕ) × ({i // ¬ p i} → ℕ) ↦
        ∫⁻ x, g q.2 x ∂(poissonMeasure (blockRate K a b))) Measurable.of_discrete,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
    change (∫⁻ _ : {i // p i} → ℕ,
        ∫⁻ y, ∫⁻ x, g y x ∂(poissonMeasure (blockRate K a b)) ∂μ₂ ∂μ₁) = _
    simp [lintegral_const, measure_univ]
  rw [h1, h2, lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  exact lintegral_congr fun y ↦ hsum_mp.lintegral_comp (f := fun x ↦ g y x) Measurable.of_discrete

private noncomputable def peelingStage (s η : ℝ) (K r ℓ : ℕ) (z : Fin K → ℕ) : ℝ :=
  (∏ t ∈ Finset.Icc 1 (ℓ - 1),
    (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
      (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
        blockSum K (peelingM s (t - 1)) (peelingM s t) z) *
  (1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) *
    (blockSum K 0 (2 * peelingM s ℓ) z : ℝ)) ^
      (blockSum K (peelingM s (ℓ - 1)) (peelingM s ℓ) z +
        (if ℓ < r then blockSum K (peelingM s ℓ) (2 * peelingM s ℓ) z else 0)) *
  Real.exp (peelingAlpha s η K r ℓ * (blockSum K 0 (2 * peelingM s ℓ) z : ℝ) +
    peelingBeta s η K r ℓ)

private lemma peelingIntegrand_le_stage_r {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {k r : ℕ} (hr : 2 ≤ r) (z : Fin (min (k ^ 2) (peelingM s r)) → ℕ) :
    poissonPeelingIntegrand (min (k ^ 2) (peelingM s r)) s η z ≤
      peelingStage s η (min (k ^ 2) (peelingM s r)) r r z := by
  let K := min (k ^ 2) (peelingM s r)
  have hK_le : K ≤ peelingM s r := min_le_right _ _
  have hs_le1 : s ≤ 1 := hs1.trans (by norm_num)
  rw [poissonPeelingIntegrand_def]
  dsimp [peelingStage]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero, peelingAlpha_self, peelingBeta_self]
  have hsum_K : (blockSum K 0 (2 * peelingM s r) z : ℝ) = ∑ j : Fin K, (z j : ℝ) := by
    rw [blockSum_eq_sum_univ (hK_le.trans (by omega)), Nat.cast_sum]
  have hexp_eq : Real.exp ((∑ j : Fin K, (z j : ℝ)) / η) =
      Real.exp (1 / η * (blockSum K 0 (2 * peelingM s r) z : ℝ)) := by
    rw [hsum_K]; congr 1; ring
  rw [hexp_eq]
  have hpart_prod : (∏ j : Fin K,
      (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ)) ^ z j) ≤
      ∏ t ∈ Finset.Icc 1 r,
        (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
          (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
            blockSum K (peelingM s (t - 1)) (peelingM s t) z := by
    let blk : ℕ → Finset (Fin K) := fun t ↦ Finset.univ.filter
      (fun j : Fin K ↦ peelingM s (t - 1) < j.val + 1 ∧ j.val + 1 ≤ peelingM s t)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ) blk := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro j _ h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := peelingM_mono hs0 hs1 (show t₁ ≤ t₂ - 1 by omega); omega
      · have := peelingM_mono hs0 hs1 (show t₂ ≤ t₁ - 1 by omega); omega
    have huniv : (Finset.Icc 1 r).biUnion blk = Finset.univ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true, blk,
        Finset.mem_filter, true_and]
      have hj_le : j.val + 1 ≤ peelingM s r := (Nat.succ_le_of_lt j.isLt).trans hK_le
      let P : ℕ → Prop := fun n ↦ j.val + 1 ≤ peelingM s n
      classical
      let t := Nat.find (⟨r, hj_le⟩ : ∃ n, P n)
      have ht_spec : P t := Nat.find_spec (⟨r, hj_le⟩ : ∃ n, P n)
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have : j.val + 1 ≤ peelingM s 0 := ht0 ▸ ht_spec
        rw [peelingM_zero] at this; omega
      exact ⟨t, ⟨ht_pos, Nat.find_min' _ hj_le⟩,
        not_le.mp (Nat.find_min (⟨r, hj_le⟩ : ∃ n, P n) (by omega)), ht_spec⟩
    rw [← huniv, Finset.prod_biUnion hdisj]
    refine Finset.prod_le_prod₀ (fun t _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun t _ ↦ ?_
    have hpow_prod : (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
        (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
          blockSum K (peelingM s (t - 1)) (peelingM s t) z =
        ∏ j ∈ blk t, (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
          (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^ z j := by
      dsimp [blockSum, blk]; rw [Finset.prod_pow_eq_pow_sum]
    rw [hpow_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    have hs_pow : s ^ (j.val + 1) ≤ s ^ (peelingM s (t - 1) + 1) :=
      pow_le_pow_of_le_one hs0.le hs_le1 (by omega)
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) ≤ (blockSum K 0 (2 * peelingM s t) z : ℝ) := by
      dsimp [blockSum]; rw [Nat.cast_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hbase : 1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) ≤
        1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
          (blockSum K 0 (2 * peelingM s t) z : ℝ) := by
      have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      gcongr
    have hbase_nn : 0 ≤ 1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) := by
      have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      positivity
    simpa only [huniv] using pow_le_pow_left₀ hbase_nn hbase (z j)
  have hIcc_r : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by ext x; simp; omega
  rw [hIcc_r, Finset.prod_insert (by simp; omega)] at hpart_prod
  calc (∏ j : Fin K, (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
          ∑ i ∈ Finset.univ.filter
            (fun i : Fin K ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ)) ^ z j) *
          Real.exp (1 / η * (blockSum K 0 (2 * peelingM s r) z : ℝ))
      ≤ ((1 + (1.04 : ℝ) * s ^ (peelingM s (r - 1) + 1) *
            (blockSum K 0 (2 * peelingM s r) z : ℝ)) ^
              blockSum K (peelingM s (r - 1)) (peelingM s r) z *
          ∏ t ∈ Finset.Icc 1 (r - 1),
            (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
              (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
                blockSum K (peelingM s (t - 1)) (peelingM s t) z) *
          Real.exp (1 / η * (blockSum K 0 (2 * peelingM s r) z : ℝ)) :=
        mul_le_mul_of_nonneg_right hpart_prod (Real.exp_pos _).le
    _ = _ := by ring

/-- Algebraic core of the backward peeling step (given `lmm:fact` bound on `X ~ Pois(lam)`). -/
private lemma peelingStage_inner_bound {b b_next α α_next β β_next lam : ℝ} {Mprev Bℓ : ℕ}
    (hb : 0 ≤ b) (h4b : 4 * b ≤ b_next) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hBM : Bℓ ≤ Mprev)
    (hα_step : α_next = α + b * lam * Real.exp α * (1 + 2 * b * Real.exp (α + 1) * lam) +
      Real.log (1 + 2 * b * Real.exp (α + 1) * lam))
    (hβ_step : β_next = β + lam * (Real.exp α * (1 + 2 * b * Real.exp (α + 1) * lam) - 1)) :
    let a := 1 + b * (Mprev : ℝ)
    let ξ := 1 + 2 * b * Real.exp (α + 1) * lam
    a ^ Bℓ * ξ ^ Bℓ * Real.exp (lam * (a * Real.exp α * ξ - 1)) +
      27 * Real.exp (-lam) * max ((4 * b * (Bℓ : ℝ)) ^ Bℓ) (a ^ Bℓ) ≤
      (1 + 27 * Real.exp (-lam)) *
        ((1 + b_next * (Mprev : ℝ)) ^ Bℓ *
          Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β))) := by
  intro a ξ
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hξ1 : 1 ≤ ξ := by
    dsimp [ξ]; linarith [show 0 ≤ 2 * b * Real.exp (α + 1) * lam by positivity]
  have hb_next_nn : 0 ≤ b_next := by linarith
  have ha_le : a ≤ 1 + b_next * (Mprev : ℝ) := by
    dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) Mprev]
  have hnext_nn : 0 ≤ 1 + b_next * (Mprev : ℝ) := by positivity
  have hmax_le : max ((4 * b * (Bℓ : ℝ)) ^ Bℓ) (a ^ Bℓ) ≤ (1 + b_next * (Mprev : ℝ)) ^ Bℓ := by
    refine max_le (pow_le_pow_left₀ (by positivity) ?_ Bℓ)
      (pow_le_pow_left₀ ha_pos.le ha_le Bℓ)
    have hBM' : (Bℓ : ℝ) ≤ (Mprev : ℝ) := by exact_mod_cast hBM
    nlinarith
  have hE_ge1 : 1 ≤ Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β)) := by
    refine Real.one_le_exp (add_nonneg (mul_nonneg ?_ (Nat.cast_nonneg Mprev)) ?_)
    · rw [hα_step]
      have : α_next - α = b * lam * Real.exp α * (1 + 2 * b * Real.exp (α + 1) * lam) +
          Real.log (1 + 2 * b * Real.exp (α + 1) * lam) := by linarith
      have hlog : 0 ≤ Real.log ξ := Real.log_nonneg hξ1
      have hterm : 0 ≤ b * lam * Real.exp α * ξ := by positivity
      dsimp [ξ] at hlog hterm; linarith
    · rw [hβ_step, add_sub_cancel_left]
      exact mul_nonneg hlam (sub_nonneg.mpr (by nlinarith [Real.one_le_exp hα]))
  have hterm1 : a ^ Bℓ * ξ ^ Bℓ * Real.exp (lam * (a * Real.exp α * ξ - 1)) ≤
      (1 + b_next * (Mprev : ℝ)) ^ Bℓ *
        Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β)) := by
    have hpow_a : a ^ Bℓ ≤ (1 + b_next * (Mprev : ℝ)) ^ Bℓ := pow_le_pow_left₀ ha_pos.le ha_le Bℓ
    have hpow_ξ : ξ ^ Bℓ ≤ Real.exp (Real.log ξ * (Mprev : ℝ)) :=
      (pow_le_pow_right₀ hξ1 hBM).trans_eq
        (by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)])
    have hexp_comb : Real.exp (Real.log ξ * (Mprev : ℝ)) *
        Real.exp (lam * (a * Real.exp α * ξ - 1)) =
        Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β)) := by
      rw [← Real.exp_add]; congr 1; rw [hα_step, hβ_step]; dsimp [a, ξ]; ring
    calc a ^ Bℓ * ξ ^ Bℓ * Real.exp (lam * (a * Real.exp α * ξ - 1))
        ≤ (1 + b_next * (Mprev : ℝ)) ^ Bℓ * Real.exp (Real.log ξ * (Mprev : ℝ)) *
            Real.exp (lam * (a * Real.exp α * ξ - 1)) := by
          gcongr
      _ = (1 + b_next * (Mprev : ℝ)) ^ Bℓ *
            Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β)) := by rw [mul_assoc, hexp_comb]
  have hterm2 : 27 * Real.exp (-lam) * max ((4 * b * (Bℓ : ℝ)) ^ Bℓ) (a ^ Bℓ) ≤
      27 * Real.exp (-lam) * ((1 + b_next * (Mprev : ℝ)) ^ Bℓ *
        Real.exp ((α_next - α) * (Mprev : ℝ) + (β_next - β))) :=
    mul_le_mul_of_nonneg_left
      (hmax_le.trans (le_mul_of_one_le_right (pow_nonneg hnext_nn Bℓ) hE_ge1)) (by positivity)
  linarith only [hterm1, hterm2]

private lemma peelingStage_mul_prev_eq {s η : ℝ} {K r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓr : ℓ - 1 < r)
    (z : Fin K → ℕ) :
    let Mprev := blockSum K 0 (2 * peelingM s (ℓ - 1)) z
    let Bℓ := blockSum K (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) z
    let αℓ := peelingAlpha s η K r ℓ
    let βℓ := peelingBeta s η K r ℓ
    let pref :=
      (∏ t ∈ Finset.Icc 1 (ℓ - 1),
        (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
          (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
            blockSum K (peelingM s (t - 1)) (peelingM s t) z) *
      Real.exp (αℓ * (Mprev : ℝ) + βℓ)
    pref * ((1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) * (Mprev : ℝ)) ^ Bℓ *
        Real.exp ((peelingAlpha s η K r (ℓ - 1) - αℓ) * (Mprev : ℝ) +
          (peelingBeta s η K r (ℓ - 1) - βℓ))) =
      peelingStage s η K r (ℓ - 1) z := by
  intro Mprev Bℓ αℓ βℓ pref
  have hIcc_prev : Finset.Icc 1 (ℓ - 1) = insert (ℓ - 1) (Finset.Icc 1 (ℓ - 2)) := by
    ext x; simp; omega
  let P := ∏ t ∈ Finset.Icc 1 (ℓ - 2),
    (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
      (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
        blockSum K (peelingM s (t - 1)) (peelingM s t) z
  let Q := 1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) * (Mprev : ℝ)
  let Aprev := blockSum K (peelingM s (ℓ - 2)) (peelingM s (ℓ - 1)) z
  have hpref_eq : pref = Q ^ Aprev * P * Real.exp (αℓ * (Mprev : ℝ) + βℓ) := by
    dsimp [pref, P, Q, Aprev, Mprev]
    rw [hIcc_prev, Finset.prod_insert (by simp; omega), show ℓ - 1 - 1 = ℓ - 2 by omega]
  have hstage_rhs : peelingStage s η K r (ℓ - 1) z =
      P * Q ^ (Aprev + Bℓ) * Real.exp (peelingAlpha s η K r (ℓ - 1) * (Mprev : ℝ) +
        peelingBeta s η K r (ℓ - 1)) := by
    dsimp [peelingStage, P, Q, Aprev, Mprev, Bℓ]
    simp only [hℓr, ↓reduceIte, show ℓ - 1 - 1 = ℓ - 2 by omega]
  have hexp_comb : Real.exp (αℓ * (Mprev : ℝ) + βℓ) *
      Real.exp ((peelingAlpha s η K r (ℓ - 1) - αℓ) * (Mprev : ℝ) +
        (peelingBeta s η K r (ℓ - 1) - βℓ)) =
      Real.exp (peelingAlpha s η K r (ℓ - 1) * (Mprev : ℝ) + peelingBeta s η K r (ℓ - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hQ_eq : 1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) * (Mprev : ℝ) = Q := rfl
  rw [hpref_eq, hstage_rhs, hQ_eq]
  calc Q ^ Aprev * P * Real.exp (αℓ * (Mprev : ℝ) + βℓ) *
          (Q ^ Bℓ * Real.exp ((peelingAlpha s η K r (ℓ - 1) - αℓ) * (Mprev : ℝ) +
            (peelingBeta s η K r (ℓ - 1) - βℓ)))
      = P * (Q ^ Aprev * Q ^ Bℓ) * (Real.exp (αℓ * (Mprev : ℝ) + βℓ) *
          Real.exp ((peelingAlpha s η K r (ℓ - 1) - αℓ) * (Mprev : ℝ) +
            (peelingBeta s η K r (ℓ - 1) - βℓ))) := by ring
    _ = P * Q ^ (Aprev + Bℓ) * Real.exp (peelingAlpha s η K r (ℓ - 1) * (Mprev : ℝ) +
          peelingBeta s η K r (ℓ - 1)) := by rw [← pow_add, hexp_comb]

private lemma peelingStage_eq_split {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {k r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓr : ℓ ≤ r) :
    let K := min (k ^ 2) (peelingM s r)
    let b_up := if ℓ < r then 2 * peelingM s ℓ else peelingM s ℓ
    let b_coeff := (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
    let αℓ := peelingAlpha s η K r ℓ
    let βℓ := peelingBeta s η K r ℓ
    ∀ z : Fin K → ℕ,
      peelingStage s η K r ℓ z =
        ((∏ t ∈ Finset.Icc 1 (ℓ - 1),
          (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
            (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
              blockSum K (peelingM s (t - 1)) (peelingM s t) z) *
          Real.exp (αℓ * (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ) + βℓ)) *
        ((1 + b_coeff * (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ)) +
          b_coeff * (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ)) ^
            (blockSum K (2 * peelingM s (ℓ - 1)) b_up z +
              blockSum K (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) z) *
        Real.exp (αℓ * (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ)) := by
  intro K b_up b_coeff αℓ βℓ z
  have hm_mono : peelingM s (ℓ - 1) ≤ 2 * peelingM s (ℓ - 1) ∧
      2 * peelingM s (ℓ - 1) ≤ peelingM s ℓ ∧ peelingM s ℓ ≤ 2 * peelingM s ℓ := by
    refine ⟨by omega, ?_, by omega⟩
    rcases hℓ2.eq_or_lt with rfl | hℓ3
    · rw [show 2 - 1 = 1 by rfl, peelingM_one]; linarith [peelingM_two_ge hs0 hs1]
    · nlinarith [peelingM_ge_three hs0 hs1 (show 2 ≤ ℓ - 1 by omega), peelingM_sq_le hs0 hs1 hℓ2]
  have hb_up_ge : 2 * peelingM s (ℓ - 1) ≤ b_up := by dsimp [b_up]; split_ifs <;> omega
  have hM_split : blockSum K 0 (2 * peelingM s (ℓ - 1)) z +
      blockSum K (2 * peelingM s (ℓ - 1)) b_up z = blockSum K 0 (2 * peelingM s ℓ) z := by
    rw [blockSum_split K 0 (2 * peelingM s (ℓ - 1)) b_up (Nat.zero_le _) hb_up_ge]
    dsimp [b_up]; split_ifs with hlt
    · rfl
    · have hℓeq : ℓ = r := by omega
      have hK_le : K ≤ peelingM s ℓ := by rw [hℓeq]; exact min_le_right _ _
      rw [blockSum_eq_sum_univ hK_le, blockSum_eq_sum_univ (hK_le.trans (by omega))]
  have hA_split : blockSum K (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) z +
      blockSum K (2 * peelingM s (ℓ - 1)) b_up z =
      blockSum K (peelingM s (ℓ - 1)) (peelingM s ℓ) z +
        (if ℓ < r then blockSum K (peelingM s ℓ) (2 * peelingM s ℓ) z else 0) := by
    dsimp [b_up]; split_ifs with hlt
    · rw [blockSum_split K _ _ _ hm_mono.1 (hm_mono.2.1.trans hm_mono.2.2),
        blockSum_split K _ _ _ (hm_mono.1.trans hm_mono.2.1) hm_mono.2.2]
    · rw [add_zero, blockSum_split K _ _ _ hm_mono.1 hm_mono.2.1]
  dsimp [peelingStage, b_coeff, αℓ, βℓ]
  rw [← hM_split, ← hA_split, add_comm (blockSum K (peelingM s (ℓ - 1)) _ z), Nat.cast_add]
  have h1 : 1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) *
      ((blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ) +
        (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ)) =
      (1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) *
        (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ)) +
      (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) *
        (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ) := by ring
  rw [h1, show peelingAlpha s η K r ℓ * ((blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ) +
      (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ)) + peelingBeta s η K r ℓ =
    (peelingAlpha s η K r ℓ * (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ) +
      peelingBeta s η K r ℓ) +
    peelingAlpha s η K r ℓ * (blockSum K (2 * peelingM s (ℓ - 1)) b_up z : ℝ) by ring,
    Real.exp_add]
  ring

/-- One backward peeling step (`C6`): `S_ℓ ≤ S_{ℓ-1} · (1 + 27 exp(-λ_ℓ))` as extended integrals. -/
private lemma peelingStage_step {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η)
    {k r ℓ : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k)
    (hℓ2 : 2 ≤ ℓ) (hℓr : ℓ ≤ r) :
    let K := min (k ^ 2) (peelingM s r)
    ∫⁻ z, ENNReal.ofReal (peelingStage s η K r ℓ z) ∂(peelingPoissonMeasure K) ≤
      ENNReal.ofReal (1 + 27 * Real.exp (-(peelingLamReal s K ℓ))) *
        ∫⁻ z, ENNReal.ofReal (peelingStage s η K r (ℓ - 1) z) ∂(peelingPoissonMeasure K) := by
  intro K
  let b_up : ℕ := if ℓ < r then 2 * peelingM s ℓ else peelingM s ℓ
  have hb_up_ge : 2 * peelingM s (ℓ - 1) ≤ b_up := by
    have hmono : 2 * peelingM s (ℓ - 1) ≤ peelingM s ℓ := by
      rcases hℓ2.eq_or_lt with rfl | hℓ3
      · rw [show 2 - 1 = 1 by rfl, peelingM_one]; linarith [peelingM_two_ge hs0 hs1]
      · nlinarith [peelingM_ge_three hs0 hs1 (show 2 ≤ ℓ - 1 by omega), peelingM_sq_le hs0 hs1 hℓ2]
    dsimp [b_up]; split_ifs <;> omega
  have hrate_X :
      ((blockRate K (2 * peelingM s (ℓ - 1)) b_up : ℝ≥0) : ℝ) = peelingLamReal s K ℓ := by
    rw [blockRate_coe_eq K _ _ hb_up_ge, peelingLamReal_def]; dsimp [b_up]
    split_ifs with hlt
    · rfl
    · have hℓeq : ℓ = r := by omega
      have hK_le : K ≤ peelingM s ℓ := by rw [hℓeq]; exact min_le_right _ _
      have hK_le2 : K ≤ 2 * peelingM s ℓ := hK_le.trans (by omega)
      rw [min_eq_right hK_le, min_eq_right hK_le2]
  let b_coeff : ℝ := (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
  let αℓ : ℝ := peelingAlpha s η K r ℓ
  let βℓ : ℝ := peelingBeta s η K r ℓ
  have hα_bds := peelingAlpha_bounds hs0 hs1 hη hk hr hr1 (by omega) hℓr
  have hα_nn : 0 ≤ αℓ := hα_bds.1
  have hα_25 : αℓ ≤ 2 / 5 := hα_bds.2.2
  have hlam_nn : 0 ≤ peelingLamReal s K ℓ := peelingLamReal_nonneg hs0 hs1 K ℓ
  have hlam_log := peelingLamReal_le_log hs0 hs1 hk hr hr1 hℓ2 hℓr
  have hcond_quarter : b_coeff * Real.exp (αℓ + 1) * peelingLamReal s K ℓ < 1 / 4 := by
    have h4ℓ : (64 : ℝ) ≤ (2 : ℝ) ^ (4 * ℓ - 2) :=
      (by norm_num : (64 : ℝ) = 2 ^ 6).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hC1 := peelingM_C1 hs0 hs1 hℓ2
    have hu_le : Real.log (peelingM s ℓ : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) ≤ 9 / 640 := by
      have h1 := (hC1.1.trans hC1.2).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h4ℓ)
      linarith
    have hexp_le : Real.exp (αℓ + 1) < 4.14 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_seven_fifths_lt
    have hbl : b_coeff * peelingLamReal s K ℓ ≤ (1.04 : ℝ) * (9 / 640 : ℝ) := by
      dsimp [b_coeff]
      nlinarith [show 0 ≤ (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) by positivity]
    calc b_coeff * Real.exp (αℓ + 1) * peelingLamReal s K ℓ
        = (b_coeff * peelingLamReal s K ℓ) * Real.exp (αℓ + 1) := by ring
      _ ≤ (1.04 : ℝ) * (9 / 640 : ℝ) * 4.14 := by gcongr
      _ < 1 / 4 := by norm_num
  have h4s : 4 * b_coeff ≤ (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) := by
    dsimp [b_coeff]
    have hdiff : 1 ≤ peelingM s (ℓ - 1) - peelingM s (ℓ - 2) := by
      rcases hℓ2.eq_or_lt with rfl | hℓ3
      · rw [show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl, peelingM_one, peelingM_zero]
      · have := peelingM_strictMono_from_one hs0 hs1 (show 1 ≤ ℓ - 2 by omega)
        rw [show ℓ - 2 + 1 = ℓ - 1 by omega] at this; omega
    have hpow : s ^ (peelingM s (ℓ - 1) + 1) =
        s ^ (peelingM s (ℓ - 2) + 1) * s ^ (peelingM s (ℓ - 1) - peelingM s (ℓ - 2)) := by
      rw [← pow_add]; congr 1; omega
    have hs_pow : s ^ (peelingM s (ℓ - 1) - peelingM s (ℓ - 2)) ≤ 1 / 10 :=
      (pow_le_pow_of_le_one hs0.le (hs1.trans (by norm_num)) hdiff).trans
        (by rw [pow_one]; exact hs1)
    rw [hpow]; nlinarith [show 0 ≤ (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) by positivity]
  let pref : (Fin K → ℕ) → ℝ := fun z ↦
    (∏ t ∈ Finset.Icc 1 (ℓ - 1),
      (1 + (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) *
        (blockSum K 0 (2 * peelingM s t) z : ℝ)) ^
          blockSum K (peelingM s (t - 1)) (peelingM s t) z) *
    Real.exp (αℓ * (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ) + βℓ)
  let F : (Fin K → ℕ) → ℕ → ℝ≥0∞ := fun z x ↦
    ENNReal.ofReal (pref z *
      ((1 + b_coeff * (blockSum K 0 (2 * peelingM s (ℓ - 1)) z : ℝ)) + b_coeff * (x : ℝ)) ^
        (x + blockSum K (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) z) *
      Real.exp (αℓ * (x : ℝ)))
  have hstage_eq : ∀ z : Fin K → ℕ,
      ENNReal.ofReal (peelingStage s η K r ℓ z) =
        F z (blockSum K (2 * peelingM s (ℓ - 1)) b_up z) := fun z ↦ by
    dsimp [F]; rw [peelingStage_eq_split hs0 hs1 hℓ2 hℓr z]
  have hF_dep : ∀ z₁ z₂ : Fin K → ℕ,
      (∀ i : Fin K, ¬ (2 * peelingM s (ℓ - 1) < i.val + 1 ∧ i.val + 1 ≤ b_up) → z₁ i = z₂ i) →
      ∀ x, F z₁ x = F z₂ x := fun z₁ z₂ hagree x ↦ by
    have hblk : ∀ u v : ℕ, v ≤ 2 * peelingM s (ℓ - 1) → blockSum K u v z₁ = blockSum K u v z₂ :=
      fun u v hv ↦ Finset.sum_congr rfl fun i hi ↦
        hagree i (by have := (Finset.mem_filter.mp hi).2; omega)
    have hpref : pref z₁ = pref z₂ := by
      dsimp [pref]; congr 1
      · refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hmt : 2 * peelingM s t ≤ 2 * peelingM s (ℓ - 1) :=
          Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (Finset.mem_Icc.mp ht).2)
        rw [hblk 0 (2 * peelingM s t) hmt, hblk _ _ (by omega)]
      · rw [hblk 0 (2 * peelingM s (ℓ - 1)) le_rfl]
    dsimp [F]
    rw [hpref, hblk 0 (2 * peelingM s (ℓ - 1)) le_rfl,
      hblk (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) le_rfl]
  rw [lintegral_congr hstage_eq, lintegral_split_block F hF_dep,
    ← lintegral_const_mul _ Measurable.of_discrete]
  refine lintegral_mono fun z ↦ ?_
  let Mprev : ℕ := blockSum K 0 (2 * peelingM s (ℓ - 1)) z
  let Bℓ : ℕ := blockSum K (peelingM s (ℓ - 1)) (2 * peelingM s (ℓ - 1)) z
  have hBℓ_le : Bℓ ≤ Mprev := Finset.sum_le_sum_of_subset fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  let a_val : ℝ := 1 + b_coeff * (Mprev : ℝ)
  have ha_pos : 0 < a_val := by dsimp [a_val, b_coeff]; positivity
  have hb_nn : 0 ≤ b_coeff := by dsimp [b_coeff]; positivity
  let lam_nn : ℝ≥0 := blockRate K (2 * peelingM s (ℓ - 1)) b_up
  have hcond_nn : b_coeff * Real.exp (αℓ + 1) * (lam_nn : ℝ) < 1 / 4 := by
    rw [hrate_X]; exact hcond_quarter
  have hpref_nn : 0 ≤ pref z :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
  have hinner_eq : ∫⁻ x, F z x ∂(poissonMeasure lam_nn) =
      ENNReal.ofReal (pref z * ∫ x : ℕ, (a_val + b_coeff * (x : ℝ)) ^ (x + Bℓ) *
        Real.exp (αℓ * (x : ℝ)) ∂(poissonMeasure lam_nn)) := by
    have hint : Integrable (fun x : ℕ ↦ (a_val + b_coeff * (x : ℝ)) ^ (x + Bℓ) *
        Real.exp (αℓ * (x : ℝ))) (poissonMeasure lam_nn) := by
      simpa only [← Nat.cast_add, Real.rpow_natCast] using
        integrable_add_mul_rpow_mul_exp_poissonMeasure (lam := lam_nn) (a := a_val)
          (b := b_coeff) (d := (Bℓ : ℝ)) (α := αℓ) ha_pos hb_nn (Nat.cast_nonneg Bℓ)
          (hcond_nn.trans (by norm_num))
    rw [ENNReal.ofReal_mul hpref_nn,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      ← lintegral_const_mul _ Measurable.of_discrete]
    exact lintegral_congr fun x ↦ by dsimp [F]; rw [mul_assoc, ENNReal.ofReal_mul hpref_nn]
  rw [hinner_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfact := integral_add_mul_pow_add_mul_exp_poissonMeasure_le (lam := lam_nn) (a := a_val)
    (b := b_coeff) (α := αℓ) (d := Bℓ) ha_pos hb_nn hcond_nn
  rw [hrate_X] at hfact
  have hα_step : peelingAlpha s η K r (ℓ - 1) =
      αℓ + b_coeff * peelingLamReal s K ℓ * Real.exp αℓ *
        (1 + 2 * b_coeff * Real.exp (αℓ + 1) * peelingLamReal s K ℓ) +
      Real.log (1 + 2 * b_coeff * Real.exp (αℓ + 1) * peelingLamReal s K ℓ) :=
    peelingAlpha_sub_one s η (by omega) hℓr
  have hβ_step : peelingBeta s η K r (ℓ - 1) =
      βℓ + peelingLamReal s K ℓ *
        (Real.exp αℓ * (1 + 2 * b_coeff * Real.exp (αℓ + 1) * peelingLamReal s K ℓ) - 1) :=
    peelingBeta_sub_one s η (by omega) hℓr
  have hcore :=
    hfact.trans (peelingStage_inner_bound hb_nn h4s hα_nn hlam_nn hBℓ_le hα_step hβ_step)
  calc pref z * ∫ x : ℕ, (a_val + b_coeff * (x : ℝ)) ^ (x + Bℓ) *
          Real.exp (αℓ * (x : ℝ)) ∂(poissonMeasure lam_nn)
      ≤ pref z * ((1 + 27 * Real.exp (-(peelingLamReal s K ℓ))) *
          ((1 + (1.04 : ℝ) * s ^ (peelingM s (ℓ - 2) + 1) * (Mprev : ℝ)) ^ Bℓ *
            Real.exp ((peelingAlpha s η K r (ℓ - 1) - αℓ) * (Mprev : ℝ) +
              (peelingBeta s η K r (ℓ - 1) - βℓ)))) :=
        mul_le_mul_of_nonneg_left hcore hpref_nn
    _ = (1 + 27 * Real.exp (-(peelingLamReal s K ℓ))) * peelingStage s η K r (ℓ - 1) z := by
        rw [← peelingStage_mul_prev_eq hℓ2 (show ℓ - 1 < r by omega) z]; ring

private lemma lintegral_peelingStage_one_le {k r : ℕ} {s η : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η)
    (hr1 : peelingM s (r - 1) < k) (hr2 : k ≤ peelingM s r) :
    let K := min (k ^ 2) (peelingM s r)
    let α_cap := (9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s)
    ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K) ≤
      ENNReal.ofReal (Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
        ∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
          Real.exp (α_cap * (x : ℝ)) ∂(poissonMeasure (3 / 2 : ℝ≥0))) := by
  intro K α_cap
  have hK2 : 2 ≤ K := hk.trans (le_min (by nlinarith) hr2)
  have hrate1 : blockRate K 0 2 = (3 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [blockRate_coe_eq K 0 2 (by omega), min_eq_left hK2, min_eq_left (Nat.zero_le K)]
    simp [harmonic, Finset.sum_range_succ]; norm_num
  have hα1_bds := peelingAlpha_bounds hs0 hs1 hη hk hr hr1 le_rfl (by omega)
  have hα1_le : peelingAlpha s η K r 1 ≤ α_cap := by
    dsimp [α_cap]
    linarith [hα1_bds.2.1, (peelingPsi_bounds hs0 hs1 (ℓ := 2) le_rfl).2.2.1]
  have hα1_25 : α_cap ≤ 2 / 5 := by
    have h1η : 1 / η ≤ 1 / 6 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    dsimp [α_cap]; linarith
  have hβ1_le := peelingBeta_one_le hs0 hs1 hη hk hr hr1
  have hcond1 : ((1.04 : ℝ) * s) * Real.exp (α_cap + 1) * ((3 / 2 : ℝ≥0) : ℝ) < 1 := by
    have hexp : Real.exp (α_cap + 1) < 4.14 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_seven_fifths_lt
    rw [show ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 by norm_num]
    calc (1.04 : ℝ) * s * Real.exp (α_cap + 1) * (3 / 2 : ℝ)
        ≤ (1.04 : ℝ) * (1 / 10 : ℝ) * 4.14 * (3 / 2 : ℝ) := by gcongr
      _ < 1 := by norm_num
  have hhint := integrable_add_mul_pow_mul_exp_poissonMeasure (lam := (3 / 2 : ℝ≥0))
    (a := 1) (b := (1.04 : ℝ) * s) (α := α_cap) zero_le_one (by positivity) hcond1
  have hS1_eq : ∀ z : Fin K → ℕ, ENNReal.ofReal (peelingStage s η K r 1 z) ≤
      ENNReal.ofReal (Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s)) *
        ENNReal.ofReal ((1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^ blockSum K 0 2 z *
          Real.exp (α_cap * (blockSum K 0 2 z : ℝ))) := fun z ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [peelingStage]
    have hIcc0 : Finset.Icc 1 (1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have h1lt : 1 < r := by omega
    have h012 := blockSum_split K 0 1 2 (by omega) (by omega) z
    simp only [hIcc0, Finset.prod_empty, one_mul, h1lt, ↓reduceIte, peelingM_zero, peelingM_one,
      zero_add, pow_one, mul_one, h012]
    rw [Real.exp_add]
    have hexp1 : Real.exp (peelingAlpha s η K r 1 * (blockSum K 0 2 z : ℝ)) ≤
        Real.exp (α_cap * (blockSum K 0 2 z : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα1_le (Nat.cast_nonneg _))
    have hexp2 : Real.exp (peelingBeta s η K r 1) ≤
        Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) :=
      Real.exp_le_exp.mpr hβ1_le
    calc (1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^ blockSum K 0 2 z *
            (Real.exp (peelingAlpha s η K r 1 * (blockSum K 0 2 z : ℝ)) *
              Real.exp (peelingBeta s η K r 1))
        = Real.exp (peelingBeta s η K r 1) *
            ((1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^ blockSum K 0 2 z *
              Real.exp (peelingAlpha s η K r 1 * (blockSum K 0 2 z : ℝ))) := by ring
      _ ≤ Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
            ((1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^ blockSum K 0 2 z *
              Real.exp (α_cap * (blockSum K 0 2 z : ℝ))) := by gcongr
  have hsplit1 : ∫⁻ z, ENNReal.ofReal ((1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^
      blockSum K 0 2 z * Real.exp (α_cap * (blockSum K 0 2 z : ℝ))) ∂(peelingPoissonMeasure K) =
      ∫⁻ x, ENNReal.ofReal ((1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x * Real.exp (α_cap * (x : ℝ)))
        ∂(poissonMeasure (3 / 2 : ℝ≥0)) := by
    have h := lintegral_split_block (K := K) (a := 0) (b := 2)
      (fun _ x ↦ ENNReal.ofReal ((1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x * Real.exp (α_cap * (x : ℝ))))
      (fun _ _ _ _ ↦ rfl)
    rw [h, hrate1, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K)
      ≤ ENNReal.ofReal (Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s)) *
          ∫⁻ z, ENNReal.ofReal ((1 + (1.04 : ℝ) * s * (blockSum K 0 2 z : ℝ)) ^
            blockSum K 0 2 z * Real.exp (α_cap * (blockSum K 0 2 z : ℝ)))
            ∂(peelingPoissonMeasure K) := by
        rw [← lintegral_const_mul _ Measurable.of_discrete]; exact lintegral_mono hS1_eq
    _ = ENNReal.ofReal (Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s)) *
          ENNReal.ofReal (∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
            Real.exp (α_cap * (x : ℝ)) ∂(poissonMeasure (3 / 2 : ℝ≥0))) := by
        rw [hsplit1, ofReal_integral_eq_lintegral_ofReal hhint
          (Eventually.of_forall fun _ ↦ by positivity)]
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- Master quantitative extended-integral bound for `poissonPeelingIntegrand` when `k ≥ 2`,
`0 < s ≤ 1/10`, `6 ≤ η`. -/
private lemma lintegral_poissonPeelingIntegrand_le_pos {k : ℕ} {s η : ℝ}
    (hk : 2 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η) :
    ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k s η z) ∂(peelingPoissonMeasure k) ≤
      ENNReal.ofReal
        (Real.exp (27 * (8 / (peelingM s 2 : ℝ) + 4 / (k : ℝ))) *
          Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
          ∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
            Real.exp (((9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s)) * (x : ℝ))
            ∂(poissonMeasure (3 / 2 : ℝ≥0))) := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_peeling_rank hs0 hs1 hk
  let K := min (k ^ 2) (peelingM s r)
  have hkK : k ≤ K := le_min (by nlinarith) hr2
  have hmono := lintegral_poissonPeelingIntegrand_mono_k hkK hs0.le (by linarith)
  have htop : ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand K s η z) ∂(peelingPoissonMeasure K) ≤
      ∫⁻ z, ENNReal.ofReal (peelingStage s η K r r z) ∂(peelingPoissonMeasure K) :=
    lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (peelingIntegrand_le_stage_r hs0 hs1 hr z)
  have hpeel : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r →
      ∫⁻ z, ENNReal.ofReal (peelingStage s η K r ℓ z) ∂(peelingPoissonMeasure K) ≤
        ENNReal.ofReal
          (Real.exp (27 * ∑ t ∈ Finset.Icc 2 ℓ, Real.exp (-(peelingLamReal s K t)))) *
          ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K) := by
    intro ℓ hℓ1 hℓr
    induction ℓ, hℓ1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep := peelingStage_step hs0 hs1 hη hk hr hr1 (show 2 ≤ m + 1 by omega) hℓr
      have hih := ih (by omega)
      rw [Nat.add_sub_cancel] at hstep
      have h127 : 1 + 27 * Real.exp (-(peelingLamReal s K (m + 1))) ≤
          Real.exp (27 * Real.exp (-(peelingLamReal s K (m + 1)))) := by
        linarith [Real.add_one_le_exp (27 * Real.exp (-(peelingLamReal s K (m + 1))))]
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by ext x; simp; omega
      have hprod : ENNReal.ofReal (1 + 27 * Real.exp (-(peelingLamReal s K (m + 1)))) *
          ENNReal.ofReal
            (Real.exp (27 * ∑ t ∈ Finset.Icc 2 m, Real.exp (-(peelingLamReal s K t)))) ≤
          ENNReal.ofReal
            (Real.exp (27 * ∑ t ∈ Finset.Icc 2 (m + 1), Real.exp (-(peelingLamReal s K t)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 + 27 * Real.exp (-(peelingLamReal s K (m + 1)))) *
                Real.exp (27 * ∑ t ∈ Finset.Icc 2 m, Real.exp (-(peelingLamReal s K t)))
            ≤ Real.exp (27 * Real.exp (-(peelingLamReal s K (m + 1)))) *
                Real.exp (27 * ∑ t ∈ Finset.Icc 2 m, Real.exp (-(peelingLamReal s K t))) :=
              mul_le_mul_of_nonneg_right h127 (Real.exp_pos _).le
          _ = Real.exp (27 * ∑ t ∈ Finset.Icc 2 (m + 1), Real.exp (-(peelingLamReal s K t))) := by
              rw [← Real.exp_add, hIcc, Finset.sum_insert (by simp)]; congr 1; ring
      calc ∫⁻ z, ENNReal.ofReal (peelingStage s η K r (m + 1) z) ∂(peelingPoissonMeasure K)
          ≤ ENNReal.ofReal (1 + 27 * Real.exp (-(peelingLamReal s K (m + 1)))) *
              (ENNReal.ofReal
                (Real.exp (27 * ∑ t ∈ Finset.Icc 2 m, Real.exp (-(peelingLamReal s K t)))) *
                ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K)) :=
            hstep.trans (mul_le_mul_right hih _)
        _ = (ENNReal.ofReal (1 + 27 * Real.exp (-(peelingLamReal s K (m + 1)))) *
              ENNReal.ofReal
                (Real.exp (27 * ∑ t ∈ Finset.Icc 2 m, Real.exp (-(peelingLamReal s K t))))) *
              ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K) :=
            (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_left hprod _
  have hS1 := lintegral_peelingStage_one_le hk hr hs0 hs1 hη hr1 hr2
  have hC4_exp : ENNReal.ofReal
      (Real.exp (27 * ∑ t ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s K t)))) ≤
      ENNReal.ofReal (Real.exp (27 * (8 / (peelingM s 2 : ℝ) + 4 / (k : ℝ)))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by linarith [sum_exp_neg_peelingLam_le hs0 hs1 hk hr hr1]))
  calc ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k s η z) ∂(peelingPoissonMeasure k)
      ≤ ∫⁻ z, ENNReal.ofReal (peelingStage s η K r r z) ∂(peelingPoissonMeasure K) :=
        hmono.trans htop
    _ ≤ ENNReal.ofReal
          (Real.exp (27 * ∑ t ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s K t)))) *
          ∫⁻ z, ENNReal.ofReal (peelingStage s η K r 1 z) ∂(peelingPoissonMeasure K) :=
        hpeel r (by omega) le_rfl
    _ ≤ ENNReal.ofReal (Real.exp (27 * (8 / (peelingM s 2 : ℝ) + 4 / (k : ℝ)))) *
          ENNReal.ofReal (Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
            ∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
              Real.exp (((9 / 7 : ℝ) * (1 / η) +
                (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s)) * (x : ℝ))
              ∂(poissonMeasure (3 / 2 : ℝ≥0))) := mul_le_mul' hC4_exp hS1
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

/-- Integrability of `poissonPeelingIntegrand k s η` under `peelingPoissonMeasure k` whenever
`0 ≤ s ≤ 1/10` and `6 ≤ η`. -/
theorem integrable_poissonPeelingIntegrand {k : ℕ} {s η : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η) :
    Integrable (poissonPeelingIntegrand k s η) (peelingPoissonMeasure k) := by
  have hfin : ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k s η z)
      ∂(peelingPoissonMeasure k) < ⊤ := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [lintegral_poissonPeelingIntegrand_zero_s k]; exact ENNReal.ofReal_lt_top
    · have hmono := lintegral_poissonPeelingIntegrand_mono_k (k₁ := k) (k₂ := max k 2)
        (le_max_left k 2) hs_pos.le (by linarith)
      exact lt_of_le_of_lt (hmono.trans
        (lintegral_poissonPeelingIntegrand_le_pos (le_max_right k 2) hs_pos hs1 hη))
        ENNReal.ofReal_lt_top
  refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦
    zero_le_one.trans (one_le_poissonPeelingIntegrand hs0 (by linarith) z))]
  exact hfin

private lemma integral_poissonPeelingIntegrand_zero_s (k : ℕ) {η : ℝ} (hη : 6 ≤ η) :
    ∫ z, poissonPeelingIntegrand k 0 η z ∂(peelingPoissonMeasure k) =
      Real.exp ((harmonic k : ℝ) * (Real.exp η⁻¹ - 1)) := by
  have h1 := lintegral_poissonPeelingIntegrand_zero_s (η := η) k
  have hint0 := integrable_poissonPeelingIntegrand (k := k) (s := 0) le_rfl (by norm_num) hη
  rw [← ofReal_integral_eq_lintegral_ofReal hint0 (Eventually.of_forall fun z ↦
    zero_le_one.trans (one_le_poissonPeelingIntegrand le_rfl (by linarith) z))] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦
    zero_le_one.trans (one_le_poissonPeelingIntegrand le_rfl (by linarith) z))
    (Real.exp_pos _).le).mp h1

private lemma harmonic_mul_exp_inv_sub_one_le (k : ℕ) {η : ℝ} (hη : 1 ≤ η) :
    (harmonic k : ℝ) * (Real.exp η⁻¹ - 1) ≤ 2 / η + 2 * (Real.log (k : ℝ) / η) := by
  have hexp_inv : Real.exp η⁻¹ - 1 ≤ 2 / η := by
    have := exp_le_one_add_two_mul (by positivity) (inv_le_one_of_one_le₀ hη)
    rw [div_eq_mul_inv]; linarith
  have hH_nn : 0 ≤ (harmonic k : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  calc (harmonic k : ℝ) * (Real.exp η⁻¹ - 1)
      ≤ (harmonic k : ℝ) * (2 / η) := mul_le_mul_of_nonneg_left hexp_inv hH_nn
    _ ≤ (1 + Real.log (k : ℝ)) * (2 / η) :=
        mul_le_mul_of_nonneg_right (harmonic_le_one_add_log k) (by positivity)
    _ = 2 / η + 2 * (Real.log (k : ℝ) / η) := by ring

/-- Explicit quantitative upper bound for the Poisson backward peeling expectation when `k ≥ 2`,
`0 < s ≤ 1/10`, and `6 ≤ η` (quantitative core of `lmm:poisson_approximation`). -/
theorem integral_poissonPeelingIntegrand_le {k : ℕ} {s η : ℝ}
    (hk : 2 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η) :
    ∫ z, poissonPeelingIntegrand k s η z ∂(peelingPoissonMeasure k) ≤
      Real.exp (27 * (8 / (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt s)⁻¹)⌋₊ : ℝ) + 4 / (k : ℝ))) *
        Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
        ∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
          Real.exp (((9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s)) * (x : ℝ))
          ∂(poissonMeasure (3 / 2 : ℝ≥0)) := by
  have hint := integrable_poissonPeelingIntegrand (k := k) hs0.le hs1 hη
  have hnn : 0 ≤ᵐ[peelingPoissonMeasure k] poissonPeelingIntegrand k s η :=
    Eventually.of_forall fun z ↦
      zero_le_one.trans (one_le_poissonPeelingIntegrand hs0.le (by linarith) z)
  have hle := lintegral_poissonPeelingIntegrand_le_pos hk hs0 hs1 hη
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
  have hrhs_nn : 0 ≤ Real.exp (27 * (8 / (peelingM s 2 : ℝ) + 4 / (k : ℝ))) *
      Real.exp ((36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s) *
      ∫ x : ℕ, (1 + (1.04 : ℝ) * s * (x : ℝ)) ^ x *
        Real.exp (((9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s)) * (x : ℝ))
        ∂(poissonMeasure (3 / 2 : ℝ≥0)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ by positivity)
  have hm2_eq : peelingM s 2 = ⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt s)⁻¹)⌋₊ := peelingM_two_eq s
  rw [hm2_eq] at hle hrhs_nn
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle

/-- Uniform `O(1)` bound for the Poisson backward peeling expectation when `0 ≤ s_n ≤ 1/10` and
`log k_n / η_n → 0` with `η_n → ∞` (`eq:s_constant` of `lmm:poisson_approximation`). -/
theorem isBigO_integral_poissonPeelingIntegrand {k : ℕ → ℕ} {s η : ℕ → ℝ}
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs1 : ∀ᶠ n in atTop, s n ≤ 1 / 10)
    (hη_top : Tendsto η atTop atTop)
    (hlog_η : Tendsto (fun n ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0)) :
    (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)))
      =O[atTop] (1 : ℕ → ℝ) := by
  have hcond_top : ((1.04 : ℝ) * (1 / 10 : ℝ)) * Real.exp ((2 / 5 : ℝ) + 1) *
      ((3 / 2 : ℝ≥0) : ℝ) < 1 := by
    have hexp : Real.exp ((2 / 5 : ℝ) + 1) < 4.14 := by
      rw [show (2 / 5 : ℝ) + 1 = 7 / 5 by norm_num]; exact exp_seven_fifths_lt
    rw [show ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 by norm_num]; nlinarith
  have hint_top := integrable_add_mul_pow_mul_exp_poissonMeasure (lam := (3 / 2 : ℝ≥0))
    (a := 1) (b := (1.04 : ℝ) * (1 / 10 : ℝ)) (α := 2 / 5) zero_le_one (by norm_num) hcond_top
  let C : ℝ := Real.exp (27 * (8 / 3 + 2)) * Real.exp (36 / 7 + 27 / 100) *
    ∫ x : ℕ, (1 + (1.04 : ℝ) * (1 / 10 : ℝ) * (x : ℝ)) ^ x *
      Real.exp ((2 / 5 : ℝ) * (x : ℝ)) ∂(poissonMeasure (3 / 2 : ℝ≥0))
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C (Real.exp 3), ?_⟩
  filter_upwards [hs0, hs1, hη_top.eventually_ge_atTop 6,
    hlog_η.eventually (ge_mem_nhds zero_lt_one)] with n hs0n hs1n hηn hlogn
  have hint_n := integrable_poissonPeelingIntegrand (k := k n) hs0n hs1n hηn
  have hnn_n :
      0 ≤ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)) :=
    integral_nonneg fun z ↦ zero_le_one.trans (one_le_poissonPeelingIntegrand hs0n (by linarith) z)
  rw [Real.norm_of_nonneg hnn_n, Pi.one_apply, norm_one, mul_one]
  rcases hs0n.eq_or_lt with hs_eq0 | hs_pos
  · rw [← hs_eq0, integral_poissonPeelingIntegrand_zero_s (k n) hηn]
    have hhar := harmonic_mul_exp_inv_sub_one_le (k n) (show (1 : ℝ) ≤ η n by linarith)
    refine (Real.exp_le_exp.mpr (hhar.trans ?_)).trans (le_max_right _ _)
    have : 2 / η n ≤ 2 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hηn
    linarith
  · refine le_trans ?_ (le_max_left C (Real.exp 3))
    let k' := max (k n) 2
    have hηn_pos : 0 < η n := by linarith
    have hmono := lintegral_poissonPeelingIntegrand_mono_k (k₁ := k n) (k₂ := k') (le_max_left _ _)
      hs_pos.le hηn_pos
    have hint' := integrable_poissonPeelingIntegrand (k := k') hs_pos.le hs1n hηn
    have hnn' : 0 ≤ᵐ[peelingPoissonMeasure k'] poissonPeelingIntegrand k' (s n) (η n) :=
      Eventually.of_forall fun z ↦
        zero_le_one.trans (one_le_poissonPeelingIntegrand hs_pos.le hηn_pos z)
    have hnn_ae : 0 ≤ᵐ[peelingPoissonMeasure (k n)] poissonPeelingIntegrand (k n) (s n) (η n) :=
      Eventually.of_forall fun z ↦
        zero_le_one.trans (one_le_poissonPeelingIntegrand hs_pos.le hηn_pos z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint' hnn'] at hmono
    have hle_k' : ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)) ≤
        ∫ z, poissonPeelingIntegrand k' (s n) (η n) z ∂(peelingPoissonMeasure k') :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦
        zero_le_one.trans (one_le_poissonPeelingIntegrand hs_pos.le (by linarith) z))).mp hmono
    have hpeel_k' := integral_poissonPeelingIntegrand_le (k := k') (s := s n) (η := η n)
      (le_max_right _ _) hs_pos hs1n hηn
    refine (hle_k'.trans hpeel_k').trans ?_
    have hm2_ge : (3 : ℝ) ≤ (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ) := by
      have h := peelingM_two_ge hs_pos hs1n
      rw [peelingM_two_eq] at h
      exact_mod_cast h
    have hk'_ge : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right (k n) 2
    have hlog_k' : Real.log (k' : ℝ) / η n ≤ 1 := by
      rcases le_total (k n) 2 with hle2 | hge2
      · rw [show k' = 2 from max_eq_right hle2]
        have hlog2 : Real.log ((2 : ℕ) : ℝ) < 1 := by
          simpa using Real.log_two_lt_d9.trans (by norm_num)
        rw [div_le_one (by linarith)]; linarith
      · rw [show k' = k n from max_eq_left hge2]; exact hlogn
    have hα_cap : (9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n) ≤ 2 / 5 := by
      have : 1 / η n ≤ 1 / 6 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    have hcond_n : ((1.04 : ℝ) * s n) *
        Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) + 1) *
          ((3 / 2 : ℝ≥0) : ℝ) < 1 := by
      have hle : ((1.04 : ℝ) * s n) *
          Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) + 1) *
            ((3 / 2 : ℝ≥0) : ℝ) ≤
          ((1.04 : ℝ) * (1 / 10 : ℝ)) * Real.exp ((2 / 5 : ℝ) + 1) * ((3 / 2 : ℝ≥0) : ℝ) := by
        gcongr
      exact hle.trans_lt hcond_top
    have hint_cap := integrable_add_mul_pow_mul_exp_poissonMeasure (lam := (3 / 2 : ℝ≥0))
      (a := 1) (b := (1.04 : ℝ) * s n)
      (α := (9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n))
      zero_le_one (by positivity) hcond_n
    have hint_le : ∫ x : ℕ, (1 + (1.04 : ℝ) * s n * (x : ℝ)) ^ x *
          Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) * (x : ℝ))
          ∂(poissonMeasure (3 / 2 : ℝ≥0)) ≤
        ∫ x : ℕ, (1 + (1.04 : ℝ) * (1 / 10 : ℝ) * (x : ℝ)) ^ x *
          Real.exp ((2 / 5 : ℝ) * (x : ℝ)) ∂(poissonMeasure (3 / 2 : ℝ≥0)) :=
      integral_mono hint_cap hint_top fun x ↦ by gcongr
    have h83 : 8 / (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ) ≤ 8 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2_ge
    have h42 : 4 / (k' : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hexp1 : Real.exp (27 * (8 / (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ) +
        4 / (k' : ℝ))) ≤ Real.exp (27 * (8 / 3 + 2)) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp ((36 / 7 : ℝ) * (Real.log (k' : ℝ) / η n) + (27 / 10 : ℝ) * s n) ≤
        Real.exp (36 / 7 + 27 / 100) := Real.exp_le_exp.mpr (by linarith)
    dsimp [C]
    exact mul_le_mul (mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (Real.exp_pos _).le) hint_le
      (integral_nonneg fun _ ↦ by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Helper for `tendsto_integral_poissonPeelingIntegrand_one` under the extra assumption
`k_n → ∞`. -/
private lemma tendsto_integral_poissonPeelingIntegrand_one_of_tendsto {k : ℕ → ℕ} {s η : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hs0 : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs_zero : Tendsto s atTop (𝓝 0)) (hη_top : Tendsto η atTop atTop)
    (hlog_η : Tendsto (fun n ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)))
      atTop (𝓝 1) := by
  let invM2 : ℕ → ℝ := fun n ↦
    if s n = 0 then 0 else 8 / (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ)
  let U : ℕ → ℝ := fun n ↦
    max
      (Real.exp (27 * (invM2 n + 4 / (k n : ℝ))) *
        Real.exp ((36 / 7 : ℝ) * (Real.log (k n : ℝ) / η n) + (27 / 10 : ℝ) * s n) *
        ∫ x : ℕ, (1 + (1.04 : ℝ) * s n * (x : ℝ)) ^ x *
          Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) * (x : ℝ))
          ∂(poissonMeasure (3 / 2 : ℝ≥0)))
      (Real.exp ((harmonic (k n) : ℝ) * (Real.exp (η n)⁻¹ - 1)))
  have hinvM2_zero : Tendsto invM2 atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM.le
    have hlogM_pos : 0 < Real.log ((M : ℝ) + 1) + 1 := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (M : ℝ) + 1)]
    let δ : ℝ := (3 / (8 * (Real.log ((M : ℝ) + 1) + 1))) ^ 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    refine eventually_atTop.mp ?_
    filter_upwards [hs0, hs_zero.eventually (gt_mem_nhds hδ_pos)] with n hs0n hsn
    rw [Real.dist_eq, sub_zero]
    dsimp [invM2]
    split_ifs with h0
    · simpa using hε
    · have hs_pos : 0 < s n := lt_of_le_of_ne hs0n (Ne.symm h0)
      have hsqrt_lt : Real.sqrt (s n) < 3 / (8 * (Real.log ((M : ℝ) + 1) + 1)) := by
        rw [← Real.sqrt_sq (show 0 ≤ 3 / (8 * (Real.log ((M : ℝ) + 1) + 1)) by positivity)]
        exact Real.sqrt_lt_sqrt hs0n hsn
      have harg_gt : Real.log ((M : ℝ) + 1) + 1 < (3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹ := by
        have hpos : 0 < Real.sqrt (s n) := Real.sqrt_pos.mpr hs_pos
        rw [lt_mul_inv_iff₀ hpos]
        have h1 := mul_lt_mul_of_pos_left hsqrt_lt
          (show 0 < 8 * (Real.log ((M : ℝ) + 1) + 1) by linarith)
        rw [mul_div_cancel₀ _ (by linarith : 8 * (Real.log ((M : ℝ) + 1) + 1) ≠ 0)] at h1
        linarith
      have hexp_gt : (M : ℝ) + 1 < Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹) := by
        calc (M : ℝ) + 1 = Real.exp (Real.log ((M : ℝ) + 1)) := (Real.exp_log (by linarith)).symm
          _ < Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹) := Real.exp_lt_exp.mpr (by linarith)
      have hfl_gt : (M : ℝ) < (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ) := by
        linarith [Nat.sub_one_lt_floor (Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹))]
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ (hM_pos.trans hfl_gt)]
      nlinarith [(div_lt_iff₀ hε).mp hM]
  have h1η_zero : Tendsto (fun n ↦ 1 / η n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hη_top
  have h4k_zero : Tendsto (fun n ↦ 4 / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  have hterm1_one : Tendsto
      (fun n ↦ Real.exp (27 * (invM2 n + 4 / (k n : ℝ))) *
        Real.exp ((36 / 7 : ℝ) * (Real.log (k n : ℝ) / η n) + (27 / 10 : ℝ) * s n) *
        ∫ x : ℕ, (1 + (1.04 : ℝ) * s n * (x : ℝ)) ^ x *
          Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) * (x : ℝ))
          ∂(poissonMeasure (3 / 2 : ℝ≥0))) atTop (𝓝 1) := by
    have he1 : Tendsto (fun n ↦ Real.exp (27 * (invM2 n + 4 / (k n : ℝ)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ 27 * (invM2 n + 4 / (k n : ℝ))) atTop (𝓝 0) := by
        simpa using (hinvM2_zero.add h4k_zero).const_mul (27 : ℝ)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    have he2 : Tendsto (fun n ↦ Real.exp ((36 / 7 : ℝ) * (Real.log (k n : ℝ) / η n) +
        (27 / 10 : ℝ) * s n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ (36 / 7 : ℝ) * (Real.log (k n : ℝ) / η n) +
          (27 / 10 : ℝ) * s n) atTop (𝓝 0) := by
        simpa using (hlog_η.const_mul (36 / 7 : ℝ)).add (hs_zero.const_mul (27 / 10 : ℝ))
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    have hα_zero : Tendsto (fun n ↦ (9 / 7 : ℝ) * (1 / η n) +
        (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) atTop (𝓝 0) := by
      have ha : Tendsto (fun n ↦ (9 / 7 : ℝ) * (1 / η n)) atTop (𝓝 0) := by
        simpa using h1η_zero.const_mul (9 / 7 : ℝ)
      have hb : Tendsto (fun n ↦ (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) atTop (𝓝 0) := by
        simpa using (hs_zero.const_mul (63 / 32 : ℝ)).const_mul (36 / 49 : ℝ)
      simpa using ha.add hb
    have hint1 : Tendsto (fun n ↦ ∫ x : ℕ, (1 + (1.04 : ℝ) * s n * (x : ℝ)) ^ x *
        Real.exp (((9 / 7 : ℝ) * (1 / η n) + (36 / 49 : ℝ) * ((63 / 32 : ℝ) * s n)) * (x : ℝ))
        ∂(poissonMeasure (3 / 2 : ℝ≥0))) atTop (𝓝 1) :=
      tendsto_integral_one_add_mul_pow_mul_exp_poissonMeasure
        (by simpa using hs_zero.const_mul (1.04 : ℝ)) hα_zero
    simpa using (he1.mul he2).mul hint1
  have hterm2_one : Tendsto (fun n ↦ Real.exp ((harmonic (k n) : ℝ) * (Real.exp (η n)⁻¹ - 1)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ (harmonic (k n) : ℝ) * (Real.exp (η n)⁻¹ - 1)) atTop (𝓝 0) := by
      have hup : Tendsto (fun n ↦ 2 / η n + 2 * (Real.log (k n : ℝ) / η n)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (h1η_zero.const_mul (2 : ℝ)).add (hlog_η.const_mul (2 : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [hη_top.eventually_ge_atTop 1] with n _
        have hH_nn : 0 ≤ (harmonic (k n) : ℝ) := by
          simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
        exact mul_nonneg hH_nn (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      · filter_upwards [hη_top.eventually_ge_atTop 1] with n hηn
        exact harmonic_mul_exp_inv_sub_one_le (k n) hηn
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have hU_one : Tendsto U atTop (𝓝 1) := by
    have hmax := hterm1_one.max hterm2_one
    simpa only [U, one_div, max_self] using hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_one ?_ ?_
  · filter_upwards [hs0, hs_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
      hη_top.eventually_ge_atTop 6] with n hs0n hs1n hηn
    have hint_n := integrable_poissonPeelingIntegrand (k := k n) hs0n hs1n hηn
    have h1_int : ∫ _z, (1 : ℝ) ∂(peelingPoissonMeasure (k n)) = 1 := by simp
    rw [← h1_int]
    exact integral_mono (integrable_const 1) hint_n fun z ↦
      one_le_poissonPeelingIntegrand hs0n (by linarith) z
  · filter_upwards [hk.eventually_ge_atTop 2, hs0,
      hs_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
      hη_top.eventually_ge_atTop 6] with n hkn hs0n hs1n hηn
    rcases hs0n.eq_or_lt with hs_eq0 | hs_pos
    · rw [← hs_eq0, integral_poissonPeelingIntegrand_zero_s (k n) hηn]
      exact le_max_right _ _
    · have hinv_eq : invM2 n = 8 / (⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt (s n))⁻¹)⌋₊ : ℝ) := by
        dsimp [invM2]; simp [hs_pos.ne']
      refine (integral_poissonPeelingIntegrand_le hkn hs_pos hs1n hηn).trans ?_
      rw [← hinv_eq]
      exact le_max_left _ _

/-- Asymptotic convergence to `1` for the Poisson backward peeling expectation when `s_n → 0`
(`s_n ≥ 0`), `η_n → ∞`, and `log k_n / η_n → 0` (`eq:s_little_o_1` of
`lmm:poisson_approximation`). -/
theorem tendsto_integral_poissonPeelingIntegrand_one {k : ℕ → ℕ} {s η : ℕ → ℝ}
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs_zero : Tendsto s atTop (𝓝 0)) (hη_top : Tendsto η atTop atTop)
    (hlog_η : Tendsto (fun n ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)))
      atTop (𝓝 1) := by
  let k' : ℕ → ℕ := fun n ↦ max (k n) ⌊η n⌋₊
  have hk'_top : Tendsto k' atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ eventually_atTop.mp ?_
    filter_upwards [hη_top.eventually_ge_atTop (b : ℝ)] with n hn
    exact (Nat.le_floor hn).trans (le_max_right _ _)
  have hlog_self : Tendsto (fun n ↦ Real.log (η n) / η n) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp hη_top
  have hmax : Tendsto (fun n ↦ max (Real.log (k n : ℝ) / η n) (Real.log (η n) / η n))
      atTop (𝓝 0) := by
    simpa only [max_self] using hlog_η.max hlog_self
  have hlog_k' : Tendsto (fun n ↦ Real.log (k' n : ℝ) / η n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax ?_ ?_
    · filter_upwards [hη_top.eventually_ge_atTop 1] with n hηn
      have hk'1 : (1 : ℝ) ≤ (k' n : ℝ) := by
        exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using hηn)).trans
          (le_max_right (k n) ⌊η n⌋₊)
      exact div_nonneg (Real.log_nonneg hk'1) (by linarith)
    · filter_upwards [hη_top.eventually_ge_atTop 1] with n hηn
      rcases le_total (k n) ⌊η n⌋₊ with hle | hge
      · rw [show k' n = ⌊η n⌋₊ from max_eq_right hle]
        have hfl1 : (1 : ℝ) ≤ (⌊η n⌋₊ : ℝ) := by
          exact_mod_cast Nat.le_floor (by simpa only [Nat.cast_one] using hηn)
        have hlog_le : Real.log (⌊η n⌋₊ : ℝ) ≤ Real.log (η n) :=
          Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
        exact (div_le_div_of_nonneg_right hlog_le (by linarith)).trans (le_max_right _ _)
      · rw [show k' n = k n from max_eq_left hge]
        exact le_max_left _ _
  have hlim' :=
    tendsto_integral_poissonPeelingIntegrand_one_of_tendsto hk'_top hs0 hs_zero hη_top hlog_k'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · filter_upwards [hs0, hs_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
      hη_top.eventually_ge_atTop 6] with n hs0n hs1n hηn
    have hint_n := integrable_poissonPeelingIntegrand (k := k n) hs0n hs1n hηn
    have h1_int : ∫ _z, (1 : ℝ) ∂(peelingPoissonMeasure (k n)) = 1 := by simp
    rw [← h1_int]
    exact integral_mono (integrable_const 1) hint_n fun z ↦
      one_le_poissonPeelingIntegrand hs0n (by linarith) z
  · filter_upwards [hs0, hs_zero.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
      hη_top.eventually_ge_atTop 6] with n hs0n hs1n hηn
    have hηn_pos : 0 < η n := by linarith
    have hmono := lintegral_poissonPeelingIntegrand_mono_k (k₁ := k n) (k₂ := k' n)
      (le_max_left _ _) hs0n hηn_pos
    have hint_n := integrable_poissonPeelingIntegrand (k := k n) hs0n hs1n hηn
    have hint' := integrable_poissonPeelingIntegrand (k := k' n) hs0n hs1n hηn
    have hnn_n :
        0 ≤ᵐ[peelingPoissonMeasure (k n)] poissonPeelingIntegrand (k n) (s n) (η n) :=
      Eventually.of_forall fun z ↦
        zero_le_one.trans (one_le_poissonPeelingIntegrand hs0n hηn_pos z)
    have hnn' :
        0 ≤ᵐ[peelingPoissonMeasure (k' n)] poissonPeelingIntegrand (k' n) (s n) (η n) :=
      Eventually.of_forall fun z ↦
        zero_le_one.trans (one_le_poissonPeelingIntegrand hs0n hηn_pos z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n,
      ← ofReal_integral_eq_lintegral_ofReal hint' hnn'] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦
      zero_le_one.trans (one_le_poissonPeelingIntegrand hs0n hηn_pos z))).mp hmono

end Papers.arxiv_2008_10097
