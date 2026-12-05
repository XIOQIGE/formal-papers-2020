module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Universal Conditional-Distribution Approximation by Softmax Neural Classifiers

Universal approximation of discrete conditional distributions in Kullback–Leibler divergence and
conditional entropy approximation by single-hidden-layer `Real.sigmoid`-activated softmax neural
networks `SoftmaxClassifierNet` for "Neural Joint Entropy Estimation" (`arXiv:2012.11197v1`).

## Main declarations

- KL-to-CE approximation bridges: `abs_classifierCE_sub_condEntropyRVReal_le_of_expectation_kl_le`,
  `abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le`,
  `abs_classifierCE_sub_condEntropyRVReal_le_of_ae_kl_le`.
- Universal conditional KL approximation: `exists_softmaxClassifierNet_kl_approx_lt`,
  `exists_softmaxClassifierNet_kl_approx`, `exists_softmaxClassifierNet_kl_approx_of_two_le`,
  `exists_probOfANN_kl_approx`.
- Classifier cross-entropy approximation of conditional entropy:
  `exists_softmaxClassifierNet_ce_approx`, `exists_softmaxClassifierNet_ce_approx_of_two_le`,
  `exists_probOfANN_ce_approx`.
- Concrete non-degenerate witness: `witnessJointPMF`, `witnessJointMeasure`,
  `condEntropyRVReal_witnessJointMeasure_pos`, `exists_ce_approx_witness`.

## Source correspondence (`main.tex`)

- : `exists_softmaxClassifierNet_kl_approx_lt`,
  `exists_softmaxClassifierNet_kl_approx`, `exists_softmaxClassifierNet_kl_approx_of_two_le`,
  `exists_probOfANN_kl_approx`.
- : `abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le`,
  `exists_softmaxClassifierNet_ce_approx`, `exists_softmaxClassifierNet_ce_approx_of_two_le`,
  `exists_probOfANN_ce_approx`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

section BridgeLemmas

private lemma sum_map_real_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ u : α, μ.real {u} = 1 := by
  rw [← probReal_univ (μ := μ), Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

private lemma snd_real_singleton_eq_sum {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) :
    ρ.snd.real {y} = ∑ x : X, ρ.real {(x, y)} := by
  have hsnd : ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
    rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
        ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
      ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
      Finset.sum_singleton]
  rw [Measure.real, hsnd, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

/-- **Expectation KL bridge**: if the marginal-averaged KL divergence between the true conditional
law `P(Y | U = u)` and a positive simplex model `G (φ u)` is at most `δ`, then
`|CE(G(Y | φ ∘ U)) - H(Y | U)| ≤ δ`. -/
theorem abs_classifierCE_sub_condEntropyRVReal_le_of_expectation_kl_le {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d a_y : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    {G : (Fin d → ℝ) → Fin a_y → ℝ} (hG_pos : ∀ u : α, ∀ y : Fin a_y, 0 < G (φ u) y)
    (hG_sum : ∀ u : α, ∑ y : Fin a_y, G (φ u) y = 1) {δ : ℝ}
    (hkl : ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}) (G (φ u)) ≤ δ) :
    |classifierCE P (φ ∘ U) Y G - InformationTheory.condEntropyRVReal Y U P| ≤ δ := by
  have hle := condEntropyRVReal_le_classifierCE hU hY φ hG_pos hG_sum
  have hgap := classifierCE_sub_condEntropyRVReal_eq hU hY φ hG_pos
  rw [abs_of_nonneg (sub_nonneg.mpr hle), hgap]
  exact hkl

/-- **Pointwise KL bridge**: if `D_{KL}(P(Y | U = u) ‖ G(· | φ u)) ≤ δ` for every `u` with
`P(U = u) ≠ 0` and `G (φ u)` is a positive probability vector, then
`|CE(G(Y | φ ∘ U)) - H(Y | U)| ≤ δ`. -/
theorem abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y} (hU : AEMeasurable U P)
    (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ) {G : (Fin d → ℝ) → Fin a_y → ℝ}
    (hG_pos : ∀ u : α, ∀ y : Fin a_y, 0 < G (φ u) y)
    (hG_sum : ∀ u : α, ∑ y : Fin a_y, G (φ u) y = 1) {δ : ℝ}
    (hkl : ∀ u : α, (P.map U).real {u} ≠ 0 → InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}) (G (φ u)) ≤ δ) :
    |classifierCE P (φ ∘ U) Y G - InformationTheory.condEntropyRVReal Y U P| ≤ δ := by
  refine abs_classifierCE_sub_condEntropyRVReal_le_of_expectation_kl_le hU hY φ hG_pos hG_sum ?_
  calc
    ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}) (G (φ u))
      ≤ ∑ u : α, (P.map U).real {u} * δ := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases hu : (P.map U).real {u} = 0
        · simp [hu]
        · exact mul_le_mul_of_nonneg_left (hkl u hu) measureReal_nonneg
    _ = (∑ u : α, (P.map U).real {u}) * δ := by rw [Finset.sum_mul]
    _ = δ := by rw [sum_map_real_singleton_eq_one (P.map U), one_mul]

/-- **Almost-everywhere KL bridge**: if `D_{KL}(P(Y | U) ‖ G(· | φ ∘ U)) ≤ δ` holds `P`-a.e. for
a positive simplex model `G`, then `|CE(G(Y | φ ∘ U)) - H(Y | U)| ≤ δ`. -/
theorem abs_classifierCE_sub_condEntropyRVReal_le_of_ae_kl_le {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y} (hU : AEMeasurable U P)
    (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ) {G : (Fin d → ℝ) → Fin a_y → ℝ}
    (hG_pos : ∀ u : α, ∀ y : Fin a_y, 0 < G (φ u) y)
    (hG_sum : ∀ u : α, ∑ y : Fin a_y, G (φ u) y = 1) {δ : ℝ}
    (hkl : ∀ᵐ ω ∂P, InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
      (G (φ (U ω))) ≤ δ) :
    |classifierCE P (φ ∘ U) Y G - InformationTheory.condEntropyRVReal Y U P| ≤ δ := by
  refine abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le hU hY φ hG_pos hG_sum fun u hu ↦ ?_
  have hP_pos : P (U ⁻¹' {u}) ≠ 0 := by
    intro h0
    apply hu
    rw [Measure.real, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton u), h0,
      ENNReal.toReal_zero]
  rw [ae_iff] at hkl
  have hnonempty : (U ⁻¹' {u} ∩ {ω | InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
      (G (φ (U ω))) ≤ δ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⁻¹' {u} ⊆ {ω | ¬ InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
        (G (φ (U ω))) ≤ δ} := fun ω hω hle ↦ by
      have hmem : ω ∈ (∅ : Set Ω) := hemp ▸ ⟨hω, hle⟩
      exact hmem
    exact hP_pos (measure_mono_null hsub hkl)
  obtain ⟨ω, hωu, hωle⟩ := hnonempty
  have hu_eq : U ω = u := hωu
  simpa [hu_eq] using hωle

end BridgeLemmas

section UniversalApproximation

private lemma ae_map_real_singleton_ne_zero {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hU : AEMeasurable U P) :
    ∀ᵐ ω ∂P, (P.map U).real {U ω} ≠ 0 := by
  let S : Set α := {u : α | (P.map U).real {u} = 0}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hS_zero : (P.map U) S = 0 := by
    rw [← (Set.toFinite S).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_mem : (P.map U).real {u} = 0 := (Set.toFinite S).mem_toFinset.mp hu
    exact ((ENNReal.toReal_eq_zero_iff _).mp hu_mem).resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ (P.map U).real {U ω} ≠ 0} = U ⁻¹' S := by
    ext ω; simp [S]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hU hS_meas]
  exact hS_zero

private lemma stacked_net_logits_eq {d a_y : ℕ} {N_y : Fin a_y → ℕ}
    (W₁_y : ∀ y : Fin a_y, Matrix (Fin (N_y y)) (Fin d) ℝ)
    (b₁_y w₂_y : ∀ y : Fin a_y, Fin (N_y y) → ℝ) (b₂_y : Fin a_y → ℝ)
    (act : ℝ → ℝ) (x : Fin d → ℝ) (y : Fin a_y) :
    let ι := (Σ y' : Fin a_y, Fin (N_y y')) ⊕ Unit
    let N := Fintype.card ι
    let e : ι ≃ Fin N := Fintype.equivFin ι
    let net : SoftmaxClassifierNet d N a_y :=
      { W₁ := Matrix.of fun k j ↦ match e.symm k with
          | Sum.inl s => W₁_y s.1 s.2 j
          | Sum.inr () => 0
        b₁ := fun k ↦ match e.symm k with
          | Sum.inl s => b₁_y s.1 s.2
          | Sum.inr () => 0
        W₂ := Matrix.of fun y' k ↦ match e.symm k with
          | Sum.inl s => if s.1 = y' then w₂_y s.1 s.2 else 0
          | Sum.inr () => 0
        b₂ := b₂_y }
    net.logits act x y =
      (NeuralNetwork.ANN.singleHiddenLayer (W₁_y y) (b₁_y y) (w₂_y y)
        (b₂_y y)).realizeEuclidScalar act rfl rfl (WithLp.toLp 2 x) := by
  intro ι N e net
  have hR := NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer
    (W₁_y y) (b₁_y y) (w₂_y y) (b₂_y y) act (WithLp.toLp 2 x)
  have hsum : (∑ k : Fin N, net.W₂ y k * act ((net.W₁.mulVec x) k + net.b₁ k)) =
      ∑ k : Fin (N_y y), w₂_y y k * act (((W₁_y y).mulVec x) k + b₁_y y k) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hunit : (∑ u : Unit, net.W₂ y (e (Sum.inr u)) *
        act ((net.W₁.mulVec x) (e (Sum.inr u)) + net.b₁ (e (Sum.inr u)))) = 0 := by
      simp [net, Equiv.symm_apply_apply]
    rw [hunit, add_zero, Fintype.sum_sigma]
    have hterm : ∀ y' : Fin a_y, (∑ i : Fin (N_y y'), net.W₂ y (e (Sum.inl ⟨y', i⟩)) *
        act ((net.W₁.mulVec x) (e (Sum.inl ⟨y', i⟩)) + net.b₁ (e (Sum.inl ⟨y', i⟩)))) =
        if y' = y then ∑ i : Fin (N_y y'),
          w₂_y y' i * act (((W₁_y y').mulVec x) i + b₁_y y' i) else 0 := fun y' ↦ by
      by_cases hy' : y' = y
      · simp only [hy', ite_true]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hW₁ : (net.W₁.mulVec x) (e (Sum.inl ⟨y', i⟩)) = ((W₁_y y').mulVec x) i := by
          simp [net, Matrix.mulVec, dotProduct, Equiv.symm_apply_apply]
        simp [net, hy', hW₁, Equiv.symm_apply_apply]
      · simp only [hy', ite_false]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [net, hy', Equiv.symm_apply_apply]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    net.logits act x y
      = (∑ k : Fin N, net.W₂ y k * act ((net.W₁.mulVec x) k + net.b₁ k)) + net.b₂ y :=
          SoftmaxClassifierNet.logits_apply net act x y
    _ = ∑ k : Fin (N_y y), w₂_y y k * act (((W₁_y y).mulVec x) k + b₁_y y k) + b₂_y y := by
          rw [hsum]
    _ = (NeuralNetwork.ANN.singleHiddenLayer (W₁_y y) (b₁_y y) (w₂_y y)
          (b₂_y y)).realizeEuclidScalar act rfl rfl (WithLp.toLp 2 x) := hR.symm

/-- **Universal conditional KL approximation (strict bound)**: for any finite-alphabet
random variable `U` embedded injectively into `ℝ^d` via `φ`, any finite target `Y` with
`a_y ≠ 0`, and any `ε > 0`, there exists a `Real.sigmoid`-activated `SoftmaxClassifierNet`
with `0 < N` hidden units and parameters in a compact box `[-R, R]^k` approximating `P(Y | U)`
within `< ε / 2` in KL divergence everywhere on the support of `U`, `P`-a.e., and in
`P`-expectation. -/
theorem exists_softmaxClassifierNet_kl_approx_lt {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N a_y),
      0 < N ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N a_y) R ∧
      (∀ u : α, (P.map U).real {u} ≠ 0 →
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
          (net.prob Real.sigmoid (φ u)) < ε / 2) ∧
      (∀ᵐ ω ∂P,
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
          (net.prob Real.sigmoid (φ (U ω))) < ε / 2) ∧
      (∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
        (net.prob Real.sigmoid (φ u)) < ε / 2) := by
  classical
  have hsnd_eq : (P.map fun ω ↦ (Y ω, U ω)).snd = P.map U := Measure.snd_map_prodMk₀ hY hU
  have hay_pos : (0 : ℝ) < (a_y : ℝ) := Nat.cast_pos.mpr (NeZero.pos a_y)
  let p₀ : α → Fin a_y → ℝ := fun u y ↦
    if (P.map U).real {u} = 0 then (a_y : ℝ)⁻¹
    else (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}
  have hp₀_nn : ∀ u y, 0 ≤ p₀ u y := fun u y ↦ by
    dsimp [p₀]
    split_ifs
    · positivity
    · exact div_nonneg measureReal_nonneg measureReal_nonneg
  have hp₀_sum : ∀ u, ∑ y : Fin a_y, p₀ u y = 1 := fun u ↦ by
    dsimp [p₀]
    split_ifs with hu
    · simp [hay_pos.ne']
    · rw [← Finset.sum_div, ← snd_real_singleton_eq_sum (P.map fun ω ↦ (Y ω, U ω)) u, hsnd_eq,
        div_self hu]
  let lam : ℝ := 1 - Real.exp (-(ε / 4))
  have hlam_pos : 0 < lam := by
    dsimp [lam]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -(ε / 4) < 0)]
  have h1mlam_eq : 1 - lam = Real.exp (-(ε / 4)) := by dsimp [lam]; ring
  have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam_eq]; exact Real.exp_pos _
  let q : α → Fin a_y → ℝ := fun u y ↦ (1 - lam) * p₀ u y + lam * (a_y : ℝ)⁻¹
  have hq_pos : ∀ u y, 0 < q u y := fun u y ↦ by
    dsimp [q]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1mlam_pos.le (hp₀_nn u y))
      (mul_pos hlam_pos (inv_pos.mpr hay_pos))
  have hq_sum : ∀ u, ∑ y : Fin a_y, q u y = 1 := fun u ↦ by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hp₀_sum u, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hay_pos.ne']
    ring
  have hkl_q : ∀ u : α, InformationTheory.discreteKLDiv (p₀ u) (q u) < ε / 4 := fun u ↦ by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    have hterm_lt : ∀ y : Fin a_y, p₀ u y ≠ 0 →
        p₀ u y * Real.log (p₀ u y / q u y) < p₀ u y * (ε / 4) := fun y hpy ↦ by
      have hpy_pos : 0 < p₀ u y := lt_of_le_of_ne (hp₀_nn u y) (Ne.symm hpy)
      have hlt_q : (1 - lam) * p₀ u y < q u y := by
        dsimp [q]; linarith [mul_pos hlam_pos (inv_pos.mpr hay_pos)]
      have hdiv_lt : p₀ u y / q u y < Real.exp (ε / 4) := by
        calc
          p₀ u y / q u y < p₀ u y / ((1 - lam) * p₀ u y) :=
            div_lt_div_of_pos_left hpy_pos (mul_pos h1mlam_pos hpy_pos) hlt_q
          _ = (1 - lam)⁻¹ := by field_simp [hpy_pos.ne', h1mlam_pos.ne']
          _ = Real.exp (ε / 4) := by rw [h1mlam_eq, ← Real.exp_neg, neg_neg]
      have hlog_lt : Real.log (p₀ u y / q u y) < ε / 4 := by
        calc
          Real.log (p₀ u y / q u y) < Real.log (Real.exp (ε / 4)) :=
            Real.log_lt_log (div_pos hpy_pos (hq_pos u y)) hdiv_lt
          _ = ε / 4 := Real.log_exp _
      exact mul_lt_mul_of_pos_left hlog_lt hpy_pos
    have hterm_le : ∀ y : Fin a_y, p₀ u y * Real.log (p₀ u y / q u y) ≤ p₀ u y * (ε / 4) := by
      intro y
      by_cases hpy : p₀ u y = 0
      · simp [hpy]
      · exact (hterm_lt y hpy).le
    have hex_pos : ∃ y₀ : Fin a_y, p₀ u y₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ y : Fin a_y, p₀ u y = 0 := Finset.sum_eq_zero fun y _ ↦ hnone y
      linarith [hp₀_sum u]
    obtain ⟨y₀, hy₀⟩ := hex_pos
    calc
      ∑ y : Fin a_y, p₀ u y * Real.log (p₀ u y / q u y)
        < ∑ y : Fin a_y, p₀ u y * (ε / 4) :=
          Finset.sum_lt_sum (fun y _ ↦ hterm_le y) ⟨y₀, Finset.mem_univ y₀, hterm_lt y₀ hy₀⟩
      _ = (∑ y : Fin a_y, p₀ u y) * (ε / 4) := by rw [Finset.sum_mul]
      _ = ε / 4 := by rw [hp₀_sum u, one_mul]
  let emb : α → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (φ u)
  have hemb : Function.Injective emb := fun u₁ u₂ h ↦
    hφ (by simpa [emb] using congrArg WithLp.ofLp h)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Set.range emb
  have hK_fin : K.Finite := Set.finite_range emb
  have hK_comp : IsCompact K := hK_fin.isCompact
  let target : Fin a_y → EuclideanSpace ℝ (Fin d) → ℝ := fun y x ↦
    if hx : x ∈ K then Real.log (q (Classical.choose hx) y) else 0
  have htarget_eq : ∀ y u, target y (emb u) = Real.log (q u y) := fun y u ↦ by
    have hx : emb u ∈ K := ⟨u, rfl⟩
    dsimp [target]
    split_ifs
    exact congrArg (fun u' ↦ Real.log (q u' y)) (hemb (Classical.choose_spec hx))
  have htarget_cont : ∀ y : Fin a_y, ContinuousOn (target y) K := fun y ↦ by
    have _ : Finite K := hK_fin.to_subtype
    exact continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
  have happrox_all : ∀ y : Fin a_y,
      ∃ (N_y : ℕ) (W₁_y : Matrix (Fin N_y) (Fin d) ℝ) (b₁_y w₂_y : Fin N_y → ℝ) (b₂_y : ℝ),
        ∀ x ∈ K, |(NeuralNetwork.ANN.singleHiddenLayer W₁_y b₁_y w₂_y b₂_y).realizeEuclidScalar
          Real.sigmoid rfl rfl x - target y x| < ε / 8 := fun y ↦
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK_comp (htarget_cont y)
      (by linarith)
  choose N_y hrest using happrox_all
  choose W₁_y b₁_y w₂_y b₂_y happrox using hrest
  let ι := (Σ y' : Fin a_y, Fin (N_y y')) ⊕ Unit
  let N : ℕ := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let net : SoftmaxClassifierNet d N a_y :=
    { W₁ := Matrix.of fun k j ↦ match e.symm k with
        | Sum.inl s => W₁_y s.1 s.2 j
        | Sum.inr () => 0
      b₁ := fun k ↦ match e.symm k with
        | Sum.inl s => b₁_y s.1 s.2
        | Sum.inr () => 0
      W₂ := Matrix.of fun y' k ↦ match e.symm k with
        | Sum.inl s => if s.1 = y' then w₂_y s.1 s.2 else 0
        | Sum.inr () => 0
      b₂ := b₂_y }
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨Sum.inr ()⟩
  let kDim : ℕ := SoftmaxClassifierNet.paramDim d N a_y
  let R : ℝ := if h : (Finset.univ : Finset (Fin kDim)).Nonempty then
    Finset.univ.sup' h (fun i ↦ |net.toParam i|) else 0
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      exact (abs_nonneg (net.toParam i₀)).trans (Finset.le_sup' (fun i ↦ |net.toParam i|) hi₀)
    · exact le_rfl
  have hmem_box : net.toParam ∈ paramBox kDim R := mem_paramBox_of_le fun i ↦ by
    dsimp [R]
    split_ifs with h
    · exact Finset.le_sup' (fun j ↦ |net.toParam j|) (Finset.mem_univ i)
    · exact absurd ⟨i, Finset.mem_univ i⟩ h
  have hkl_net : ∀ u : α, InformationTheory.discreteKLDiv (p₀ u) (net.prob Real.sigmoid (φ u)) <
      ε / 2 := fun u ↦ by
    have hlogits : ∀ y : Fin a_y, |net.logits Real.sigmoid (φ u) y - Real.log (q u y)| ≤ ε / 8 :=
      fun y ↦ by
        rw [stacked_net_logits_eq W₁_y b₁_y w₂_y b₂_y Real.sigmoid (φ u) y, ← htarget_eq y u]
        exact (happrox y (emb u) ⟨u, rfl⟩).le
    have hprob_log : ∀ y : Fin a_y,
        |-Real.log (net.prob Real.sigmoid (φ u) y) - (-Real.log (q u y))| ≤ ε / 4 := fun y ↦ by
      rw [SoftmaxClassifierNet.prob_def]
      calc
        |-Real.log ((Finset.univ : Finset (Fin a_y)).softmax
            (net.logits Real.sigmoid (φ u)) y) - (-Real.log (q u y))|
          ≤ 2 * (ε / 8) :=
              abs_neg_log_univ_softmax_sub_neg_log_le (hq_pos u) (hq_sum u) hlogits y
        _ = ε / 4 := by ring
    have hdiff_le : InformationTheory.discreteKLDiv (p₀ u) (net.prob Real.sigmoid (φ u)) -
        InformationTheory.discreteKLDiv (p₀ u) (q u) ≤ ε / 4 := by
      rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
        ← Finset.sum_sub_distrib]
      calc
        ∑ y : Fin a_y, (p₀ u y * Real.log (p₀ u y / net.prob Real.sigmoid (φ u) y) -
            p₀ u y * Real.log (p₀ u y / q u y))
          ≤ ∑ y : Fin a_y, p₀ u y * (ε / 4) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hpy : p₀ u y = 0
            · simp [hpy]
            · have hpy_pos : 0 < p₀ u y := lt_of_le_of_ne (hp₀_nn u y) (Ne.symm hpy)
              have hnet_pos : 0 < net.prob Real.sigmoid (φ u) y :=
                net.prob_pos Real.sigmoid (φ u) y
              have hlog_sub : Real.log (p₀ u y / net.prob Real.sigmoid (φ u) y) -
                  Real.log (p₀ u y / q u y) =
                  -Real.log (net.prob Real.sigmoid (φ u) y) - (-Real.log (q u y)) := by
                rw [Real.log_div hpy_pos.ne' hnet_pos.ne',
                  Real.log_div hpy_pos.ne' (hq_pos u y).ne']
                ring
              rw [← mul_sub, hlog_sub]
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hprob_log y)) hpy_pos.le
        _ = (∑ y : Fin a_y, p₀ u y) * (ε / 4) := by rw [Finset.sum_mul]
        _ = ε / 4 := by rw [hp₀_sum u, one_mul]
    linarith [hkl_q u]
  have hpt : ∀ u : α, (P.map U).real {u} ≠ 0 → InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
      (net.prob Real.sigmoid (φ u)) < ε / 2 := fun u hu ↦ by
    have hp₀_eq : p₀ u = fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u} :=
      funext fun y ↦ by simp [p₀, hu]
    rw [← hp₀_eq]
    exact hkl_net u
  have hae : ∀ᵐ ω ∂P, InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
      (net.prob Real.sigmoid (φ (U ω))) < ε / 2 := by
    filter_upwards [ae_map_real_singleton_ne_zero hU] with ω hω
    exact hpt (U ω) hω
  have hexp : ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
      (net.prob Real.sigmoid (φ u)) < ε / 2 := by
    have hsumU : ∑ u : α, (P.map U).real {u} = 1 := sum_map_real_singleton_eq_one (P.map U)
    have hex_u : ∃ u₀ : α, (P.map U).real {u₀} ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ u : α, (P.map U).real {u} = 0 := Finset.sum_eq_zero fun u _ ↦ hnone u
      linarith
    obtain ⟨u₀, hu₀⟩ := hex_u
    have hu₀_pos : 0 < (P.map U).real {u₀} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu₀)
    calc
      ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
          (net.prob Real.sigmoid (φ u))
        < ∑ u : α, (P.map U).real {u} * (ε / 2) := by
          refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
          · by_cases hu : (P.map U).real {u} = 0
            · simp [hu]
            · exact mul_le_mul_of_nonneg_left (hpt u hu).le measureReal_nonneg
          · exact mul_lt_mul_of_pos_left (hpt u₀ hu₀) hu₀_pos
      _ = (∑ u : α, (P.map U).real {u}) * (ε / 2) := by rw [Finset.sum_mul]
      _ = ε / 2 := by rw [hsumU, one_mul]
  exact ⟨N, R, net, hN_pos, hR_nn, hmem_box, hpt, hae, hexp⟩

/-- **Universal conditional KL approximation** (non-strict bound `≤ ε / 2`): for any
finite-alphabet random variable `U` embedded injectively into `ℝ^d` via `φ`, any finite target
`Y` with `a_y ≠ 0`, and any `ε > 0`, there exists a `Real.sigmoid`-activated `SoftmaxClassifierNet`
with `0 < N` hidden units and parameters in a compact box `[-R, R]^k` approximating `P(Y | U)`
within `≤ ε / 2` in KL divergence everywhere on the support of `U`, `P`-a.e., and in
`P`-expectation. -/
theorem exists_softmaxClassifierNet_kl_approx {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N a_y),
      0 < N ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N a_y) R ∧
      (∀ u : α, (P.map U).real {u} ≠ 0 →
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
          (net.prob Real.sigmoid (φ u)) ≤ ε / 2) ∧
      (∀ᵐ ω ∂P,
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
          (net.prob Real.sigmoid (φ (U ω))) ≤ ε / 2) ∧
      (∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
        (net.prob Real.sigmoid (φ u)) ≤ ε / 2) := by
  obtain ⟨N, R, net, hN, hR, hbox, hpt, hae, hexp⟩ :=
    exists_softmaxClassifierNet_kl_approx_lt hU hY φ hφ hε
  refine ⟨N, R, net, hN, hR, hbox, fun u hu ↦ (hpt u hu).le, ?_, hexp.le⟩
  filter_upwards [hae] with ω hω
  exact hω.le

/-- Convenience corollary of `exists_softmaxClassifierNet_kl_approx` assuming `2 ≤ a_y`. -/
theorem exists_softmaxClassifierNet_kl_approx_of_two_le {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} (ha : 2 ≤ a_y)
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N a_y),
      0 < N ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N a_y) R ∧
      (∀ u : α, (P.map U).real {u} ≠ 0 →
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
          (net.prob Real.sigmoid (φ u)) ≤ ε / 2) ∧
      (∀ᵐ ω ∂P,
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
          (net.prob Real.sigmoid (φ (U ω))) ≤ ε / 2) ∧
      (∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
        (net.prob Real.sigmoid (φ u)) ≤ ε / 2) := by
  have : NeZero a_y := ⟨by omega⟩
  exact exists_softmaxClassifierNet_kl_approx hU hY φ hφ hε

/-- Packaging `exists_softmaxClassifierNet_kl_approx` as a depth-2 `NeuralNetwork.ANN` via
`probOfANN`. -/
theorem exists_probOfANN_kl_approx {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = a_y),
      Φ.length = 2 ∧
      (∀ u : α, (P.map U).real {u} ≠ 0 →
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
          (probOfANN Φ Real.sigmoid hin hout (φ u)) ≤ ε / 2) ∧
      (∀ᵐ ω ∂P,
        InformationTheory.discreteKLDiv
          (fun y ↦ (P.map fun ω' ↦ (Y ω', U ω')).real {(y, U ω)} / (P.map U).real {U ω})
          (probOfANN Φ Real.sigmoid hin hout (φ (U ω))) ≤ ε / 2) ∧
      (∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u})
        (probOfANN Φ Real.sigmoid hin hout (φ u)) ≤ ε / 2) := by
  obtain ⟨N, _, net, _, _, _, hpt, hae, hexp⟩ :=
    exists_softmaxClassifierNet_kl_approx hU hY φ hφ hε
  have hprob_eq : ∀ x, net.prob Real.sigmoid x =
      probOfANN net.toANN Real.sigmoid net.inDim_toANN net.outDim_toANN x := fun x ↦
    funext fun y ↦ net.prob_eq_probOfANN Real.sigmoid x y
  refine ⟨net.toANN, net.inDim_toANN, net.outDim_toANN, net.length_toANN, ?_, ?_, ?_⟩
  · simpa only [← hprob_eq] using hpt
  · simpa only [← hprob_eq] using hae
  · simpa only [← hprob_eq] using hexp

/-- **Classifier cross-entropy approximation of conditional entropy**: for any finite-alphabet
random variable `U` embedded injectively into `ℝ^d` via `φ`, any finite target `Y` with
`a_y ≠ 0`, and any `ε > 0`, there exists a `Real.sigmoid`-activated `SoftmaxClassifierNet`
with `0 < N` hidden units and parameters in a compact box `[-R, R]^k` satisfying
`H(Y | U) ≤ CE(G(Y | φ ∘ U))` and `|CE(G(Y | φ ∘ U)) - H(Y | U)| ≤ ε / 2`. -/
theorem exists_softmaxClassifierNet_ce_approx {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N a_y),
      0 < N ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N a_y) R ∧
      InformationTheory.condEntropyRVReal Y U P ≤
        classifierCE P (φ ∘ U) Y (net.prob Real.sigmoid) ∧
      |classifierCE P (φ ∘ U) Y (net.prob Real.sigmoid) -
        InformationTheory.condEntropyRVReal Y U P| ≤ ε / 2 := by
  obtain ⟨N, R, net, hN, hR, hbox, hpt, _, _⟩ :=
    exists_softmaxClassifierNet_kl_approx hU hY φ hφ hε
  refine ⟨N, R, net, hN, hR, hbox, ?_, ?_⟩
  · exact condEntropyRVReal_le_classifierCE hU hY φ
      (fun u y ↦ net.prob_pos Real.sigmoid (φ u) y)
      (fun u ↦ net.sum_prob_eq_one Real.sigmoid (φ u))
  · exact abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le hU hY φ
      (fun u y ↦ net.prob_pos Real.sigmoid (φ u) y)
      (fun u ↦ net.sum_prob_eq_one Real.sigmoid (φ u)) hpt

/-- Convenience corollary of `exists_softmaxClassifierNet_ce_approx` assuming `2 ≤ a_y`. -/
theorem exists_softmaxClassifierNet_ce_approx_of_two_le {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} (ha : 2 ≤ a_y)
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N a_y),
      0 < N ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N a_y) R ∧
      InformationTheory.condEntropyRVReal Y U P ≤
        classifierCE P (φ ∘ U) Y (net.prob Real.sigmoid) ∧
      |classifierCE P (φ ∘ U) Y (net.prob Real.sigmoid) -
        InformationTheory.condEntropyRVReal Y U P| ≤ ε / 2 := by
  have : NeZero a_y := ⟨by omega⟩
  exact exists_softmaxClassifierNet_ce_approx hU hY φ hφ hε

/-- Packaging `exists_softmaxClassifierNet_ce_approx` as a depth-2 `NeuralNetwork.ANN` via
`probOfANN`. -/
theorem exists_probOfANN_ce_approx {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y}
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ)
    (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = a_y),
      Φ.length = 2 ∧
      InformationTheory.condEntropyRVReal Y U P ≤
        classifierCE P (φ ∘ U) Y (probOfANN Φ Real.sigmoid hin hout) ∧
      |classifierCE P (φ ∘ U) Y (probOfANN Φ Real.sigmoid hin hout) -
        InformationTheory.condEntropyRVReal Y U P| ≤ ε / 2 := by
  obtain ⟨N, _, net, _, _, _, hle, habs⟩ := exists_softmaxClassifierNet_ce_approx hU hY φ hφ hε
  have hprob_eq : probOfANN net.toANN Real.sigmoid net.inDim_toANN net.outDim_toANN =
      net.prob Real.sigmoid :=
    funext fun x ↦ funext fun y ↦ (net.prob_eq_probOfANN Real.sigmoid x y).symm
  refine ⟨net.toANN, net.inDim_toANN, net.outDim_toANN, net.length_toANN, ?_, ?_⟩
  · simpa only [hprob_eq] using hle
  · simpa only [hprob_eq] using habs

end UniversalApproximation

section Witnesses

/-- Non-product joint probability mass function on `Fin 2 × (Fin 2 → Fin 2)` assigning mass
`3 / 16` when `u 0 = y` and `1 / 16` otherwise. -/
def witnessJointPMF : PMF (Fin 2 × (Fin 2 → Fin 2)) :=
  PMF.ofFintype (fun ω ↦ (((if ω.2 0 = ω.1 then (3 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16)) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    norm_cast
    rw [show (∑ ω : Fin 2 × (Fin 2 → Fin 2), if ω.2 0 = ω.1 then (3 : ℕ) else 1) = 16 by decide]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

lemma witnessJointPMF_def : witnessJointPMF =
    PMF.ofFintype (fun ω ↦ (((if ω.2 0 = ω.1 then (3 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16)) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      norm_cast
      rw [show (∑ ω : Fin 2 × (Fin 2 → Fin 2),
        if ω.2 0 = ω.1 then (3 : ℕ) else 1) = 16 by decide]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

@[simp] lemma witnessJointPMF_apply (ω : Fin 2 × (Fin 2 → Fin 2)) :
    witnessJointPMF ω = (((if ω.2 0 = ω.1 then (3 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16) := rfl

/-- Joint probability measure associated with `witnessJointPMF`. -/
def witnessJointMeasure : Measure (Fin 2 × (Fin 2 → Fin 2)) := witnessJointPMF.toMeasure

lemma witnessJointMeasure_def : witnessJointMeasure = witnessJointPMF.toMeasure := rfl

instance instIsProbabilityMeasureWitnessJointMeasure :
    IsProbabilityMeasure witnessJointMeasure :=
  PMF.toMeasure.isProbabilityMeasure witnessJointPMF

private lemma witnessJointMeasure_singleton (ω : Fin 2 × (Fin 2 → Fin 2)) :
    witnessJointMeasure {ω} = (((if ω.2 0 = ω.1 then (3 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16) := by
  rw [witnessJointMeasure_def,
    witnessJointPMF.toMeasure_apply_singleton ω (measurableSet_singleton ω), witnessJointPMF_apply]

private lemma witnessJointMeasure_map_snd_zero :
    witnessJointMeasure.map Prod.snd {fun _ : Fin 2 ↦ (0 : Fin 2)} = (4 : ℝ≥0∞) / 16 := by
  let u₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  rw [Measure.map_apply measurable_snd (measurableSet_singleton u₀)]
  have hpre : Prod.snd ⁻¹' ({u₀} : Set (Fin 2 → Fin 2)) =
      ({(0, u₀)} ∪ {(1, u₀)} : Set (Fin 2 × (Fin 2 → Fin 2))) := by
    ext ⟨y, u⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases y <;> simp
  rw [hpre, measure_union (by simp) (measurableSet_singleton _), witnessJointMeasure_singleton,
    witnessJointMeasure_singleton]
  rw [show (if u₀ 0 = (0 : Fin 2) then (3 : ℕ) else 1) = 3 by rfl,
    show (if u₀ 0 = (1 : Fin 2) then (3 : ℕ) else 1) = 1 by rfl,
    Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ← add_mul (3 : ℝ≥0∞) 1 (16 : ℝ≥0∞)⁻¹]
  norm_num

/-- `witnessJointMeasure` has strictly positive conditional entropy `H(Y | U) > 0` and dependent
marginals (`¬ IndepFun Prod.fst Prod.snd witnessJointMeasure`). -/
theorem condEntropyRVReal_witnessJointMeasure_pos :
    0 < InformationTheory.condEntropyRVReal Prod.fst Prod.snd witnessJointMeasure ∧
      ¬ IndepFun Prod.fst Prod.snd witnessJointMeasure := by
  let u₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  have hpos : 0 < InformationTheory.condEntropyRVReal Prod.fst Prod.snd witnessJointMeasure := by
    refine lt_of_le_of_ne (InformationTheory.condEntropyRVReal_nonneg _ _ _) (fun h0 ↦ ?_)
    have heq := (InformationTheory.condEntropyRVReal_eq_zero_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mp h0.symm u₀ (by
      rw [witnessJointMeasure_map_snd_zero]; norm_num)
    obtain ⟨y, hy⟩ := heq
    have hmap : witnessJointMeasure.map (fun ω : Fin 2 × (Fin 2 → Fin 2) ↦ (ω.1, ω.2)) =
        witnessJointMeasure := Measure.map_id
    rw [hmap, witnessJointMeasure_singleton, witnessJointMeasure_map_snd_zero] at hy
    have hyr := congrArg ENNReal.toReal hy
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hyr
    fin_cases y <;> simp [u₀] at hyr
    norm_num at hyr
  have hnot_indep : ¬ IndepFun Prod.fst Prod.snd witnessJointMeasure := by
    intro hind
    have hinter := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      {0} {u₀} (measurableSet_singleton 0) (measurableSet_singleton u₀)
    have hLHS : witnessJointMeasure (Prod.fst ⁻¹' {0} ∩ Prod.snd ⁻¹' {u₀}) = (3 : ℝ≥0∞) / 16 := by
      rw [show (Prod.fst ⁻¹' ({0} : Set (Fin 2)) ∩ Prod.snd ⁻¹' ({u₀} : Set (Fin 2 → Fin 2))) =
          ({(0, u₀)} : Set (Fin 2 × (Fin 2 → Fin 2))) by ext ⟨y, u⟩; simp [Prod.ext_iff]]
      rw [witnessJointMeasure_singleton]
      simp [u₀]
    have hSnd : witnessJointMeasure (Prod.snd ⁻¹' {u₀}) = (4 : ℝ≥0∞) / 16 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton u₀)]
      exact witnessJointMeasure_map_snd_zero
    have hFst : witnessJointMeasure (Prod.fst ⁻¹' {0}) = (8 : ℝ≥0∞) / 16 := by
      have hpre : Prod.fst ⁻¹' ({0} : Set (Fin 2)) =
          ((Finset.image (fun u : Fin 2 → Fin 2 ↦ (0, u)) Finset.univ :
            Finset (Fin 2 × (Fin 2 → Fin 2))) : Set (Fin 2 × (Fin 2 → Fin 2))) := by
        ext ⟨y, u⟩; simp [eq_comm]
      rw [hpre, ← sum_measure_singleton,
        Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      simp_rw [witnessJointMeasure_singleton, div_eq_mul_inv, ← Finset.sum_mul]
      norm_cast
    rw [hLHS, hFst, hSnd] at hinter
    have hinterr := congrArg ENNReal.toReal hinter
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hinterr
    norm_num at hinterr
  exact ⟨hpos, hnot_indep⟩

/-- **Concrete non-degenerate intended-domain witness** instantiating universal conditional
cross-entropy approximation on `α = Fin 2 → Fin 2`, `d = 2`, `a_y = 2`, and `φ = finVecToReal`,
with strictly positive conditional entropy and dependent joint distribution. -/
theorem exists_ce_approx_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Measure (Fin 2 × (Fin 2 → Fin 2))) (_ : IsProbabilityMeasure P),
      0 < InformationTheory.condEntropyRVReal Prod.fst Prod.snd P ∧
      ¬ IndepFun Prod.fst Prod.snd P ∧
      ∃ (N : ℕ) (R : ℝ) (net : SoftmaxClassifierNet 2 N 2),
        0 < N ∧ 0 ≤ R ∧
        net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim 2 N 2) R ∧
        InformationTheory.condEntropyRVReal Prod.fst Prod.snd P ≤
          classifierCE P (finVecToReal ∘ Prod.snd) Prod.fst (net.prob Real.sigmoid) ∧
        |classifierCE P (finVecToReal ∘ Prod.snd) Prod.fst (net.prob Real.sigmoid) -
          InformationTheory.condEntropyRVReal Prod.fst Prod.snd P| ≤ ε / 2 := by
  obtain ⟨hpos, hnot_indep⟩ := condEntropyRVReal_witnessJointMeasure_pos
  obtain ⟨N, R, net, hN, hR, hbox, hle, habs⟩ := exists_softmaxClassifierNet_ce_approx
    (P := witnessJointMeasure) (U := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable
    (finVecToReal (k := 2) (b := fun _ ↦ 2)) finVecToReal_injective hε
  exact ⟨witnessJointMeasure, instIsProbabilityMeasureWitnessJointMeasure, hpos, hnot_indep,
    N, R, net, hN, hR, hbox, hle, habs⟩

end Witnesses

end Papers.arxiv_2012_11197

end
