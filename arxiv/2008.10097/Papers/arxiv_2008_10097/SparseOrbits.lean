module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.OrbitEnumeration
public import Papers.arxiv_2008_10097.SparseConditioning

import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Sparse Erdős–Rényi Orbit Factorization and Generating-Function Reduction

This module formalizes Propositions `prop:con1` and `prop:con2`, equations `eq:short_orbit_subgraph`
and `eq:gf-pseudoforest`, and the corresponding appendix proofs (`sec:con1`, `sec:con2`) of
*Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097`):

1. **Long orbits (`prop:con1`)**:
   `∫ q, (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, X_O) ∂Q ≤ (1 + ρ ^ k) ^ (n ^ 2 / k)`.
2. **Incomplete orbits and generating-function reduction (`prop:con2`, `eq:short_orbit_subgraph`,
   `eq:gf-pseudoforest`)**:
   Exact incomplete-orbit inequality (`prop:con2`) both in fiberwise form and in standalone
   conditional-expectation form (`E_Q[∏_{O ∈ 𝒪_k \ J} X_O | 𝒥_k = J] ≤ 1`), yielding
   `E_Q[(∏ O, X_O) * 1_{H_k.HasPseudoforestDensity}] ≤
     (1 + ρ ^ k) ^ (n ^ 2 / k) * ∑ H ∈ ℋ_k, s ^ (2 |E(H)|)` and combining with `thm:jk`.

## Main declarations

- `er_prod_longOrbits_le`, `er_integral_prod_longOrbits_le`.
- `one_sub_div_pow_two_mul_ge`, `er_setIntegral_orbitFactor_incomplete_le`,
  `er_cond_integral_orbitFactor_incomplete_le_one`,
  `er_cond_integral_prod_incompleteOrbits_le_one`,
  `shortPseudoforestOrbitSets`, `mem_shortPseudoforestOrbitSets_iff`,
  `er_integral_prod_orbitFactor_pseudoforest_le_shortOrbit`,
  `er_integral_shortOrbit_pseudoforest_le_sum`,
  `er_integral_prod_orbitFactor_pseudoforest_le`.

## Source correspondence

Source file: `main.tex`:
- ,  (lines 4879–4884, 9874–9892):
  `er_prod_longOrbits_le`, `er_integral_prod_longOrbits_le`.
- , , ,
  ,  (lines 4888–4938, 9894–9946):
  `one_sub_div_pow_two_mul_ge`, `er_cond_integral_orbitFactor_incomplete_le_one`,
  `er_cond_integral_prod_incompleteOrbits_le_one`,
  `er_integral_prod_orbitFactor_pseudoforest_le_shortOrbit`,
  `er_integral_shortOrbit_pseudoforest_le_sum`,
  `er_integral_prod_orbitFactor_pseudoforest_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Long Orbits (`prop:con1`, `sec:con1`) -/

section LongOrbits

private lemma card_sdiff_shortEdgeOrbitFinset_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) :
    ∀ {k : ℕ}, 1 ≤ k →
      #(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) * k ≤ (Fintype.card V) ^ 2 := by
  intro k _
  have hsum_le : ∑ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (k + 1) ≤
      2 * Fintype.card (OffDiagSym2 V) := by
    calc ∑ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (k + 1)
        ≤ ∑ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, 2 * #O :=
          Finset.sum_le_sum fun O hO ↦
            lt_two_mul_card_of_notMem_shortEdgeOrbitFinset
              (Finset.mem_sdiff.mp hO).1 (Finset.mem_sdiff.mp hO).2
      _ ≤ ∑ O ∈ allEdgeOrbits σ, 2 * #O := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = 2 * ∑ O ∈ allEdgeOrbits σ, #O := (Finset.mul_sum _ _ _).symm
      _ = 2 * Fintype.card (OffDiagSym2 V) := by
          congr 1
          have hmaps : ∀ e ∈ (Finset.univ : Finset (OffDiagSym2 V)),
              edgeOrbit σ e ∈ allEdgeOrbits σ := fun e _ ↦ by
            rw [allEdgeOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
          change ∑ O ∈ allEdgeOrbits σ, #O = #(Finset.univ : Finset (OffDiagSym2 V))
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun O hO ↦ ?_
          rw [allEdgeOrbits_def] at hO
          obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
          have hfib : Finset.univ.filter (fun e ↦ edgeOrbit σ e = edgeOrbit σ e₀) =
              edgeOrbit σ e₀ := by
            ext e; simp [edgeOrbit_eq_iff_sameCycle, Equiv.Perm.sameCycle_comm]
          rw [hfib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_off : 2 * Fintype.card (OffDiagSym2 V) ≤ (Fintype.card V) ^ 2 := by
    rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]
    have hdiv : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) =
        Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    rw [hdiv, sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  rw [Finset.sum_const, smul_eq_mul] at hsum_le
  exact (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans (hsum_le.trans hcard_off)

/-- Pointwise product bound over long edge orbits: for `1 ≤ k`,
`∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ (2 * #O)) ≤
  (1 + ρ ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / k)`. -/
theorem er_prod_longOrbits_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ (2 * #O))) ≤
      (1 + ρ ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm : ∀ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
      (1 + ρ ^ (2 * #O)) ≤ 1 + ρ ^ k := fun O hO ↦ by
    have h2 : k ≤ 2 * #O :=
      (lt_two_mul_card_of_notMem_shortEdgeOrbitFinset
        (Finset.mem_sdiff.mp hO).1 (Finset.mem_sdiff.mp hO).2).le
    exact add_le_add_right (pow_le_pow_of_le_one hρ0 hρ1 h2) 1
  have hprod : (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ (2 * #O))) ≤
      (1 + ρ ^ k) ^ #(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) := by
    calc (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ (2 * #O)))
        ≤ ∏ _O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ k) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
      _ = (1 + ρ ^ k) ^ #(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) := Finset.prod_const _
  have h1 : 1 ≤ 1 + ρ ^ k := by linarith [pow_nonneg hρ0 k]
  have hexp : (#(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast card_sdiff_shortEdgeOrbitFinset_mul_le σ hk
  calc (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + ρ ^ (2 * #O)))
      ≤ (1 + ρ ^ k) ^ #(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) := hprod
    _ = (1 + ρ ^ k) ^ (#(allEdgeOrbits σ \ shortEdgeOrbitFinset σ k) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (1 + ρ ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1 hexp

/-- **Proposition `prop:con1` (Long orbits, `main.tex:4879-4884`, `sec:con1`)**:
for any `σ : Equiv.Perm V`, `1 ≤ k`, `0 < p`, and `p * s < 1`,
`∫ q, (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q)
    ∂(erNullMeasure V p s) ≤ (1 + erCorr p s ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / k)`. -/
theorem er_integral_prod_longOrbits_le {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (σ : Equiv.Perm V) {k : ℕ} (hk : 1 ≤ k) :
    ∫ q, (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
        orbitFactor (erEdgeLR p s) σ O q) ∂(erNullMeasure V p s) ≤
      (1 + erCorr p s ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) := by
  classical
  let μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
  have hind := iIndepFun_orbitFactor (V := V) μ₀ (measurable_of_finite (fun q : Bool × Bool ↦
    erEdgeLR p s q.1 q.2)) σ
  let S : Finset (allEdgeOrbits σ) :=
    Finset.univ.filter (fun O : allEdgeOrbits σ ↦ O.1 ∉ shortEdgeOrbitFinset σ k)
  have hprod_eq : (fun q ↦ ∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
      orbitFactor (erEdgeLR p s) σ O q) =
      fun q ↦ ∏ O ∈ S, orbitFactor (erEdgeLR p s) σ O.1 q := by
    ext q
    symm
    refine Finset.prod_bij (fun O _ ↦ O.1)
      (fun O hO ↦ Finset.mem_sdiff.mpr ⟨O.2, (Finset.mem_filter.mp hO).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun O hO ↦ ⟨⟨O, (Finset.mem_sdiff.mp hO).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hO).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∫ q, (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
      orbitFactor (erEdgeLR p s) σ O q) ∂(Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀) ≤ _
  rw [hprod_eq]
  have hind_sub := hind.precomp (g := fun O : S ↦ O.1) Subtype.coe_injective
  have hprod_S : ∀ q, (∏ O ∈ S, orbitFactor (erEdgeLR p s) σ O.1 q) =
      ∏ O : S, orbitFactor (erEdgeLR p s) σ O.1.1 q :=
    fun q ↦ (Finset.prod_coe_sort S _).symm
  simp_rw [hprod_S]
  rw [ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral hind_sub
    (fun _ ↦ (measurable_of_finite _).aestronglyMeasurable)]
  have hfactor : (∏ O : S, ∫ q, orbitFactor (erEdgeLR p s) σ O.1.1 q
      ∂((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀))) =
      ∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, (1 + erCorr p s ^ (2 * #O)) := by
    rw [Finset.prod_coe_sort S (fun O : allEdgeOrbits σ ↦
      ∫ q, orbitFactor (erEdgeLR p s) σ O.1 q ∂((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)))]
    have hbij : (∏ O ∈ S, ∫ q, orbitFactor (erEdgeLR p s) σ O.1 q
        ∂((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
          (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀))) =
        ∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
          (1 + erCorr p s ^ (2 * #O)) := by
      refine Finset.prod_bij (fun (O : allEdgeOrbits σ) _ ↦ O.1)
        (fun O hO ↦ Finset.mem_sdiff.mpr ⟨O.2, (Finset.mem_filter.mp hO).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun O hO ↦ ⟨⟨O, (Finset.mem_sdiff.mp hO).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hO).2⟩, rfl⟩)
        (fun O _ ↦ ?_)
      have hO : O.1 ∈ Finset.univ.image (edgeOrbit σ) := by
        rw [← allEdgeOrbits_def]; exact O.2
      obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp hO
      have hEq := er_integral_orbitFactor (V := V) hp hps σ e₀
      rw [he₀] at hEq
      exact hEq
    exact hbij
  rw [hfactor]
  exact er_prod_longOrbits_le σ hk (erCorr_nonneg p s) (erCorr_le_one p s)

end LongOrbits

/-! ### 2. Incomplete Orbits and Generating-Function Reduction
(`prop:con2`, `eq:gf-pseudoforest`) -/

section IncompleteOrbits

private lemma mem_allEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    edgeOrbit σ e ∈ allEdgeOrbits σ := by
  rw [allEdgeOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)

private lemma eq_of_mem_allEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {O : allEdgeOrbits σ}
    {e : OffDiagSym2 V} (he : e ∈ O.1) : edgeOrbit σ e = O.1 := by
  rcases O with ⟨O', hO⟩
  dsimp only at he ⊢
  have hO' : O' ∈ Finset.univ.image (edgeOrbit σ) := by rwa [← allEdgeOrbits_def]
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO'
  exact edgeOrbit_eq_iff_sameCycle.mpr (mem_edgeOrbit_iff.mp he).symm

/-- Algebraic inequality `eq:X_O_bound_1` (`main.tex:9939`): for `0 ≤ p ≤ 1/2`, `0 ≤ s ≤ 1/2`,
and `1 ≤ m`, `p ^ (2 * m) ≤ 1 - ((1 - p) / (1 - p * s)) ^ (2 * m)`. -/
theorem one_sub_div_pow_two_mul_ge {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hs1 : s ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    p ^ (2 * m) ≤ 1 - ((1 - p) / (1 - p * s)) ^ (2 * m) := by
  have hps_lt : p * s < 1 := by nlinarith
  have h1ps : 0 < 1 - p * s := sub_pos.mpr hps_lt
  have h1p : 0 < 1 - p := by linarith
  let r : ℝ := (1 - p) / (1 - p * s)
  have hr0 : 0 ≤ r := div_nonneg h1p.le h1ps.le
  have hr1 : r ≤ 1 := (div_le_one h1ps).mpr (by nlinarith)
  have hr_sq : r ^ 2 ≤ 1 - p ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos h1ps)]
    have hkey : (1 - p * s) ^ 2 * (1 - p ^ 2) - (1 - p) ^ 2 =
        p * (1 - p) * (2 - 2 * s - 2 * p * s + p * s ^ 2 + p ^ 2 * s ^ 2) := by ring
    have hpoly : 0 ≤ 2 - 2 * s - 2 * p * s + p * s ^ 2 + p ^ 2 * s ^ 2 := by
      have h1 : 2 - 2 * s - 2 * p * s = 2 * (1 - s * (1 + p)) := by ring
      have h2 : s * (1 + p) ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) := by nlinarith
      nlinarith [mul_nonneg hp0 (sq_nonneg s), mul_nonneg (sq_nonneg p) (sq_nonneg s)]
    have hprod : 0 ≤ p * (1 - p) * (2 - 2 * s - 2 * p * s + p * s ^ 2 + p ^ 2 * s ^ 2) :=
      mul_nonneg (mul_nonneg hp0 h1p.le) hpoly
    linarith
  have hp_sq_le : p ^ (2 * m) ≤ p ^ 2 := pow_le_pow_of_le_one hp0 (by linarith) (by omega)
  have hr_pow_le : r ^ (2 * m) ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by omega)
  linarith

private lemma erNullMeasure_real_completeOrbitEvent {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) (O : Finset (OffDiagSym2 V)) :
    (erNullMeasure V p s).real (erCompleteOrbitEvent π O) =
      ((p : ℝ) * (s : ℝ)) ^ (2 * #O) := by
  classical
  let μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
  have hbt : μ₀ {true} = ENNReal.ofReal ((p : ℝ) * (s : ℝ)) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    exact (ENNReal.ofReal_eq_coe_nnreal (mul_nonneg p.2.1 s.2.1)).symm
  have hbt_real : μ₀.real {true} = (p : ℝ) * (s : ℝ) := by
    rw [measureReal_def, hbt, ENNReal.toReal_ofReal (mul_nonneg p.2.1 s.2.1)]
  have hpre : erCompleteOrbitEvent π O =
      (Set.univ.pi (fun e : OffDiagSym2 V ↦ if e ∈ O then ({true} : Set Bool) else Set.univ)) ×ˢ
        (Set.univ.pi (fun e : OffDiagSym2 V ↦
          if (graphEdgePerm π)⁻¹ e ∈ O then ({true} : Set Bool) else Set.univ)) := by
    ext ⟨A, B⟩
    simp only [mem_erCompleteOrbitEvent_iff, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
      · split_ifs with he <;> [exact (h e he).1; exact trivial]
      · split_ifs with he
        · simpa using (h ((graphEdgePerm π)⁻¹ e) he).2
        · exact trivial
    · rintro ⟨hA, hB⟩ e he
      have hA' := hA e
      have hB' := hB (graphEdgePerm π e)
      simp only [he, ↓reduceIte, Set.mem_singleton_iff] at hA'
      have hinv : (graphEdgePerm π)⁻¹ (graphEdgePerm π e) = e :=
        Equiv.symm_apply_apply (graphEdgePerm π) e
      simp only [hinv, he, ↓reduceIte, Set.mem_singleton_iff] at hB'
      exact ⟨hA', hB'⟩
  rw [erNullMeasure_def, measureReal_def, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
  have h1 : (∏ e : OffDiagSym2 V,
      (μ₀ (if e ∈ O then ({true} : Set Bool) else Set.univ)).toReal) =
      ((p : ℝ) * (s : ℝ)) ^ #O := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : OffDiagSym2 V ↦ e ∈ O)
      (fun e ↦ (μ₀ (if e ∈ O then ({true} : Set Bool) else Set.univ)).toReal)
    have hf1 : (Finset.univ.filter fun e : OffDiagSym2 V ↦ e ∈ O) = O := by ext e; simp
    have hp1 : (∏ e ∈ O, (μ₀ (if e ∈ O then ({true} : Set Bool) else Set.univ)).toReal) =
        ((p : ℝ) * (s : ℝ)) ^ #O := by
      calc (∏ e ∈ O, (μ₀ (if e ∈ O then ({true} : Set Bool) else Set.univ)).toReal)
          = ∏ _e ∈ O, ((p : ℝ) * (s : ℝ)) := Finset.prod_congr rfl fun e he ↦ by
              simp only [he, ↓reduceIte]; rw [← measureReal_def, hbt_real]
        _ = ((p : ℝ) * (s : ℝ)) ^ #O := Finset.prod_const _
    have hp2 : (∏ e ∈ Finset.univ.filter (fun e : OffDiagSym2 V ↦ e ∉ O),
        (μ₀ (if e ∈ O then ({true} : Set Bool) else Set.univ)).toReal) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        simp only [(Finset.mem_filter.mp he).2, ↓reduceIte, measure_univ, ENNReal.toReal_one]
    rw [hf1, hp1, hp2, mul_one] at hsplit
    exact hsplit.symm
  have h2 : (∏ e : OffDiagSym2 V,
      (μ₀ (if (graphEdgePerm π)⁻¹ e ∈ O then ({true} : Set Bool) else Set.univ)).toReal) =
      ((p : ℝ) * (s : ℝ)) ^ #O := by
    rw [← Equiv.prod_comp (graphEdgePerm π) (fun e ↦
      (μ₀ (if (graphEdgePerm π)⁻¹ e ∈ O then ({true} : Set Bool) else Set.univ)).toReal)]
    simpa [Equiv.symm_apply_apply] using h1
  rw [h1, h2, two_mul, pow_add]

/-- Fiberwise incomplete-orbit inequality (`prop:con2`, `main.tex:9920-9945`):
for `0 < p ≤ 1/2`, `0 ≤ s ≤ 1/2`, and any `O ∈ allEdgeOrbits σ`,
`∫ q in (erCompleteOrbitEvent 1 O)ᶜ, orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s) ≤
  (erNullMeasure V p s).real (erCompleteOrbitEvent 1 O)ᶜ`. -/
theorem er_setIntegral_orbitFactor_incomplete_le {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hs1 : (s : ℝ) ≤ 1 / 2) {σ : Equiv.Perm V} {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) :
    ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ,
        orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s) ≤
      (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ := by
  have hps_lt : (p : ℝ) * (s : ℝ) < 1 := by nlinarith [s.2.1]
  have hmE : MeasurableSet (erCompleteOrbitEvent (1 : Equiv.Perm V) O) :=
    MeasurableSet.of_discrete
  have hsplit := integral_add_compl hmE (Integrable.of_finite
    (μ := erNullMeasure V p s) (f := orbitFactor (erEdgeLR p s) σ O))
  obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO)
  have htot : ∫ q, orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s) =
      1 + erCorr p s ^ (2 * #O) := by
    rw [← he₀]; exact er_integral_orbitFactor hp0 hps_lt σ e₀
  have hE_eq : ∀ q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O,
      orbitFactor (erEdgeLR p s) σ O q = ((p : ℝ)⁻¹) ^ (2 * #O) := by
    intro q hq
    rw [mem_erCompleteOrbitEvent_iff] at hq
    rw [orbitFactor_def]
    calc ∏ e ∈ O, edgePairFactor (erEdgeLR p s) σ q e
        = ∏ _e ∈ O, ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) := Finset.prod_congr rfl fun e he ↦ by
            have h1 := hq e he
            have h2 := hq (graphEdgePerm σ e) (graphEdgePerm_mem_of_mem_edgeOrbit hO he)
            rw [graphEdgePerm_one, Equiv.Perm.one_apply] at h1 h2
            rw [edgePairFactor_def, h1.1, h1.2, h2.2]
            simp [erEdgeLR_def]
      _ = ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) ^ #O := Finset.prod_const _
      _ = ((p : ℝ)⁻¹) ^ (2 * #O) := by rw [← sq, ← pow_mul]
  have hon : ∫ q in erCompleteOrbitEvent (1 : Equiv.Perm V) O,
      orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s) = (s : ℝ) ^ (2 * #O) := by
    rw [setIntegral_congr_fun hmE hE_eq, setIntegral_const, smul_eq_mul,
      erNullMeasure_real_completeOrbitEvent, mul_pow, inv_pow]
    field_simp [hp0.ne']
  have hcompl_real : (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ =
      1 - ((p : ℝ) * (s : ℝ)) ^ (2 * #O) := by
    rw [probReal_compl_eq_one_sub hmE, erNullMeasure_real_completeOrbitEvent]
  have hO_pos : 1 ≤ #O := by
    rw [← he₀, card_edgeOrbit]; exact (graphEdgePerm σ).cycleLength_pos e₀
  have h1ps : 0 < 1 - (p : ℝ) * (s : ℝ) := sub_pos.mpr hps_lt
  have hρ_eq : erCorr p s ^ (2 * #O) =
      (s : ℝ) ^ (2 * #O) * ((1 - (p : ℝ)) / (1 - (p : ℝ) * (s : ℝ))) ^ (2 * #O) := by
    rw [erCorr_def, show (s : ℝ) * (1 - (p : ℝ)) / (1 - (p : ℝ) * (s : ℝ)) =
      (s : ℝ) * ((1 - (p : ℝ)) / (1 - (p : ℝ) * (s : ℝ))) by ring, mul_pow]
  have halg := one_sub_div_pow_two_mul_ge hp0.le hp1 hs1 hO_pos
  have hmul := mul_le_mul_of_nonneg_left halg (pow_nonneg s.2.1 (2 * #O))
  rw [mul_one_sub, ← mul_pow, mul_comm (s : ℝ) (p : ℝ), ← hρ_eq] at hmul
  linarith

/-- Conditional-expectation form of `prop:con2` for a single orbit (`main.tex:9920`):
`∫ q, orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s)[|(erCompleteOrbitEvent 1 O)ᶜ] ≤ 1`. -/
theorem er_cond_integral_orbitFactor_incomplete_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hs1 : (s : ℝ) ≤ 1 / 2) {σ : Equiv.Perm V} {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) :
    ∫ q, orbitFactor (erEdgeLR p s) σ O q
        ∂((erNullMeasure V p s)[|(erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ]) ≤ 1 := by
  let Q := erNullMeasure V p s
  let E := (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ
  have hE_real : Q.real E = 1 - ((p : ℝ) * (s : ℝ)) ^ (2 * #O) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, erNullMeasure_real_completeOrbitEvent]
  obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO)
  have hO_pos : 1 ≤ #O := by rw [← he₀, card_edgeOrbit]; exact (graphEdgePerm σ).cycleLength_pos e₀
  have hps_lt : (p : ℝ) * (s : ℝ) < 1 := by nlinarith [s.2.1]
  have hps_pow_lt : ((p : ℝ) * (s : ℝ)) ^ (2 * #O) < 1 :=
    pow_lt_one₀ (mul_nonneg hp0.le s.2.1) hps_lt (by omega)
  have hQ_pos : 0 < Q.real E := by rw [hE_real]; linarith
  have hcond_eq : ∫ q, orbitFactor (erEdgeLR p s) σ O q ∂(Q[|E]) =
      (Q.real E)⁻¹ * ∫ q in E, orbitFactor (erEdgeLR p s) σ O q ∂Q := by
    change ∫ q, orbitFactor (erEdgeLR p s) σ O q ∂((Q E)⁻¹ • Q.restrict E) = _
    rw [integral_smul_measure, smul_eq_mul]
    congr 1
    rw [measureReal_def, ENNReal.toReal_inv]
  rw [hcond_eq, inv_mul_le_one₀ hQ_pos]
  exact er_setIntegral_orbitFactor_incomplete_le hp0 hp1 hs1 hO

private def erOrbitBlockEquiv {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    (OffDiagSym2 V → Bool × Bool) ≃ᵐ (∀ O : allEdgeOrbits σ, O.1 → Bool × Bool) where
  toFun f O e := f e.1
  invFun g e := g ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ ⟨e, self_mem_edgeOrbit σ e⟩
  left_inv _ := rfl
  right_inv g := by
    funext O ⟨e, he⟩
    have heq : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
      Subtype.ext (eq_of_mem_allEdgeOrbits he)
    cases heq; rfl
  measurable_toFun := Measurable.of_eval fun _ ↦
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  measurable_invFun := Measurable.of_eval fun e ↦
    (measurable_pi_apply (a := (⟨e, self_mem_edgeOrbit σ e⟩ : edgeOrbit σ e))).comp
      (measurable_pi_apply (a := (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ)))

private lemma measurePreserving_erOrbitBlockEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν] (σ : Equiv.Perm V) :
    MeasurePreserving (erOrbitBlockEquiv σ)
      (Measure.pi fun _ : OffDiagSym2 V ↦ ν)
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ ν) := by
  refine ⟨(erOrbitBlockEquiv σ).measurable, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun O : allEdgeOrbits σ ↦
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : O.1 ↦ {s : Set (Bool × Bool) | MeasurableSet s}))
    (fun _ ↦ generateFrom_pi)
    (fun _ ↦ isPiSystem_pi)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ ν.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht_meas ht_eq using hs
  have hm_s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi fun O ↦ by
    rw [← ht_eq O]; exact MeasurableSet.univ_pi fun e ↦ ht_meas O e (Set.mem_univ _)
  rw [Measure.map_apply (erOrbitBlockEquiv σ).measurable hm_s]
  have hpre : erOrbitBlockEquiv σ ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun e : OffDiagSym2 V ↦
        t ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ ⟨e, self_mem_edgeOrbit σ e⟩) := by
    ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hf e ↦ ?_, fun hf O ↦ ?_⟩
    · have hO := hf ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩
      rw [← ht_eq] at hO; exact hO ⟨e, self_mem_edgeOrbit σ e⟩ trivial
    · rw [← ht_eq]; intro ⟨e, he⟩ _
      have hsub : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
        Subtype.ext (eq_of_mem_allEdgeOrbits he)
      have hfe := hf e; cases hsub; exact hfe
  rw [hpre, Measure.pi_pi]
  have hmaps : ∀ e ∈ (Finset.univ : Finset (OffDiagSym2 V)),
      (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) ∈
        (Finset.univ : Finset (allEdgeOrbits σ)) := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun O _ ↦ ?_
  rw [← ht_eq O, Measure.pi_pi]
  refine Finset.prod_bij (fun e he ↦ ⟨e, ?_⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Subtype.ext (eq_of_mem_allEdgeOrbits he)⟩, rfl⟩)
    (fun e he ↦ ?_)
  · have hEq : edgeOrbit σ e = O.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
    rw [← hEq]; exact self_mem_edgeOrbit σ e
  · have hsub : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
      (Finset.mem_filter.mp he).2
    cases hsub; rfl

private lemma er_orbitBlock_eq_prod_measure {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) :
    let μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
    let Q := erNullMeasure V p s
    let b : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) →
        (∀ O : allEdgeOrbits σ, O.1 → Bool × Bool) := fun q _O e ↦ (q.1 e.1, q.2 e.1)
    MeasurePreserving b Q
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀) := by
  intro μ₀ Q b
  have hmp1 := (measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
    (fun _ ↦ μ₀) (fun _ ↦ μ₀)).symm
  exact (measurePreserving_erOrbitBlockEquiv (μ₀.prod μ₀) σ).comp hmp1

private lemma iIndepFun_orbitBlock_pair {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) :
    iIndepFun (fun (O : allEdgeOrbits σ)
        (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) (e : O.1) ↦ (q.1 e.1, q.2 e.1))
      (erNullMeasure V p s) := by
  let μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
  let b : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) →
      (∀ O : allEdgeOrbits σ, O.1 → Bool × Bool) := fun q O e ↦ (q.1 e.1, q.2 e.1)
  have hmp := er_orbitBlock_eq_prod_measure p s σ
  have hind_pi : iIndepFun (fun (O : allEdgeOrbits σ)
      (g : ∀ O' : allEdgeOrbits σ, O'.1 → Bool × Bool) ↦ g O)
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas_g : ∀ O ∈ S, MeasurableSet
      ((fun g : ∀ O' : allEdgeOrbits σ, O'.1 → Bool × Bool ↦ g O) ⁻¹' sets O) := fun O hO ↦
    (measurable_pi_apply O) (hsets O hO)
  have hinter : (⋂ O ∈ S, (fun q ↦ (fun e : O.1 ↦ (q.1 e.1, q.2 e.1))) ⁻¹' sets O) =
      b ⁻¹' (⋂ O ∈ S, (fun g : ∀ O' : allEdgeOrbits σ, O'.1 → Bool × Bool ↦ g O) ⁻¹' sets O) := by
    ext q; simp [b]
  have hm_inter : MeasurableSet
      (⋂ O ∈ S, (fun g : ∀ O' : allEdgeOrbits σ, O'.1 → Bool × Bool ↦ g O) ⁻¹' sets O) :=
    Finset.measurableSet_biInter S hmeas_g
  rw [hinter, hmp.measure_preimage hm_inter.nullMeasurableSet,
    hind_pi.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun O hO ↦ ?_
  exact (hmp.measure_preimage (hmeas_g O hO).nullMeasurableSet).symm

/-- Unified block-independence factorization on `{erShortCompleteOrbitsId σ k q = J}`:
for any block-local per-orbit observable `f O`, integrating `∏ O ∈ 𝒪_k, f O q` over `{𝒥_k = J}`
factors over `O ∈ J` (intersected with `complete O`) and `O ∈ 𝒪_k \ J` (intersected with
`¬ complete O`). -/
private lemma er_setIntegral_on_AJ {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    (J : Finset (Finset (OffDiagSym2 V))) (hJ : J ⊆ shortEdgeOrbitFinset σ k)
    (f : Finset (OffDiagSym2 V) → ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ)
    (hf_loc : ∀ O : allEdgeOrbits σ, ∃ φ : (O.1 → Bool × Bool) → ℝ,
      f O.1 = fun q ↦ φ (fun e : O.1 ↦ (q.1 e.1, q.2 e.1))) :
    let Q := erNullMeasure V p s
    let A_J : Set ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
      {q | erShortCompleteOrbitsId σ k q = J}
    (∫ q in A_J, (∏ O ∈ shortEdgeOrbitFinset σ k, f O q) ∂Q) =
      (∏ O ∈ J, ∫ q in erCompleteOrbitEvent (1 : Equiv.Perm V) O, f O q ∂Q) *
      (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ, f O q ∂Q) := by
  classical
  intro Q A_J
  let b : allEdgeOrbits σ → ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun O q ↦
    f O.1 q *
      (if O.1 ∈ J then (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1).indicator 1 q
       else (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1)ᶜ.indicator 1 q)
  have hcomp_b : ∀ O : allEdgeOrbits σ, ∃ φ : (O.1 → Bool × Bool) → ℝ,
      b O = fun q ↦ φ (fun e : O.1 ↦ (q.1 e.1, q.2 e.1)) := by
    intro O
    obtain ⟨φ₀, hφ₀⟩ := hf_loc O
    let φ : (O.1 → Bool × Bool) → ℝ := fun w ↦
      φ₀ w * (if O.1 ∈ J then (if ∀ e : O.1, (w e).1 = true ∧ (w e).2 = true then 1 else 0)
        else if ∀ e : O.1, (w e).1 = true ∧ (w e).2 = true then 0 else 1)
    refine ⟨φ, funext fun q ↦ ?_⟩
    have hmem : (∀ e : O.1, q.1 e.1 = true ∧ q.2 e.1 = true) ↔
        q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1 := by
      rw [mem_erCompleteOrbitEvent_iff, graphEdgePerm_one]
      exact ⟨fun h e he ↦ by simpa using h ⟨e, he⟩, fun h e ↦ by simpa using h e.1 e.2⟩
    dsimp only [b, φ]
    rw [hφ₀]
    congr 1
    by_cases hOJ : O.1 ∈ J
    · simp only [hOJ, ↓reduceIte]
      by_cases hq : q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1
      · rw [Set.indicator_of_mem hq, Pi.one_apply, ite_eq_left (hmem.mpr hq)]
      · rw [Set.indicator_of_notMem hq, ite_eq_right (mt hmem.mp hq)]
    · simp only [hOJ, ↓reduceIte]
      by_cases hq : q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hq), ite_eq_left (hmem.mpr hq)]
      · rw [Set.indicator_of_mem (Set.mem_compl hq), Pi.one_apply, ite_eq_right (mt hmem.mp hq)]
  have hind : iIndepFun b Q := by
    have hind0 := iIndepFun_orbitBlock_pair p s σ
    let g : (O : allEdgeOrbits σ) → (O.1 → Bool × Bool) → ℝ := fun O ↦ (hcomp_b O).choose
    have hEq : b = fun O ↦ g O ∘ fun q (e : O.1) ↦ (q.1 e.1, q.2 e.1) :=
      funext fun O ↦ (hcomp_b O).choose_spec
    rw [hEq]
    exact hind0.comp g (fun _ ↦ measurable_of_finite _)
  let S : Finset (allEdgeOrbits σ) :=
    Finset.univ.filter (fun O : allEdgeOrbits σ ↦ O.1 ∈ shortEdgeOrbitFinset σ k)
  have hA_J_mem : ∀ q, q ∈ A_J ↔ ∀ O ∈ S,
      (O.1 ∈ J → q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1) ∧
      (O.1 ∉ J → q ∈ (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1)ᶜ) := by
    intro q
    simp only [A_J, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hq O hO
      subst hq
      rw [erShortCompleteOrbitsId_def, mem_erShortCompleteOrbits_iff]
      exact ⟨fun hmem ↦ hmem.2, fun hnot hcomp ↦ hnot ⟨hO, hcomp⟩⟩
    · intro hq
      ext O
      rw [erShortCompleteOrbitsId_def, mem_erShortCompleteOrbits_iff]
      constructor
      · rintro ⟨hO, hcomp⟩
        by_contra hnot
        exact (hq ⟨O, (mem_shortEdgeOrbitFinset_iff.mp hO).1⟩ hO).2 hnot hcomp
      · intro hOJ
        have hO : O ∈ shortEdgeOrbitFinset σ k := hJ hOJ
        exact ⟨hO, (hq ⟨O, (mem_shortEdgeOrbitFinset_iff.mp hO).1⟩ hO).1 hOJ⟩
  have hleft_eq :
      (∫ q in A_J, (∏ O ∈ shortEdgeOrbitFinset σ k, f O q) ∂Q) = ∫ q, ∏ O ∈ S, b O q ∂Q := by
    have hind_fun : A_J.indicator (fun q ↦ ∏ O ∈ shortEdgeOrbitFinset σ k, f O q) =
        fun q ↦ ∏ O ∈ S, b O q := by
      ext q
      have hprod_S : (∏ O ∈ shortEdgeOrbitFinset σ k, f O q) = ∏ O ∈ S, f O.1 q := by
        symm
        refine Finset.prod_bij (fun O _ ↦ O.1) (fun O hO ↦ (Finset.mem_filter.mp hO).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun O hO ↦ ⟨⟨O, (mem_shortEdgeOrbitFinset_iff.mp hO).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      by_cases hq : q ∈ A_J
      · rw [Set.indicator_of_mem hq, hprod_S]
        refine Finset.prod_congr rfl fun O hO ↦ ?_
        have hqO := (hA_J_mem q).mp hq O hO
        dsimp only [b]
        by_cases hOJ : O.1 ∈ J
        · simp only [hOJ, ↓reduceIte, Set.indicator_of_mem (hqO.1 hOJ), Pi.one_apply, mul_one]
        · simp only [hOJ, ↓reduceIte, Set.indicator_of_mem (hqO.2 hOJ), Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hq]
        have hbad_ex : ∃ O ∈ S, ¬ ((O.1 ∈ J → q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1) ∧
            (O.1 ∉ J → q ∈ (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1)ᶜ)) := by
          by_contra hall
          exact hq ((hA_J_mem q).mpr (fun O hO ↦ by
            by_contra hbad
            exact hall ⟨O, hO, hbad⟩))
        obtain ⟨O, hO, hbad⟩ := hbad_ex
        symm
        refine Finset.prod_eq_zero hO ?_
        dsimp only [b]
        by_cases hOJ : O.1 ∈ J
        · have hnot : q ∉ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1 := fun hm ↦
            hbad ⟨fun _ ↦ hm, fun hne ↦ absurd hOJ hne⟩
          simp only [hOJ, ↓reduceIte, Set.indicator_of_notMem hnot, mul_zero]
        · have hnot : q ∉ (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1)ᶜ := fun hm ↦
            hbad ⟨fun hmJ ↦ absurd hmJ hOJ, fun _ ↦ hm⟩
          simp only [hOJ, ↓reduceIte, Set.indicator_of_notMem hnot, mul_zero]
    rw [← integral_indicator MeasurableSet.of_discrete, hind_fun]
  rw [hleft_eq]
  have hind_sub : iIndepFun (fun O : S ↦ b O.1) Q :=
    hind.precomp (g := fun O : S ↦ O.1) Subtype.coe_injective
  have hprod_sort : (fun q ↦ ∏ O ∈ S, b O q) = fun q ↦ ∏ O : S, b O.1 q :=
    funext fun q ↦ (Finset.prod_coe_sort S _).symm
  rw [hprod_sort, ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral hind_sub
    (fun _ ↦ (measurable_of_finite _).aestronglyMeasurable),
    Finset.prod_coe_sort S (fun O : allEdgeOrbits σ ↦ ∫ q, b O q ∂Q)]
  let S₁ : Finset (allEdgeOrbits σ) := S.filter (fun O ↦ O.1 ∈ J)
  let S₂ : Finset (allEdgeOrbits σ) := S.filter (fun O ↦ O.1 ∉ J)
  have hS_part : ∏ O ∈ S, ∫ q, b O q ∂Q =
      (∏ O ∈ S₁, ∫ q, b O q ∂Q) * (∏ O ∈ S₂, ∫ q, b O q ∂Q) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun O ↦ O.1 ∈ J) (fun O ↦ ∫ q, b O q ∂Q)).symm
  rw [hS_part]
  congr 1
  · refine Finset.prod_bij (fun O _ ↦ O.1) (fun O hO ↦ (Finset.mem_filter.mp hO).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun O hO ↦ ⟨⟨O, (mem_shortEdgeOrbitFinset_iff.mp (hJ hO)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ hO⟩, hO⟩, rfl⟩)
      fun O hO ↦ ?_
    have hOJ : O.1 ∈ J := (Finset.mem_filter.mp hO).2
    have hind_O : b O = (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1).indicator (f O.1) := by
      ext q; dsimp only [b]; simp only [hOJ, ↓reduceIte]
      by_cases hq : q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1 <;> simp [hq]
    rw [hind_O, integral_indicator MeasurableSet.of_discrete]
  · refine Finset.prod_bij (fun O _ ↦ O.1)
      (fun O hO ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hO).1).2, (Finset.mem_filter.mp hO).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun O hO ↦ ⟨⟨O, (mem_shortEdgeOrbitFinset_iff.mp (Finset.mem_sdiff.mp hO).1).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hO).1⟩, (Finset.mem_sdiff.mp hO).2⟩, rfl⟩)
      fun O hO ↦ ?_
    have hOJ : O.1 ∉ J := (Finset.mem_filter.mp hO).2
    have hind_O : b O = (erCompleteOrbitEvent (1 : Equiv.Perm V) O.1)ᶜ.indicator (f O.1) := by
      ext q; dsimp only [b]; simp only [hOJ, ↓reduceIte]
      by_cases hq : q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O.1 <;> simp [hq]
    rw [hind_O, integral_indicator MeasurableSet.of_discrete]

private lemma orbitFactor_local {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (O : allEdgeOrbits σ) :
    ∃ φ : (O.1 → Bool × Bool) → ℝ,
      orbitFactor (erEdgeLR p s) σ O.1 = fun q ↦ φ (fun e : O.1 ↦ (q.1 e.1, q.2 e.1)) := by
  let φ : (O.1 → Bool × Bool) → ℝ := fun w ↦
    ∏ e : O.1, erEdgeLR p s (w e).1
        (w ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.2 e.2⟩).2 *
      erEdgeLR p s (w e).1 (w e).2
  refine ⟨φ, funext fun q ↦ ?_⟩
  rw [orbitFactor_def, ← Finset.prod_attach O.1]
  rfl

private lemma erNullMeasure_real_AJ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    {J : Finset (Finset (OffDiagSym2 V))} (hJ : J ⊆ shortEdgeOrbitFinset σ k) :
    (erNullMeasure V p s).real {q | erShortCompleteOrbitsId σ k q = J} =
      (∏ O ∈ J, (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)) *
      (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ) := by
  have h1 := er_setIntegral_on_AJ p s σ k J hJ (fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ ⟨fun _ ↦ 1, rfl⟩)
  simpa only [Finset.prod_const_one, setIntegral_const, smul_eq_mul, mul_one] using h1

/-- **Proposition `prop:con2` (Incomplete orbits, `main.tex:4888-4894`, `sec:con2`)**:
conditional on `𝒥_k = J` (with `J ⊆ shortEdgeOrbitFinset σ k`),
`∫ q, (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q)
    ∂(erNullMeasure V p s)[|{q | erShortCompleteOrbitsId σ k q = J}] ≤ 1`. -/
theorem er_cond_integral_prod_incompleteOrbits_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hs1 : (s : ℝ) ≤ 1 / 2) (σ : Equiv.Perm V) (k : ℕ)
    {J : Finset (Finset (OffDiagSym2 V))} (hJ : J ⊆ shortEdgeOrbitFinset σ k) :
    let Q := erNullMeasure V p s
    let A_J : Set ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
      {q | erShortCompleteOrbitsId σ k q = J}
    ∫ q, (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q)
        ∂(Q[|A_J]) ≤ 1 := by
  classical
  intro Q A_J
  by_cases hAJ0 : Q A_J = 0
  · have hcond0 : Q[|A_J] = 0 := by
      have hres : Q.restrict A_J = 0 := Measure.restrict_eq_zero.mpr hAJ0
      change (Q A_J)⁻¹ • Q.restrict A_J = 0
      rw [hres, smul_zero]
    rw [hcond0, integral_zero_measure]
    exact zero_le_one
  have hQ_pos : 0 < Q.real A_J := ENNReal.toReal_pos hAJ0 (measure_ne_top Q _)
  have hcond_eq : ∫ q, (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q)
        ∂(Q[|A_J]) =
      (Q.real A_J)⁻¹ * ∫ q in A_J,
        (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q) ∂Q := by
    change ∫ q, (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q)
        ∂((Q A_J)⁻¹ • Q.restrict A_J) = _
    rw [integral_smul_measure, smul_eq_mul]
    congr 1
    rw [measureReal_def, ENNReal.toReal_inv]
  rw [hcond_eq, inv_mul_le_one₀ hQ_pos]
  let f : Finset (OffDiagSym2 V) → ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ :=
    fun O q ↦ if O ∈ J then (1 : ℝ) else orbitFactor (erEdgeLR p s) σ O q
  have hnum_eq :
      (∫ q in A_J, (∏ O ∈ shortEdgeOrbitFinset σ k \ J, orbitFactor (erEdgeLR p s) σ O q) ∂Q) =
      ∫ q in A_J, (∏ O ∈ shortEdgeOrbitFinset σ k, f O q) ∂Q := by
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun q _ ↦ ?_
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not (shortEdgeOrbitFinset σ k) (fun O ↦ O ∈ J)]
    have h1 : ∏ O ∈ (shortEdgeOrbitFinset σ k).filter (fun O ↦ O ∈ J), f O q = 1 :=
      Finset.prod_eq_one fun O hO ↦ by
        dsimp only [f]; simp only [(Finset.mem_filter.mp hO).2, ↓reduceIte]
    have h2 : (shortEdgeOrbitFinset σ k).filter (fun O ↦ O ∉ J) =
        shortEdgeOrbitFinset σ k \ J := by
      ext O; simp [Finset.mem_sdiff]
    rw [h1, one_mul, h2]
    refine Finset.prod_congr rfl fun O hO ↦ ?_
    dsimp only [f]; simp only [(Finset.mem_sdiff.mp hO).2, ↓reduceIte]
  have hf_loc : ∀ O : allEdgeOrbits σ, ∃ φ : (O.1 → Bool × Bool) → ℝ,
      f O.1 = fun q ↦ φ (fun e : O.1 ↦ (q.1 e.1, q.2 e.1)) := by
    intro O
    by_cases hOJ : O.1 ∈ J
    · refine ⟨fun _ ↦ 1, funext fun _ ↦ ?_⟩
      dsimp only [f]; simp only [hOJ, ↓reduceIte]
    · obtain ⟨φ, hφ⟩ := orbitFactor_local p s σ O
      refine ⟨φ, funext fun q ↦ ?_⟩
      dsimp only [f]; simp only [hOJ, ↓reduceIte]; rw [hφ]
  have hfac := er_setIntegral_on_AJ p s σ k J hJ f hf_loc
  have hfac1 : (∏ O ∈ J, ∫ q in erCompleteOrbitEvent (1 : Equiv.Perm V) O, f O q ∂Q) =
      ∏ O ∈ J, Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O) := by
    refine Finset.prod_congr rfl fun O hO ↦ ?_
    have hconst : ∀ q, f O q = 1 := fun _ ↦ by dsimp only [f]; simp only [hO, ↓reduceIte]
    simp_rw [hconst, setIntegral_const, smul_eq_mul, mul_one]
  have hfac2 : (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ, f O q ∂Q) =
      ∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ,
          orbitFactor (erEdgeLR p s) σ O q ∂Q := by
    refine Finset.prod_congr rfl fun O hO ↦ ?_
    have hof : ∀ q, f O q = orbitFactor (erEdgeLR p s) σ O q := fun _ ↦ by
      dsimp only [f]; simp only [(Finset.mem_sdiff.mp hO).2, ↓reduceIte]
    simp_rw [hof]
  rw [hnum_eq, hfac, hfac1, hfac2, erNullMeasure_real_AJ_eq p s σ k hJ]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
  refine Finset.prod_le_prod₀
    (fun _ _ ↦ setIntegral_nonneg MeasurableSet.of_discrete fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ mul_nonneg (erEdgeLR_nonneg _ _ _ _) (erEdgeLR_nonneg _ _ _ _))
    fun O hO ↦ ?_
  have hO_all : O ∈ allEdgeOrbits σ :=
    (mem_shortEdgeOrbitFinset_iff.mp (Finset.mem_sdiff.mp hO).1).1
  exact er_setIntegral_orbitFactor_incomplete_le hp0 hp1 hs1 hO_all

/-- Finite collection of short-orbit subsets `J ⊆ shortEdgeOrbitFinset σ k` whose union graph
`orbitUnionGraph J` is a pseudoforest. -/
noncomputable def shortPseudoforestOrbitSets {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) : Finset (Finset (Finset (OffDiagSym2 V))) := by
  classical
  exact (shortEdgeOrbitFinset σ k).powerset.filter fun J ↦
    (orbitUnionGraph J).HasPseudoforestDensity

@[simp, grind =]
theorem mem_shortPseudoforestOrbitSets_iff {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {k : ℕ} {J : Finset (Finset (OffDiagSym2 V))} :
    J ∈ shortPseudoforestOrbitSets σ k ↔
      J ⊆ shortEdgeOrbitFinset σ k ∧ (orbitUnionGraph J).HasPseudoforestDensity := by
  classical
  simp [shortPseudoforestOrbitSets]

private noncomputable def erLongOrbitsProd {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) : ℝ :=
  ∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q

private noncomputable def erShortOrbitProdPF {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) : ℝ :=
  (∏ O ∈ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q) *
    {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator (fun _ ↦ (1 : ℝ)) q

section LocalOrbitSubFinsets

private noncomputable def erLongOrbitSubFinset {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) : Finset (allEdgeOrbits σ) := by
  classical
  exact Finset.univ.filter fun O : allEdgeOrbits σ ↦ O.1 ∉ shortEdgeOrbitFinset σ k

private noncomputable def erShortOrbitSubFinset {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) : Finset (allEdgeOrbits σ) := by
  classical
  exact Finset.univ.filter fun O : allEdgeOrbits σ ↦ O.1 ∈ shortEdgeOrbitFinset σ k

private lemma disjoint_erLongOrbitSubFinset_erShortOrbitSubFinset
    {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) (k : ℕ) :
    Disjoint (erLongOrbitSubFinset σ k) (erShortOrbitSubFinset σ k) := by
  classical
  simp only [erLongOrbitSubFinset, erShortOrbitSubFinset]
  exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2

private noncomputable def erLongOrbitsLocalFn {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    (w : ∀ O : erLongOrbitSubFinset σ k, O.1.1 → Bool × Bool) : ℝ :=
  ∏ O, ∏ e : O.1.1, erEdgeLR p s (w O e).1
      (w O ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩).2 *
    erEdgeLR p s (w O e).1 (w O e).2

private noncomputable def erShortOrbitLocalFn {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ)
    (w : ∀ O : erShortOrbitSubFinset σ k, O.1.1 → Bool × Bool) : ℝ := by
  classical
  let J := Finset.image (fun O : erShortOrbitSubFinset σ k ↦ O.1.1)
    (Finset.univ.filter fun O ↦ ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true)
  exact (∏ O, ∏ e : O.1.1, erEdgeLR p s (w O e).1
      (w O ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩).2 *
      erEdgeLR p s (w O e).1 (w O e).2) *
    (if (orbitUnionGraph J).HasPseudoforestDensity then (1 : ℝ) else 0)

end LocalOrbitSubFinsets

private lemma erLongOrbitsProd_eq_local {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    erLongOrbitsProd p s σ k = fun q ↦
      erLongOrbitsLocalFn p s σ k (fun _ e ↦ (q.1 e.1, q.2 e.1)) := by
  classical
  ext q
  dsimp only [erLongOrbitsProd, erLongOrbitsLocalFn]
  have hbij : (∏ O ∈ allEdgeOrbits σ \ shortEdgeOrbitFinset σ k,
      orbitFactor (erEdgeLR p s) σ O q) =
      ∏ O ∈ erLongOrbitSubFinset σ k, orbitFactor (erEdgeLR p s) σ O.1 q :=
    (Finset.prod_bij (fun O _ ↦ O.1)
      (fun O hO ↦ by
        simp only [erLongOrbitSubFinset, Finset.mem_filter] at hO
        exact Finset.mem_sdiff.mpr ⟨O.2, hO.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun O hO ↦ ⟨⟨O, (Finset.mem_sdiff.mp hO).1⟩, by
        simp only [erLongOrbitSubFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_sdiff.mp hO).2, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij, ← Finset.prod_coe_sort (erLongOrbitSubFinset σ k)]
  refine Finset.prod_congr rfl fun O _ ↦ ?_
  rw [orbitFactor_def, ← Finset.prod_attach O.1.1]
  rfl

private lemma erShortOrbitProdPF_eq_local {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    erShortOrbitProdPF p s σ k = fun q ↦
      erShortOrbitLocalFn p s σ k (fun _ e ↦ (q.1 e.1, q.2 e.1)) := by
  classical
  ext q
  dsimp only [erShortOrbitProdPF, erShortOrbitLocalFn]
  congr 1
  · have hbij : (∏ O ∈ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q) =
        ∏ O ∈ erShortOrbitSubFinset σ k, orbitFactor (erEdgeLR p s) σ O.1 q :=
      (Finset.prod_bij (fun O _ ↦ O.1)
        (fun O hO ↦ by
          simp only [erShortOrbitSubFinset, Finset.mem_filter] at hO
          exact hO.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun O hO ↦ ⟨⟨O, (mem_shortEdgeOrbitFinset_iff.mp hO).1⟩, by
          simp only [erShortOrbitSubFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hO, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← Finset.prod_coe_sort (erShortOrbitSubFinset σ k)]
    refine Finset.prod_congr rfl fun O _ ↦ ?_
    rw [orbitFactor_def, ← Finset.prod_attach O.1.1]
    rfl
  · have hJ_eq : erShortCompleteOrbitsId σ k q =
        Finset.image (fun O : erShortOrbitSubFinset σ k ↦ O.1.1)
          (Finset.univ.filter fun O : erShortOrbitSubFinset σ k ↦
            ∀ e : O.1.1, q.1 e.1 = true ∧ q.2 e.1 = true) := by
      ext O
      simp only [erShortCompleteOrbitsId_def, mem_erShortCompleteOrbits_iff,
        mem_erCompleteOrbitEvent_iff, graphEdgePerm_one, Equiv.Perm.one_apply,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hO, hqO⟩
        refine ⟨⟨⟨O, (mem_shortEdgeOrbitFinset_iff.mp hO).1⟩, ?_⟩, fun e ↦ hqO e.1 e.2, rfl⟩
        simp only [erShortOrbitSubFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hO
      · rintro ⟨⟨⟨O, _⟩, hO⟩, hqO, rfl⟩
        simp only [erShortOrbitSubFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hO
        exact ⟨hO, fun e he ↦ hqO ⟨e, he⟩⟩
    by_cases hpf : (erShortOrbitGraphId σ k q).HasPseudoforestDensity
    · rw [Set.indicator_of_mem hpf]
      rw [erShortOrbitGraphId_def, hJ_eq] at hpf
      simp only [hpf, ↓reduceIte]
    · rw [Set.indicator_of_notMem hpf]
      rw [erShortOrbitGraphId_def, hJ_eq] at hpf
      simp only [hpf, ↓reduceIte]

private lemma measurable_erLongOrbitsLocalFn {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    Measurable (erLongOrbitsLocalFn p s σ k) := by
  unfold erLongOrbitsLocalFn
  have hL : Measurable fun q : Bool × Bool ↦ erEdgeLR p s q.1 q.2 := measurable_of_finite _
  refine Finset.measurable_prod Finset.univ fun O _ ↦
    Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have hm1 : Measurable fun w : ∀ O' : erLongOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
      (w O e).1 :=
    measurable_fst.comp ((measurable_pi_apply e).comp (measurable_pi_apply O))
  have hm2 : Measurable fun w : ∀ O' : erLongOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
      (w O ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩).2 :=
    measurable_snd.comp ((measurable_pi_apply
      (⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩ : O.1.1)).comp
      (measurable_pi_apply O))
  have hm3 : Measurable fun w : ∀ O' : erLongOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
      (w O e).2 :=
    measurable_snd.comp ((measurable_pi_apply e).comp (measurable_pi_apply O))
  exact (hL.comp (hm1.prodMk hm2)).mul (hL.comp (hm1.prodMk hm3))

private lemma measurable_erShortOrbitLocalFn {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    Measurable (erShortOrbitLocalFn p s σ k) := by
  classical
  unfold erShortOrbitLocalFn
  have hL : Measurable fun q : Bool × Bool ↦ erEdgeLR p s q.1 q.2 := measurable_of_finite _
  have hprod : Measurable fun w : ∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
      ∏ O, ∏ e : O.1.1, erEdgeLR p s (w O e).1
        (w O ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩).2 *
        erEdgeLR p s (w O e).1 (w O e).2 := by
    refine Finset.measurable_prod Finset.univ fun O _ ↦
      Finset.measurable_prod Finset.univ fun e _ ↦ ?_
    have hm1 : Measurable fun w : ∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
        (w O e).1 :=
      measurable_fst.comp ((measurable_pi_apply e).comp (measurable_pi_apply O))
    have hm2 : Measurable fun w : ∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
        (w O ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩).2 :=
      measurable_snd.comp ((measurable_pi_apply
        (⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit O.1.2 e.2⟩ : O.1.1)).comp
        (measurable_pi_apply O))
    have hm3 : Measurable fun w : ∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦
        (w O e).2 :=
      measurable_snd.comp ((measurable_pi_apply e).comp (measurable_pi_apply O))
    exact (hL.comp (hm1.prodMk hm2)).mul (hL.comp (hm1.prodMk hm3))
  let ev : erShortOrbitSubFinset σ k →
      Set (∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool) :=
    fun O ↦ {w | ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true}
  have hev : ∀ O : erShortOrbitSubFinset σ k, MeasurableSet (ev O) := fun O ↦ by
    have heq : ev O = ⋂ e : O.1.1,
        (fun w : ∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool ↦ w O e) ⁻¹'
          {(true, true)} := by
      ext w; simp [ev, Prod.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun e ↦
      ((measurable_pi_apply e).comp (measurable_pi_apply O)) (measurableSet_singleton (true, true))
  let goodT : Finset (Finset (erShortOrbitSubFinset σ k)) :=
    Finset.univ.filter fun T : Finset (erShortOrbitSubFinset σ k) ↦
      (orbitUnionGraph (Finset.image
        (fun O : erShortOrbitSubFinset σ k ↦ O.1.1) T)).HasPseudoforestDensity
  let S_pf : Set (∀ O' : erShortOrbitSubFinset σ k, O'.1.1 → Bool × Bool) :=
    {w | (orbitUnionGraph (Finset.image (fun O : erShortOrbitSubFinset σ k ↦ O.1.1)
      (Finset.univ.filter fun O ↦
        ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true))).HasPseudoforestDensity}
  have hS_eq : S_pf = ⋃ T ∈ goodT, ⋂ O : erShortOrbitSubFinset σ k,
      if O ∈ T then ev O else (ev O)ᶜ := by
    ext w
    simp only [S_pf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, goodT, Finset.mem_filter,
      Finset.mem_univ, true_and, ev]
    constructor
    · intro hpf
      refine ⟨Finset.univ.filter (fun O ↦ ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true),
        hpf, fun O ↦ ?_⟩
      by_cases hO : ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true
      · have hm : O ∈ Finset.univ.filter
            (fun O ↦ ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO⟩
        rw [ite_eq_left hm]; exact hO
      · have hnm : O ∉ Finset.univ.filter
            (fun O ↦ ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true) :=
          fun h ↦ hO (Finset.mem_filter.mp h).2
        rw [ite_eq_right hnm]; exact hO
    · rintro ⟨T, hpf, hT⟩
      have hTeq : T = Finset.univ.filter
          (fun O ↦ ∀ e : O.1.1, (w O e).1 = true ∧ (w O e).2 = true) := by
        ext O
        have hTO := hT O
        by_cases hOT : O ∈ T
        · rw [ite_eq_left hOT] at hTO
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ hTO, fun _ ↦ hOT⟩
        · rw [ite_eq_right hOT] at hTO
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ absurd h hOT, fun h ↦ absurd h hTO⟩
      rwa [← hTeq]
  have hS_meas : MeasurableSet S_pf := by
    rw [hS_eq]
    refine Finset.measurableSet_biUnion goodT fun T _ ↦ MeasurableSet.iInter fun O ↦ ?_
    split_ifs <;> [exact hev O; exact (hev O).compl]
  exact hprod.mul (Measurable.ite hS_meas measurable_const measurable_const)

private lemma er_indepFun_longProd_shortPF {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    IndepFun (erLongOrbitsProd p s σ k) (erShortOrbitProdPF p s σ k) (erNullMeasure V p s) := by
  have hm_coord : ∀ O : allEdgeOrbits σ, Measurable
      (fun (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) (e : O.1) ↦
        (q.1 e.1, q.2 e.1)) := fun _ ↦
    Measurable.of_eval fun e ↦
      ((measurable_pi_apply e.1).comp measurable_fst).prodMk
        ((measurable_pi_apply e.1).comp measurable_snd)
  have hind_pair := iIndepFun.indepFun_finset
    (erLongOrbitSubFinset σ k) (erShortOrbitSubFinset σ k)
    (disjoint_erLongOrbitSubFinset_erShortOrbitSubFinset σ k)
    (iIndepFun_orbitBlock_pair p s σ) hm_coord
  rw [erLongOrbitsProd_eq_local, erShortOrbitProdPF_eq_local]
  have hind_comp := hind_pair.comp (measurable_erLongOrbitsLocalFn p s σ k)
    (measurable_erShortOrbitLocalFn p s σ k)
  exact hind_comp

private lemma er_integral_shortPF_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) (k : ℕ) :
    ∫ q, erShortOrbitProdPF p s σ k q ∂(erNullMeasure V p s) =
      ∑ J ∈ shortPseudoforestOrbitSets σ k,
        ∫ q in {q | erShortCompleteOrbitsId σ k q = J},
          (∏ O ∈ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q)
          ∂(erNullMeasure V p s) := by
  classical
  let ev : Finset (Finset (OffDiagSym2 V)) →
      Set ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
    fun J ↦ {q | erShortCompleteOrbitsId σ k q = J}
  have hev_eq : {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity} =
      ⋃ J ∈ shortPseudoforestOrbitSets σ k, ev J := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_shortPseudoforestOrbitSets_iff, ev]
    constructor
    · intro hpf
      have hsub : erShortCompleteOrbitsId σ k q ⊆ shortEdgeOrbitFinset σ k := fun _ hO ↦ by
        rw [erShortCompleteOrbitsId_def] at hO
        exact (mem_erShortCompleteOrbits_iff.mp hO).1
      rw [erShortOrbitGraphId_def] at hpf
      exact ⟨erShortCompleteOrbitsId σ k q, ⟨hsub, hpf⟩, rfl⟩
    · rintro ⟨J, ⟨_, hpf⟩, rfl⟩
      rw [erShortOrbitGraphId_def]
      exact hpf
  have hev_disj : (shortPseudoforestOrbitSets σ k : Set (Finset (Finset (OffDiagSym2 V)))).Pairwise
      (Function.onFun Disjoint ev) := by
    intro J₁ _ J₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    exact hne (h1.symm.trans h2)
  have hcongr : erShortOrbitProdPF p s σ k =
      {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
        (fun q ↦ ∏ O ∈ shortEdgeOrbitFinset σ k, orbitFactor (erEdgeLR p s) σ O q) := by
    ext q
    dsimp only [erShortOrbitProdPF]
    by_cases hq : (erShortOrbitGraphId σ k q).HasPseudoforestDensity
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, mul_one]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero]
  rw [hcongr, integral_indicator MeasurableSet.of_discrete, hev_eq,
    integral_biUnion_finset (shortPseudoforestOrbitSets σ k)
      (fun _ _ ↦ MeasurableSet.of_discrete) hev_disj
      (fun _ _ ↦ Integrable.of_finite.integrableOn)]

/-- **Short-orbit subgraph inequality (`eq:short_orbit_subgraph`, `main.tex:4901`)**:
for `0 < p ≤ 1/2`, `0 ≤ s ≤ 1/2`, and `1 ≤ k`,
`∫ q, (∏ O ∈ allEdgeOrbits σ, X_O q) * 1_{H_k(q).HasPseudoforestDensity} ∂Q ≤
  (1 + ρ ^ k) ^ (n ^ 2 / k) * ∑ J ∈ shortPseudoforestOrbitSets σ k,
    (1 / p) ^ (2 * e(H_J)) * Q.real {𝒥_k = J}`. -/
theorem er_integral_prod_orbitFactor_pseudoforest_le_shortOrbit {V : Type*} [Fintype V]
    [DecidableEq V] {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hs1 : (s : ℝ) ≤ 1 / 2) (σ : Equiv.Perm V) {k : ℕ} (hk : 1 ≤ k) :
    let Q := erNullMeasure V p s
    ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
        {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator (fun _ ↦ (1 : ℝ)) q ∂Q ≤
      (1 + erCorr p s ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) *
        ∑ J ∈ shortPseudoforestOrbitSets σ k,
          ((p : ℝ)⁻¹) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) *
            Q.real {q | erShortCompleteOrbitsId σ k q = J} := by
  classical
  intro Q
  have hps_lt : (p : ℝ) * (s : ℝ) < 1 := by nlinarith [s.2.1]
  have hsplit_fun : ∀ q,
      (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
        {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator (fun _ ↦ (1 : ℝ)) q =
      erLongOrbitsProd p s σ k q * erShortOrbitProdPF p s σ k q := by
    intro q
    dsimp only [erLongOrbitsProd, erShortOrbitProdPF]
    have hsub : shortEdgeOrbitFinset σ k ⊆ allEdgeOrbits σ := fun _ hO ↦
      (mem_shortEdgeOrbitFinset_iff.mp hO).1
    rw [← Finset.prod_sdiff hsub]
    ring
  simp_rw [hsplit_fun]
  have hind_mul := er_indepFun_longProd_shortPF p s σ k
  rw [hind_mul.integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable]
  have hlong_bd : ∫ q, erLongOrbitsProd p s σ k q ∂Q ≤
      (1 + erCorr p s ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) :=
    er_integral_prod_longOrbits_le hp0 hps_lt σ hk
  have hshort_nn : 0 ≤ ∫ q, erShortOrbitProdPF p s σ k q ∂Q := integral_nonneg fun q ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (erEdgeLR_nonneg _ _ _ _) (erEdgeLR_nonneg _ _ _ _))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  refine mul_le_mul hlong_bd ?_ hshort_nn
    (Real.rpow_nonneg (by linarith [pow_nonneg (erCorr_nonneg p s) k]) _)
  rw [er_integral_shortPF_eq_sum]
  refine Finset.sum_le_sum fun J hJ_mem ↦ ?_
  have hJ : J ⊆ shortEdgeOrbitFinset σ k := (mem_shortPseudoforestOrbitSets_iff.mp hJ_mem).1
  have hfac := er_setIntegral_on_AJ p s σ k J hJ (orbitFactor (erEdgeLR p s) σ)
    (orbitFactor_local p s σ)
  rw [hfac]
  have hJ_val : ∀ O ∈ J,
      (∫ q in erCompleteOrbitEvent (1 : Equiv.Perm V) O, orbitFactor (erEdgeLR p s) σ O q ∂Q) =
      ((p : ℝ)⁻¹) ^ (2 * #O) * Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O) := by
    intro O hO
    have hO_all : O ∈ allEdgeOrbits σ := (mem_shortEdgeOrbitFinset_iff.mp (hJ hO)).1
    have hE_eq : ∀ q ∈ erCompleteOrbitEvent (1 : Equiv.Perm V) O,
        orbitFactor (erEdgeLR p s) σ O q = ((p : ℝ)⁻¹) ^ (2 * #O) := by
      intro q hq
      rw [mem_erCompleteOrbitEvent_iff] at hq
      rw [orbitFactor_def]
      calc ∏ e ∈ O, edgePairFactor (erEdgeLR p s) σ q e
          = ∏ _e ∈ O, ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) := Finset.prod_congr rfl fun e he ↦ by
              have h1 := hq e he
              have h2 := hq (graphEdgePerm σ e) (graphEdgePerm_mem_of_mem_edgeOrbit hO_all he)
              rw [graphEdgePerm_one, Equiv.Perm.one_apply] at h1 h2
              rw [edgePairFactor_def, h1.1, h1.2, h2.2]
              simp [erEdgeLR_def]
        _ = ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) ^ #O := Finset.prod_const _
        _ = ((p : ℝ)⁻¹) ^ (2 * #O) := by rw [← sq, ← pow_mul]
    rw [setIntegral_congr_fun MeasurableSet.of_discrete hE_eq, setIntegral_const, smul_eq_mul,
      mul_comm]
  have hJ_prod :
      (∏ O ∈ J, ∫ q in erCompleteOrbitEvent (1 : Equiv.Perm V) O,
        orbitFactor (erEdgeLR p s) σ O q ∂Q) =
      ((p : ℝ)⁻¹) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) *
        ∏ O ∈ J, Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O) := by
    rw [Finset.prod_congr rfl hJ_val, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [ncard_edgeSet_orbitUnionGraph (fun O hO ↦ (mem_shortEdgeOrbitFinset_iff.mp (hJ hO)).1),
      Finset.mul_sum]
  have hinc_le :
      (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ,
          orbitFactor (erEdgeLR p s) σ O q ∂Q) ≤
      ∏ O ∈ shortEdgeOrbitFinset σ k \ J,
        Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ :=
    Finset.prod_le_prod₀
      (fun _ _ ↦ setIntegral_nonneg MeasurableSet.of_discrete fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ mul_nonneg (erEdgeLR_nonneg _ _ _ _) (erEdgeLR_nonneg _ _ _ _))
      fun O hO ↦ er_setIntegral_orbitFactor_incomplete_le hp0 hp1 hs1
        (mem_shortEdgeOrbitFinset_iff.mp (Finset.mem_sdiff.mp hO).1).1
  rw [hJ_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  dsimp only [Q] at hinc_le ⊢
  have hprod_le :
      (∏ O ∈ J, (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)) *
        (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
          ∫ q in (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ,
            orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s)) ≤
      (∏ O ∈ J, (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)) *
        (∏ O ∈ shortEdgeOrbitFinset σ k \ J,
          (erNullMeasure V p s).real (erCompleteOrbitEvent (1 : Equiv.Perm V) O)ᶜ) :=
    mul_le_mul_of_nonneg_left hinc_le (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
  exact hprod_le.trans_eq (erNullMeasure_real_AJ_eq p s σ k hJ).symm

/-- **Orbit-pseudoforest generating-function reduction (`eq:gf-pseudoforest`, `main.tex:4923`)**:
`∑ J ∈ shortPseudoforestOrbitSets σ k,
    (1 / p) ^ (2 * e(H_J)) * Q.real {𝒥_k = J} ≤
  ∑ H ∈ orbitPseudoforestFinset σ k, s ^ (2 * H.edgeSet.ncard)`. -/
theorem er_integral_shortOrbit_pseudoforest_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (σ : Equiv.Perm V) (k : ℕ) :
    let Q := erNullMeasure V p s
    ∑ J ∈ shortPseudoforestOrbitSets σ k,
        ((p : ℝ)⁻¹) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) *
          Q.real {q | erShortCompleteOrbitsId σ k q = J} ≤
      ∑ H ∈ orbitPseudoforestFinset σ k, (s : ℝ) ^ (2 * H.edgeSet.ncard) := by
  classical
  intro Q
  refine Finset.sum_le_sum_of_injOn orbitUnionGraph
    (fun J₁ h₁ J₂ h₂ heq ↦ orbitUnionGraph_injOn_short
      (mem_shortPseudoforestOrbitSets_iff.mp (Finset.mem_coe.mp h₁)).1
      (mem_shortPseudoforestOrbitSets_iff.mp (Finset.mem_coe.mp h₂)).1 heq)
    (fun H hH ↦ by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
      rw [mem_shortPseudoforestOrbitSets_iff] at hJ
      rw [mem_orbitPseudoforestFinset_iff, mem_orbitPseudoforests_iff]
      exact ⟨isOrbitGraph_orbitUnionGraph hJ.1, hJ.2⟩)
    (fun J hJ_mem ↦ ?_)
    (fun H _ _ ↦ pow_nonneg s.2.1 _)
  have hJ : J ⊆ shortEdgeOrbitFinset σ k := (mem_shortPseudoforestOrbitSets_iff.mp hJ_mem).1
  have hQ_le : Q.real {q | erShortCompleteOrbitsId σ k q = J} ≤
      ∏ O ∈ J, Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O) := by
    rw [erNullMeasure_real_AJ_eq p s σ k hJ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      (Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ measureReal_le_one)
  have hps_prod : ∏ O ∈ J, Q.real (erCompleteOrbitEvent (1 : Equiv.Perm V) O) =
      ((p : ℝ) * (s : ℝ)) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) := by
    dsimp only [Q]
    simp_rw [erNullMeasure_real_completeOrbitEvent]
    rw [Finset.prod_pow_eq_pow_sum,
      ncard_edgeSet_orbitUnionGraph (fun O hO ↦ (mem_shortEdgeOrbitFinset_iff.mp (hJ hO)).1),
      Finset.mul_sum]
  calc ((p : ℝ)⁻¹) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) *
          Q.real {q | erShortCompleteOrbitsId σ k q = J}
      ≤ ((p : ℝ)⁻¹) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) *
          ((p : ℝ) * (s : ℝ)) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) :=
        mul_le_mul_of_nonneg_left (hQ_le.trans_eq hps_prod) (by positivity)
    _ = (s : ℝ) ^ (2 * (orbitUnionGraph J).edgeSet.ncard) := by
        rw [← mul_pow, inv_mul_cancel_left₀ hp0.ne']

/-- **Full fixed-`σ` pseudoforest-truncated second-moment bound** (combining `prop:con1`,
`prop:con2`, `eq:short_orbit_subgraph`, `eq:gf-pseudoforest`, and `thm:jk`):
for `0 < p ≤ 1/2`, `0 ≤ s ≤ 1/2`, and `1 ≤ k`,
`∫ q, (∏ O ∈ allEdgeOrbits σ, X_O q) * 1_{H_k(q).HasPseudoforestDensity} ∂Q ≤
  (1 + ρ ^ k) ^ (n ^ 2 / k) * ∏ m ∈ Icc 1 k, (...) ^ (σ.cycleCount m)`. -/
theorem er_integral_prod_orbitFactor_pseudoforest_le {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hs1 : (s : ℝ) ≤ 1 / 2) (σ : Equiv.Perm V) {k : ℕ} (hk : 1 ≤ k) :
    ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
        {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator (fun _ ↦ (1 : ℝ)) q
        ∂(erNullMeasure V p s) ≤
      (1 + erCorr p s ^ k) ^ ((Fintype.card V : ℝ) ^ 2 / (k : ℝ)) *
        ∏ m ∈ Finset.Icc 1 k,
          (1 + (if Even m then (s : ℝ) ^ m * (σ.cycleCount m : ℝ) else 0) +
            2 * (s : ℝ) ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
            (if 2 * m ≤ k then (s : ℝ) ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
              (σ.cycleCount m) := by
  have h1 := er_integral_prod_orbitFactor_pseudoforest_le_shortOrbit hp0 hp1 hs1 σ hk
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (by linarith [pow_nonneg (erCorr_nonneg p s) k]) _))
  exact (er_integral_shortOrbit_pseudoforest_le_sum hp0 σ k).trans
    (sum_orbitPseudoforests_ncard_le σ k s.2.1 s.2.2)

end IncompleteOrbits

end Papers.arxiv_2008_10097
