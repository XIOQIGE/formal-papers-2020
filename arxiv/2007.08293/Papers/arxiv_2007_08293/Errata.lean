module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedConnectedRaney
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.BipartiteExpanders
public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.PolymerDynamics
public import Papers.arxiv_2007_08293.StoppingMixing
public import Papers.arxiv_2007_08293.TotalVariationAndStopping
public import TauCeti.Probability.MarkovChain.Coupling.Basic
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Period

import all Papers.arxiv_2007_08293.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Literal Source Discrepancy Disproofs and Non-Vacuity Witnesses

Formal disproofs (strictly under standard Lean axioms, without megatheorems) of the seven literal
source discrepancies identified in *Polymer Dynamics via Cliques: New Conditions for
Approximations* (`arXiv:2007.08293`), together with joint non-vacuity witnesses confirming that
the repaired theorems across `StoppingMixing`, `PolymerDynamics`, `ExpanderPolymers`, and
`BipartiteExpanders` are inhabited on genuine non-degenerate mathematical objects.

## Main declarations

- `Papers.arxiv_2007_08293.not_exp_potential_literal`: disproves the literal bound in
  `lemma:exp_potential` (`content/preliminaries.tex:88-111`, L105) for `ε = 0.98` via an explicit
  ergodic uniform Markov kernel on `Fin 100` (`kernelMixingTime = 1`, while the literal RHS is
  strictly less than `1`).
- `Papers.arxiv_2007_08293.not_counterexampleToCouplingTheorem_3_4_5`: disproves the exact
  distance-preservation identity `E[δ(X', Y')] = δ(x, y) = 1` in
  `ex:counterexampleToCouplingTheorem` (`content/appendix.tex:27-47`) for `n ∈ {3, 4, 5}`,
  showing the exact expectation is `(n - 2) / 4 < 1`.
- `Papers.arxiv_2007_08293.not_mixing_literal` and
  `Papers.arxiv_2007_08293.not_markov_chain_literal`: disprove the literal `O(...)` bounds in
  `lemma:mixing` (`content/polymer_dynamics.tex:73-87`) and `thm:markov_chain`
  (`content/polymer_dynamics.tex:91-107`) on `singletonPolymerModel` (`m = 1`, `f ≡ 1`), where
  the literal log factor vanishes at `w = 2` (`lemma:mixing`) and shrinks below `1 / C` as
  `w → 0⁺` (`thm:markov_chain`) while `kernelMixingTime = 1`.
- `Papers.arxiv_2007_08293.not_count_vertex_at_most_k`: disproves the "at most `k` vertices"
  phrasing of `lemma:count_vertex` (`content/appendix.tex:771-774`) on `K₂` (`d = 1, k = 2`),
  wrapping `SimpleGraph.not_ncard_setOf_connected_induce_le_two_top_fin_two`.
- `Papers.arxiv_2007_08293.not_hc_alpha_edgeless`: disproves the edgeless case of
  `lemma:hc_alpha` (`content/appendix.tex:756-766`) on `⊥ : SimpleGraph (Fin 2)` (`K₂ᶜ`).
- `Papers.arxiv_2007_08293.not_enum_vertex_deg_one`: disproves the `exp (O(k log Δ))` runtime
  bound of `lemma:enum_vertex` (`content/appendix.tex:784-788`) at `Δ = 1, k = 2` on `K₂`.
- `Papers.arxiv_2007_08293.not_hc_appx_deg_one`: disproves the `(n / ε)^{O(log Δ)}` runtime
  bound of `thm:hc_appx` (`content/appendix.tex:792-796`) at `Δ = 1` on `K₂` for `hcApproxAlg`
  (and any algorithm taking `≥ 2` steps), while referencing `not_hc_alpha_edgeless` for `K₂ᶜ`.
- Joint non-vacuity witnesses:
  `Papers.arxiv_2007_08293.exp_potential_and_cycle_repaired_nonvacuous`,
  `Papers.arxiv_2007_08293.markov_chain_mixing_repaired_nonvacuous`,
  `Papers.arxiv_2007_08293.expander_polymers_repaired_nonvacuous`, and
  `Papers.arxiv_2007_08293.repaired_theorems_nonvacuous`.

## Source correspondence

- `content/preliminaries.tex`: lines 88–111
  (`lemma:exp_potential`).
- `content/polymer_dynamics.tex`: lines 73–87 (`lemma:mixing`)
  and 91–107 (`thm:markov_chain`).
- `content/appendix.tex`: lines 27–47
  (`ex:counterexampleToCouplingTheorem`), 756–766 (`lemma:hc_alpha`), 771–774
  (`lemma:count_vertex`), 784–788 (`lemma:enum_vertex`), and 792–796 (`thm:hc_appx`).

## Formalization Notes

All seven literal discrepancies are explicitly refuted in this module under standard Lean axioms;
see `README.md` (`## Formalization Notes`) for full details and references to the repaired
theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2007_08293

/-! ### 1. Exponential-Potential Coupling Disproof (`lemma:exp_potential`) -/

section ExpPotentialDisproof

private noncomputable def uniformFin100PMF : PMF (Fin 100) :=
  uniformFinPMF 100 (by norm_num)

private lemma uniformFin100PMF_apply (z : Fin 100) :
    uniformFin100PMF z = (100 : ℝ≥0∞)⁻¹ :=
  uniformFinPMF_apply (by norm_num) z

private noncomputable def uniformFin100Kernel : Kernel (Fin 100) (Fin 100) :=
  Kernel.ofPMF (fun _ ↦ uniformFin100PMF)

private lemma uniformFin100Kernel_def :
    uniformFin100Kernel = Kernel.ofPMF (fun _ ↦ uniformFin100PMF) := by rfl

private noncomputable instance instIsMarkovKernelUniformFin100Kernel :
    IsMarkovKernel uniformFin100Kernel := by
  rw [uniformFin100Kernel_def]
  infer_instance

private noncomputable def uniformFin100DiagPMF :
    Fin 100 × Fin 100 → PMF (Fin 100 × Fin 100) :=
  fun _ ↦ uniformFin100PMF.map (fun z ↦ (z, z))

private lemma uniformFin100DiagPMF_def (p : Fin 100 × Fin 100) :
    uniformFin100DiagPMF p = uniformFin100PMF.map (fun z ↦ (z, z)) := by rfl

private noncomputable def uniformFin100Coupling :
    Kernel (Fin 100 × Fin 100) (Fin 100 × Fin 100) :=
  Kernel.ofPMF uniformFin100DiagPMF

private lemma uniformFin100Coupling_def :
    uniformFin100Coupling = Kernel.ofPMF uniformFin100DiagPMF := by rfl

private noncomputable instance instIsMarkovKernelUniformFin100Coupling :
    IsMarkovKernel uniformFin100Coupling := by
  rw [uniformFin100Coupling_def]
  infer_instance

private lemma exp_potential_literal_rhs_lt_one :
    ((Real.log (1 / 1) + 2 * Real.log 2) ^ 2 /
        ((Real.log (1 + 0.9)) ^ 2 * 0.9)) * Real.log (1 / 0.98) < 1 := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hnum_lt : (Real.log (1 / 1) + 2 * Real.log 2) ^ 2 < 4 := by
    rw [div_one, Real.log_one, zero_add]
    have h1 : 0 ≤ 2 * Real.log 2 := by linarith
    have h2 : 2 * Real.log 2 < 2 := by linarith
    nlinarith
  have hlog_inv_eta : Real.log (10 / 19 : ℝ) ≤ -(9 / 19) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 19)
    linarith
  have hlog_eta : (9 / 19 : ℝ) ≤ Real.log (1 + 0.9) := by
    have h1 : Real.log (10 / 19 : ℝ) = -Real.log (19 / 10 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have h2 : (1 + 0.9 : ℝ) = 19 / 10 := by norm_num
    rw [h2]; linarith
  have hden_ge : (1 / 5 : ℝ) ≤ (Real.log (1 + 0.9)) ^ 2 * 0.9 := by
    have hsq : (9 / 19 : ℝ) ^ 2 ≤ (Real.log (1 + 0.9)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlog_eta 2
    nlinarith
  have hlog_eps_nn : 0 ≤ Real.log (1 / 0.98 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog_eps_le : Real.log (1 / 0.98 : ℝ) ≤ 1 / 49 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 0.98)
    linarith
  have hfrac_lt :
      (Real.log (1 / 1) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + 0.9)) ^ 2 * 0.9) < 20 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hprod :
      ((Real.log (1 / 1) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + 0.9)) ^ 2 * 0.9)) *
          Real.log (1 / 0.98) ≤
        20 * (1 / 49) :=
    mul_le_mul hfrac_lt.le hlog_eps_le hlog_eps_nn (by norm_num)
  linarith

/-- **Disproof of literal `lemma:exp_potential`** (`content/preliminaries.tex:88-111`, line 105):
an explicit ergodic Markov chain on `Fin 100` (uniform `1/100` transitions, stationary measure
`π`, diagonal coupling `C`, metric `δ(x, y) = [x ≠ y]`, `d = D = 1`, `κ = η = 0.9`) satisfies
all hypotheses of `lemma:exp_potential`, yet at `ε = 0.98` the literal mixing-time bound fails:
`probTvDist (dirac 0) π = 99 / 100 > 0.98`, so `1 ≤ kernelMixingTime P π 0.98`, while the
literal right-hand side is strictly less than `1`. -/
theorem not_exp_potential_literal :
    ∃ (P : Kernel (Fin 100) (Fin 100)) (_ : IsMarkovKernel P)
      (π : Measure (Fin 100)) (_ : IsProbabilityMeasure π)
      (C : Kernel (Fin 100 × Fin 100) (Fin 100 × Fin 100)) (_ : IsMarkovKernel C)
      (δ : Fin 100 → Fin 100 → ℝ) (d D κ η ε : ℝ),
      Kernel.IsIrreducible Measure.count P ∧
      P.IsAperiodic ∧
      (∀ x : Fin 100, P.IsPositiveRecurrent x) ∧
      P.Invariant π ∧
      (∃! π' : Measure (Fin 100), IsProbabilityMeasure π' ∧ P.Invariant π') ∧
      (∀ ν : Measure (Fin 100), IsProbabilityMeasure ν →
        Tendsto (fun n : ℕ ↦ tvDist (((P ^ n : Kernel _ _) ∘ₘ ν)) π) atTop (𝓝 0)) ∧
      (∀ x, 0 < P x {x}) ∧
      (∀ p, IsCoupling (C p) (P p.1) (P p.2)) ∧
      0 < d ∧ d ≤ D ∧
      (∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D)) ∧
      (∀ x y, δ x y = 0 ↔ x = y) ∧
      (∀ x y, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y) ∧
      0 < κ ∧ κ < 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ x y, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|}) ∧
      ε ∈ Set.Ioc 0 1 ∧
      1 ≤ kernelMixingTime P π ε ∧
      ((Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)) *
        Real.log (1 / ε) < (kernelMixingTime P π ε : ℝ) := by
  let P := uniformFin100Kernel
  let π : Measure (Fin 100) := uniformFin100PMF.toMeasure
  let C := uniformFin100Coupling
  let _ : IsMarkovKernel P := inferInstanceAs (IsMarkovKernel uniformFin100Kernel)
  let _ : IsMarkovKernel C := inferInstanceAs (IsMarkovKernel uniformFin100Coupling)
  let δ : Fin 100 → Fin 100 → ℝ := fun x y ↦ if x = y then 0 else 1
  have hpos_step : ∀ x y : Fin 100, 0 < P x {y} := fun x y ↦ by
    dsimp only [P]
    rw [uniformFin100Kernel_def, Kernel.ofPMF_apply_singleton, uniformFin100PMF_apply]
    exact ENNReal.inv_pos.mpr (by norm_num)
  have h_irr : Kernel.IsIrreducible Measure.count P := by
    rw [Kernel.isIrreducible_count_iff_forall_reaches]
    exact fun x y ↦ Kernel.reaches_of_pos (hpos_step x y)
  have h_aper : P.IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    exact fun x ↦ Kernel.period_eq_one_of_pos_apply (hpos_step x x)
  have h_inv : P.Invariant π := by
    dsimp only [P, π]
    rw [uniformFin100Kernel_def, Kernel.invariant_ofPMF_toMeasure_iff]
    intro y
    rw [tsum_fintype]
    simp only [uniformFin100PMF_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_assoc]
    have hmul : (100 : ℝ≥0∞) * (100 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [hmul, one_mul]
  have h_uniq : ∃! π' : Measure (Fin 100), IsProbabilityMeasure π' ∧ P.Invariant π' :=
    ⟨π, ⟨inferInstance, h_inv⟩, fun _ ⟨_, hπ'⟩ ↦
      Kernel.invariant_eq_of_isProbabilityMeasure hπ' h_inv⟩
  have h_coup : ∀ p : Fin 100 × Fin 100, IsCoupling (C p) (P p.1) (P p.2) := fun p ↦ by
    dsimp only [C, P]
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, uniformFin100Coupling_def, Kernel.ofPMF_apply, uniformFin100DiagPMF_def,
        PMF.toMeasure_map _ _ measurable_fst, uniformFin100Kernel_def, Kernel.ofPMF_apply,
        PMF.map_comp, show Prod.fst ∘ (fun z : Fin 100 ↦ (z, z)) = id from rfl, PMF.map_id]
    · rw [Measure.snd, uniformFin100Coupling_def, Kernel.ofPMF_apply, uniformFin100DiagPMF_def,
        PMF.toMeasure_map _ _ measurable_snd, uniformFin100Kernel_def, Kernel.ofPMF_apply,
        PMF.map_comp, show Prod.snd ∘ (fun z : Fin 100 ↦ (z, z)) = id from rfl, PMF.map_id]
  have h_drift : ∀ x y : Fin 100, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y := fun x y ↦ by
    have hC_eq : C (x, y) = π.map (fun z : Fin 100 ↦ (z, z)) := by
      dsimp only [C, π]
      rw [uniformFin100Coupling_def, Kernel.ofPMF_apply, uniformFin100DiagPMF_def,
        ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
    rw [hC_eq, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [δ, ↓reduceIte, integral_zero]
    split_ifs <;> norm_num
  have h_jump : ∀ x y : Fin 100, x ≠ y →
      (0.9 : ℝ) ≤ (C (x, y)).real {p | (0.9 : ℝ) * δ x y ≤ |δ p.1 p.2 - δ x y|} :=
    fun x y hne ↦ by
      have hC_eq : C (x, y) = π.map (fun z : Fin 100 ↦ (z, z)) := by
        dsimp only [C, π]
        rw [uniformFin100Coupling_def, Kernel.ofPMF_apply, uniformFin100DiagPMF_def,
          ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
      have hpre : (fun z : Fin 100 ↦ (z, z)) ⁻¹'
          {p | (0.9 : ℝ) * δ x y ≤ |δ p.1 p.2 - δ x y|} = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, δ, ↓reduceIte,
          ite_eq_right hne, mul_one, zero_sub, abs_neg, abs_one]
        norm_num
      rw [hC_eq, measureReal_def,
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet, hpre,
        ← measureReal_def, probReal_univ]
      norm_num
  have htv0 : probTvDist ((P ^ 0 : Kernel (Fin 100) (Fin 100)) 0) π = 99 / 100 := by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, probTvDist_dirac_left, measureReal_def]
    have hπ0 : π {0} = (100 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), uniformFin100PMF_apply]
    rw [hπ0, ENNReal.toReal_inv]
    norm_num
  have h1_mem : ∀ x : Fin 100, probTvDist ((P ^ 1 : Kernel (Fin 100) (Fin 100)) x) π ≤ 0.98 :=
    fun x ↦ by
      dsimp only [P, π]
      rw [pow_one, uniformFin100Kernel_def, Kernel.ofPMF_apply, probTvDist_self]
      norm_num
  have hmix_ge : 1 ≤ kernelMixingTime P π 0.98 := by
    rw [kernelMixingTime_def]
    refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    have hmem : 0 ∈ {t : ℕ | ∀ x : Fin 100, probTvDist ((P ^ t : Kernel _ _) x) π ≤ 0.98} := by
      have hne : {t : ℕ | ∀ x : Fin 100,
          probTvDist ((P ^ t : Kernel _ _) x) π ≤ 0.98}.Nonempty := ⟨1, h1_mem⟩
      exact h0 ▸ Nat.sInf_mem hne
    have hle := hmem 0
    rw [htv0] at hle
    norm_num at hle
  have hmix_real : (1 : ℝ) ≤ (kernelMixingTime P π 0.98 : ℝ) := by exact_mod_cast hmix_ge
  refine ⟨P, inferInstance, π, inferInstance, C, inferInstance, δ, 1, 1, 0.9, 0.9, 0.98,
    h_irr, h_aper, fun x ↦ Kernel.Invariant.isPositiveRecurrent h_inv x, h_inv, h_uniq,
    fun ν _ ↦ h_inv.tendsto_tvDist_pow_comp h_aper ν, fun x ↦ hpos_step x x, h_coup,
    by norm_num, by norm_num, fun x y ↦ by by_cases h : x = y <;> simp [δ, h],
    fun x y ↦ by by_cases h : x = y <;> simp [δ, h], h_drift, by norm_num, by norm_num,
    by norm_num, by norm_num, h_jump, ⟨by norm_num, by norm_num⟩, hmix_ge,
    exp_potential_literal_rhs_lt_one.trans_le hmix_real⟩

end ExpPotentialDisproof

/-! ### 2. Cycle Random Walk Coupling Disproof for `n ∈ {3, 4, 5}` -/

section CycleCounterexampleDisproof

private lemma ne_add_one_of_eq_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x y : Fin n}
    (hxy : x = y + 1) : ¬ y = x + 1 := by
  intro hyx
  have heq : y + (1 + 1 : Fin n) = y := by
    calc y + (1 + 1 : Fin n) = (y + 1) + 1 := by abel
      _ = x + 1 := by rw [← hxy]
      _ = y := hyx.symm
  have h2 : (1 + 1 : Fin n) = 0 := by simpa using congrArg (· - y) heq
  have h1val : (1 : Fin n).val = 1 := by
    have h : (1 : Fin n).val = 1 % n := rfl
    rw [h, Nat.mod_eq_of_lt (by omega)]
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private lemma cycleDist_three_sub_of_small {n : ℕ} [NeZero n]
    (hn : n = 3 ∨ n = 4 ∨ n = 5) {x y : Fin n} (hxy : x = y + 1) :
    cycleDist (x + 1) (y - 1) = n - 3 := by
  have hsub : (x + 1) - (y - 1) = (1 + 1 + 1 : Fin n) := by subst hxy; abel
  have hsub2 : (y - 1) - (x + 1) = -(1 + 1 + 1 : Fin n) := by subst hxy; abel
  rw [cycleDist_def, hsub, hsub2]
  have h3 : 3 ≤ n := by omega
  have h1val : (1 : Fin n).val = 1 := by
    have h : (1 : Fin n).val = 1 % n := rfl
    rw [h, Nat.mod_eq_of_lt (by omega)]
  have h11 : (1 + 1 : Fin n).val = 2 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have h111 : (1 + 1 + 1 : Fin n).val = 3 % n := by rw [Fin.val_add, h11, h1val]
  rw [h111, Fin.val_neg, h111]
  rcases hn with rfl | rfl | rfl <;> simp

private lemma cycle_four_point_integral {n : ℕ} [NeZero n] {x y a b : Fin n}
    (h1 : cycleMetric x y = 1) (h3 : cycleMetric a b = (n : ℝ) - 3) :
    let f : Fin 4 → Fin n × Fin n := fun i ↦
      match i with | 0 => (x, x) | 1 => (y, y) | 2 => (x, y) | 3 => (a, b)
    (∫ p, cycleMetric p.1 p.2 ∂((uniformFinPMF 4 (by norm_num)).map f).toMeasure) =
      ((n : ℝ) - 2) / 4 := by
  intro f
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), integral_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have h4 : (ENNReal.toReal (4 : ℝ≥0∞))⁻¹ = 1 / 4 := by norm_num
  have hxx : cycleMetric x x = 0 := by simp [cycleMetric_def]
  have hyy : cycleMetric y y = 0 := by simp [cycleMetric_def]
  simp only [Fin.sum_univ_four, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), uniformFinPMF_apply, ENNReal.toReal_inv,
    Nat.cast_ofNat, h4, smul_eq_mul, f, hxx, hyy, h1, h3]
  ring

/-- **Disproof of `ex:counterexampleToCouplingTheorem` for `n ∈ {3, 4, 5}`**
(`content/appendix.tex:27-47`): on the `n`-cycle with `n ∈ {3, 4, 5}`, the adjacent-pair coupling
`lazyCycleCouplingKernel n (x, y)` satisfies `δ(x, y) = 1`, yet the fourth outcome
`(x + 1, y - 1)` wraps around to distance `n - 3 < 3`, giving exact expectation
`(n - 2) / 4 < 1 = δ(x, y)`. -/
theorem not_counterexampleToCouplingTheorem_3_4_5 {n : ℕ} [NeZero n]
    (hn : n = 3 ∨ n = 4 ∨ n = 5) {x y : Fin n} (hadj : IsCycleAdjacent x y) :
    let ν := lazyCycleCouplingKernel n (x, y)
    IsCoupling ν (lazyCycleKernel n x) (lazyCycleKernel n y) ∧
      cycleMetric x y = 1 ∧
      (∫ p, cycleMetric p.1 p.2 ∂ν) = ((n : ℝ) - 2) / 4 ∧
      (∫ p, cycleMetric p.1 p.2 ∂ν) < cycleMetric x y := by
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have hn_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub h3]; norm_num
  have hlt : ((n : ℝ) - 2) / 4 < 1 := by rcases hn with rfl | rfl | rfl <;> norm_num
  rw [isCycleAdjacent_def] at hadj
  refine ⟨isCoupling_lazyCycleCouplingKernel n (x, y), ?_⟩
  rcases hadj.2 with hxy | hyx
  · have hδ1 : cycleMetric x y = 1 := by
      rw [hxy, cycleMetric_def, cycleDist_add_one h2 y, Nat.cast_one]
    have hδ3 : cycleMetric (x + 1) (y - 1) = (n : ℝ) - 3 := by
      rw [cycleMetric_def, cycleDist_three_sub_of_small hn hxy, hn_cast]
    have hint :
        (∫ p, cycleMetric p.1 p.2 ∂lazyCycleCouplingKernel n (x, y)) = ((n : ℝ) - 2) / 4 := by
      rw [lazyCycleCouplingKernel_def, Kernel.ofPMF_apply, lazyCycleCouplingPMF_def]
      dsimp only
      rw [ite_eq_left hxy]
      exact cycle_four_point_integral hδ1 hδ3
    exact ⟨hδ1, hint, hint.trans_lt (hδ1 ▸ hlt)⟩
  · have hneq : ¬ x = y + 1 := ne_add_one_of_eq_add_one h3 hyx
    have hδ1 : cycleMetric x y = 1 := by
      rw [cycleMetric_comm, hyx, cycleMetric_def, cycleDist_add_one h2 x, Nat.cast_one]
    have hδ3 : cycleMetric (x - 1) (y + 1) = (n : ℝ) - 3 := by
      rw [cycleMetric_comm, cycleMetric_def, cycleDist_three_sub_of_small hn hyx, hn_cast]
    have hint :
        (∫ p, cycleMetric p.1 p.2 ∂lazyCycleCouplingKernel n (x, y)) = ((n : ℝ) - 2) / 4 := by
      rw [lazyCycleCouplingKernel_def, Kernel.ofPMF_apply, lazyCycleCouplingPMF_def]
      dsimp only
      rw [ite_eq_right hneq, ite_eq_left hyx]
      exact cycle_four_point_integral hδ1 hδ3
    exact ⟨hδ1, hint, hint.trans_lt (hδ1 ▸ hlt)⟩

end CycleCounterexampleDisproof

/-! ### 3. Polymer Clique Dynamics Mixing-Time Disproofs (`lemma:mixing`, `thm:markov_chain`) -/

section PolymerMixingDisproof

private lemma singleton_satisfiesPMC {w : ℝ} (hw : 0 < w) :
    SatisfiesPMC (singletonPolymerModel hw) (fun _ ↦ 1) := by
  rw [satisfiesPMC_iff]
  refine ⟨fun _ ↦ one_pos, fun γ ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hemp : IsEmpty {γ' : Fin 1 // (singletonPolymerModel hw).incompat γ' γ ∧ γ' ≠ γ} :=
    ⟨fun ⟨γ', _, hne⟩ ↦ hne (Subsingleton.elim γ' γ)⟩
  simp

private noncomputable def singletonSingleFamily {w : ℝ} (hw : 0 < w) :
    PolymerFamily (singletonPolymerModel hw) :=
  ⟨{0}, isPolymerFamily_singleton (singletonPolymerModel hw) 0⟩

private lemma singleton_polymerFamily_cases {w : ℝ} (hw : 0 < w)
    (Γ : PolymerFamily (singletonPolymerModel hw)) :
    Γ = ∅ ∨ Γ = singletonSingleFamily hw := by
  rcases Γ.val.eq_empty_or_nonempty with hemp | ⟨γ, hγ⟩
  · exact Or.inl (PolymerFamily.ext hemp)
  · right
    ext x
    rw [Fin.eq_zero x]
    rw [Fin.eq_zero γ] at hγ
    simp [singletonSingleFamily, hγ]

private lemma singleton_empty_ne_single {w : ℝ} (hw : 0 < w) :
    (∅ : PolymerFamily (singletonPolymerModel hw)) ≠ singletonSingleFamily hw := fun h ↦ by
  have hval : (∅ : Finset (Fin 1)) = {0} := congrArg PolymerFamily.val h
  exact Finset.singleton_ne_empty 0 hval.symm

private lemma singleton_partitionFunction_eq {w : ℝ} (hw : 0 < w) :
    partitionFunction (singletonPolymerModel hw) = 1 + w := by
  let P := singletonPolymerModel hw
  rw [partitionFunction_def, tsum_fintype]
  have huniv :
      (Finset.univ : Finset (PolymerFamily P)) = {∅, singletonSingleFamily hw} := by
    ext Γ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact singleton_polymerFamily_cases hw Γ
  rw [huniv, Finset.sum_pair (singleton_empty_ne_single hw), familyWeight_empty]
  have hwt1 : familyWeight P (singletonSingleFamily hw) = w := by
    rw [familyWeight_def]
    change (∏ _ ∈ ({0} : Finset (Fin 1)), w) = w
    simp
  rw [hwt1]

private lemma singleton_zMax_eq {w : ℝ} (hw : 0 < w) :
    zMax (singletonPolymerModel hw) (singletonCliqueCover hw) = 1 + w := by
  rw [zMax_def]
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          restrictedPartitionFunction (singletonPolymerModel hw)
            ((singletonCliqueCover hw).clique i)) =
        restrictedPartitionFunction (singletonPolymerModel hw)
          ((singletonCliqueCover hw).clique 0) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Fin.eq_zero i])
      (Finset.le_sup'
        (fun i ↦ restrictedPartitionFunction (singletonPolymerModel hw)
          ((singletonCliqueCover hw).clique i))
        (Finset.mem_univ (0 : Fin 1)))
  have hcl : (singletonCliqueCover hw).clique 0 = Set.univ := rfl
  rw [hsup, hcl, restrictedPartitionFunction_univ, singleton_partitionFunction_eq hw]

private lemma singleton_kernel_pow_one_eq {w : ℝ} (hw : 0 < w)
    (Γ : PolymerFamily (singletonPolymerModel hw)) :
    ((cliqueDynamicsKernel (singletonPolymerModel hw) (singletonCliqueCover hw) ^ 1 :
        Kernel _ _) Γ) = gibbsMeasure (singletonPolymerModel hw) := by
  classical
  let P := singletonPolymerModel hw
  let Λ := singletonCliqueCover hw
  have htarget : ∀ Δ : RestrictedFamily P (Λ.clique 0),
      cliqueStepTarget P (Λ.clique 0) Γ Δ = Δ.toPolymerFamily := fun Δ ↦ by
    have hcl : Λ.clique 0 = Set.univ := rfl
    rcases Δ.val.eq_empty_or_nonempty with hemp | ⟨γ, hγ⟩
    · rw [cliqueStepTarget_empty P _ Γ hemp]
      ext x
      simp [mem_eraseClique, hcl, hemp]
    · have hΔ0 : Δ.val = {0} := by
        ext x
        rw [Fin.eq_zero x]
        rw [Fin.eq_zero γ] at hγ
        simp [hγ]
      have hne : Δ.val ≠ ∅ := by rw [hΔ0]; exact Finset.singleton_ne_empty 0
      have hcompat : IsPolymerFamily P (Γ.val ∪ Δ.val) := fun a _ b _ hne_ab ↦
        (hne_ab (Subsingleton.elim a b)).elim
      ext1
      rw [cliqueStepTarget_singleton_of_compat P (Λ.clique 0) Γ hne hcompat]
      rcases singleton_polymerFamily_cases hw Γ with rfl | rfl
      · simp [hΔ0]
      · simp [singletonSingleFamily, hΔ0]
  refine Measure.ext_iff_singleton.mpr fun Γ' ↦ ?_
  rw [pow_one, cliqueDynamicsKernel_apply_singleton, cliqueDynamicsPMF_apply,
    Fin.sum_univ_one, Nat.cast_one, div_one, cliqueStepPMF_apply]
  let Δ₀ : RestrictedFamily P (Λ.clique 0) := ⟨Γ'.val, Γ'.prop, Set.subset_univ _⟩
  have huniq : ∀ Δ : RestrictedFamily P (Λ.clique 0),
      Γ' = cliqueStepTarget P (Λ.clique 0) Γ Δ ↔ Δ = Δ₀ := fun Δ ↦ by
    rw [htarget Δ]
    exact ⟨fun h ↦ RestrictedFamily.ext (congrArg PolymerFamily.val h).symm,
      fun h ↦ by subst h; rfl⟩
  rw [tsum_eq_single Δ₀ fun Δ hΔ ↦ ite_eq_right fun he ↦ hΔ ((huniq Δ).mp he)]
  rw [ite_eq_left ((huniq Δ₀).mpr rfl), restrictedGibbsPMF_apply, gibbsMeasure_singleton]
  have hwt_eq : familyWeight P Δ₀.toPolymerFamily = familyWeight P Γ' := rfl
  have hden_eq : restrictedPartitionFunction P (Λ.clique 0) = partitionFunction P := by
    have hcl : Λ.clique 0 = Set.univ := rfl
    rw [hcl, restrictedPartitionFunction_univ]
  rw [hwt_eq, hden_eq]

private lemma singleton_probTvDist_dirac_empty {w : ℝ} (hw : 0 < w) :
    probTvDist
        (((cliqueDynamicsKernel (singletonPolymerModel hw) (singletonCliqueCover hw) ^ 0 :
          Kernel _ _) ∅))
        (gibbsMeasure (singletonPolymerModel hw)) = w / (1 + w) := by
  let P := singletonPolymerModel hw
  rw [pow_zero, Kernel.one_def, Kernel.id_apply, probTvDist_dirac_left, measureReal_def,
    gibbsMeasure_singleton, familyWeight_empty, singleton_partitionFunction_eq hw,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]
  have hw1 : 1 + w ≠ 0 := by linarith
  field_simp
  ring

private lemma singleton_mixingTime_eq_one {w ε : ℝ} (hw : 0 < w) (hε_pos : 0 < ε)
    (hε_lt : ε < w / (1 + w)) :
    kernelMixingTime (cliqueDynamicsKernel (singletonPolymerModel hw) (singletonCliqueCover hw))
      (gibbsMeasure (singletonPolymerModel hw)) ε = 1 := by
  let P := singletonPolymerModel hw
  let Λ := singletonCliqueCover hw
  let κ := cliqueDynamicsKernel P Λ
  have h1 : kernelMixingTime κ (gibbsMeasure P) ε ≤ 1 :=
    kernelMixingTime_le fun Γ ↦ by
      rw [singleton_kernel_pow_one_eq hw Γ, probTvDist_self]
      exact hε_pos.le
  have hne0 : kernelMixingTime κ (gibbsMeasure P) ε ≠ 0 := fun h0 ↦ by
    have hmem : 0 ∈ {t : ℕ | ∀ Γ : PolymerFamily P, probTvDist ((κ ^ t : Kernel _ _) Γ)
        (gibbsMeasure P) ≤ ε} := by
      have hne : {t : ℕ | ∀ Γ : PolymerFamily P, probTvDist ((κ ^ t : Kernel _ _) Γ)
          (gibbsMeasure P) ≤ ε}.Nonempty :=
        ⟨1, fun Γ ↦ by rw [singleton_kernel_pow_one_eq hw Γ, probTvDist_self]; exact hε_pos.le⟩
      exact h0 ▸ Nat.sInf_mem hne
    have hle := hmem ∅
    rw [singleton_probTvDist_dirac_empty hw] at hle
    linarith
  exact Nat.le_antisymm h1 (Nat.pos_of_ne_zero hne0)

/-- **Disproof of literal `lemma:mixing`** (`content/polymer_dynamics.tex:73-87`): for
`singletonPolymerModel` with `w = 2`, `singletonCliqueCover` (`m = 1`), `f ≡ 1`, and `ε = 1 / 2`,
`SatisfiesPMC P f` holds and `probTvDist ((cliqueDynamicsKernel P Λ ^ 0) ∅) (gibbsMeasure P) =
2 / 3 > 1 / 2`, so `kernelMixingTime = 1`, whereas `Real.log (1 * dMax / dMin) = Real.log 1 = 0`,
refuting every `C > 0` constant factor on the literal RHS. -/
theorem not_mixing_literal :
    let hw : (0 : ℝ) < 2 := by norm_num
    let P := singletonPolymerModel hw
    let Λ := singletonCliqueCover hw
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    SatisfiesPMC P f ∧
    ε ∈ Set.Ioc 0 1 ∧
    probTvDist (((cliqueDynamicsKernel P Λ ^ 0 : Kernel _ _) ∅)) (gibbsMeasure P) = 2 / 3 ∧
    1 ≤ kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ∧
    let zMin := sInf (Set.range (zWeight P Λ))
    let dMin := sInf (Set.range (deltaAtom P Λ f))
    let dMax := sSup (Set.range (deltaAtom P Λ f))
    ∀ C : ℝ, 0 < C →
      C * ((1 : ℝ) ^ 3 / zMin * (Real.log ((1 : ℝ) * dMax / dMin)) ^ 2 * Real.log (1 / ε)) <
        (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε : ℝ) := by
  intro hw P Λ f ε
  have hpmc := singleton_satisfiesPMC hw
  have htv : probTvDist (((cliqueDynamicsKernel P Λ ^ 0 : Kernel _ _) ∅)) (gibbsMeasure P) =
      2 / 3 := by
    rw [singleton_probTvDist_dirac_empty hw]
    norm_num
  have hmix : kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε = 1 :=
    singleton_mixingTime_eq_one hw (by norm_num) (by norm_num)
  refine ⟨hpmc, ⟨by norm_num, by norm_num⟩, htv, by omega, ?_⟩
  intro zMin dMin dMax C _
  have hrg : Set.range (deltaAtom P Λ f) = {deltaAtom P Λ f 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ congrArg _ (Fin.eq_zero γ), fun h ↦ ⟨0, h.symm⟩⟩
  have hd_eq : dMax = dMin := by
    rw [show dMax = sSup (Set.range (deltaAtom P Λ f)) from rfl,
      show dMin = sInf (Set.range (deltaAtom P Λ f)) from rfl,
      hrg, csSup_singleton, csInf_singleton]
  have hd_pos : 0 < dMin := by
    rw [show dMin = sInf (Set.range (deltaAtom P Λ f)) from rfl, hrg, csInf_singleton]
    exact deltaAtom_pos P Λ (fun _ ↦ one_pos) 0
  have hlog0 : Real.log ((1 : ℝ) * dMax / dMin) = 0 := by
    rw [hd_eq, one_mul, div_self hd_pos.ne', Real.log_one]
  rw [hlog0, hmix]
  norm_num

/-- **Disproof of literal `thm:markov_chain`** (`content/polymer_dynamics.tex:91-107`): for every
proposed universal constant `C > 0`, choosing `w = min (1 / 2) (1 / (64 * C + 1))` and
`ε = w / (2 * (1 + w)) ∈ (0, 1]` on `singletonPolymerModel hw`, `singletonCliqueCover hw`
(`m = 1`), and `f ≡ 1` yields `SatisfiesPMC P f` and `kernelMixingTime = 1`, while the literal RHS
without `+ 2 * log 2` and `max 1` is at most `18 * C * w < 1`. -/
theorem not_markov_chain_literal (C : ℝ) (hC : 0 < C) :
    ∃ (w : ℝ) (hw : 0 < w) (f : Fin 1 → ℝ) (ε : ℝ),
      let P := singletonPolymerModel hw
      let Λ := singletonCliqueCover hw
      SatisfiesPMC P f ∧
      ε ∈ Set.Ioc 0 1 ∧
      1 ≤ kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ∧
      let fMin := sInf (Set.range f)
      let fMax := sSup (Set.range f)
      C * ((1 : ℝ) ^ 3 * zMax P Λ *
        (Real.log ((1 : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin))) ^ 2 *
        Real.log (1 / ε)) <
        (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε : ℝ) := by
  let w : ℝ := min (1 / 2) (1 / (64 * C + 1))
  have hw_pos : 0 < w := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hw_half : w ≤ 1 / 2 := min_le_left _ _
  have hw_C : w ≤ 1 / (64 * C + 1) := min_le_right _ _
  let ε : ℝ := w / (2 * (1 + w))
  have hε_pos : 0 < ε := div_pos hw_pos (by linarith)
  have hε_lt : ε < w / (1 + w) := by
    have hpos : 0 < w / (1 + w) := div_pos hw_pos (by linarith)
    have heq : ε = (w / (1 + w)) / 2 := by
      dsimp only [ε]
      rw [mul_comm 2 (1 + w), ← div_div]
    linarith
  have hε_le1 : ε ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let f : Fin 1 → ℝ := fun _ ↦ 1
  have hf_rg : Set.range f = {1} := by
    ext x
    simp [f]
  have hmix : kernelMixingTime (cliqueDynamicsKernel (singletonPolymerModel hw_pos)
      (singletonCliqueCover hw_pos)) (gibbsMeasure (singletonPolymerModel hw_pos)) ε = 1 :=
    singleton_mixingTime_eq_one hw_pos hε_pos hε_lt
  refine ⟨w, hw_pos, f, ε, singleton_satisfiesPMC hw_pos, ⟨hε_pos, hε_le1⟩, by omega, ?_⟩
  intro fMin fMax
  have hfMin_eq : fMin = 1 := by
    rw [show fMin = sInf (Set.range f) from rfl, hf_rg, csInf_singleton]
  have hfMax_eq : fMax = 1 := by
    rw [show fMax = sSup (Set.range f) from rfl, hf_rg, csSup_singleton]
  have hz_eq : zMax (singletonPolymerModel hw_pos) (singletonCliqueCover hw_pos) = 1 + w :=
    singleton_zMax_eq hw_pos
  rw [hfMin_eq, hfMax_eq, hz_eq, hmix]
  simp only [div_self one_ne_zero, one_pow, one_mul, mul_one, Nat.cast_one]
  have hlog_1w_nn : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have hlog_1w_le : Real.log (1 + w) ≤ w := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w)
    linarith
  have hlog_sq_le : (Real.log ((1 + w) ^ 2)) ^ 2 ≤ 4 * w ^ 2 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    have h1 : 0 ≤ 2 * Real.log (1 + w) := by linarith
    have h2 : 2 * Real.log (1 + w) ≤ 2 * w := by linarith
    nlinarith
  have hlog_eps_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have hlog_eps_le : Real.log (1 / ε) ≤ 3 / w := by
    have hinv : 1 / ε = 2 * (1 + w) / w := by
      dsimp only [ε]
      field_simp [hw_pos.ne']
    have hinv_le : 1 / ε ≤ 3 / w := by
      rw [hinv]
      exact div_le_div_of_nonneg_right (by linarith) hw_pos.le
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε_pos)
    linarith
  have hprod_le :
      C * ((1 + w) * (Real.log ((1 + w) ^ 2)) ^ 2 * Real.log (1 / ε)) ≤
        C * ((3 / 2) * (4 * w ^ 2) * (3 / w)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h1 : (1 + w) * (Real.log ((1 + w) ^ 2)) ^ 2 ≤ (3 / 2) * (4 * w ^ 2) :=
      mul_le_mul (by linarith) hlog_sq_le (sq_nonneg _) (by norm_num)
    exact mul_le_mul h1 hlog_eps_le hlog_eps_nn (by positivity)
  have hsimp : C * ((3 / 2) * (4 * w ^ 2) * (3 / w)) = 18 * (C * w) := by
    have hw_ne : w ≠ 0 := hw_pos.ne'
    field_simp
    ring
  have hCw_lt : C * w < 1 / 64 := by
    have h1 : C * w ≤ C * (1 / (64 * C + 1)) := mul_le_mul_of_nonneg_left hw_C hC.le
    have h2 : C * (1 / (64 * C + 1)) < 1 / 64 := by
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans_lt h2
  linarith

end PolymerMixingDisproof

/-! ### 4. Subgraph Counting and Edgeless Expander Disproofs -/

section ExpanderDisproofs

/-- **Disproof of "at most `k`" phrasing of `lemma:count_vertex`**
(`content/appendix.tex:771-774`): on `⊤ : SimpleGraph (Fin 2)` (`K₂`, maximum degree `Δ = 1`) at
root `0` and `k = 2`, there are `2` connected induced subsets of size at most `2` containing `0`
(namely `{0}` and `{0, 1}`), which strictly exceeds `e^2 * 1^1 / (2^(3/2) * √(2π))`. -/
theorem not_count_vertex_at_most_k :
    (∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1) ∧
      (∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1) ∧
      {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard = 2 ∧
      (Real.exp 1) ^ 2 * (1 : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) <
        ({W : Set (Fin 2) |
          (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
            ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard : ℝ) := by
  obtain ⟨hncard, hcnt, hnot⟩ :=
    SimpleGraph.not_ncard_setOf_connected_induce_le_two_top_fin_two
  exact ⟨by decide, hncard, hcnt, lt_of_not_ge hnot⟩

private lemma hcPartitionFunction_bot_fin_two {lam : ℝ} (hlam : 0 ≤ lam) :
    hcPartitionFunction (⊥ : SimpleGraph (Fin 2)) lam = (1 + lam) ^ 2 := by
  classical
  rw [hcPartitionFunction_eq_sum (⊥ : SimpleGraph (Fin 2)) hlam]
  let e :
      (Bool × Bool) ≃
        {s : Finset (Fin 2) // (⊥ : SimpleGraph (Fin 2)).IsIndepSet (s : Set (Fin 2))} :=
    { toFun p := ⟨(if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅), fun _ _ _ _ _ h ↦ h⟩
      invFun s := (decide ((0 : Fin 2) ∈ s.1), decide ((1 : Fin 2) ∈ s.1))
      left_inv p := by
        rcases p with ⟨b0, b1⟩
        cases b0 <;> cases b1 <;> simp
      right_inv s := by
        ext x
        fin_cases x <;> by_cases h0 : (0 : Fin 2) ∈ s.1 <;> by_cases h1 : (1 : Fin 2) ∈ s.1 <;>
          simp [h0, h1] }
  rw [← Fintype.sum_equiv e (fun p ↦ lam ^ (e p).1.card) _ (fun _ ↦ rfl)]
  have hsum :
      ∑ p : Bool × Bool, lam ^ (e p).1.card =
        lam ^ (e (false, false)).1.card + lam ^ (e (true, false)).1.card +
          lam ^ (e (false, true)).1.card + lam ^ (e (true, true)).1.card := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    ring
  have h00 : (e (false, false)).1.card = 0 := by simp [e]
  have h10 : (e (true, false)).1.card = 1 := by simp [e]
  have h01 : (e (false, true)).1.card = 1 := by simp [e]
  have h11 : (e (true, true)).1.card = 2 := by
    change ({0} ∪ {1} : Finset (Fin 2)).card = 2
    decide
  rw [hsum, h00, h10, h01, h11]
  ring

/-- **Disproof of edgeless case of `lemma:hc_alpha`** (`content/appendix.tex:756-766`): on the
edgeless 2-vertex graph `G = (⊥ : SimpleGraph (Fin 2))` (`K₂ᶜ`) with `V_L = {0}`, `V_R = {1}`,
`α = 1 / 2`, and `λ = exp 22 ≥ exp (11 / α)`, `IsBipartiteAlphaExpander G V_L V_R α` holds
vacuously (since every small subset is empty), yet `hcSidePartition G V_L λ = hcSidePartition G
V_R λ = 1`, giving `(1 + λ) * 1 + (1 + λ) * 1 = 2 * (1 + λ) < (1 - exp (-2)) * (1 + λ) ^ 2 =
(1 - exp (-n)) * Z(G, λ)`. -/
theorem not_hc_alpha_edgeless :
    let G : SimpleGraph (Fin 2) := ⊥
    let V_L : Finset (Fin 2) := {0}
    let V_R : Finset (Fin 2) := {1}
    let α : ℝ := 1 / 2
    let lam : ℝ := Real.exp 22
    IsBipartiteAlphaExpander G V_L V_R α ∧
      ¬ G.edgeSet.Nonempty ∧
      Real.exp (11 / α) ≤ lam ∧
      (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam <
        (1 - Real.exp (-(Fintype.card (Fin 2) : ℝ))) * hcPartitionFunction G lam := by
  intro G V_L V_R α lam
  have hbip : G.IsBipartiteWith (V_L : Set (Fin 2)) (V_R : Set (Fin 2)) :=
    ⟨Set.disjoint_left.mpr fun x hxL hxR ↦ by fin_cases x <;> simp_all [V_L, V_R],
      fun _ _ h ↦ False.elim h⟩
  have hexp_side : ∀ (A : Finset (Fin 2)), A.card = 1 →
      ∀ S : Finset (Fin 2), S ⊆ A → (S.card : ℝ) ≤ (A.card : ℝ) / 2 →
        (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := fun A hA S _ hsmall ↦ by
    have hS0 : S.card = 0 := by
      have hhalf : (S.card : ℝ) ≤ 1 / 2 := by
        rw [hA, Nat.cast_one] at hsmall
        exact hsmall
      have hnat : S.card < 1 := by exact_mod_cast (by linarith : (S.card : ℝ) < 1)
      omega
    rw [hS0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hexp : IsBipartiteAlphaExpander G V_L V_R α := by
    rw [isBipartiteAlphaExpander_def]
    exact ⟨by norm_num, by norm_num, hbip, by decide, by decide,
      hexp_side V_L (by decide), hexp_side V_R (by decide)⟩
  have hno_edge : ¬ G.edgeSet.Nonempty := fun ⟨e, he⟩ ↦ by
    cases e using Sym2.ind with
    | _ u v => exact he
  have hlam_ge : Real.exp (11 / α) ≤ lam := by
    have heq : (11 / α : ℝ) = 22 := by dsimp only [α]; norm_num
    rw [heq]
  have hL1 : hcSidePartition G V_L lam = 1 :=
    hcSidePartition_eq_one_of_card_le_one G (by decide : V_L.card ≤ 1) lam
  have hR1 : hcSidePartition G V_R lam = 1 :=
    hcSidePartition_eq_one_of_card_le_one G (by decide : V_R.card ≤ 1) lam
  have hZ : hcPartitionFunction G lam = (1 + lam) ^ 2 :=
    hcPartitionFunction_bot_fin_two (Real.exp_pos 22).le
  have hcardL : V_L.card = 1 := by decide
  have hcardR : V_R.card = 1 := by decide
  have hcardV : Fintype.card (Fin 2) = 2 := by decide
  refine ⟨hexp, hno_edge, hlam_ge, ?_⟩
  rw [hL1, hR1, hZ, hcardL, hcardR, hcardV, pow_one, mul_one]
  have hexp2_gt : (3 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_neg2 : Real.exp (-(2 : ℕ) : ℝ) < 1 / 3 := by
    rw [Nat.cast_ofNat, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp2_gt
  have hlam_gt : (23 : ℝ) ≤ lam := by
    linarith [Real.add_one_le_exp (22 : ℝ)]
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hstep : 2 < (1 - Real.exp (-(2 : ℕ) : ℝ)) * (1 + lam) := by
    have h1 : (2 / 3 : ℝ) < 1 - Real.exp (-(2 : ℕ) : ℝ) := by linarith
    have h2 : (24 : ℝ) ≤ 1 + lam := by linarith
    calc (2 : ℝ) < (2 / 3) * 24 := by norm_num
      _ < (1 - Real.exp (-(2 : ℕ) : ℝ)) * 24 := by gcongr
      _ ≤ (1 - Real.exp (-(2 : ℕ) : ℝ)) * (1 + lam) := by gcongr
  calc 1 + lam + (1 + lam) = 2 * (1 + lam) := by ring
    _ < ((1 - Real.exp (-(2 : ℕ) : ℝ)) * (1 + lam)) * (1 + lam) :=
        mul_lt_mul_of_pos_right hstep h1lam_pos
    _ = (1 - Real.exp (-(2 : ℕ) : ℝ)) * (1 + lam) ^ 2 := by ring

/-- **Disproof of `Δ = 1` case of `lemma:enum_vertex`** (`content/appendix.tex:784-788`):
on `G = (⊤ : SimpleGraph (Fin 2))` (`K₂`, maximum degree `d = 1`) at root `u = 0` and `k = 2`,
every valid enumerator `out` of `{W | 0 ∈ W ∧ 1 ≤ #W ∧ #W ≤ 2 ∧ (G.induce W).Connected}`
contains both `{0}` and `Finset.univ`, so `2 ≤ #out` (and in particular
`2 ≤ enumRootedConnectedRuntime 1 2`), whereas `Real.exp (C * 2 * Real.log 1) = 1` for every
`C : ℝ`. -/
theorem not_enum_vertex_deg_one :
    let G : SimpleGraph (Fin 2) := ⊤
    (∀ v : Fin 2, G.degree v ≤ 1) ∧
      (∀ W : Finset (Fin 2), W ∈ enumRootedConnected G 0 1 2 ↔
        (0 : Fin 2) ∈ W ∧ 1 ≤ W.card ∧ W.card ≤ 2 ∧ (G.induce (W : Set (Fin 2))).Connected) ∧
      (∀ C : ℝ, ∀ out : Finset (Finset (Fin 2)),
        (∀ W : Finset (Fin 2), W ∈ out ↔
          (0 : Fin 2) ∈ W ∧ 1 ≤ W.card ∧ W.card ≤ 2 ∧
            (G.induce (W : Set (Fin 2))).Connected) →
        Real.exp (C * (2 : ℝ) * Real.log (1 : ℝ)) < (out.card : ℝ)) ∧
      (∀ C : ℝ,
        Real.exp (C * (2 : ℝ) * Real.log (1 : ℝ)) < (enumRootedConnectedRuntime 1 2 : ℝ)) := by
  intro G
  have hdeg : ∀ v : Fin 2, G.degree v ≤ 1 := by decide
  have hmem := fun W ↦ mem_enumRootedConnected_iff (G := G) (k := 2) (0 : Fin 2) hdeg W
  have h0_conn : (G.induce (({0} : Finset (Fin 2)) : Set (Fin 2))).Connected := by
    rw [Finset.coe_singleton]
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, rfl⟩⟩ }
    have ha : a = ⟨0, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp a.2)
    have hb : b = ⟨0, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp b.2)
    subst ha; subst hb
    exact ⟨SimpleGraph.Walk.nil⟩
  have h01_conn : (G.induce ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, Finset.mem_univ _⟩⟩ }
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (fun h ↦ hab (Subtype.ext h)) SimpleGraph.Walk.nil⟩
  have h0_spec : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ∧ 1 ≤ ({0} : Finset (Fin 2)).card ∧
      ({0} : Finset (Fin 2)).card ≤ 2 ∧
      (G.induce (({0} : Finset (Fin 2)) : Set (Fin 2))).Connected :=
    ⟨Finset.mem_singleton_self 0, by decide, by decide, h0_conn⟩
  have h01_spec : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) ∧
      1 ≤ (Finset.univ : Finset (Fin 2)).card ∧ (Finset.univ : Finset (Fin 2)).card ≤ 2 ∧
      (G.induce ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).Connected :=
    ⟨Finset.mem_univ 0, by decide, by decide, h01_conn⟩
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hrunt : 2 ≤ enumRootedConnectedRuntime 1 2 := by
    rw [enumRootedConnectedRuntime_def, enumRootedConnectedSteps_def]
    decide
  refine ⟨hdeg, hmem, fun C out hout ↦ ?_, fun C ↦ ?_⟩
  · have hsub : ({{0}, Finset.univ} : Finset (Finset (Fin 2))) ⊆ out := by
      intro W hW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl
      · exact (hout {0}).mpr h0_spec
      · exact (hout Finset.univ).mpr h01_spec
    have hcard : 2 ≤ out.card := by
      have hpair : ({{0}, Finset.univ} : Finset (Finset (Fin 2))).card = 2 := Finset.card_pair hne
      exact hpair.le.trans' (le_refl 2) |>.trans (Finset.card_le_card hsub)
    rw [Real.log_one, mul_zero, Real.exp_zero]
    exact_mod_cast (by omega : 1 < out.card)
  · rw [Real.log_one, mul_zero, Real.exp_zero]
    exact_mod_cast (by omega : 1 < enumRootedConnectedRuntime 1 2)

/-- **Disproof of `Δ = 1` case of `thm:hc_appx`** (`content/appendix.tex:792-796`):
on `G = (⊤ : SimpleGraph (Fin 2))` (`K₂`, `n = 2`, `Δ = 1`, `α = 1 / 2`, `λ = exp 22`,
`V_L = {0}`, `V_R = {1}`), all hypotheses of `thm:hc_appx` (including `G.edgeSet.Nonempty` and
`1 ≤ Δ`) hold, and `hc_appx_of_one_le_deg` supplies an FPRAS `alg` with runtime bounded by
`(n / ε) ^ (C₀ * (1 + log 1))`, yet `((n : ℝ) / ε) ^ (C * log 1) = 1 < 3 ≤ (alg.time ε ω : ℝ)`
for every `C : ℝ` (as well as `< alg'.time ε ω` for every `ProbAlg` `alg'` taking `≥ 2` steps). -/
theorem not_hc_appx_deg_one :
    let G : SimpleGraph (Fin 2) := ⊤
    let V_L : Finset (Fin 2) := {0}
    let V_R : Finset (Fin 2) := {1}
    let α : ℝ := 1 / 2
    let Δ : ℕ := 1
    let lam : ℝ := Real.exp 22
    let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
    let alg := hcApproxAlg G V_L V_R lam (Real.exp_pos 22)
      (by decide : ∀ v : Fin 2, G.degree v ≤ Δ)
    IsBipartiteAlphaExpander G V_L V_R α ∧
      G.edgeSet.Nonempty ∧
      1 ≤ Δ ∧ (∀ v, G.degree v ≤ Δ) ∧
      max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧
        (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}, Measurable (alg.out ε)) ∧
        (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
          IsRandEpsApprox μ (alg.out ε) (hcPartitionFunction G lam) ε.1) ∧
        (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
          (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
          (alg.time ε ω : ℝ) ≤
            ((Fintype.card (Fin 2) : ℝ) / ε.1) ^ (C₀ * (1 + Real.log (Δ : ℝ)))) ∧
        (∀ (C : ℝ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
          (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
          ((Fintype.card (Fin 2) : ℝ) / ε.1) ^ (C * Real.log (Δ : ℝ)) <
            (alg.time ε ω : ℝ))) ∧
      (∀ {Ω : Type*} (C : ℝ)
        (alg' : Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1} Ω ℝ),
        (∀ ε ω, 2 ≤ alg'.time ε ω) →
        ∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : Ω),
          ((Fintype.card (Fin 2) : ℝ) / ε.1) ^ (C * Real.log (Δ : ℝ)) <
            (alg'.time ε ω : ℝ)) := by
  intro G V_L V_R α Δ lam μ alg
  have hbip : G.IsBipartiteWith (V_L : Set (Fin 2)) (V_R : Set (Fin 2)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxL hxR ↦ by fin_cases x <;> simp_all [V_L, V_R], ?_⟩
    intro u v huv
    simp only [G, SimpleGraph.top_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all [V_L, V_R]
  have hexp_side : ∀ (A : Finset (Fin 2)), A.card = 1 →
      ∀ S : Finset (Fin 2), S ⊆ A → (S.card : ℝ) ≤ (A.card : ℝ) / 2 →
        (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := fun A hA S _ hsmall ↦ by
    have hS0 : S.card = 0 := by
      have hhalf : (S.card : ℝ) ≤ 1 / 2 := by
        rw [hA, Nat.cast_one] at hsmall
        exact hsmall
      have hnat : S.card < 1 := by exact_mod_cast (by linarith : (S.card : ℝ) < 1)
      omega
    rw [hS0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hexp : IsBipartiteAlphaExpander G V_L V_R α := by
    rw [isBipartiteAlphaExpander_def]
    exact ⟨by norm_num, by norm_num, hbip, by decide, by decide,
      hexp_side V_L (by decide), hexp_side V_R (by decide)⟩
  have hedge : G.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hdeg : ∀ v : Fin 2, G.degree v ≤ Δ := by decide
  have hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam := by
    have h1 : (Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α) ≤ Real.exp 22 := by
      have hpow : 1 / α = (2 : ℝ) := by dsimp only [α]; norm_num
      rw [hpow, Real.rpow_two]
      have hlt : Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8 < 4 := by
        have hΔ1 : (Δ : ℝ) = 1 := by norm_num [Δ]
        rw [hΔ1, one_pow, mul_one]
        exact (div_lt_iff₀ (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
      have hnn : 0 ≤ Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8 := by positivity
      have hsq : (Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ 2 < 16 := by nlinarith
      linarith [Real.add_one_le_exp (22 : ℝ)]
    have h2 : Real.exp (11 / α) ≤ lam := by
      have heq : (11 / α : ℝ) = 22 := by dsimp only [α]; norm_num
      rw [heq]
    exact max_le h1 h2
  obtain ⟨C₀, hC₀, hmain⟩ := hc_appx_of_one_le_deg
  obtain ⟨hmeas, hrand, htime, htime_ge⟩ :=
    hmain G V_L V_R hexp hedge le_rfl hdeg hlam
  have hrpow_one : ∀ (C : ℝ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}),
      ((Fintype.card (Fin 2) : ℝ) / ε.1) ^ (C * Real.log (Δ : ℝ)) = 1 := fun C ε ↦ by
    have hΔ1 : (Δ : ℝ) = 1 := by norm_num [Δ]
    rw [hΔ1, Real.log_one, mul_zero, Real.rpow_zero]
  refine ⟨hexp, hedge, le_rfl, hdeg, hlam,
    ⟨C₀, hC₀, hmeas, hrand, htime, fun C ε ω ↦ ?_⟩, fun {Ω} C alg' hge ε ω ↦ ?_⟩
  · rw [hrpow_one C ε]
    have h3 : 3 ≤ alg.time ε ω := htime_ge ε ω
    exact_mod_cast (by omega : 1 < alg.time ε ω)
  · rw [hrpow_one C ε]
    have h2 : 2 ≤ alg'.time ε ω := hge ε ω
    exact_mod_cast (by omega : 1 < alg'.time ε ω)

end ExpanderDisproofs

/-! ### 5. Joint Non-Vacuity of Repaired Theorems -/

section RepairedNonVacuity

/-- Joint non-vacuity for `StoppingMixing`: witnesses `exp_potential` and
`exp_potential_asymptotic` at `ε = 1 / 2` via `exp_potential_nonvacuous`, together with
`counterexample_to_coupling_theorem` at `n = 6` (`IsCycleAdjacent (1 : Fin 6) 0`). -/
theorem exp_potential_and_cycle_repaired_nonvacuous :
    (∃ (P : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel P)
      (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (C : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (_ : IsMarkovKernel C)
      (δ : Fin 2 → Fin 2 → ℝ) (d D κ η : ℝ),
      P.Invariant π ∧ (∀ x, 0 < P x {x}) ∧
      (∀ p, IsCoupling (C p) (P p.1) (P p.2)) ∧
      0 < d ∧ 2 * d ≤ D ∧
      (∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D)) ∧
      (∀ x y, δ x y = 0 ↔ x = y) ∧
      (∀ x y, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y) ∧
      0 < κ ∧ κ < 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ x y, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|}) ∧
      kernelMixingTime P π (1 / 2) ≤
        Nat.ceil (Real.exp 1 *
          ((Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ))) *
          Nat.ceil (max 0 (Real.log (1 / (1 / 2)))) ∧
      (kernelMixingTime P π (1 / 2) : ℝ) ≤
        68 * ((Real.log (D / d)) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ) *
          Real.log (1 / (1 / 2)))) ∧
    (IsCycleAdjacent (1 : Fin 6) 0 ∧
      cycleMetric (1 : Fin 6) 0 = 1 ∧
      (∫ p, cycleMetric p.1 p.2 ∂lazyCycleCouplingKernel 6 ((1 : Fin 6), 0)) =
        cycleMetric (1 : Fin 6) 0 ∧
      (lazyCycleCouplingKernel 6 ((1 : Fin 6), 0)).real
          {p | (0.999 : ℝ) * cycleMetric (1 : Fin 6) 0 ≤
            |cycleMetric p.1 p.2 - cycleMetric (1 : Fin 6) 0|} = 3 / 4) := by
  constructor
  · obtain ⟨P, _, π, _, C, _, δ, d, D, κ, η, hinv, hself, hcoup, hd, hdD, hrange, hzero,
      hdrift, hκ0, hκ1, hη0, hη1, hjump⟩ := exp_potential_nonvacuous
    have h1 := exp_potential hinv hcoup hd (by linarith) hrange hzero hdrift hκ0 ⟨hη0, hη1⟩ hjump
      (ε := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := exp_potential_asymptotic hinv hcoup hd hdD hrange hzero hdrift hκ0 ⟨hη0, hη1⟩
      hjump (ε := 1 / 2) ⟨by norm_num, le_rfl⟩
    exact ⟨P, inferInstance, π, inferInstance, C, inferInstance, δ, d, D, κ, η,
      hinv, hself, hcoup, hd, hdD, hrange, hzero, hdrift, hκ0, hκ1, hη0, hη1, hjump, h1, h2⟩
  · have hadj : IsCycleAdjacent (1 : Fin 6) 0 := by
      rw [isCycleAdjacent_def]
      exact ⟨by decide, Or.inl (by decide)⟩
    exact ⟨hadj, counterexample_to_coupling_theorem (n := 6) le_rfl hadj⟩

/-- Joint non-vacuity for `PolymerDynamics`: witnesses `markov_chain_mixing_nonvacuous` together
with the repaired mixing-time inequalities `mixing` and `markov_chain_mixing` at `ε = 1 / 2`. -/
theorem markov_chain_mixing_repaired_nonvacuous :
    ∃ (P : PolymerModel (Fin 2)) (Λ : CliqueCover P 2) (f : Fin 2 → ℝ),
      SatisfiesPMC P f ∧ 1 < partitionFunction P ∧ 1 < zMax P Λ ∧
      (∃! π : Measure (PolymerFamily P),
        IsProbabilityMeasure π ∧ (cliqueDynamicsKernel P Λ).Invariant π) ∧
      (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P) ∧
      (let zMin := sInf (Set.range (zWeight P Λ))
       let dMin := sInf (Set.range (deltaAtom P Λ f))
       let dMax := sSup (Set.range (deltaAtom P Λ f))
       (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) (1 / 2) : ℝ) ≤
         122 * ((2 : ℝ) ^ 3 / zMin *
           (Real.log ((2 : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 *
           max 1 (Real.log (1 / (1 / 2))))) ∧
      (let fMin := sInf (Set.range f)
       let fMax := sSup (Set.range f)
       (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) (1 / 2) : ℝ) ≤
         122 * ((2 : ℝ) ^ 3 * zMax P Λ *
           (Real.log ((2 : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin)) + 2 * Real.log 2) ^ 2 *
           max 1 (Real.log (1 / (1 / 2))))) := by
  obtain ⟨P, Λ, f, hpmc, hZ, hzMax, hinv⟩ := markov_chain_mixing_nonvacuous
  have hε : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hmix := mixing P Λ hpmc hε
  obtain ⟨huniq, _, hmc⟩ := markov_chain_mixing P Λ hpmc
  exact ⟨P, Λ, f, hpmc, hZ, hzMax, huniq, hinv, hmix, hmc hε⟩

/-- Joint non-vacuity for `ExpanderPolymers` and `BipartiteExpanders` on `K_{2,2}`
(`completeBipartiteGraph (Fin 2) (Fin 2)` with `α = 1 / 2`, `Δ = 2`, `λ = exp 22`): jointly
witnesses `bipartiteExpander_witness_k22`, `hc_alpha`, `hc_appx`, and `count_vertex` on `K_{2,2}`,
plus the exact-`k` witness on `K₂` (`ncard_setOf_connected_induce_top_fin_two_two`). -/
theorem expander_polymers_repaired_nonvacuous :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := completeBipartiteGraph (Fin 2) (Fin 2)
    let V_L : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inl
    let V_R : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inr
    let α : ℝ := 1 / 2
    let Δ : ℕ := 2
    let lam : ℝ := Real.exp 22
    (∃ (inst : DecidableRel G.Adj),
      let _ := inst
      ∃ (hsL : 2 ≤ V_L.card) (hsR : 2 ≤ V_R.card) (hlam_pos : 0 < lam),
        IsBipartiteAlphaExpander G V_L V_R α ∧
        G.edgeSet.Nonempty ∧
        2 ≤ Δ ∧ (∀ v, G.degree v ≤ Δ) ∧
        max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam ∧
        SatisfiesSPMC (hcPolymerModel G V_L hsL hlam_pos) (hcSizeFunction G V_L) ∧
        (∀ i, SatisfiesCTC (hcPolymerModel G V_L hsL hlam_pos)
          ((hcCliqueCover G V_L hsL hlam_pos).clique i) (hcSizeFunction G V_L)
          (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1) ∧
        SatisfiesSPMC (hcPolymerModel G V_R hsR hlam_pos) (hcSizeFunction G V_R) ∧
        (∀ i, SatisfiesCTC (hcPolymerModel G V_R hsR hlam_pos)
          ((hcCliqueCover G V_R hsR hlam_pos).clique i) (hcSizeFunction G V_R)
          (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1) ∧
        ((1 - Real.exp (-4 : ℝ)) * hcPartitionFunction G lam ≤
            (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
              (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ∧
          (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
              (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ≤
            (1 + Real.exp (-4 : ℝ)) * hcPartitionFunction G lam) ∧
        ({W : Set (Fin 2 ⊕ Fin 2) |
            Sum.inl 0 ∈ W ∧ W.ncard = 2 ∧ (G.induce W).Connected}.ncard : ℝ) ≤
          (Real.exp 1) ^ 2 * (Δ : ℝ) ^ (2 - 1) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi))) ∧
    ({W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard =
        1 ∧
      ({W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 2 * (1 : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi))) := by
  intro G V_L V_R α Δ lam
  obtain ⟨inst, hsL, hsR, hlam_pos, hexp, hedge, hΔ2, hdeg, hlam, hspmcL, hctcL,
    hspmcR, hctcR, hα⟩ := bipartiteExpander_witness_k22
  let _ := inst
  have hcnt_k22 :
      ({W : Set (Fin 2 ⊕ Fin 2) |
          Sum.inl 0 ∈ W ∧ W.ncard = 2 ∧ (G.induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 2 * (Δ : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) :=
    count_vertex (Sum.inl 0) hdeg (by norm_num)
  obtain ⟨_, hcnt_k2, _, hbd_k2⟩ := SimpleGraph.ncard_setOf_connected_induce_top_fin_two_two
  exact ⟨⟨inst, hsL, hsR, hlam_pos, hexp, hedge, hΔ2, hdeg, hlam, hspmcL, hctcL,
    hspmcR, hctcR, hα, hcnt_k22⟩, ⟨hcnt_k2, hbd_k2⟩⟩

/-- Combined non-vacuity summary confirming that the repaired theorems across `StoppingMixing`,
`PolymerDynamics`, `ExpanderPolymers`, and `BipartiteExpanders` are all jointly inhabited. -/
theorem repaired_theorems_nonvacuous :
    (∃ (P : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel P)
      (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (C : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (_ : IsMarkovKernel C)
      (δ : Fin 2 → Fin 2 → ℝ) (d D κ η : ℝ),
      P.Invariant π ∧ 0 < d ∧ 2 * d ≤ D ∧ 0 < κ ∧ κ < 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ p, IsCoupling (C p) (P p.1) (P p.2)) ∧
      (∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D)) ∧
      (∀ x y, δ x y = 0 ↔ x = y) ∧
      (∀ x y, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y) ∧
      (kernelMixingTime P π (1 / 2) : ℝ) ≤
        68 * ((Real.log (D / d)) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ) *
          Real.log (1 / (1 / 2)))) ∧
    (∃ (P : PolymerModel (Fin 2)) (Λ : CliqueCover P 2) (f : Fin 2 → ℝ),
      SatisfiesPMC P f ∧ 1 < partitionFunction P ∧ 1 < zMax P Λ ∧
      (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P)) ∧
    (∃ (C : ℝ), 0 < C ∧
      ∃ (inst : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj),
        let _ := inst
        ∃ (hdeg : ∀ v, (completeBipartiteGraph (Fin 2) (Fin 2)).degree v ≤ 2),
          let alg := hcApproxAlg (completeBipartiteGraph (Fin 2) (Fin 2))
            (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
            (Real.exp 22) (Real.exp_pos 22) hdeg
          (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
            IsRandEpsApprox (Measure.infinitePi fun _ : ℕ ↦
              uniformIcoMeasure.prod uniformIcoMeasure) (alg.out ε)
              (hcPartitionFunction (completeBipartiteGraph (Fin 2) (Fin 2)) (Real.exp 22))
              ε.1) ∧
          (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
            (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
            (alg.time ε ω : ℝ) ≤ ((4 : ℝ) / ε.1) ^ (C * Real.log 2))) := by
  obtain ⟨⟨P, hP, π, hπ, Ck, hCk, δ, d, D, κ, η, hinv, _, hcoup, hd, hdD, hrange, hzero,
    hdrift, hκ0, hκ1, hη0, hη1, _, _, hasymp⟩, _⟩ := exp_potential_and_cycle_repaired_nonvacuous
  obtain ⟨Pm, Λ, f, hpmc, hZ, hzMax, _, hinv_m, _, _⟩ := markov_chain_mixing_repaired_nonvacuous
  obtain ⟨⟨inst, _, _, _, hexp, hedge, hΔ2, hdeg, hlam, _, _, _, _, _, _⟩, _⟩ :=
    expander_polymers_repaired_nonvacuous
  let _ := inst
  obtain ⟨Cappx, hCappx, happx⟩ := hc_appx
  obtain ⟨_, hrand, htime⟩ :=
    happx (completeBipartiteGraph (Fin 2) (Fin 2)) (Finset.univ.image Sum.inl)
      (Finset.univ.image Sum.inr) hexp hedge hΔ2 hdeg hlam
  have hcard4 : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  rw [hcard4] at htime
  exact ⟨⟨P, hP, π, hπ, Ck, hCk, δ, d, D, κ, η, hinv, hd, hdD, hκ0, hκ1, hη0, hη1, hcoup,
      hrange, hzero, hdrift, hasymp⟩,
    ⟨Pm, Λ, f, hpmc, hZ, hzMax, hinv_m⟩, ⟨Cappx, hCappx, inst, hdeg, hrand, htime⟩⟩

end RepairedNonVacuity

end Papers.arxiv_2007_08293
