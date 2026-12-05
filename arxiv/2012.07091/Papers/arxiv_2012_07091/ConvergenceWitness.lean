module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Ghorbani, Reshad Hosseini, Seyed
   Pooya Shariatpanahi, Majid Nili Ahmadabadi, "Reinforcement Learning with Subspaces using Free
   Energy Paradigm", arXiv:2012.07091 (v1), https://arxiv.org/abs/2012.07091. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07091.Convergence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Non-Vacuity Witnesses for FETS under Perceptual Aliasing

Explicit two-state, two-action (`Fin 2`) MDP non-vacuity witnesses for the Free Energy Subspace
Selection (`FETS`) framework of Ghorbani et al. (`arXiv:2012.07091v1`), using only standard Lean
axioms:
- `PerceptualAliasingWitness`: static asymptotic witness demonstrating perceptual aliasing under
  $\Phi : \mathrm{Fin}\,2 \to \mathrm{Unit}$, strict free-energy dominance of the main space
  ($F^*(s, m_{\mathrm{Main}}) < F^*(s, m_{\mathrm{sub}})$), and recovery of the exact optimal
  policy and value vector `ProbabilityTheory.optValue`.
- `DynamicTrajectoryWitness`: end-to-end dynamic stochastic-trajectory witness instantiating
  `fets_converges_to_optimal_policy` on an infinite product probability space with asynchronous
  visit-count Q-learning and interval-belief Thompson sampling.

## Formalization Notes: None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace Papers.arxiv_2012_07091

/-! ### Static Non-Vacuity Witness: Two-State MDP with Perceptual Aliasing -/

section PerceptualAliasingWitness

/-- Transition kernel of a two-state, two-action MDP (`Fin 2`) with absorbing states
$P(\cdot \mid s, a) = \delta_s$. -/
def aliasedTwoStateP : Fin 2 → Fin 2 → PMF (Fin 2) := fun s _ ↦ PMF.pure s

/-- Definitional unfolding of `aliasedTwoStateP`. -/
lemma aliasedTwoStateP_def : aliasedTwoStateP = fun s _ ↦ PMF.pure s := (rfl)

/-- Evaluation of `aliasedTwoStateP` at state `s` and action `a`. -/
@[simp]
lemma aliasedTwoStateP_apply (s a : Fin 2) : aliasedTwoStateP s a = PMF.pure s := (rfl)

/-- Reward function of the two-state MDP (`R 0 0 = 2`, `R 0 1 = 0`, `R 1 0 = 0`,
`R 1 1 = 2`). -/
def aliasedTwoStateR : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = a then 2 else 0

/-- Definitional unfolding of `aliasedTwoStateR`. -/
lemma aliasedTwoStateR_def : aliasedTwoStateR = fun s a ↦ if s = a then 2 else 0 := (rfl)

/-- Evaluation of `aliasedTwoStateR` at state `s` and action `a`. -/
@[simp]
lemma aliasedTwoStateR_apply (s a : Fin 2) :
    aliasedTwoStateR s a = if s = a then 2 else 0 := (rfl)

/-- Collapsing `Fin 2` via `Φ : Fin 2 → Unit := fun _ ↦ ()` induces genuine perceptual aliasing
for the state-dependent optimal policy `fun s : Fin 2 ↦ s`. -/
theorem hasPerceptualAliasing_unit_proj :
    HasPerceptualAliasing (fun _ : Fin 2 ↦ ()) (fun s : Fin 2 ↦ s) :=
  hasPerceptualAliasing_iff.mpr ⟨0, 1, rfl, by decide⟩

/-- Closed-form optimal value vector $v^*(s) = 2 / (1 - \gamma)$ of the two-state MDP for
$0 \le \gamma < 1$. -/
theorem aliasedTwoState_optValue_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ =
      fun _ ↦ 2 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  symm; apply ProbabilityTheory.optValue_unique; ext s
  rw [ProbabilityTheory.optBellmanOp_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [ProbabilityTheory.bellmanActionVal_def]
    simp only [aliasedTwoStateP_apply, aliasedTwoStateR_apply, PMF.pure_apply,
      apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs
    · field_simp [h1γ.ne']; linarith
    · have hnonneg : 0 ≤ 2 / (1 - γ) := div_nonneg (by norm_num) h1γ.le
      have hle := mul_le_mul_of_nonneg_right hγ₁.le hnonneg; linarith
  · refine le_trans ?_ (Finset.le_sup' (fun a ↦ ProbabilityTheory.bellmanActionVal
      aliasedTwoStateP aliasedTwoStateR γ (fun _ ↦ 2 / (1 - γ)) s a) (Finset.mem_univ s))
    rw [ProbabilityTheory.bellmanActionVal_def]
    simp only [aliasedTwoStateP_apply, aliasedTwoStateR_apply, ite_true, PMF.pure_apply,
      apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    field_simp [h1γ.ne']; linarith

private lemma rpow_one_hundredth_le_one_tenth {p : ℝ} (hp : 1 / 2 ≤ p) :
    ((1 : ℝ) / 100) ^ p ≤ 1 / 10 := by
  have hstep := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num : (1 : ℝ) / 100 ≤ 1) hp
  have hsqrt : ((1 : ℝ) / 100) ^ ((1 : ℝ) / 2) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hstep.trans_eq hsqrt

/-- Explicit numerical free-energy gap at $\alpha = 4$, $\beta = 7$, $\epsilon = 1/10$,
$\xi = 1/100$: for any state $s \in \mathrm{Fin}\,2$ and any disagreeing action $a_{\mathrm{sub}}
\ne s$, the main space's optimal subspace free energy is strictly smaller than that of the
aliased subspace. -/
theorem aliasedTwoState_freeEnergy_main_lt_of_ne (s a_sub : Fin 2) (hne : a_sub ≠ s) :
    let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
    let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
    optimalSubspaceFreeEnergy (1 / 100) 4 7
        (epsilonGreedyPMF (1 / 10) hε₀ hε₁ s) (PMF.pure s) (PMF.pure s) <
      optimalSubspaceFreeEnergy (1 / 100) 4 7
        (epsilonGreedyPMF (1 / 10) hε₀ hε₁ a_sub) (PMF.pure a_sub) (PMF.pure s) := by
  dsimp only
  have hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
  have hξ₀ : (0 : ℝ) < 1 / 100 := by norm_num
  have hξ₁ : (1 : ℝ) / 100 ≤ 1 := by norm_num
  rw [optimalSubspaceFreeEnergy_lt_iff_partitionFn_lt (by norm_num)
    (epsilonGreedyPMF (1 / 10) hε₀ hε₁ s) (epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ s)
    (epsilonGreedyPMF (1 / 10) hε₀ hε₁ a_sub) (epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ a_sub)
    (PMF.pure s) (PMF.pure a_sub) (PMF.pure s),
    asymptotic_subspacePartitionFn_eq hξ₀ hξ₁ 4 (by norm_num) hε₀ hε₁ hne.symm,
    asymptotic_mainPartitionFn_eq hξ₀ hξ₁ 4 7 hε₀ hε₁ s]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hp1 := rpow_one_hundredth_le_one_tenth (p := (4 : ℝ) * (7 - 1) / 7) (by norm_num)
  have hp2 := rpow_one_hundredth_le_one_tenth (p := (4 : ℝ) / 7) (by norm_num)
  have hp3 : (0 : ℝ) ≤ ((1 : ℝ) / 100) ^ (4 : ℝ) := Real.rpow_nonneg (by norm_num) 4
  linarith

/-- End-to-end non-vacuity witness on `Fin 2`: at $\alpha = 4$, $\beta = 7$, $\epsilon = 1/10$,
$\xi = 1/100$, for any perceptually aliased subspace policy $\pi_{\mathrm{sub}} : \mathrm{Unit} \to
\mathrm{Fin}\,2$ projected via $\Phi(s) = ()$, FETS selects the optimal policy
$d_{\mathrm{FETS}}(s) = s$ and recovers `ProbabilityTheory.optValue`. -/
theorem aliasedTwoState_fets_recovers_optValue
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_sub : Unit → Fin 2) :
    let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
    let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
    let aStar : Fin 2 → Fin 2 → Fin 2 := fun m s ↦ if m = 0 then s else π_sub ()
    let d_fets : Fin 2 → Fin 2 := fun s ↦
      aStar (selectBestModel fun m ↦
        optimalSubspaceFreeEnergy (1 / 100) 4 7
          (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aStar m s))
          (PMF.pure (aStar m s)) (PMF.pure (aStar 0 s))) s
    d_fets = (fun s ↦ s) ∧
      ProbabilityTheory.policyValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ d_fets =
        ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ := by
  dsimp only
  have hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
  have hd_eq :
      (fun s : Fin 2 ↦
        (if (selectBestModel fun m : Fin 2 ↦
            optimalSubspaceFreeEnergy (1 / 100) 4 7
              (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (if m = 0 then s else π_sub ()))
              (PMF.pure (if m = 0 then s else π_sub ()))
              (PMF.pure (if (0 : Fin 2) = 0 then s else π_sub ()))) = 0 then
          s
        else π_sub ())) = fun s ↦ s := by
    funext s
    let F_models : Fin 2 → ℝ := fun m ↦
      optimalSubspaceFreeEnergy (1 / 100) 4 7
        (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (if m = 0 then s else π_sub ()))
        (PMF.pure (if m = 0 then s else π_sub ())) (PMF.pure s)
    change (if selectBestModel F_models = 0 then s else π_sub ()) = s
    by_cases hsub : π_sub () = s
    · have hcases : selectBestModel F_models = 0 ∨ selectBestModel F_models = 1 := by
        generalize selectBestModel F_models = i; fin_cases i <;> simp
      rcases hcases with hsel | hsel <;> simp [hsel, hsub]
    · have hsel : selectBestModel F_models = 0 := by
        apply selectBestModel_eq_of_lt; intro m hm; fin_cases m
        · exact absurd rfl hm
        · simpa [F_models] using aliasedTwoState_freeEnergy_main_lt_of_ne s (π_sub ()) hsub
      rw [hsel]; rfl
  refine ⟨hd_eq, ?_⟩
  rw [hd_eq]
  apply ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy
  rw [ProbabilityTheory.isGreedyPolicy_iff_forall]; intro s a
  rw [aliasedTwoState_optValue_eq hγ₀ hγ₁, ProbabilityTheory.bellmanActionVal_def,
    ProbabilityTheory.bellmanActionVal_def]
  simp only [aliasedTwoStateP_apply, aliasedTwoStateR_apply, ite_true, PMF.pure_apply,
    apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  split_ifs <;> norm_num

end PerceptualAliasingWitness

/-! ### Dynamic Stochastic-Trajectory Non-Vacuity Witness -/

section DynamicTrajectoryWitness

private abbrev witnessUnitMeasure : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure witnessUnitMeasure := ⟨by simp [Real.volume_Icc]⟩

private abbrev witnessProdMeasure : Measure (ℕ → ℝ) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ witnessUnitMeasure)

private abbrev witnessFiltration : Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ ℝ) _) :=
  MeasureTheory.Filtration.piLE (ι := ℕ) (X := fun _ ↦ ℝ)

private lemma witnessUnitMeasure_Iio_toReal (t : ℝ) :
    (witnessUnitMeasure (Set.Iio t)).toReal = max 0 (min 1 t) := by
  rw [Measure.restrict_apply measurableSet_Iio]
  rcases le_total t 0 with ht0 | ht0
  · have hinter : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]; intro hlt hx0; linarith
    rw [hinter, measure_empty, ENNReal.toReal_zero, max_eq_left ((min_le_right 1 t).trans ht0)]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · have hinter : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, (hxt.trans ht1).le⟩⟩
      rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0,
        max_eq_right (le_min zero_le_one ht0), min_eq_right ht1.le]
    · have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Iio t ∩ Set.Icc (0 : ℝ) 1 := fun x hx ↦
        ⟨hx.2.trans_le ht1, hx.1, hx.2.le⟩
      have hsup : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_right
      have hvol : MeasureTheory.volume (Set.Iio t ∩ Set.Icc (0 : ℝ) 1) = 1 :=
        le_antisymm ((measure_mono hsup).trans (by simp [Real.volume_Icc]))
          ((by simp [Real.volume_Ico] :
            (1 : ℝ≥0∞) ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1)).trans (measure_mono hsub))
      rw [hvol, ENNReal.toReal_one, max_eq_right (le_min zero_le_one ht0), min_eq_left ht1]

private lemma witnessUnitMeasure_Ici_toReal (t : ℝ) :
    (witnessUnitMeasure (Set.Ici t)).toReal = 1 - max 0 (min 1 t) := by
  have h1 : witnessUnitMeasure (Set.Ici t) = 1 - witnessUnitMeasure (Set.Iio t) := by
    rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]
  have hle : witnessUnitMeasure (Set.Iio t) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [h1, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    witnessUnitMeasure_Iio_toReal]

private lemma witnessBeliefVal_measurable (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s b : Fin 2) :
    Measurable (fun ωB : ℝ ↦ Q (s, b) + (1 / ((k : ℝ) + 1)) * ((b.val : ℝ) + 1) * ωB) :=
  measurable_const.add (measurable_const.mul measurable_id)

lemma aliasedTwoState_belief_ties (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s a b : Fin 2)
    (hab : a ≠ b) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      {ωB : ℝ | Q (s, a) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB =
        Q (s, b) + (1 / ((k : ℝ) + 1)) * ((b.val : ℝ) + 1) * ωB} = 0 := by
  let ca : ℝ := (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1)
  let cb : ℝ := (1 / ((k : ℝ) + 1)) * ((b.val : ℝ) + 1)
  have hne : ca - cb ≠ 0 := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hv : (a.val : ℝ) ≠ (b.val : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hab)
    dsimp only [ca, cb]; intro hzero
    rcases mul_eq_zero.mp (show (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) - (b.val : ℝ)) = 0 by
      linarith) with h1 | h2
    · exact hk.ne' h1
    · exact hv (sub_eq_zero.mp h2)
  refine measure_mono_null (t := {(Q (s, b) - Q (s, a)) / (ca - cb)}) (fun ωB hωB ↦ ?_)
    (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le)
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hωB ⊢
  rw [eq_div_iff hne]; dsimp only [ca, cb] at hωB ⊢; linarith

private def witnessTSPolicy (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : PMF (Fin 2) :=
  thompsonSamplingPMF witnessUnitMeasure
    (fun s' a ωB ↦ Q (s', a) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB) s
    (witnessBeliefVal_measurable k Q s) (aliasedTwoState_belief_ties k Q s)

private lemma toReal_witnessTSPolicy_zero (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    (witnessTSPolicy k Q s 0).toReal = max 0 (min 1 (((k : ℝ) + 1) * (Q (s, 0) - Q (s, 1)))) := by
  rw [witnessTSPolicy, toReal_thompsonSamplingPMF_apply, thompsonSamplingProb_def]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hev : strictMaximizerEvent
      (fun s' a ωB ↦ Q (s', a) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB) s 0 =
      Set.Iio (((k : ℝ) + 1) * (Q (s, 0) - Q (s, 1))) := by
    ext ωB
    simp only [mem_strictMaximizerEvent, Fin.forall_fin_two, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self, not_false_eq_true,
      forall_true_left, Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero, zero_add,
      one_add_one_eq_two, true_and, Set.mem_Iio]
    constructor
    · intro hlt; have h1 : (1 / ((k : ℝ) + 1)) * ωB < Q (s, 0) - Q (s, 1) := by linarith
      rwa [one_div, inv_mul_lt_iff₀ hk] at h1
    · intro hlt; have h1 : (1 / ((k : ℝ) + 1)) * ωB < Q (s, 0) - Q (s, 1) := by
        rwa [one_div, inv_mul_lt_iff₀ hk]
      linarith
  rw [hev, witnessUnitMeasure_Iio_toReal]

private def witnessGreedyAction (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : Fin 2 :=
  if Q (s, 1) ≤ Q (s, 0) then 0 else 1

private lemma witnessSubBeliefVal_measurable (k : ℕ) (b : Fin 2) :
    Measurable (fun ωB : ℝ ↦
      (if b = (0 : Fin 2) then (2 : ℝ) else 0) + (1 / ((k : ℝ) + 1)) * ((b.val : ℝ) + 1) * ωB) :=
  measurable_const.add (measurable_const.mul measurable_id)

private def witnessSubTSPolicy (k : ℕ) (s : Fin 2) : PMF (Fin 2) :=
  thompsonSamplingPMF witnessUnitMeasure
    (fun _ a ωB ↦
      (if a = (0 : Fin 2) then (2 : ℝ) else 0) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB)
    s (witnessSubBeliefVal_measurable k)
    (aliasedTwoState_belief_ties k (fun sa ↦ if sa.2 = 0 then 2 else 0) s)

private lemma toReal_witnessSubTSPolicy_one {k : ℕ} (hk : 2 ≤ k) (s : Fin 2) :
    (witnessSubTSPolicy k s 1).toReal = 0 := by
  rw [witnessSubTSPolicy, toReal_thompsonSamplingPMF_apply, thompsonSamplingProb_def]
  have hempty : strictMaximizerEvent
      (fun _ a ωB ↦
        (if a = (0 : Fin 2) then (2 : ℝ) else 0) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB)
      s 1 ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext ωB
    simp only [Set.mem_inter_iff, mem_strictMaximizerEvent, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hmax h0 h1
    have hlt := hmax 0 (by decide)
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Fin.val_zero, Nat.cast_zero,
      zero_add, mul_one, Fin.val_one, Nat.cast_one, one_add_one_eq_two] at hlt
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_ge
    have hmul : (1 / ((k : ℝ) + 1)) * 2 * ωB ≤ 2 / 3 := by nlinarith
    have hnn : 0 ≤ (1 / ((k : ℝ) + 1)) * ωB := by positivity
    linarith
  rw [Measure.restrict_apply' measurableSet_Icc, hempty, measure_empty, ENNReal.toReal_zero]

private def witnessFetsZeroProbAux (ξ : ℝ) (k : ℕ) (a₀ : Fin 2)
    (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
  (fetsStepDiscrete ξ 4 7 (0 : Fin 2)
    (fun m : Fin 2 ↦ epsilonGreedyPMF (1 / 10) hε₀ hε₁ (if m = 0 then a₀ else 0))
    (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ _)
    (fun m : Fin 2 ↦ if m = 0 then witnessTSPolicy k Q s else witnessSubTSPolicy k s) 0).toReal

private def witnessFetsZeroProb (ξ : ℝ) (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
  (fetsStepDiscrete ξ 4 7 (0 : Fin 2)
    (fun m : Fin 2 ↦ epsilonGreedyPMF (1 / 10) hε₀ hε₁
      (if m = 0 then witnessGreedyAction Q s else 0))
    (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ _)
    (fun m : Fin 2 ↦ if m = 0 then witnessTSPolicy k Q s else witnessSubTSPolicy k s) 0).toReal

private lemma witnessFetsZeroProb_eq_ite (ξ : ℝ) (k : ℕ) (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    witnessFetsZeroProb ξ k Q s =
      if Q (s, 1) ≤ Q (s, 0) then witnessFetsZeroProbAux ξ k 0 Q s
      else witnessFetsZeroProbAux ξ k 1 Q s := by
  by_cases h : Q (s, 1) ≤ Q (s, 0)
  · simp [witnessFetsZeroProb, witnessFetsZeroProbAux, witnessGreedyAction, h]
  · simp [witnessFetsZeroProb, witnessFetsZeroProbAux, witnessGreedyAction, h]

private lemma continuous_witnessTSPolicy (k : ℕ) (s a : Fin 2) :
    Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦ (witnessTSPolicy k Q s a).toReal) := by
  have h0 : Continuous (fun Q ↦ (witnessTSPolicy k Q s 0).toReal) := by
    simp_rw [toReal_witnessTSPolicy_zero]; fun_prop
  fin_cases a
  · exact h0
  · change Continuous fun Q ↦ (witnessTSPolicy k Q s 1).toReal
    have h1 : (fun Q ↦ (witnessTSPolicy k Q s 1).toReal) =
        fun Q ↦ 1 - (witnessTSPolicy k Q s 0).toReal := by
      funext Q; have hs := PMF.sum_toReal_eq_one (witnessTSPolicy k Q s)
      rw [Fin.sum_univ_two] at hs; linarith
    rw [h1]; exact continuous_const.sub h0

private lemma continuous_subspacePartitionFn_of_eff {ξ : ℝ} (k : ℕ) (s : Fin 2)
    (πB : PMF (Fin 2)) (πTS_m : (Fin 2 × Fin 2 → ℝ) → PMF (Fin 2))
    (hU : ∀ a : Fin 2, Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      effectiveUtility ξ 7 (πTS_m Q) (witnessTSPolicy k Q s) a)) :
    Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      subspacePartitionFn ξ 4 7 πB (πTS_m Q) (witnessTSPolicy k Q s)) := by
  simp_rw [subspacePartitionFn_def, priorPartitionFn_def, Fin.sum_univ_two]
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hU 0)))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hU 1))))

private lemma continuous_optimalSubspaceFreeEnergy_of_eff {ξ : ℝ} (k : ℕ) (s : Fin 2)
    (πB : PMF (Fin 2)) (hπB : ∀ a, πB a ≠ 0) (πTS_m : (Fin 2 × Fin 2 → ℝ) → PMF (Fin 2))
    (hU : ∀ a : Fin 2, Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      effectiveUtility ξ 7 (πTS_m Q) (witnessTSPolicy k Q s) a)) :
    Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      optimalSubspaceFreeEnergy ξ 4 7 πB (πTS_m Q) (witnessTSPolicy k Q s)) := by
  simp_rw [optimalSubspaceFreeEnergy_eq]
  exact continuous_const.mul ((continuous_subspacePartitionFn_of_eff k s πB πTS_m hU).log
    fun Q ↦ (subspacePartitionFn_pos ξ 4 7 πB hπB (πTS_m Q) (witnessTSPolicy k Q s)).ne')

private lemma continuous_optimalSubspaceWeight_of_eff {ξ : ℝ} (k : ℕ) (s : Fin 2)
    (πB : PMF (Fin 2)) (hπB : ∀ a, πB a ≠ 0) (πTS_m : (Fin 2 × Fin 2 → ℝ) → PMF (Fin 2))
    (hU : ∀ a : Fin 2, Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      effectiveUtility ξ 7 (πTS_m Q) (witnessTSPolicy k Q s) a)) :
    Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      optimalSubspaceWeight ξ 4 7 πB (πTS_m Q) (witnessTSPolicy k Q s) 0) := by
  simp_rw [optimalSubspaceWeight_def, priorGibbsWeight_def, ← subspacePartitionFn_def]
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hU 0)))).div
    (continuous_subspacePartitionFn_of_eff k s πB πTS_m hU)
    fun Q ↦ (subspacePartitionFn_pos ξ 4 7 πB hπB (πTS_m Q) (witnessTSPolicy k Q s)).ne'

private lemma choose_congr {M : Type*} {p q : M → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (h : p = q) : Classical.choose hp = Classical.choose hq := by
  subst h; rfl

private lemma selectBestModel_fin_two_eq (F₀ F₁ : ℝ) :
    selectBestModel (fun m : Fin 2 ↦ if m = 0 then F₀ else F₁) =
      if F₀ < F₁ then (0 : Fin 2) else if F₁ < F₀ then 1 else
        selectBestModel (fun _ : Fin 2 ↦ (0 : ℝ)) := by
  let F_models : Fin 2 → ℝ := fun m ↦ if m = 0 then F₀ else F₁
  change selectBestModel F_models = _
  rcases lt_trichotomy F₀ F₁ with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    apply selectBestModel_eq_of_lt; intro m hm; fin_cases m
    · exact absurd rfl hm
    · simpa [F_models] using hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    have hconst : ∀ m : Fin 2, F_models m = F₀ := fun m ↦ by fin_cases m <;> simp [F_models, heq]
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty F_models = F₀ := by
      refine le_antisymm ?_
        (Finset.le_inf' Finset.univ_nonempty F_models fun m _ ↦ (hconst m).ge)
      simp [hconst 0]
    have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      exact Finset.inf'_le (fun _ : Fin 2 ↦ (0 : ℝ)) (Finset.mem_univ (0 : Fin 2))
    rw [selectBestModel_def, selectBestModel_def]
    refine choose_congr _ _ (funext fun m ↦ propext ?_)
    simp only [Finset.mem_univ, true_and, hinf_eq, hconst m, hinf0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    apply selectBestModel_eq_of_lt; intro m hm; fin_cases m
    · simpa [F_models] using hgt
    · exact absurd rfl hm

private lemma measurable_witnessFetsZeroProbAux {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) (a₀ s : Fin 2) :
    Measurable (fun Q : Fin 2 × Fin 2 → ℝ ↦ witnessFetsZeroProbAux ξ k a₀ Q s) := by
  let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
  let πB₀ : PMF (Fin 2) := epsilonGreedyPMF (1 / 10) hε₀ hε₁ a₀
  let hπB₀ := epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ a₀
  let πB₁ : PMF (Fin 2) := epsilonGreedyPMF (1 / 10) hε₀ hε₁ (0 : Fin 2)
  let hπB₁ := epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ (0 : Fin 2)
  let F₀ : (Fin 2 × Fin 2 → ℝ) → ℝ := fun Q ↦
    optimalSubspaceFreeEnergy ξ 4 7 πB₀ (witnessTSPolicy k Q s) (witnessTSPolicy k Q s)
  let F₁ : (Fin 2 × Fin 2 → ℝ) → ℝ := fun Q ↦
    optimalSubspaceFreeEnergy ξ 4 7 πB₁ (witnessSubTSPolicy k s) (witnessTSPolicy k Q s)
  let w₀ : (Fin 2 × Fin 2 → ℝ) → ℝ := fun Q ↦
    optimalSubspaceWeight ξ 4 7 πB₀ (witnessTSPolicy k Q s) (witnessTSPolicy k Q s) 0
  let w₁ : (Fin 2 × Fin 2 → ℝ) → ℝ := fun Q ↦
    optimalSubspaceWeight ξ 4 7 πB₁ (witnessSubTSPolicy k s) (witnessTSPolicy k Q s) 0
  let m_tie : Fin 2 := selectBestModel (fun _ : Fin 2 ↦ (0 : ℝ))
  have heff₀ : ∀ a : Fin 2, Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      effectiveUtility ξ 7 (witnessTSPolicy k Q s) (witnessTSPolicy k Q s) a) := fun a ↦ by
    simp_rw [effectiveUtility_self, smoothedTSUtility_def, smoothedTSProb_def]
    exact ((continuous_witnessTSPolicy k s a).max continuous_const).log fun Q ↦
      (lt_of_lt_of_le hξ (le_max_right _ _)).ne'
  have heff₁ : ∀ a : Fin 2, Continuous (fun Q : Fin 2 × Fin 2 → ℝ ↦
      effectiveUtility ξ 7 (witnessSubTSPolicy k s) (witnessTSPolicy k Q s) a) := fun a ↦ by
    simp_rw [effectiveUtility_def, smoothedTSUtility_def, smoothedTSProb_def]
    refine continuous_const.sub (continuous_const.mul (continuous_const.sub ?_))
    exact ((continuous_witnessTSPolicy k s a).max continuous_const).log fun Q ↦
      (lt_of_lt_of_le hξ (le_max_right _ _)).ne'
  have hF₀ : Measurable F₀ :=
    (continuous_optimalSubspaceFreeEnergy_of_eff k s πB₀ hπB₀ _ heff₀).measurable
  have hF₁ : Measurable F₁ :=
    (continuous_optimalSubspaceFreeEnergy_of_eff k s πB₁ hπB₁ _ heff₁).measurable
  have hw₀ : Measurable w₀ :=
    (continuous_optimalSubspaceWeight_of_eff k s πB₀ hπB₀ _ heff₀).measurable
  have hw₁ : Measurable w₁ :=
    (continuous_optimalSubspaceWeight_of_eff k s πB₁ hπB₁ _ heff₁).measurable
  have heq : (fun Q : Fin 2 × Fin 2 → ℝ ↦ witnessFetsZeroProbAux ξ k a₀ Q s) =
      fun Q ↦ if F₀ Q < F₁ Q then w₀ Q else if F₁ Q < F₀ Q then w₁ Q else
        if m_tie = 0 then w₀ Q else w₁ Q := by
    funext Q
    dsimp only [witnessFetsZeroProbAux]
    rw [fetsStepDiscrete_def]; dsimp only
    rw [snd_freeEnergyEval]; simp_rw [fst_freeEnergyEval]; rw [toReal_optimalSubspacePMF_apply]
    simp only [ite_true]
    have hF_fun : (fun m : Fin 2 ↦ optimalSubspaceFreeEnergy ξ 4 7
        (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (if m = 0 then a₀ else 0))
        (if m = 0 then witnessTSPolicy k Q s else witnessSubTSPolicy k s)
        (witnessTSPolicy k Q s)) = fun m ↦ if m = 0 then F₀ Q else F₁ Q := by
      funext m; fin_cases m <;> rfl
    rw [hF_fun, selectBestModel_fin_two_eq]
    rcases lt_trichotomy (F₀ Q) (F₁ Q) with hlt | heq | hgt
    · simp only [hlt, ite_true]
      rfl
    · simp only [heq, lt_self_iff_false, ite_false]
      by_cases hm : m_tie = 0
      · dsimp only [m_tie] at hm ⊢; simp only [hm, ite_true]; rfl
      · dsimp only [m_tie] at hm ⊢; simp only [hm, ite_false]; rfl
    · simp only [not_lt_of_gt hgt, hgt, ite_false, ite_true, show (1 : Fin 2) ≠ 0 by decide]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt hF₀ hF₁) hw₀
    (Measurable.ite (measurableSet_lt hF₁ hF₀) hw₁ (if hm : m_tie = 0 then
      by simp only [hm, ite_true]; exact hw₀ else by simp only [hm, ite_false]; exact hw₁))

private lemma measurable_witnessFetsZeroProb {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) (s : Fin 2) :
    Measurable (fun Q : Fin 2 × Fin 2 → ℝ ↦ witnessFetsZeroProb ξ k Q s) := by
  simp_rw [witnessFetsZeroProb_eq_ite]
  exact Measurable.ite
    (measurableSet_le (measurable_pi_apply (s, 1)) (measurable_pi_apply (s, 0)))
    (measurable_witnessFetsZeroProbAux hξ k 0 s)
    (measurable_witnessFetsZeroProbAux hξ k 1 s)

private def witnessState (k : ℕ) (ω : ℕ → ℝ) : Fin 2 := if ω (2 * k) < 1 / 2 then 0 else 1

private def witnessTrajStep (ξ : ℝ) (ω : ℕ → ℝ) :
    ℕ → Fin 2 × (Fin 2 × Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℕ)
  | 0 => (if ω 1 < witnessFetsZeroProb ξ 0 (fun _ ↦ 0) (witnessState 0 ω) then 0 else 1,
      fun _ ↦ 0, fun _ ↦ 1)
  | k + 1 =>
    let st := witnessTrajStep ξ ω k
    let Q1 : Fin 2 × Fin 2 → ℝ := fun sa ↦
      st.2.1 sa + (if (witnessState k ω, st.1) = sa then (st.2.2 sa : ℝ)⁻¹ else 0) *
        (aliasedTwoStateR (witnessState k ω) st.1 +
          (1 / 2) * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ st.2.1 (witnessState k ω, a')) -
          st.2.1 sa)
    (if ω (2 * (k + 1) + 1) < witnessFetsZeroProb ξ (k + 1) Q1 (witnessState (k + 1) ω) then
      0 else 1, Q1, fun sa ↦ st.2.2 sa + if (witnessState k ω, st.1) = sa then 1 else 0)

/-- Action process for the dynamic two-state FETS trajectory witness. -/
def aliasedTwoStateFetsAction (ξ : ℝ) (k : ℕ) (ω : ℕ → ℝ) : Fin 2 := (witnessTrajStep ξ ω k).1

private lemma witnessTrajStep_counts_and_Q (ξ : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    (witnessTrajStep ξ ω k).2.2 =
      ProbabilityTheory.visitCount witnessState (aliasedTwoStateFetsAction ξ) k ω ∧
    (witnessTrajStep ξ ω k).2.1 =
      qLearningRewardIter (fun _ ↦ 0)
        (ProbabilityTheory.visitStepSize witnessState (aliasedTwoStateFetsAction ξ))
        (fun j ω' ↦ aliasedTwoStateR (witnessState j ω') (aliasedTwoStateFetsAction ξ j ω'))
        witnessState (1 / 2) k ω := by
  induction k with
  | zero => refine ⟨rfl, ?_⟩; ext sa; rw [qLearningRewardIter_zero]; rfl
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · ext sa
      rw [ProbabilityTheory.visitCount_apply, Finset.range_add_one, Finset.filter_insert]
      have hstep : (witnessTrajStep ξ ω (k + 1)).2.2 sa =
          (witnessTrajStep ξ ω k).2.2 sa +
            if (witnessState k ω, aliasedTwoStateFetsAction ξ k ω) = sa then 1 else 0 := rfl
      rw [hstep, ih.1, ProbabilityTheory.visitCount_apply]
      by_cases h : (witnessState k ω, aliasedTwoStateFetsAction ξ k ω) = sa
      · simp [h, add_comm]
      · simp [h]
    · ext sa; simp only [witnessTrajStep, aliasedTwoStateFetsAction, qLearningRewardIter_succ,
        ProbabilityTheory.visitStepSize_apply, ih.1, ih.2]; rfl

private lemma measurable_coord_witnessFiltration {i j : ℕ} (hij : j ≤ i) :
    Measurable[witnessFiltration i] (fun ω : ℕ → ℝ ↦ ω j) :=
  (measurable_pi_apply ⟨j, hij⟩).comp (comap_measurable (Preorder.restrictLe i))

private lemma measurable_witnessState (k : ℕ) :
    Measurable[witnessFiltration (2 * k)] (witnessState k) :=
  Measurable.ite (measurableSet_lt (measurable_coord_witnessFiltration le_rfl) measurable_const)
    measurable_const measurable_const

private lemma measurable_witnessFetsZeroProb_comp {ξ : ℝ} (hξ : 0 < ξ) (m n : ℕ)
    {Q : (ℕ → ℝ) → Fin 2 × Fin 2 → ℝ} (hQ : Measurable[witnessFiltration n] Q)
    {S : (ℕ → ℝ) → Fin 2} (hS : Measurable[witnessFiltration n] S) :
    Measurable[witnessFiltration n] (fun ω ↦ witnessFetsZeroProb ξ m (Q ω) (S ω)) := by
  have hm : Measurable (fun p : (Fin 2 × Fin 2 → ℝ) × Fin 2 ↦
      witnessFetsZeroProb ξ m p.1 p.2) := by
    have heq : (fun p : (Fin 2 × Fin 2 → ℝ) × Fin 2 ↦ witnessFetsZeroProb ξ m p.1 p.2) =
        fun p ↦ if p.2 = 0 then witnessFetsZeroProb ξ m p.1 0 else
          witnessFetsZeroProb ξ m p.1 1 := by
      funext ⟨Q, s⟩; fin_cases s <;> rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      ((measurable_witnessFetsZeroProb hξ m 0).comp measurable_fst)
      ((measurable_witnessFetsZeroProb hξ m 1).comp measurable_fst)
  exact hm.comp (hQ.prodMk hS)

private lemma measurable_witnessTrajStep {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    Measurable[witnessFiltration (2 * k)] (fun ω ↦ (witnessTrajStep ξ ω k).2.1) ∧
      Measurable[witnessFiltration (2 * k)] (fun ω ↦ (witnessTrajStep ξ ω k).2.2) ∧
      Measurable[witnessFiltration (2 * k + 1)] (aliasedTwoStateFetsAction ξ k) := by
  have hact : ∀ (m : ℕ) (Q : (ℕ → ℝ) → Fin 2 × Fin 2 → ℝ),
      Measurable[witnessFiltration (2 * m)] Q →
      Measurable[witnessFiltration (2 * m + 1)] (fun ω ↦
        if ω (2 * m + 1) < witnessFetsZeroProb ξ m (Q ω) (witnessState m ω) then
          (0 : Fin 2) else 1) := fun m Q hQ ↦
    Measurable.ite (measurableSet_lt (measurable_coord_witnessFiltration le_rfl)
      (measurable_witnessFetsZeroProb_comp hξ m (2 * m + 1)
        (hQ.mono (witnessFiltration.mono (by omega)) le_rfl)
        ((measurable_witnessState m).mono (witnessFiltration.mono (by omega)) le_rfl)))
      measurable_const measurable_const
  induction k with
  | zero => exact ⟨measurable_const, measurable_const, hact 0 (fun _ _ ↦ 0) measurable_const⟩
  | succ k ih =>
    obtain ⟨hQ_prev, hN_prev, hA_prev⟩ := ih
    have hmono1 := witnessFiltration.mono (show 2 * k ≤ 2 * (k + 1) by omega)
    have hQk := hQ_prev.mono hmono1 le_rfl; have hNk := hN_prev.mono hmono1 le_rfl
    have hSk := (measurable_witnessState k).mono hmono1 le_rfl
    have hAk := hA_prev.mono (witnessFiltration.mono (show 2 * k + 1 ≤ 2 * (k + 1) by omega)) le_rfl
    have hN_next : Measurable[witnessFiltration (2 * (k + 1))]
        (fun ω ↦ (witnessTrajStep ξ ω (k + 1)).2.2) := by
      rw [@measurable_pi_iff _ _ _ (witnessFiltration (2 * (k + 1)))]
      intro sa
      exact ((@measurable_pi_iff _ _ _ (witnessFiltration (2 * (k + 1)))).mp hNk sa).add
        (Measurable.ite ((hSk.prodMk hAk) (measurableSet_singleton sa))
          measurable_const measurable_const)
    have hQ_next : Measurable[witnessFiltration (2 * (k + 1))]
        (fun ω ↦ (witnessTrajStep ξ ω (k + 1)).2.1) := by
      rw [@measurable_pi_iff _ _ _ (witnessFiltration (2 * (k + 1)))]; intro sa
      have hsup_eq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ (witnessTrajStep ξ ω k).2.1 (witnessState k ω, a'))) =
          fun ω ↦ max ((witnessTrajStep ξ ω k).2.1 (witnessState k ω, 0))
            ((witnessTrajStep ξ ω k).2.1 (witnessState k ω, 1)) := by
        funext ω
        refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_)
          (max_le
            (Finset.le_sup' (fun a' : Fin 2 ↦ (witnessTrajStep ξ ω k).2.1 (witnessState k ω, a'))
              (Finset.mem_univ (0 : Fin 2)))
            (Finset.le_sup' (fun a' : Fin 2 ↦ (witnessTrajStep ξ ω k).2.1 (witnessState k ω, a'))
              (Finset.mem_univ (1 : Fin 2))))
        fin_cases a
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hev : ∀ a : Fin 2, Measurable[witnessFiltration (2 * (k + 1))]
          (fun ω ↦ (witnessTrajStep ξ ω k).2.1 (witnessState k ω, a)) := fun a ↦
        (continuous_prod_of_discrete_right (f := fun p : (Fin 2 × Fin 2 → ℝ) × Fin 2 ↦
          p.1 (p.2, a)) |>.mpr fun s ↦ continuous_apply (s, a)).measurable.comp
            (hQk.prodMk hSk)
      have hQsa := (@measurable_pi_iff _ _ _ (witnessFiltration (2 * (k + 1)))).mp hQk sa
      have hcnt : Measurable[witnessFiltration (2 * (k + 1))]
          (fun ω ↦ ((witnessTrajStep ξ ω k).2.2 sa : ℝ)⁻¹) :=
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          ((@measurable_pi_iff _ _ _ (witnessFiltration (2 * (k + 1)))).mp hNk sa)).inv
      exact hQsa.add ((Measurable.ite ((hSk.prodMk hAk) (measurableSet_singleton sa))
        hcnt measurable_const).mul
        (((Measurable.ite (measurableSet_eq_fun hSk hAk) measurable_const measurable_const).add
          (measurable_const.mul (by rw [hsup_eq]; exact (hev 0).max (hev 1)))).sub hQsa))
    exact ⟨hQ_next, hN_next, hact (k + 1) _ hQ_next⟩

private lemma indep_coord_witnessFiltration {i j : ℕ} (hij : i < j) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance)
      (witnessFiltration i) witnessProdMeasure := by
  have hpi : witnessFiltration i =
      ⨆ k ∈ Set.Iic i, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance := by
    change MeasurableSpace.pi.comap (Preorder.restrictLe i) = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_subtype]
    refine iSup_congr fun k ↦ iSup_congr fun hk ↦ ?_
    rw [MeasurableSpace.comap_comp]; rfl
  have hsing : MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance =
      ⨆ k ∈ ({j} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance := by simp
  rw [hsing, hpi]
  refine ProbabilityTheory.indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le)
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessUnitMeasure)
      fun _ ↦ measurable_id) ?_
  rw [Set.disjoint_singleton_left, Set.mem_Iic]; exact not_le.mpr hij

private lemma condExp_restrictLe_coord_ae_eq {i j : ℕ} (hij : i < j)
    {F : (Set.Iic i → ℝ) × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    witnessProdMeasure[fun ω ↦ F (Preorder.restrictLe i ω, ω j) | witnessFiltration i] =ᵐ[
      witnessProdMeasure] fun ω ↦ ∫ y, F (Preorder.restrictLe i ω, y) ∂witnessUnitMeasure := by
  let X₀ : (ℕ → ℝ) → (Set.Iic i → ℝ) := Preorder.restrictLe i
  let Y : (ℕ → ℝ) → ℝ := fun ω ↦ ω j
  let G : (Set.Iic i → ℝ) → ℝ := fun x ↦ ∫ y, F (x, y) ∂witnessUnitMeasure
  have hX₀ : Measurable X₀ := Preorder.measurable_restrictLe i
  have hY : Measurable Y := measurable_pi_apply j
  have hmapProd : witnessProdMeasure.map (fun ω ↦ (X₀ ω, Y ω)) =
      (witnessProdMeasure.map X₀).prod witnessUnitMeasure := by
    have hmapY : witnessProdMeasure.map Y = witnessUnitMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ witnessUnitMeasure) j
    rw [← hmapY]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hX₀.aemeasurable hY.aemeasurable).mp (indep_coord_witnessFiltration hij).symm
  have hG_meas : Measurable G := by
    let c : ℝ := max C 0
    have hnn : ∀ p, 0 ≤ F p + c := fun p ↦ by
      have := (abs_le.mp (hC p)).1; have := le_max_left C 0; linarith
    have hint : ∀ x, Integrable (fun y ↦ F (x, y)) witnessUnitMeasure := fun x ↦
      Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hC _)
    have heq : G =
      fun x ↦ (∫⁻ y, ENNReal.ofReal (F (x, y) + c) ∂witnessUnitMeasure).toReal - c := by
      funext x; dsimp only [G]
      have hpos_int : ∫ y, (F (x, y) + c) ∂witnessUnitMeasure =
          (∫⁻ y, ENNReal.ofReal (F (x, y) + c) ∂witnessUnitMeasure).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ hnn (x, y))
          ((hF.comp (measurable_const.prodMk measurable_id)).add
            measurable_const).aestronglyMeasurable
      rw [integral_add (hint x) (integrable_const c), integral_const] at hpos_int
      simp only [probReal_univ, one_smul] at hpos_int
      linarith
    rw [heq]
    exact (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
      (hF.add measurable_const))).ennreal_toReal.sub measurable_const
  have hG_sm : StronglyMeasurable G := hG_meas.stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ F (X₀ ω, Y ω)) witnessProdMeasure :=
    Integrable.of_bound (hF.comp (hX₀.prodMk hY)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)
  have hG_int : Integrable (fun ω ↦ G (X₀ ω)) witnessProdMeasure :=
    Integrable.of_bound (hG_sm.comp_measurable hX₀).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun ω ↦ (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (Eventually.of_forall fun y ↦ (hC _).trans (le_max_left C 0))).trans_eq (by simp)))
  have hGX₀_meas : Measurable[witnessFiltration i] (fun ω ↦ G (X₀ ω)) :=
    hG_meas.comp (@comap_measurable (ℕ → ℝ) (Set.Iic i → ℝ) MeasurableSpace.pi
      (Preorder.restrictLe i))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (witnessFiltration.le i) hf_int
    (fun s _ _ ↦ hG_int.integrableOn) (fun s hs _ ↦ ?_)
    hGX₀_meas.stronglyMeasurable.aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hF_map_int : IntegrableOn F (t ×ˢ Set.univ)
      ((witnessProdMeasure.map X₀).prod witnessUnitMeasure) :=
    (Integrable.of_bound hF.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p)).integrableOn
  have hG_eq : G = fun x ↦ ∫ y in Set.univ, F (x, y) ∂witnessUnitMeasure :=
    funext fun x ↦ (setIntegral_univ (f := fun y ↦ F (x, y)) (μ := witnessUnitMeasure)).symm
  have hpre : (fun x ↦ (X₀ x, Y x)) ⁻¹' (t ×ˢ Set.univ) = Preorder.restrictLe i ⁻¹' t := by
    ext x; simp [X₀]
  rw [← setIntegral_map ht hG_sm.aestronglyMeasurable hX₀.aemeasurable, hG_eq,
    ← setIntegral_prod F hF_map_int, ← hmapProd,
    setIntegral_map (ht.prod MeasurableSet.univ) hF.aestronglyMeasurable
      (hX₀.aemeasurable.prodMk hY.aemeasurable), hpre]

private lemma witnessState_ae_infinite :
    ∀ᵐ ω ∂witnessProdMeasure, ∀ s : Fin 2, {k : ℕ | witnessState k ω = s}.Infinite := by
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun k ↦ witnessFiltration (2 * k)
      mono' := fun i j hij ↦ witnessFiltration.mono (by omega)
      le' := fun k ↦ witnessFiltration.le (2 * k) }
  refine ae_infinite_state_visits_of_uniform_reachability (ℱ := ℱ)
    (fun k s ↦ measurable_witnessState k (measurableSet_singleton s))
    ⟨1, le_rfl, 1 / 2, by norm_num, fun k s ↦ ?_⟩
  let f : (ℕ → ℝ) → ℝ := {ω | witnessState (k + 1) ω = s}.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω (2 * (k + 1)))
      inferInstance] f := stronglyMeasurable_const.indicator
    ⟨{x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = s},
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const) (measurableSet_singleton s), rfl⟩
  filter_upwards [condExp_indep_eq ((measurable_pi_apply (2 * (k + 1))).comap_le) (ℱ.le k) hf_meas
    (indep_coord_witnessFiltration (i := 2 * k) (j := 2 * (k + 1)) (by omega))] with ω hω
  change 1 / 2 ≤ witnessProdMeasure[f | ℱ k] ω
  have hset_eq : {ω : ℕ → ℝ | witnessState (k + 1) ω = s} =
      (fun ω : ℕ → ℝ ↦ ω (2 * (k + 1))) ⁻¹'
        {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = s} := rfl
  have hm_set : MeasurableSet {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = s} :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const) (measurableSet_singleton s)
  have hint : ∫ x, f x ∂witnessProdMeasure =
      (witnessUnitMeasure {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = s}).toReal := by
    have hind_eq : f = ((fun ω : ℕ → ℝ ↦ ω (2 * (k + 1))) ⁻¹'
        {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = s}).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [hind_eq, integral_indicator_const _ ((measurable_pi_apply (2 * (k + 1))) hm_set),
      smul_eq_mul, mul_one, Measure.real_def]
    rw [← Measure.map_apply (measurable_pi_apply (2 * (k + 1))) hm_set,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ witnessUnitMeasure) (2 * (k + 1))]
  rw [hω, hint]
  rcases s with ⟨_ | _ | n, hn⟩
  · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [h0, show {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = 0} = Set.Iio (1 / 2) by
      ext x; simp, witnessUnitMeasure_Iio_toReal]; norm_num
  · have h1 : (⟨0 + 1, hn⟩ : Fin 2) = 1 := rfl
    rw [h1, show {x : ℝ | (if x < 1 / 2 then (0 : Fin 2) else 1) = 1} = Set.Ici (1 / 2) by
      ext x; simp, witnessUnitMeasure_Ici_toReal]; norm_num
  · omega

private lemma witnessAction_condExp {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) (a : Fin 2) :
    witnessProdMeasure[{ω' | aliasedTwoStateFetsAction ξ k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration (2 * k)] =ᵐ[witnessProdMeasure] fun ω ↦
      let p0 := witnessFetsZeroProb ξ k (witnessTrajStep ξ ω k).2.1 (witnessState k ω)
      if a = 0 then p0 else 1 - p0 := by
  let g : (ℕ → ℝ) → ℝ := fun ω ↦
    witnessFetsZeroProb ξ k (witnessTrajStep ξ ω k).2.1 (witnessState k ω)
  have hg_meas : Measurable[witnessFiltration (2 * k)] g :=
    measurable_witnessFetsZeroProb_comp hξ k (2 * k)
      (measurable_witnessTrajStep hξ k).1 (measurable_witnessState k)
  obtain ⟨q, hq_meas, hq_eq⟩ := hg_meas.exists_eq_measurable_comp
  let F : (Set.Iic (2 * k) → ℝ) × ℝ → ℝ := fun p ↦
    if (if p.2 < q p.1 then (0 : Fin 2) else 1) = a then 1 else 0
  have hF_meas : Measurable F := Measurable.ite
    ((Measurable.ite (measurableSet_lt measurable_snd (hq_meas.comp measurable_fst))
      measurable_const measurable_const) (measurableSet_singleton a))
    measurable_const measurable_const
  have hF_eq : {ω' | aliasedTwoStateFetsAction ξ k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ F (Preorder.restrictLe (2 * k) ω, ω (2 * k + 1)) := by
    funext ω; have hgω : g ω = q (Preorder.restrictLe (2 * k) ω) := congrFun hq_eq ω
    have hval : (witnessTrajStep ξ ω k).1 = if ω (2 * k + 1) < g ω then (0 : Fin 2) else 1 := by
      cases k with
      | zero => simp [witnessTrajStep, g]
      | succ m => simp [witnessTrajStep, g]
    dsimp only [F, Set.indicator, Set.mem_ofPred_eq, aliasedTwoStateFetsAction]
    by_cases h1 : (if ω (2 * k + 1) < q (Preorder.restrictLe (2 * k) ω) then (0 : Fin 2) else 1) = a
    · have h2 : (witnessTrajStep ξ ω k).1 = a := by rwa [hval, hgω]
      simp [h1, h2]
    · have h2 : (witnessTrajStep ξ ω k).1 ≠ a := by rwa [hval, hgω]
      simp [h1, h2]
  rw [hF_eq]
  filter_upwards [condExp_restrictLe_coord_ae_eq (i := 2 * k) (j := 2 * k + 1) (by omega)
    hF_meas (C := 1) fun p ↦ by dsimp only [F]; split_ifs <;> norm_num] with ω hω
  rw [hω]
  have hgω : q (Preorder.restrictLe (2 * k) ω) = g ω := (congrFun hq_eq ω).symm
  have hq_bounds : 0 ≤ q (Preorder.restrictLe (2 * k) ω) ∧
      q (Preorder.restrictLe (2 * k) ω) ≤ 1 := by
    rw [hgω]; exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ 0)).trans_eq ENNReal.toReal_one⟩
  rcases a with ⟨_ | _ | n, hn⟩
  · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    have hset : (fun y ↦ F (Preorder.restrictLe (2 * k) ω, y)) =
        (Set.Iio (q (Preorder.restrictLe (2 * k) ω))).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y; dsimp only [F, Set.indicator]; rw [h0]
      by_cases hlt : y < q (Preorder.restrictLe (2 * k) ω)
      · simp [hlt]
      · simp [hlt, show (1 : Fin 2) ≠ 0 by decide]
    rw [h0, hset, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one,
      Measure.real_def, witnessUnitMeasure_Iio_toReal, min_eq_right hq_bounds.2,
      max_eq_right hq_bounds.1, hgω]; rfl
  · have h1 : (⟨0 + 1, hn⟩ : Fin 2) = 1 := rfl
    have hset : (fun y ↦ F (Preorder.restrictLe (2 * k) ω, y)) =
        (Set.Ici (q (Preorder.restrictLe (2 * k) ω))).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y; dsimp only [F, Set.indicator]; rw [h1]
      by_cases hlt : y < q (Preorder.restrictLe (2 * k) ω)
      · simp [hlt, show (0 : Fin 2) ≠ 1 by decide]
      · simp [hlt, le_of_not_gt hlt]
    rw [h1, hset, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
      Measure.real_def, witnessUnitMeasure_Ici_toReal, min_eq_right hq_bounds.2,
      max_eq_right hq_bounds.1, hgω]; rfl
  · omega

private lemma witnessBelief_conc (Q : ℕ → (ℕ → ℝ) → Fin 2 × Fin 2 → ℝ) (ω : ℕ → ℝ)
    (s a : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ (witnessUnitMeasure {ωB : ℝ | δ ≤ |(Q k ω (s, a) +
      (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB) - Q k ω (s, a)|}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hscale : (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) < δ := by
    have ha : (a.val : ℝ) + 1 ≤ 2 := by fin_cases a <;> norm_num
    have hmul : 2 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp
      (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk))
    rw [one_div, inv_mul_lt_iff₀ hk_pos]; linarith
  have hempty : {ωB : ℝ | δ ≤ |(Q k ω (s, a) +
      (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB) - Q k ω (s, a)|} ∩
      Set.Icc (0 : ℝ) 1 = ∅ := by
    ext ωB; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, add_sub_cancel_left, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hge h0; by_contra h1; push Not at h1
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1)),
      abs_of_nonneg h0] at hge
    have hle := mul_le_of_le_one_right (by positivity : 0 ≤
      (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1)) h1
    linarith
  dsimp only
  rw [Measure.restrict_apply' measurableSet_Icc, hempty, measure_empty, ENNReal.toReal_zero]

/-- End-to-end dynamic stochastic-trajectory non-vacuity witness instantiating
`fets_converges_to_optimal_policy` (`Theorem 1`) on the absorbing two-state MDP
`aliasedTwoStateP`, `aliasedTwoStateR` over `Ω = ℕ → ℝ` with i.i.d. uniform `[0, 1]` coordinates,
filtration `Filtration.piLE`, and interval-perturbed Thompson sampling beliefs. -/
theorem aliasedTwoState_fets_dynamic_convergence_witness :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 ∧ ∀ ξ ∈ Set.Ioo 0 ξ₀,
      let Ω := ℕ → ℝ
      let μ : Measure Ω := MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      let Ω_B := ℝ
      let ℙ_B : Measure Ω_B := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
      have : IsProbabilityMeasure ℙ_B := ⟨by simp [ℙ_B]⟩
      let S_proc : ℕ → Ω → Fin 2 := fun k ω ↦ if ω (2 * k) < 1 / 2 then 0 else 1
      let A_proc : ℕ → Ω → Fin 2 := aliasedTwoStateFetsAction ξ
      let S' : ℕ → Ω → Fin 2 := S_proc
      let R_samp : ℕ → Ω → ℝ := fun k ω ↦ aliasedTwoStateR (S_proc k ω) (A_proc k ω)
      let Q_main := qLearningRewardIter (fun _ ↦ 0)
        (ProbabilityTheory.visitStepSize S_proc A_proc) R_samp S' (1 / 2)
      let B_main : ℕ → Ω → Fin 2 → Fin 2 → Ω_B → ℝ := fun k ω s a ωB ↦
        Q_main k ω (s, a) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB
      have hB_meas : ∀ k ω s b, Measurable (B_main k ω s b) := fun k ω s b ↦
        measurable_const.add (measurable_const.mul measurable_id)
      have hB_ties : ∀ k ω s a b, a ≠ b →
          ℙ_B {ωB | B_main k ω s a ωB = B_main k ω s b ωB} = 0 := fun k ω s a b hab ↦
        aliasedTwoState_belief_ties k _ s a b hab
      let B_sub : ℕ → Fin 2 → Fin 2 → Ω_B → ℝ := fun k _ a ωB ↦
        (if a = (0 : Fin 2) then 2 else 0) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB
      have hB_sub_meas : ∀ k s b, Measurable (B_sub k s b) := fun _ _ _ ↦
        measurable_const.add (measurable_const.mul measurable_id)
      have hB_sub_ties : ∀ k s a b, a ≠ b →
          ℙ_B {ωB | B_sub k s a ωB = B_sub k s b ωB} = 0 := fun k s a b hab ↦
        aliasedTwoState_belief_ties k (fun sa ↦ if sa.2 = 0 then 2 else 0) s a b hab
      have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      let hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
      let hε₁ : (1 : ℝ) / 10 ≤ 1 := by norm_num
      let aB : ℕ → Ω → Fin 2 → Fin 2 → Fin 2 := fun k ω m s ↦
        if m = 0 then (if Q_main k ω (s, 1) ≤ Q_main k ω (s, 0) then 0 else 1) else 0
      let πTS : ℕ → Ω → Fin 2 → Fin 2 → PMF (Fin 2) := fun k ω m s ↦
        if m = 0 then thompsonSamplingPMF ℙ_B (B_main k ω) s (hB_meas k ω s) (hB_ties k ω s)
        else thompsonSamplingPMF ℙ_B (B_sub k) s (hB_sub_meas k s) (hB_sub_ties k s)
      ∀ᵐ ω ∂μ,
        let π_fets : ℕ → Fin 2 → PMF (Fin 2) := fun k s ↦ fetsStepDiscrete ξ 4 7 (0 : Fin 2)
          (fun m ↦ epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aB k ω m s))
          (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) hε₀ hε₁ (aB k ω m s)) (fun m ↦ πTS k ω m s)
        (∀ sa : Fin 2 × Fin 2, {k : ℕ | (S_proc k ω, A_proc k ω) = sa}.Infinite) ∧
        (∀ s a, Tendsto (fun k ↦ Q_main k ω (s, a)) atTop
          (𝓝 (ProbabilityTheory.bellmanActionVal aliasedTwoStateP aliasedTwoStateR (1 / 2)
            (ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁) s a))) ∧
        (∀ s a, ProbabilityTheory.bellmanActionVal aliasedTwoStateP aliasedTwoStateR (1 / 2)
            (ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁) s a <
          ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ s →
          Tendsto (fun k ↦ (πTS k ω (0 : Fin 2) s a).toReal) atTop (𝓝 0)) ∧
        (∀ᶠ k in atTop,
          (∀ d : Fin 2 → Fin 2,
            (∀ s a, (π_fets k s a).toReal ≤ (π_fets k s (d s)).toReal) →
            ProbabilityTheory.IsGreedyPolicy aliasedTwoStateP aliasedTwoStateR (1 / 2)
              (ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁) d ∧
            ProbabilityTheory.policyValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ d =
              ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁) ∧
          (∀ s m, (∀ a, ProbabilityTheory.bellmanActionVal aliasedTwoStateP aliasedTwoStateR
              (1 / 2) (ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁) s a =
              ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR hγ₀ hγ₁ s →
              (πTS k ω m s a).toReal ≤ ξ) →
            optimalSubspaceFreeEnergy ξ 4 7
              (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aB k ω (0 : Fin 2) s))
              (πTS k ω (0 : Fin 2) s) (πTS k ω (0 : Fin 2) s) <
            optimalSubspaceFreeEnergy ξ 4 7
              (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aB k ω m s))
              (πTS k ω m s) (πTS k ω (0 : Fin 2) s))) ∧
        (∀ᶠ k in atTop,
          optimalSubspaceFreeEnergy ξ 4 7
            (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aB k ω 0 1))
            (πTS k ω 0 1) (πTS k ω 0 1) <
          optimalSubspaceFreeEnergy ξ 4 7
            (epsilonGreedyPMF (1 / 10) hε₀ hε₁ (aB k ω 1 1))
            (πTS k ω 1 1) (πTS k ω 0 1)) := by
  obtain ⟨ξ₀, hξ₀, hξ₁_le, hconv⟩ := fets_converges_to_optimal_policy
    aliasedTwoStateP aliasedTwoStateR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (1 : ℝ) < 7) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) (0 : Fin 2)
  refine ⟨ξ₀, hξ₀, hξ₁_le, fun ξ hξ ↦ ?_⟩
  dsimp only
  let Q_iter := qLearningRewardIter (fun _ ↦ 0)
    (ProbabilityTheory.visitStepSize witnessState (aliasedTwoStateFetsAction ξ))
    (fun j ω' ↦ aliasedTwoStateR (witnessState j ω') (aliasedTwoStateFetsAction ξ j ω'))
    witnessState (1 / 2)
  let π_step := fun k ω s ↦ thompsonSamplingPMF witnessUnitMeasure
    (fun s' b ωB ↦ Q_iter k ω (s', b) + (1 / ((k : ℝ) + 1)) * ((b.val : ℝ) + 1) * ωB) s
    (witnessBeliefVal_measurable k _ s) (aliasedTwoState_belief_ties k _ s)
  have hS_meas : ∀ k s, MeasurableSet[witnessFiltration (2 * k)] {ω | witnessState k ω = s} :=
    fun k s ↦ measurable_witnessState k (measurableSet_singleton s)
  have hA_meas : ∀ k a,
      MeasurableSet[witnessFiltration (2 * k + 1)] {ω | aliasedTwoStateFetsAction ξ k ω = a} :=
    fun k a ↦ (measurable_witnessTrajStep hξ.1 k).2.2 (measurableSet_singleton a)
  have hR_sm : ∀ k, StronglyMeasurable[witnessFiltration (2 * k + 1)]
      (fun ω ↦ aliasedTwoStateR (witnessState k ω) (aliasedTwoStateFetsAction ξ k ω)) := fun k ↦
    (Measurable.ite (measurableSet_eq_fun
      ((measurable_witnessState k).mono (witnessFiltration.mono (by omega)) le_rfl)
      (measurable_witnessTrajStep hξ.1 k).2.2) measurable_const measurable_const).stronglyMeasurable
  have hR_cond : ∀ k (sa : Fin 2 × Fin 2), ∀ᵐ ω ∂witnessProdMeasure,
      (witnessState k ω, aliasedTwoStateFetsAction ξ k ω) = sa →
      witnessProdMeasure[fun ω' ↦ aliasedTwoStateR (witnessState k ω')
        (aliasedTwoStateFetsAction ξ k ω') | witnessFiltration (2 * k + 1)] ω =
        aliasedTwoStateR sa.1 sa.2 := fun k sa ↦ by
    rw [condExp_of_stronglyMeasurable (witnessFiltration.le (2 * k + 1)) (hR_sm k)
      (Integrable.of_bound ((hR_sm k).mono (witnessFiltration.le _)).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, aliasedTwoStateR_apply]; split_ifs <;> norm_num))]
    exact Eventually.of_forall fun ω hω ↦ by rw [← hω]
  have hS'_cond : ∀ k (sa : Fin 2 × Fin 2) s', ∀ᵐ ω ∂witnessProdMeasure,
      (witnessState k ω, aliasedTwoStateFetsAction ξ k ω) = sa →
      witnessProdMeasure[{ω' | witnessState k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration (2 * k + 1)] ω = (aliasedTwoStateP sa.1 sa.2 s').toReal :=
          fun k sa s' ↦ by
    have hs_meas := witnessFiltration.mono (show 2 * k ≤ 2 * k + 1 by omega) _ (hS_meas k s')
    rw [condExp_of_stronglyMeasurable (witnessFiltration.le (2 * k + 1))
      (stronglyMeasurable_const.indicator hs_meas)
      ((integrable_const (1 : ℝ)).indicator (witnessFiltration.le _ _ hs_meas))]
    refine Eventually.of_forall fun ω hω ↦ ?_
    have hs : witnessState k ω = sa.1 := congrArg Prod.fst hω
    by_cases hss : sa.1 = s'
    · simp [hs, hss]
    · simp [hs, hss, Ne.symm hss]
  have hA_fets : ∀ k a,
      witnessProdMeasure[{ω' | aliasedTwoStateFetsAction ξ k ω' = a}.indicator (fun _ ↦ (1 : ℝ)) |
        witnessFiltration (2 * k)] =ᵐ[witnessProdMeasure] fun ω ↦
        (fetsStepDiscrete ξ 4 7 (0 : Fin 2)
          (fun m : Fin 2 ↦ epsilonGreedyPMF (1 / 10) (by norm_num) (by norm_num)
            (if m = 0 then witnessGreedyAction (Q_iter k ω) (witnessState k ω) else 0))
          (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) (by norm_num) (by norm_num) _)
          (fun m : Fin 2 ↦
            if m = 0 then π_step k ω (witnessState k ω)
            else witnessSubTSPolicy k (witnessState k ω)) a).toReal := fun k a ↦ by
    filter_upwards [witnessAction_condExp hξ.1 k a] with ω hω
    rw [hω, (witnessTrajStep_counts_and_Q ξ k ω).2]
    rcases a with ⟨_ | _ | n, hn⟩
    · rfl
    · have h1 : (⟨0 + 1, hn⟩ : Fin 2) = 1 := rfl
      have hsum := PMF.sum_toReal_eq_one (fetsStepDiscrete ξ 4 7 (0 : Fin 2)
        (fun m : Fin 2 ↦ epsilonGreedyPMF (1 / 10) (by norm_num) (by norm_num)
          (if m = 0 then witnessGreedyAction (Q_iter k ω) (witnessState k ω) else 0))
        (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) (by norm_num) (by norm_num) _)
        (fun m : Fin 2 ↦
          if m = 0 then π_step k ω (witnessState k ω)
          else witnessSubTSPolicy k (witnessState k ω)))
      rw [Fin.sum_univ_two] at hsum
      rw [h1]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      change 1 - ((fetsStepDiscrete ξ 4 7 (0 : Fin 2)
        (fun m : Fin 2 ↦ epsilonGreedyPMF (1 / 10) (by norm_num) (by norm_num)
          (if m = 0 then witnessGreedyAction (Q_iter k ω) (witnessState k ω) else 0))
        (fun m ↦ epsilonGreedyPMF_ne_zero (1 / 10) (by norm_num) (by norm_num) _)
        (fun m : Fin 2 ↦
          if m = 0 then π_step k ω (witnessState k ω)
          else witnessSubTSPolicy k (witnessState k ω))) 0).toReal = _
      linarith
    · omega
  have hmain := hconv ξ hξ (ℙ_B := witnessUnitMeasure) (ℋ := witnessFiltration)
    (fun _ ↦ 0)
    (fun k ω m s ↦ if m = 0 then witnessGreedyAction (Q_iter k ω) s else 0)
    (fun k ω m s ↦ if m = 0 then π_step k ω s else witnessSubTSPolicy k s)
    (fun k ω s a ωB ↦ Q_iter k ω (s, a) + (1 / ((k : ℝ) + 1)) * ((a.val : ℝ) + 1) * ωB)
    (fun k ω s b ↦ witnessBeliefVal_measurable k _ s b)
    (fun k ω s a b hab ↦ aliasedTwoState_belief_ties k _ s a b hab)
    (fun _ _ _ ↦ rfl) hS_meas hA_meas
    (fun k ↦ (hR_sm k).mono (witnessFiltration.mono (by omega)))
    (fun k s' ↦ witnessFiltration.mono (by omega) _ (hS_meas k s')) (L := 2)
    (fun k ω ↦ by rw [aliasedTwoStateR_apply]; split_ifs <;> norm_num)
    hR_cond hS'_cond hA_fets (fun ω _ s a δ hδ ↦ witnessBelief_conc Q_iter ω s a hδ)
  have hbell_10 : ProbabilityTheory.bellmanActionVal aliasedTwoStateP aliasedTwoStateR (1 / 2)
      (ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) 1 0 <
      ProbabilityTheory.optValue aliasedTwoStateP aliasedTwoStateR
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 1 := by
    rw [aliasedTwoState_optValue_eq, ProbabilityTheory.bellmanActionVal_def]
    simp only [aliasedTwoStateP_apply, aliasedTwoStateR_apply, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  filter_upwards [hmain, witnessState_ae_infinite] with ω hω hS_inf
  obtain ⟨h1, h2, h3, h4⟩ := hω hS_inf
  refine ⟨h1, h2, h3, h4, ?_⟩
  filter_upwards [h4, eventually_ge_atTop 2] with k hk hk2
  refine hk.2 1 1 fun a ha ↦ ?_
  fin_cases a
  · exact absurd ha hbell_10.ne
  · change ((if (1 : Fin 2) = 0 then π_step k ω 1 else witnessSubTSPolicy k 1) 1).toReal ≤ ξ
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false,
      toReal_witnessSubTSPolicy_one hk2 1] using hξ.1.le

end DynamicTrajectoryWitness

end Papers.arxiv_2012_07091

end
end
