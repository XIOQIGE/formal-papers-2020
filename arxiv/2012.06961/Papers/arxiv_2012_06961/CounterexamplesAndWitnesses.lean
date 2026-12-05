module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.BatchedIGD
public import Papers.arxiv_2012_06961.BidPriceExample
public import Papers.arxiv_2012_06961.FiniteSupport
public import Papers.arxiv_2012_06961.LowerBounds
public import Papers.arxiv_2012_06961.PriorAndUninformative
public import Papers.arxiv_2012_06961.RandomReward
public import Papers.arxiv_2012_06961.StaticPolicy

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Joint-Hypothesis Non-Degeneracy Witnesses and Formal Source-Errata Counterexamples

Provides:
1. Unconditional non-degenerate multi-action, multi-resource joint-hypothesis witness theorems
   for `AssumptionOne ∧ ZeroActionNonneg`, `RandomRewardAssumption`, `FiniteSupportAssumption`,
   `StaticPolicy`, and main regret theorems.
2. Formal counterexample theorems establishing the four source discrepancies documented in
   `Papers/arxiv_2012_06961/README.md`:
   * **Erratum 1**: Omitting `ZeroActionNonneg f` (`f(0; θ) ≥ 0`) from Assumption 1 allows
     `dualH < 0` and violates Lemma `\ref{newupperlemma}` (`‖p_t‖_∞ ≤ q + 1`).
   * **Erratum 2**: At a non-differentiable minimizer `p*` of `dualL`, an arbitrary pointwise
     Lagrangian maximizer `x*(θ)` in `\eqref{new2007}` can violate complementary slackness
     `cᵀ p* = ∑ t, γ_tᵀ p*`, necessitating subdifferential selection (`exists_optimalAllocation`).
   * **Erratum 3**: Under Assumption 1 (`|f| ≤ 1`), `worstCaseRegret ≤ 2 T` unconditionally, so
     `Ω(max(√T, W_T))` requires `W_T ≤ T` (or `min W_T T`).
   * **Erratum 4**: In Appendix A (line 1429), the tier probabilities satisfy
     `P(A_1) = 1/2 - 2^{-k}`, `P(A_2) = 2^{-(k+1)}`, and `P(A_3) = 1/2 + 2^{-(k+1)}` (the
     signs in `P(A_1)` and `P(A_3)` are swapped in line 1429 relative to line 1403).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Non-Degenerate Multi-Action, Multi-Resource Joint-Hypothesis Witnesses -/

section NontrivialWitnesses

/-- Two-dimensional action hypercube `X = [0, 1]^2` for the multi-action witness. -/
def witX : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

@[simp]
lemma mem_witX_iff {x : Fin 2 → ℝ} :
    x ∈ witX ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl

private lemma witX_eq_pi : witX = Set.univ.pi (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_witX_iff, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, Fin.forall_fin_two]
  tauto

/-- Two-action linear reward `f(x; θ) = θ x_0 + (1/3 - θ) x_1` on `Θ = [0, 1/3]`. -/
noncomputable def witF (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3)) : ℝ :=
  θ.1 * x 0 + (1 / 3 - θ.1) * x 1

lemma witF_def (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3)) :
    witF x θ = θ.1 * x 0 + (1 / 3 - θ.1) * x 1 := by rfl

/-- Two-resource coupled consumption `g_0(x) = (2 x_0 + x_1)/3`, `g_1(x) = (x_0 + 2 x_1)/3`. -/
noncomputable def witG (x : Fin 2 → ℝ) (_θ : Set.Icc (0 : ℝ) (1 / 3)) (i : Fin 2) : ℝ :=
  if i.1 = 0 then (2 * x 0 + x 1) / 3 else (x 0 + 2 * x 1) / 3

lemma witG_zero (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3)) :
    witG x θ 0 = (2 * x 0 + x 1) / 3 := by rfl

lemma witG_one (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3)) :
    witG x θ 1 = (x 0 + 2 * x 1) / 3 := by rfl

/-- The 2-action, 2-resource instance `(witX, witF, witG)` satisfies `AssumptionOne` with
`q = 1`. -/
theorem wit_assumptionOne : AssumptionOne witX witF witG 1 where
  compact_X := witX_eq_pi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  convex_X := witX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
  zero_mem_X := by simp
  cont_f θ :=
    ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).continuousOn
  cont_g _ i := by
    fin_cases i <;> dsimp only
    · exact (((continuous_const.mul (continuous_apply 0)).add
        (continuous_apply 1)).div_const 3).continuousOn
    · exact (((continuous_apply 0).add
        (continuous_const.mul (continuous_apply 1))).div_const 3).continuousOn
  dist_eq_rho θ₁ θ₂ := by
    rw [Subtype.dist_eq, Real.dist_eq, rhoDist_def]
    have hpt (x : Fin 2 → ℝ) :
        pointSupDiff witF witG θ₁ θ₂ x = |θ₁.1 - θ₂.1| * |x 0 - x 1| := by
      rw [pointSupDiff_def]
      have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖witG x θ₁ i - witG x θ₂ i‖₊) = 0 := by
        refine Finset.sup_eq_zero.mpr fun i _ ↦ ?_
        fin_cases i <;> simp [witG]
      rw [hsup, NNReal.coe_zero, max_eq_left (abs_nonneg _), witF_def, witF_def]
      rw [show θ₁.1 * x 0 + (1 / 3 - θ₁.1) * x 1 - (θ₂.1 * x 0 + (1 / 3 - θ₂.1) * x 1) =
        (θ₁.1 - θ₂.1) * (x 0 - x 1) by ring, abs_mul]
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have he₀ : e₀ ∈ witX := by simp [e₀]
    have hgreat : IsGreatest (pointSupDiff witF witG θ₁ θ₂ '' witX) |θ₁.1 - θ₂.1| := by
      refine ⟨⟨e₀, he₀, by simp [hpt, e₀]⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hpt x]
      have habs : |x 0 - x 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
      exact mul_le_of_le_one_right (abs_nonneg _) habs
    exact hgreat.csSup_eq.symm
  abs_f_le_one x hx θ := by
    rw [witF_def, abs_le]
    have h0 : 0 ≤ θ.1 * x 0 := mul_nonneg θ.2.1 hx.1
    have h1 : 0 ≤ (1 / 3 - θ.1) * x 1 := mul_nonneg (by linarith [θ.2.2]) hx.2.2.1
    have h2 : θ.1 * x 0 ≤ θ.1 * 1 := mul_le_mul_of_nonneg_left hx.2.1 θ.2.1
    have h3 : (1 / 3 - θ.1) * x 1 ≤ (1 / 3 - θ.1) * 1 :=
      mul_le_mul_of_nonneg_left hx.2.2.2 (by linarith [θ.2.2])
    constructor <;> linarith
  g_nonneg x hx _ i := by
    fin_cases i <;> simp only [witG, ↓reduceIte, one_ne_zero]
    · linarith [hx.1, hx.2.2.1]
    · linarith [hx.1, hx.2.2.1]
  g_le_one x hx _ i := by
    fin_cases i <;> simp only [witG, ↓reduceIte, one_ne_zero]
    · linarith [hx.2.1, hx.2.2.2]
    · linarith [hx.2.1, hx.2.2.2]
  g_zero θ i := by
    fin_cases i <;> simp [witG]
  q_pos := zero_lt_one
  f_le_q_mul_g x hx θ i _ := by
    rw [witF_def, one_mul]
    have h0 : θ.1 * x 0 ≤ (1 / 3 : ℝ) * x 0 := mul_le_mul_of_nonneg_right θ.2.2 hx.1
    have h1 : (1 / 3 - θ.1) * x 1 ≤ (1 / 3 : ℝ) * x 1 :=
      mul_le_mul_of_nonneg_right (by linarith [θ.2.1]) hx.2.2.1
    fin_cases i <;> simp only [witG, ↓reduceIte, one_ne_zero]
    · linarith [hx.1, hx.2.2.1]
    · linarith [hx.1, hx.2.2.1]
  concave_f θ := ⟨witX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [witF_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
  convex_g θ i := ⟨witX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
    fin_cases i <;>
      simp only [witG, ↓reduceIte, one_ne_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linarith⟩

/-- Zero action yields `0 ≥ 0` on `(witX, witF, witG)`. -/
theorem wit_zeroActionNonneg : ZeroActionNonneg witF :=
  zeroActionNonneg_iff.mpr fun _ ↦ by simp [witF_def]

/-- **Non-degenerate multi-action, multi-resource witness** for `AssumptionOne` and
`ZeroActionNonneg`, together with an explicit instantiation of `thm_newnonstationtheorem`. -/
theorem assumptionOne_and_zeroActionNonneg_nontrivial_witness :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Θ → ℝ) (g : (Fin 2 → ℝ) → Θ → Fin 2 → ℝ)
      (q : ℝ) (hAssump : AssumptionOne X f g q),
      ZeroActionNonneg f ∧
      (∃ x ∈ X, x 0 ≠ x 1) ∧
      (∀ (T : ℕ) (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i)
        (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
          ∃ (pStar : Fin 2 → ℝ) (γ : Fin T → Fin 2 → ℝ),
            IsOptimalAllocation X f g c P pStar γ ∧
            expectedRegret X f g c P (igdPolicy hAssump hc γ) ≤
              ((2 : ℝ) / 2 + (2 : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (2 : ℝ)) := by
  refine ⟨Set.Icc (0 : ℝ) (1 / 3), inferInstance, inferInstance, inferInstance,
    witX, witF, witG, 1, wit_assumptionOne, wit_zeroActionNonneg,
    ⟨fun i ↦ if i = 0 then 1 else 0, by simp, by norm_num⟩, ?_⟩
  intro T c hc P _
  obtain ⟨pStar, γ, _, _, hγ, hreg, _⟩ :=
    thm_newnonstationtheorem wit_assumptionOne wit_zeroActionNonneg hc P
  exact ⟨pStar, γ, hγ, hreg⟩

/-- Realized random reward `fRand(x; θ, ξ) = ξ * (θ x_0 + (1/3 - θ) x_1)` on `Ξ = [0, 1]`. -/
noncomputable def witFRand (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3))
    (ξ : Set.Icc (0 : ℝ) 1) : ℝ :=
  ξ.1 * witF x θ

/-- Realized random consumption `gRand_i(x; θ, ξ) = witG_i(x; θ)`. -/
noncomputable def witGRand (x : Fin 2 → ℝ) (θ : Set.Icc (0 : ℝ) (1 / 3))
    (_ξ : Set.Icc (0 : ℝ) 1) (i : Fin 2) : ℝ :=
  witG x θ i

/-- Exogenous noise point `ξ = 1 ∈ [0, 1]`. -/
def witXiOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- **Non-degenerate multi-action, multi-resource witness** for `RandomRewardAssumption` and
`thm_random`. -/
theorem randomRewardAssumption_nontrivial_witness :
    ∃ (Θ Ξ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (X : Set (Fin 2 → ℝ)) (fRand : (Fin 2 → ℝ) → Θ → Ξ → ℝ)
      (gRand : (Fin 2 → ℝ) → Θ → Ξ → Fin 2 → ℝ) (q : ℝ),
      RandomRewardAssumption ν X fRand gRand q := by
  let ν : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac witXiOne
  have hν : IsProbabilityMeasure ν := Measure.dirac.isProbabilityMeasure
  have hexpF : expectedF ν witFRand = witF := by
    ext x θ
    have hm : Measurable (fun ξ : Set.Icc (0 : ℝ) 1 ↦ witFRand x θ ξ) :=
      continuous_subtype_val.measurable.mul measurable_const
    dsimp only [ν]
    rw [expectedF_apply, integral_dirac' _ _ hm.stronglyMeasurable]
    simp [witFRand, witXiOne]
  have hexpG : expectedG ν witGRand = witG := by
    ext x θ i
    have hm : Measurable (fun ξ : Set.Icc (0 : ℝ) 1 ↦ witGRand x θ ξ i) := measurable_const
    dsimp only [ν]
    rw [expectedG_apply, integral_dirac' _ _ hm.stronglyMeasurable]
    rfl
  refine ⟨Set.Icc (0 : ℝ) (1 / 3), Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, ν, hν, witX, witFRand, witGRand, 1, ?_⟩
  refine
    { assumptionOne_hat := by rw [hexpF, hexpG]; exact wit_assumptionOne
      zeroActionNonneg_hat := by rw [hexpF]; exact wit_zeroActionNonneg
      meas_fRand := by
        have h1 : Measurable (fun p : ((Fin 2 → ℝ) × Set.Icc (0 : ℝ) (1 / 3)) ×
            Set.Icc (0 : ℝ) 1 ↦ p.2.1) :=
          continuous_subtype_val.measurable.comp measurable_snd
        have h2 : Measurable (fun p : ((Fin 2 → ℝ) × Set.Icc (0 : ℝ) (1 / 3)) ×
            Set.Icc (0 : ℝ) 1 ↦ p.1.2.1 * p.1.1 0 + (1 / 3 - p.1.2.1) * p.1.1 1) :=
          ((continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)).mul
            ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst))).add
            ((measurable_const.sub (continuous_subtype_val.measurable.comp
              (measurable_snd.comp measurable_fst))).mul
              ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_fst)))
        exact h1.mul h2
      meas_gRand := fun i ↦ by
        fin_cases i
        · exact (((measurable_const.mul ((measurable_pi_apply 0).comp
            (measurable_fst.comp measurable_fst))).add
            ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_fst))).div_const 3)
        · exact ((((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)).add
            (measurable_const.mul ((measurable_pi_apply 1).comp
              (measurable_fst.comp measurable_fst)))).div_const 3)
      abs_fRand_le_one := fun x hx θ ξ ↦ by
        rw [witFRand, abs_mul, abs_of_nonneg ξ.2.1]
        simpa only [one_mul] using
          mul_le_mul ξ.2.2 (wit_assumptionOne.abs_f_le_one x hx θ) (abs_nonneg _) zero_le_one
      gRand_nonneg := fun x hx θ _ i ↦ wit_assumptionOne.g_nonneg x hx θ i
      gRand_le_one := fun x hx θ _ i ↦ wit_assumptionOne.g_le_one x hx θ i
      gRand_zero := fun θ _ i ↦ wit_assumptionOne.g_zero θ i
      fRand_zero_nonneg := fun θ ξ ↦ by simp [witFRand, witF_def]
      fRand_le_q_mul_gRand := fun x hx θ ξ i hi ↦ by
        rw [witFRand, witGRand]
        have hf := wit_assumptionOne.f_le_q_mul_g x hx θ i hi
        rcases le_total 0 (witF x θ) with hpos | hneg
        · exact (mul_le_of_le_one_left hpos ξ.2.2).trans hf
        · have h1 : ξ.1 * witF x θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ξ.2.1 hneg
          have h2 : 0 ≤ 1 * witG x θ i := by
            rw [one_mul]; exact wit_assumptionOne.g_nonneg x hx θ i
          linarith }

/-- **Non-degenerate 2-type, 2-resource witness** for `AssumptionOne lpX (lpF rFn) (lpG aFn) 1`,
`FiniteSupportAssumption`, non-emptiness of `ambiguitySetPriorFiniteSupport` with misspecified
probability prior `Phat ≠ P` and `0 < WT`, and `resolvePolicy` regret non-negativity. -/
theorem finiteSupportAssumption_nontrivial_witness :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (rFn : Θ → ℝ) (aFn : Θ → Fin 2 → ℝ)
      (support : Fin 2 → Θ) (P Phat : Fin 4 → Measure Θ)
      (_ : ∀ t, IsProbabilityMeasure (P t)) (_ : ∀ t, IsProbabilityMeasure (Phat t))
      (WT : ℝ),
      AssumptionOne lpX (lpF rFn) (lpG aFn) 1 ∧
      FiniteSupportAssumption support P (1 / 2) ∧
      (∀ t : Fin 4, (Phat t) (Set.range support)ᶜ = 0) ∧
      0 < WT ∧
      P ≠ Phat ∧
      P ∈ ambiguitySetPriorFiniteSupport support Phat (1 / 2) WT ∧
      0 ≤ expectedRegret lpX (lpF rFn) (lpG aFn) (fun _ ↦ 1) P
        (resolvePolicy rFn aFn support Phat (fun _ ↦ 1) (fun _ ↦ zero_le_one)) := by
  let rFn : Set.Icc (0 : ℝ) (1 / 3) → ℝ := fun θ ↦ θ.1
  let aFn : Set.Icc (0 : ℝ) (1 / 3) → Fin 2 → ℝ :=
    fun θ i ↦ if i.1 = 0 then (1 + θ.1) / 2 else (2 - θ.1) / 3
  let θ₀ : Set.Icc (0 : ℝ) (1 / 3) := ⟨0, by norm_num, by norm_num⟩
  let θ₁ : Set.Icc (0 : ℝ) (1 / 3) := ⟨1 / 3, by norm_num, by norm_num⟩
  let support : Fin 2 → Set.Icc (0 : ℝ) (1 / 3) := fun j ↦ if j.1 = 0 then θ₀ else θ₁
  let Q : Measure (Set.Icc (0 : ℝ) (1 / 3)) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac θ₀ + ENNReal.ofReal (1 / 2) • Measure.dirac θ₁
  let Qhat : Measure (Set.Icc (0 : ℝ) (1 / 3)) :=
    ENNReal.ofReal (3 / 4) • Measure.dirac θ₀ + ENNReal.ofReal (1 / 4) • Measure.dirac θ₁
  let P : Fin 4 → Measure (Set.Icc (0 : ℝ) (1 / 3)) := fun _ ↦ Q
  let Phat : Fin 4 → Measure (Set.Icc (0 : ℝ) (1 / 3)) := fun _ ↦ Qhat
  have hinj : Function.Injective support := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [support, ↓reduceIte, one_ne_zero] at hab ⊢
    · have : (0 : ℝ) = 1 / 3 := congrArg Subtype.val hab
      norm_num at this
    · have : (1 / 3 : ℝ) = 0 := congrArg Subtype.val hab
      norm_num at this
  have hne01 : θ₀ ≠ θ₁ := fun h ↦ by
    have : (0 : ℝ) = 1 / 3 := congrArg Subtype.val h
    norm_num at this
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hQhat_prob : IsProbabilityMeasure Qhat := by
    constructor
    simp only [Qhat, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hP_prob : ∀ t : Fin 4, IsProbabilityMeasure (P t) := fun _ ↦ hQ_prob
  have hPhat_prob : ∀ t : Fin 4, IsProbabilityMeasure (Phat t) := fun _ ↦ hQhat_prob
  have hrange : Set.range support = {θ₀, θ₁} := by
    ext θ
    simp only [Set.mem_range, Fin.exists_fin_two, support, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hP_supp : ∀ t : Fin 4, P t (Set.range support)ᶜ = 0 := fun _ ↦ by
    rw [hrange]
    simp only [P, Q, add_apply, smul_apply, smul_eq_mul]
    have h0 : Measure.dirac θ₀ ({θ₀, θ₁} : Set (Set.Icc (0 : ℝ) (1 / 3)))ᶜ = 0 := by simp
    have h1 : Measure.dirac θ₁ ({θ₀, θ₁} : Set (Set.Icc (0 : ℝ) (1 / 3)))ᶜ = 0 := by simp
    rw [h0, h1, mul_zero, add_zero]
  have hPhat_supp : ∀ t : Fin 4, Phat t (Set.range support)ᶜ = 0 := fun _ ↦ by
    rw [hrange]
    simp only [Phat, Qhat, add_apply, smul_apply, smul_eq_mul]
    have h0 : Measure.dirac θ₀ ({θ₀, θ₁} : Set (Set.Icc (0 : ℝ) (1 / 3)))ᶜ = 0 := by simp
    have h1 : Measure.dirac θ₁ ({θ₀, θ₁} : Set (Set.Icc (0 : ℝ) (1 / 3)))ᶜ = 0 := by simp
    rw [h0, h1]; simp
  have hP_min : ∀ t : Fin 4, ∀ j : Fin 2, (1 / 2 : ℝ) ≤ (P t).real {support j} := fun t j ↦ by
    rw [Measure.real]
    fin_cases j
    · have h0 : P t {support ⟨0, by decide⟩} = ENNReal.ofReal (1 / 2) := by
        simp [P, Q, support, hne01.symm]
      rw [h0, ENNReal.toReal_ofReal (by norm_num)]
    · have h1 : P t {support ⟨1, by decide⟩} = ENNReal.ofReal (1 / 2) := by
        simp [P, Q, support, hne01]
      rw [h1, ENNReal.toReal_ofReal (by norm_num)]
  have hlpX_eq : lpX = Set.univ.pi (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_lpX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left, Fin.forall_fin_one]
  have hAssump : AssumptionOne lpX (lpF rFn) (lpG aFn) 1 := by
    refine
      { compact_X := hlpX_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
        convex_X := hlpX_eq ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
        zero_mem_X := by simp
        cont_f θ := by
          have hfun : (fun x : Fin 1 → ℝ ↦ lpF rFn x θ) = fun x ↦ rFn θ * x 0 :=
            funext fun x ↦ lpF_def rFn x θ
          rw [hfun]
          exact (continuous_const.mul (continuous_apply 0)).continuousOn
        cont_g θ i := by
          have hfun : (fun x : Fin 1 → ℝ ↦ lpG aFn x θ i) = fun x ↦ aFn θ i * x 0 :=
            funext fun x ↦ lpG_def aFn x θ i
          rw [hfun]
          exact (continuous_const.mul (continuous_apply 0)).continuousOn
        dist_eq_rho x₁ x₂ := by
          rw [Subtype.dist_eq, Real.dist_eq, rhoDist_def]
          have hpt (x : Fin 1 → ℝ) :
              pointSupDiff (lpF rFn) (lpG aFn) x₁ x₂ x = |x₁.1 - x₂.1| * |x 0| := by
            rw [pointSupDiff_def]
            have hsup : ((Finset.univ.sup fun i : Fin 2 ↦
                ‖lpG aFn x x₁ i - lpG aFn x x₂ i‖₊ : ℝ≥0) : ℝ) ≤ |x₁.1 - x₂.1| * |x 0| := by
              rw [← NNReal.coe_mk (|x₁.1 - x₂.1| * |x 0|) (by positivity), NNReal.coe_le_coe]
              refine Finset.sup_le fun i _ ↦ ?_
              rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk,
                lpG_def, lpG_def]
              fin_cases i <;>
                simp only [aFn, ↓reduceIte, one_ne_zero]
              · rw [show (1 + x₁.1) / 2 * x 0 - (1 + x₂.1) / 2 * x 0 =
                  (1 / 2 : ℝ) * (x₁.1 - x₂.1) * x 0 by ring, abs_mul, abs_mul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                nlinarith [abs_nonneg (x₁.1 - x₂.1), abs_nonneg (x 0)]
              · rw [show (2 - x₁.1) / 3 * x 0 - (2 - x₂.1) / 3 * x 0 =
                  (-(1 / 3 : ℝ)) * (x₁.1 - x₂.1) * x 0 by ring, abs_mul, abs_mul,
                  show |-(1 / 3 : ℝ)| = 1 / 3 by norm_num]
                nlinarith [abs_nonneg (x₁.1 - x₂.1), abs_nonneg (x 0)]
            rw [lpF_def, lpF_def, ← sub_mul, abs_mul]
            exact max_eq_left hsup
          have hgreat : IsGreatest (pointSupDiff (lpF rFn) (lpG aFn) x₁ x₂ '' lpX)
              |x₁.1 - x₂.1| := by
            refine ⟨⟨fun _ ↦ 1, one_mem_lpX, by simp [hpt]⟩, ?_⟩
            rintro _ ⟨x, hx, rfl⟩
            rw [mem_lpX_iff] at hx
            rw [hpt x, abs_of_nonneg hx.1]
            exact mul_le_of_le_one_right (abs_nonneg _) hx.2
          exact hgreat.csSup_eq.symm
        abs_f_le_one x hx θ := by
          rw [mem_lpX_iff] at hx
          rw [lpF_def, abs_mul, abs_of_nonneg θ.2.1, abs_of_nonneg hx.1]
          nlinarith [θ.2.2, hx.2]
        g_nonneg x hx θ i := by
          rw [mem_lpX_iff] at hx
          rw [lpG_def]
          fin_cases i <;>
            simp only [aFn, ↓reduceIte, one_ne_zero]
          · exact mul_nonneg (by linarith [θ.2.1]) hx.1
          · exact mul_nonneg (by linarith [θ.2.2]) hx.1
        g_le_one x hx θ i := by
          rw [mem_lpX_iff] at hx
          rw [lpG_def]
          fin_cases i <;>
            simp only [aFn, ↓reduceIte, one_ne_zero] <;>
            nlinarith [θ.2.1, θ.2.2, hx.1, hx.2]
        g_zero θ i := by simp [lpG_def]
        q_pos := zero_lt_one
        f_le_q_mul_g x hx θ i _ := by
          rw [mem_lpX_iff] at hx
          rw [lpF_def, lpG_def, one_mul]
          fin_cases i <;>
            simp only [aFn, ↓reduceIte, one_ne_zero]
          · have : θ.1 ≤ (1 + θ.1) / 2 := by linarith [θ.2.2]
            exact mul_le_mul_of_nonneg_right this hx.1
          · have : θ.1 ≤ (2 - θ.1) / 3 := by linarith [θ.2.2]
            exact mul_le_mul_of_nonneg_right this hx.1
        concave_f θ := ⟨hlpX_eq ▸ convex_pi fun _ _ ↦ convex_Icc 0 1,
          fun _ _ _ _ _ _ _ _ _ ↦ by
            simp only [lpF_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
        convex_g θ i := ⟨hlpX_eq ▸ convex_pi fun _ _ ↦ convex_Icc 0 1,
          fun _ _ _ _ _ _ _ _ _ ↦ by
            simp only [lpG_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩ }
  have hfs : FiniteSupportAssumption support P (1 / 2) :=
    finiteSupportAssumption_iff.mpr ⟨hinj, by norm_num, hP_supp, hP_min⟩
  have hne_PPhat : P ≠ Phat := by
    intro heq
    have h0 : (P 0).real {θ₀} = (Phat 0).real {θ₀} :=
      congrArg (fun M : Fin 4 → Measure (Set.Icc (0 : ℝ) (1 / 3)) ↦ (M 0).real {θ₀}) heq
    have hP0 : (P 0).real {θ₀} = 1 / 2 := by
      rw [Measure.real]
      have h' : P 0 {θ₀} = ENNReal.ofReal (1 / 2) := by simp [P, Q, hne01.symm]
      rw [h', ENNReal.toReal_ofReal (by norm_num)]
    have hPhat0 : (Phat 0).real {θ₀} = 3 / 4 := by
      rw [Measure.real]
      have h' : Phat 0 {θ₀} = ENNReal.ofReal (3 / 4) := by simp [Phat, Qhat, hne01.symm]
      rw [h', ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hwbdb : wbdb P Phat ≤ 8 := by
    rw [wbdb_def]
    calc ∑ t : Fin 4, wDist (P t) (Phat t)
        ≤ ∑ _t : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun t _ ↦ wDist_le_two hAssump (P t) (Phat t)
      _ = 8 := by norm_num
  have hmem : P ∈ ambiguitySetPriorFiniteSupport support Phat (1 / 2) 8 :=
    mem_ambiguitySetPriorFiniteSupport_iff.mpr ⟨mem_ambiguitySetPrior_iff.mpr ⟨hP_prob, hwbdb⟩, hfs⟩
  have hreg_nn : 0 ≤ expectedRegret lpX (lpF rFn) (lpG aFn) (fun _ ↦ 1) P
      (resolvePolicy rFn aFn support Phat (fun _ ↦ 1) (fun _ ↦ zero_le_one)) :=
    expectedRegret_nonneg hAssump P _
  exact ⟨Set.Icc (0 : ℝ) (1 / 3), inferInstance, inferInstance, inferInstance,
    rFn, aFn, support, P, Phat, hP_prob, hPhat_prob, 8,
    hAssump, hfs, hPhat_supp, by norm_num, hne_PPhat, hmem, hreg_nn⟩

/-- **Non-degenerate randomized static policy witness** for `StaticPolicy` (Section 6.2). -/
theorem staticPolicy_nontrivial_witness (T : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (π : StaticPolicy staticX staticG (staticCap T) (T := T) (Ω := Ω)),
      ∃ ω₁ ω₂ : Ω, ∀ (t : Fin T) (θ : Set.Icc (0 : ℝ) 1),
        π.rule ω₁ t θ 0 ≠ π.rule ω₂ t θ 0 := by
  have := isProbabilityMeasure_unifIcc01
  let π : StaticPolicy staticX staticG (staticCap T) (T := T) (Ω := Set.Icc (0 : ℝ) 1) :=
    { rule := fun ω _ θ _ ↦ (ω.1 + θ.1) / 2
      measurable_rule := fun _ ↦
        Measurable.of_eval fun _ ↦
          ((continuous_subtype_val.measurable.comp measurable_fst).add
            (continuous_subtype_val.measurable.comp measurable_snd)).div_const 2
      mem_X := fun ω _ θ ↦ by
        rw [mem_staticX_iff]
        constructor <;> linarith [ω.2.1, ω.2.2, θ.2.1, θ.2.2] }
  exact ⟨Set.Icc (0 : ℝ) 1, inferInstance, unifIcc01, inferInstance, π,
    ⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun _ θ h ↦ by
      dsimp only [π] at h; linarith⟩

end NontrivialWitnesses

/-! ### 2. Formal Counterexamples for Source Discrepancies 1–4 -/

section ErrataCounterexamples

/-- Action set `X = [0, 1]` for Errata 1 and 2 counterexamples. -/
def errX : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}

@[simp]
lemma mem_errX_iff {x : Fin 1 → ℝ} : x ∈ errX ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

private lemma errX_eq_pi : errX = Set.univ.pi (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_errX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left, Fin.forall_fin_one]

/-- Erratum 1 reward `f(x; θ) = 2 x_0 - 1` on `X = [0, 1]`: satisfies `AssumptionOne` with
`q = 1`, yet `f(0; θ) = -1 < 0` (`¬ ZeroActionNonneg f`). -/
def err1F (x : Fin 1 → ℝ) (_θ : Unit) : ℝ := 2 * x 0 - 1

/-- Erratum 1 consumption `g(x; θ) = x_0`. -/
def err1G (x : Fin 1 → ℝ) (_θ : Unit) (_i : Fin 1) : ℝ := x 0

/-- The Erratum 1 instance satisfies all hypotheses of Assumption 1
(`AssumptionOne errX err1F err1G 1`), yet violates `ZeroActionNonneg err1F` (`err1F 0 () = -1`). -/
theorem err1_assumptionOne_and_not_zeroActionNonneg :
    AssumptionOne errX err1F err1G 1 ∧ ¬ ZeroActionNonneg err1F := by
  refine ⟨?_, ?_⟩
  · refine
      { compact_X := errX_eq_pi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
        convex_X := errX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
        zero_mem_X := by simp
        cont_f _ := ((continuous_const.mul (continuous_apply 0)).sub
          continuous_const).continuousOn
        cont_g _ _ := (continuous_apply 0).continuousOn
        dist_eq_rho θ₁ θ₂ := by
          rw [Subsingleton.elim θ₁ θ₂, dist_self, rhoDist_def]
          have himg : pointSupDiff err1F err1G θ₂ θ₂ '' errX = {0} := by
            ext r
            simp only [Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨x, _, rfl⟩
              simp [pointSupDiff_def]
            · rintro rfl
              exact ⟨0, by simp, by simp [pointSupDiff_def]⟩
          rw [himg, csSup_singleton]
        abs_f_le_one x hx _ := by
          rw [err1F, abs_le]; constructor <;> linarith [hx.1, hx.2]
        g_nonneg _ hx _ _ := hx.1
        g_le_one _ hx _ _ := hx.2
        g_zero _ _ := rfl
        q_pos := zero_lt_one
        f_le_q_mul_g _ hx _ _ _ := by
          rw [err1F, err1G, one_mul]; linarith [hx.2]
        concave_f _ := ⟨errX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1,
          fun _ _ _ _ _ _ _ _ _ ↦ by
            simp only [err1F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
        convex_g _ _ := ⟨errX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1,
          fun _ _ _ _ _ _ _ _ _ ↦ by
            simp only [err1G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩ }
  · intro hf0
    have h0 := (zeroActionNonneg_iff.mp hf0) ()
    simp [err1F] at h0
    linarith

/-- **Erratum 1 counterexample**: without `ZeroActionNonneg f`, `dualH` can be strictly negative
(`dualH errX err1F err1G (fun _ ↦ 3) () = -1 < 0`), and Lemma `\ref{newupperlemma}`
(`‖p_t‖_∞ ≤ q + 1`) fails even for a valid pointwise Lagrangian maximizer selector (`xSel`) with
`γ = 0` (`p_7 = 7/3 > 2 = q + 1` at `T = 9`). -/
theorem erratum1_counterexample_without_zeroActionNonneg :
    dualH errX err1F err1G (fun _ ↦ 3) () < 0 ∧
    ∃ (T : ℕ) (c : Fin 1 → ℝ) (γ : Fin T → Fin 1 → ℝ)
      (xSel : (Fin 1 → ℝ) → Unit → Fin 1 → ℝ) (H : Fin T → Unit) (t : Fin T),
      1 ≤ T ∧
      (∀ p θ, xSel p θ ∈ errX) ∧
      (∀ p θ, err1F (xSel p θ) θ - ∑ i : Fin 1, p i * err1G (xSel p θ) θ i =
        dualH errX err1F err1G p θ) ∧
      (∀ s i, 0 ≤ γ s i) ∧ (∀ i, ∑ s : Fin T, γ s i ≤ c i) ∧
      1 + 1 < igdPrice err1G c γ xSel t.1 H 0 := by
  have hdual_neg : dualH errX err1F err1G (fun _ ↦ 3) () < 0 := by
    have hgreat : IsGreatest
        ((fun x ↦ err1F x () - ∑ i : Fin 1, (3 : ℝ) * err1G x () i) '' errX) (-1) := by
      refine ⟨⟨0, by simp, by simp [err1F, err1G]⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simp only [err1F, err1G, Fin.sum_univ_one]
      linarith [hx.1]
    rw [dualH_def, hgreat.csSup_eq]
    norm_num
  refine ⟨hdual_neg, ?_⟩
  let xSel : (Fin 1 → ℝ) → Unit → Fin 1 → ℝ := fun p _ _ ↦ if p 0 ≤ 2 then 1 else 0
  have hxSel_mem : ∀ p θ, xSel p θ ∈ errX := fun p _ ↦ by
    rw [mem_errX_iff]; dsimp only [xSel]; split_ifs <;> norm_num
  have hxSel_opt : ∀ p θ,
      err1F (xSel p θ) θ - ∑ i : Fin 1, p i * err1G (xSel p θ) θ i =
        dualH errX err1F err1G p θ := fun p _ ↦ by
    rw [dualH_def]
    by_cases hp : p 0 ≤ 2
    · have hgreat : IsGreatest
          ((fun x ↦ err1F x () - ∑ i : Fin 1, p i * err1G x () i) '' errX) (1 - p 0) := by
        refine ⟨⟨fun _ ↦ 1, by simp, by simp [err1F, err1G]; ring⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [err1F, err1G, Fin.sum_univ_one]
        nlinarith [hx.2]
      rw [hgreat.csSup_eq]
      simp [xSel, hp, err1F, err1G]; ring
    · have hgreat : IsGreatest
          ((fun x ↦ err1F x () - ∑ i : Fin 1, p i * err1G x () i) '' errX) (-1) := by
        refine ⟨⟨0, by simp, by simp [err1F, err1G]⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [err1F, err1G, Fin.sum_univ_one]
        nlinarith [hx.1]
      rw [hgreat.csSup_eq]
      simp [xSel, hp, err1F, err1G]
  let c : Fin 1 → ℝ := 0
  let γ : Fin 9 → Fin 1 → ℝ := 0
  let H : Fin 9 → Unit := fun _ ↦ ()
  have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp_val : ∀ n ≤ 7, igdPrice err1G c γ xSel n H 0 = (n : ℝ) / 3 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
        have hn_lt : n < 9 := by omega
        rw [igdPrice_succ_lt hn_lt]
        have ihn := ih (by omega)
        have hle2 : igdPrice err1G c γ xSel n H 0 ≤ 2 := by
          rw [ihn]
          have : (n : ℝ) ≤ 6 := by exact_mod_cast (by omega : n ≤ 6)
          linarith
        have hx1 : err1G (igdVirtualAction err1G c γ xSel H ⟨n, hn_lt⟩) () 0 = 1 := by
          simp [igdVirtualAction_def, xSel, hle2, err1G]
        rw [hx1, hsqrt9]
        simp only [γ, Pi.zero_apply, sub_zero, mul_one, ihn]
        have hnn : 0 ≤ (n : ℝ) / 3 + 1 / 3 := by positivity
        rw [max_eq_left hnn]
        push_cast
        ring
  refine ⟨9, c, γ, xSel, H, ⟨7, by omega⟩, by omega, hxSel_mem, hxSel_opt,
    fun _ _ ↦ le_rfl, fun _ ↦ by simp [c, γ], ?_⟩
  rw [hp_val 7 (by omega)]
  norm_num

/-- Erratum 2 reward `f(x; θ) = x_0` on `X = [0, 1]`. -/
def err2F (x : Fin 1 → ℝ) (_θ : Unit) : ℝ := x 0

/-- Erratum 2 consumption `g(x; θ) = x_0`. -/
def err2G (x : Fin 1 → ℝ) (_θ : Unit) (_i : Fin 1) : ℝ := x 0

/-- **Erratum 2 counterexample**: for `(errX, err2F, err2G)` with `T = 1`, `c = 1`, and
`P _ = Measure.dirac ()`, the dual objective `L(p) = p_0 + max(1 - p_0, 0)` is minimized on
`{p | 0 ≤ p 0}` at `p* = 1`, is NOT differentiable at `p* = 1`, and the valid pointwise Lagrangian
maximizer `x*(()) = 0` fails complementary slackness `c^T p* = ∑ t, γ_t^T p*` (`1 ≠ 0`),
so `¬ IsOptimalAllocation errX err2F err2G c P p* (fun _ ↦ 0)`. -/
theorem erratum2_non_differentiable_dualL_and_argmax_violation :
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Measure Unit := fun _ ↦ Measure.dirac ()
    let pStar : Fin 1 → ℝ := fun _ ↦ 1
    IsMinOn (dualL errX err2F err2G c P) {p | ∀ i, 0 ≤ p i} pStar ∧
    ¬ DifferentiableAt ℝ (dualL errX err2F err2G c P) pStar ∧
    (err2F 0 () - ∑ i : Fin 1, pStar i * err2G 0 () i = dualH errX err2F err2G pStar ()) ∧
    ¬ IsOptimalAllocation errX err2F err2G c P pStar (fun _ _ ↦ 0) := by
  intro c P pStar
  have hdualH_eq : ∀ p : Fin 1 → ℝ, dualH errX err2F err2G p () = max (1 - p 0) 0 := fun p ↦ by
    rw [dualH_def]
    by_cases hp : p 0 ≤ 1
    · have hgreat : IsGreatest
          ((fun x ↦ err2F x () - ∑ i : Fin 1, p i * err2G x () i) '' errX) (1 - p 0) := by
        refine ⟨⟨fun _ ↦ 1, by simp, by simp [err2F, err2G]⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [err2F, err2G, Fin.sum_univ_one]
        nlinarith [hx.2]
      rw [hgreat.csSup_eq, max_eq_left (sub_nonneg.mpr hp)]
    · have hgreat : IsGreatest
          ((fun x ↦ err2F x () - ∑ i : Fin 1, p i * err2G x () i) '' errX) 0 := by
        refine ⟨⟨0, by simp, by simp [err2F, err2G]⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [err2F, err2G, Fin.sum_univ_one]
        nlinarith [hx.1]
      rw [hgreat.csSup_eq, max_eq_right (by linarith)]
  have hdualL_eq : ∀ p : Fin 1 → ℝ,
      dualL errX err2F err2G c P p = p 0 + max (1 - p 0) 0 := fun p ↦ by
    rw [dualL_def, Fin.sum_univ_one, Fin.sum_univ_one, dualLQ_def]
    simp only [c, P, integral_dirac' _ _ measurable_const.stronglyMeasurable, hdualH_eq, one_mul]
  have hmin : IsMinOn (dualL errX err2F err2G c P) {p | ∀ i, 0 ≤ p i} pStar := by
    intro p _
    change dualL errX err2F err2G c P pStar ≤ dualL errX err2F err2G c P p
    rw [hdualL_eq pStar, hdualL_eq p]
    simp only [pStar, sub_self, max_self, add_zero]
    linarith [le_max_left (1 - p 0) 0]
  have hndiff : ¬ DifferentiableAt ℝ (dualL errX err2F err2G c P) pStar := by
    rintro ⟨f', hf'⟩
    let g : ℝ → Fin 1 → ℝ := fun x ↦ ((1 : ℝ) + x) • fun _ : Fin 1 ↦ (1 : ℝ)
    have hg0 : g 0 = pStar := by ext i; simp [g, pStar]
    have hline : HasDerivAt (fun x : ℝ ↦ dualL errX err2F err2G c P (g x))
        (f' ((1 : ℝ) • fun _ : Fin 1 ↦ (1 : ℝ))) 0 :=
      (hg0 ▸ hf').comp_hasDerivAt 0
        (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hcomp_eq : (fun x : ℝ ↦ dualL errX err2F err2G c P (g x)) =
        fun x : ℝ ↦ (1 + x) + max (-x) 0 := by
      ext x
      rw [hdualL_eq]
      simp only [g, Pi.smul_apply, smul_eq_mul, mul_one]
      ring_nf
    rw [hcomp_eq] at hline
    have hleft : HasDerivWithinAt (fun x : ℝ ↦ (1 + x) + max (-x) 0) 0 (Set.Iic 0) 0 := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ (1 + x) + max (-x) 0) (fun _ ↦ 1) (Set.Iic 0) :=
        fun x hx ↦ by
          dsimp only
          rw [Set.mem_Iic] at hx
          rw [max_eq_left (by linarith)]
          ring
      exact (hasDerivWithinAt_const 0 (Set.Iic (0 : ℝ)) (1 : ℝ)).congr hcongr
        (by simp)
    have hright : HasDerivWithinAt (fun x : ℝ ↦ (1 + x) + max (-x) 0) 1 (Set.Ici 0) 0 := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ (1 + x) + max (-x) 0) (fun x ↦ 1 + x) (Set.Ici 0) :=
        fun x hx ↦ by
          dsimp only
          rw [Set.mem_Ici] at hx
          rw [max_eq_right (by linarith), add_zero]
      exact ((hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_add (1 : ℝ)).congr hcongr
        (by simp)
    have hu_left := (uniqueDiffWithinAt_Iic 0).eq_deriv (Set.Iic 0)
      (hline.hasDerivWithinAt (s := Set.Iic 0)) hleft
    have hu_right := (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0)
      (hline.hasDerivWithinAt (s := Set.Ici 0)) hright
    linarith
  have hargmax :
      err2F 0 () - ∑ i : Fin 1, pStar i * err2G 0 () i = dualH errX err2F err2G pStar () := by
    rw [hdualH_eq pStar]
    simp [err2F, err2G, pStar]
  have hnot_opt : ¬ IsOptimalAllocation errX err2F err2G c P pStar (fun _ _ ↦ 0) := by
    intro hopt
    have hslack := hopt.sum_mul_eq
    simp [c, pStar] at hslack
  exact ⟨hmin, hndiff, hargmax, hnot_opt⟩

/-- **Erratum 3 upper bound**: under `AssumptionOne`, `worstCaseRegret X f g c Ξ π ≤ 2 * T`
unconditionally for every non-stationarity set `Ξ`. -/
theorem worstCaseRegret_le_two_mul {k m T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    {Ξ : Set (Fin T → Measure Θ)} (hprob : ∀ P ∈ Ξ, ∀ t, IsProbabilityMeasure (P t))
    (π : CausalPolicy X g c (T := T)) :
    worstCaseRegret X f g c Ξ π ≤ 2 * (T : ℝ) := by
  by_cases hne : Ξ.Nonempty
  · refine worstCaseRegret_le hne fun P hP ↦ ?_
    have := hprob P hP
    exact expectedRegret_le_two_mul h hc P π
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, worstCaseRegret_def, Set.image_empty, Real.sSup_empty]
    positivity

/-- **Erratum 3 counterexample**: for every constant `C > 0` and horizon `T₀`, fixing `T = max T₀ 1`
and letting `W_T = (2 T + 1) / C`, every instance `(X, f, g, c)` satisfying `AssumptionOne` and
every policy `π` has `worstCaseRegret < C * max (√T) W_T` (so `Ω(max(√T, W_T))` in Theorems
`\ref{newlowertheorem}` and `\ref{lowertheorem}` cannot hold without `W_T ≤ T` or `min W_T T`). -/
theorem erratum3_unbounded_WT_counterexample {k m : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q) (c : ℕ → Fin m → ℝ) (hc : ∀ T i, 0 ≤ c T i)
    {C : ℝ} (hC : 0 < C) (T₀ : ℕ) :
    ∃ (T : ℕ) (WT : ℝ), T₀ ≤ T ∧ 0 ≤ WT ∧
      ∀ (Ξ : Set (Fin T → Measure Θ)) (_ : ∀ P ∈ Ξ, ∀ t, IsProbabilityMeasure (P t))
        (π : CausalPolicy X g (c T) (T := T)),
        worstCaseRegret X f g (c T) Ξ π < C * max (Real.sqrt (T : ℝ)) WT := by
  let T : ℕ := max T₀ 1
  let WT : ℝ := (2 * (T : ℝ) + 1) / C
  refine ⟨T, WT, le_max_left _ _, by positivity, fun Ξ hprob π ↦ ?_⟩
  have hwc := worstCaseRegret_le_two_mul h (hc T) hprob π
  have hC_WT : C * WT = 2 * (T : ℝ) + 1 := by
    dsimp only [WT]; field_simp [hC.ne']
  have hle_max : C * WT ≤ C * max (Real.sqrt (T : ℝ)) WT :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le
  linarith

/-- Appendix A tier `A_1 = {θ | r_{k-1} ≤ θ}` in `InfiniteSupportBase`. -/
noncomputable def appATierOne (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {θ | (infSuppAtom (k - 1)).1 ≤ θ.1}

/-- Appendix A tier `A_2 = {r_k}` in `InfiniteSupportBase`. -/
noncomputable def appATierTwo (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {infSuppAtom k}

/-- Appendix A tier `A_3 = {θ | θ ≤ r_{k+1}}` in `InfiniteSupportBase`. -/
noncomputable def appATierThree (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {θ | θ.1 ≤ (infSuppAtom (k + 1)).1}

/-- **Erratum 4 exact tier probability identities (Appendix A)**: for all `k ≥ 2`, under
`infSuppMeasure` (defined by the atom weights in `.tex:1403`),
`P(A_1) = 1/2 - 2^{-k}`, `P(A_2) = 2^{-(k+1)}`, and `P(A_3) = 1/2 + 2^{-(k+1)}`
(whereas `.tex:1429` prints swapped signs `-` and `+` between `P(A_1)` and `P(A_3)`). -/
theorem erratum4_appendixA_tier_probabilities {k : ℕ} (hk : 2 ≤ k) :
    infSuppMeasure.real (appATierOne k) = 1 / 2 - (1 / 2 : ℝ) ^ k ∧
    infSuppMeasure.real (appATierTwo k) = (1 / 2 : ℝ) ^ (k + 1) ∧
    infSuppMeasure.real (appATierThree k) = 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by
  have : IsProbabilityMeasure infSuppMeasure := isProbabilityMeasure_infSuppMeasure
  have hm1 : MeasurableSet (appATierOne k) :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  have hm2 : MeasurableSet (appATierTwo k) := MeasurableSet.singleton _
  have hm3 : MeasurableSet (appATierThree k) :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hmem1 : ∀ j : ℕ, infSuppAtom j ∈ appATierOne k ↔ j ∈ Finset.Ico 1 k := by
    intro j
    simp only [appATierOne, Set.mem_ofPred_eq, Finset.mem_Ico]
    rw [infSuppAtom_of_ne_zero (by omega)]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast]
    by_cases hj0 : j = 0
    · subst hj0; rw [infSuppAtom_zero]
      have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
      constructor <;> intro h <;> [linarith; omega]
    · rw [infSuppAtom_of_ne_zero hj0]
      have hj_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      refine ⟨fun h ↦ ?_, fun ⟨_, hjk⟩ ↦ ?_⟩
      · have hle := (div_le_div_iff₀ hk_pos hj_pos).mp (by linarith : 1 / (2 * (k : ℝ)) ≤ _)
        have hnat : j + 1 ≤ k := by exact_mod_cast (show (j : ℝ) + 1 ≤ (k : ℝ) by linarith)
        omega
      · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
        have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
          rw [div_le_div_iff₀ hk_pos hj_pos]; linarith
        linarith
  have hp1 : infSuppMeasure.real (appATierOne k) = 1 / 2 - (1 / 2 : ℝ) ^ k := by
    rw [Measure.real, infSuppMeasure_def, Measure.sum_apply _ hm1]
    have htsum : (∑' j : ℕ, (ENNReal.ofReal (infSuppWeight j) • Measure.dirac (infSuppAtom j))
        (appATierOne k)) = ∑ j ∈ Finset.Ico 1 k, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
      rw [tsum_eq_sum (s := Finset.Ico 1 k)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [smul_apply, Measure.dirac_apply' _ hm1, (hmem1 j).mpr hj,
          infSuppWeight_of_ne_zero hj_ne]
      · intro j hj
        simp [smul_apply, Measure.dirac_apply' _ hm1,
          show infSuppAtom j ∉ appATierOne k from fun h ↦ hj ((hmem1 j).mp h)]
    have hsum_geom : ∑ j ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ (j + 1) = 1 / 2 - (1 / 2 : ℝ) ^ k := by
      have hind : ∀ n : ℕ, 1 ≤ n →
          ∑ j ∈ Finset.Ico 1 n, (1 / 2 : ℝ) ^ (j + 1) = 1 / 2 - (1 / 2 : ℝ) ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      exact hind k (by omega)
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hsum_geom]
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact ENNReal.toReal_ofReal (by linarith [pow_one (1 / 2 : ℝ)])
  have hp2 : infSuppMeasure.real (appATierTwo k) = (1 / 2 : ℝ) ^ (k + 1) := by
    rw [Measure.real, appATierTwo, infSuppMeasure_singleton_atom,
      infSuppWeight_of_ne_zero (by omega), ENNReal.toReal_ofReal (by positivity)]
  have hlt23 : (infSuppAtom (k + 1)).1 < (infSuppAtom k).1 := by
    rw [infSuppAtom_of_ne_zero (Nat.succ_ne_zero k), infSuppAtom_of_ne_zero (by omega)]
    push_cast
    have : 1 / (2 * ((k : ℝ) + 1 + 1)) < 1 / (2 * ((k : ℝ) + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hlt12 : (infSuppAtom k).1 < (infSuppAtom (k - 1)).1 := by
    rw [infSuppAtom_of_ne_zero (by omega), infSuppAtom_of_ne_zero (by omega)]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast]
    have : 1 / (2 * ((k : ℝ) + 1)) < 1 / (2 * (k : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hd12 : Disjoint (appATierOne k) (appATierTwo k) :=
    Set.disjoint_singleton_right.mpr fun hmem ↦ by
      have hlt := Finset.mem_Ico.mp ((hmem1 k).mp hmem); omega
  have hd13 : Disjoint (appATierOne k) (appATierThree k) :=
    Set.disjoint_left.mpr fun θ h1 h3 ↦ by
      change (infSuppAtom (k - 1)).1 ≤ θ.1 at h1
      change θ.1 ≤ (infSuppAtom (k + 1)).1 at h3
      linarith
  have hd23 : Disjoint (appATierTwo k) (appATierThree k) :=
    Set.disjoint_singleton_left.mpr fun hmem ↦ by
      change (infSuppAtom k).1 ≤ (infSuppAtom (k + 1)).1 at hmem
      linarith
  have hsub_cov : Set.range infSuppAtom ⊆ appATierOne k ∪ appATierTwo k ∪ appATierThree k := by
    rintro _ ⟨j, rfl⟩
    by_cases h1 : infSuppAtom j ∈ appATierOne k
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : infSuppAtom j ∈ appATierTwo k
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ?_
        have hnot_ico : ¬ (1 ≤ j ∧ j < k) := by simpa [hmem1 j] using h1
        have hne_k : j ≠ k := fun h ↦ h2 (by simp [appATierTwo, h])
        simp only [appATierThree, Set.mem_ofPred_eq, infSuppAtom_of_ne_zero (Nat.succ_ne_zero k)]
        by_cases hj0 : j = 0
        · subst hj0; rw [infSuppAtom_zero]
          linarith [div_pos one_pos (show (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) + 1) by positivity)]
        · rw [infSuppAtom_of_ne_zero hj0]
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) + 1 := by
            have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
            linarith
          have hdiv : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith
  have hunion_one :
      infSuppMeasure.real (appATierOne k ∪ appATierTwo k ∪ appATierThree k) = 1 := by
    refine le_antisymm ?_ ?_
    · calc infSuppMeasure.real (appATierOne k ∪ appATierTwo k ∪ appATierThree k)
          ≤ infSuppMeasure.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
    · have hrange_real : infSuppMeasure.real (Set.range infSuppAtom) = 1 := by
        rw [Measure.real, infSuppMeasure_range_atom, ENNReal.toReal_one]
      calc (1 : ℝ) = infSuppMeasure.real (Set.range infSuppAtom) := hrange_real.symm
        _ ≤ infSuppMeasure.real (appATierOne k ∪ appATierTwo k ∪ appATierThree k) :=
            measureReal_mono hsub_cov
  have hadd :
      infSuppMeasure.real (appATierOne k ∪ appATierTwo k ∪ appATierThree k) =
        infSuppMeasure.real (appATierOne k) + infSuppMeasure.real (appATierTwo k) +
          infSuppMeasure.real (appATierThree k) := by
    rw [measureReal_union (Disjoint.union_left hd13 hd23) hm3,
      measureReal_union hd12 hm2]
  have hp3 : infSuppMeasure.real (appATierThree k) = 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by
    have hpow_eq : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    linarith
  exact ⟨hp1, hp2, hp3⟩

end ErrataCounterexamples

end Papers.arxiv_2012_06961
