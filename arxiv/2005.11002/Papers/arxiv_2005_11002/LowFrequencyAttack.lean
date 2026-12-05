module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mutaz Melhem, Christiana Chamon, Shahriar
   Ferdous, Laszlo B. Kish, "AC Loop Current Attacks Against The KLJN Secure Key Exchange
   Scheme", arXiv:2005.11002, https://arxiv.org/abs/2005.11002, DOI:
   https://doi.org/10.1142/S0219477521500504. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_11002.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.Probability.Queueing.GaussianSmoothed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Frequency AC Loop Current Attack (Sections 3.1 and 4.2)

Formalizes the low-frequency threshold-crossing attack of Melhem, Chamon, Ferdous, and Kish
(`arXiv:2005.11002`, Sections 3.1 and 4.2, Equations (6)–(10)), together with rigorous
counterexamples and sharp repairs for two source-statement discrepancies:

- **Equations (6)–(10)**: exceedance fraction `gammaStat`, literal Equation (7) threshold
  `literalLowFreqThreshold`, repaired midpoint wire-AC threshold `midpointLowFreqThreshold`,
  and eavesdropper decision rule `lowFreqGuess`.
- **Formalization Note (Equation (7) factor of `1/2`, `paper.md:126`)**: for every `KLJNParams`
  (even with `R_L < R_H`), every constant positive source `U_AAC(t) ≡ c > 0`, and every `N ≥ 1`,
  both `U_AC^LH = R_H c / (R_L + R_H)` and `U_AC^HL = R_L c / (R_L + R_H)` lie strictly below
  the literal Equation (7) threshold `c`, so in the low-noise limit (`T_eff → 0⁺`) Eve guesses
  `HL` in both states and achieves `p → 1/2` rather than `p → 1`.
- **Formalization Note (Section 1.1 resistor ordering `R_L > R_H`, `paper.md:37`)**: when
  `R_H < R_L`, even the repaired midpoint threshold `c / 2` inverts Equations (8)–(9), sending
  Eve's correct-guessing probability to `0` as `T_eff → 0⁺`.
- **Sharp Repaired Low-Frequency Attack (`0 < R_L < R_H` and `midpointLowFreqThreshold`)**:
  exact single-sample Gaussian exceedance probabilities via `ProbabilityTheory.gaussianLocScaleCDF`,
  exact finite-`N` binomial tail formula via `TauCeti.binomLtTailProb`, strict vulnerability
  `p > 1/2` for odd `N`, low-noise vulnerability `p → 1` as `T_eff → 0⁺`, high-noise security
  limit `p → 1/2` as `T_eff → ∞` (for odd `N`), and breakdown in the high-frequency regime
  `f_A / f_C ∈ ℤ_{>0}` (where the threshold vanishes identically and every bit is discarded by
  Equation (10)).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace Papers.arxiv_2005_11002

/-! ### Section 1: Low-Frequency Attack Definitions (Equations (6)–(10)) -/

/-- Fraction `γ_i = N_i⁺ / N` of wire voltage samples strictly exceeding the threshold `uTh`
during a bit exchange period (Equation (6)). -/
def gammaStat (N : ℕ) (uTh : ℝ) (u : Fin N → ℝ) : ℝ :=
  by classical exact ((Finset.univ.filter fun k : Fin N ↦ uTh < u k).card : ℝ) / (N : ℝ)

/-- Literal Equation (7) threshold `(1 / (t₁ - t₀)) ∫_{t₀}^{t₁} U_AAC(t) dt` from `paper.md:126`. -/
def literalLowFreqThreshold (t₀ t₁ : ℝ) (uAAC : ℝ → ℝ) : ℝ :=
  (1 / (t₁ - t₀)) * ∫ t in t₀..t₁, uAAC t

/-- Repaired midpoint wire-AC threshold `(1 / (2 (t₁ - t₀))) ∫_{t₀}^{t₁} U_AAC(t) dt`, equal to
the midpoint of the time-averaged wire AC voltages in `LH` and `HL` (and to the DC-attack
threshold `U_DC / 2`). -/
def midpointLowFreqThreshold (t₀ t₁ : ℝ) (uAAC : ℝ → ℝ) : ℝ :=
  (1 / (2 * (t₁ - t₀))) * ∫ t in t₀..t₁, uAAC t

/-- Eve's low-frequency guessing rule from Equations (8), (9), (10), and the `γ_i = 0.5` discard
rule (`paper.md:135-146`). -/
def lowFreqGuess (uTh γ : ℝ) : EveGuess :=
  if uTh = 0 ∨ γ = 1 / 2 then .undetermined
  else if (0 < uTh ∧ 1 / 2 < γ) ∨ (uTh < 0 ∧ γ < 1 / 2) then .lh
  else .hl

/-- Event that Eve's low-frequency decision matches the true secure resistor configuration `cfg`. -/
def lowFreqCorrectEvent (N : ℕ) (uTh : ℝ) (cfg : ResistorPair) : Set (Fin N → ℝ) :=
  {u | lowFreqGuess uTh (gammaStat N uTh u) = EveGuess.ofSecure cfg}

/-- Eve's overall correct-guessing probability under the low-frequency attack across equiprobable
secure states `LH` and `HL` with fixed threshold `uTh` and sampled AC waveform `uAAC`. -/
def lowFreqCorrectProb (p : KLJNParams) (N : ℕ) (uTh : ℝ) (uAAC : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p.wireSampleMeasure .LH uAAC).real (lowFreqCorrectEvent N uTh .LH) +
    (1 / 2 : ℝ) * (p.wireSampleMeasure .HL uAAC).real (lowFreqCorrectEvent N uTh .HL)

/-- Characterization of the `LH` guess region (Equation (8)). -/
lemma lowFreqGuess_eq_lh_iff (uTh γ : ℝ) :
    lowFreqGuess uTh γ = .lh ↔ (0 < uTh ∧ 1 / 2 < γ) ∨ (uTh < 0 ∧ γ < 1 / 2) := by
  unfold lowFreqGuess
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro (⟨hu, hγ⟩ | ⟨hu, hγ⟩) <;> rcases h1 with rfl | rfl <;> linarith
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h2

/-- Characterization of the `HL` guess region (Equation (9)). -/
lemma lowFreqGuess_eq_hl_iff (uTh γ : ℝ) :
    lowFreqGuess uTh γ = .hl ↔ (0 < uTh ∧ γ < 1 / 2) ∨ (uTh < 0 ∧ 1 / 2 < γ) := by
  unfold lowFreqGuess
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro (⟨hu, hγ⟩ | ⟨hu, hγ⟩) <;> rcases h1 with rfl | rfl <;> linarith
  · constructor
    · intro h; cases h
    · rintro (⟨hu, hγ⟩ | ⟨hu, hγ⟩) <;> rcases h2 with ⟨hu', hγ'⟩ | ⟨hu', hγ'⟩ <;> linarith
  · constructor
    · intro _
      push Not at h1 h2
      rcases lt_or_gt_of_ne h1.1 with hu | hu
      · rcases lt_or_gt_of_ne h1.2 with hγ | hγ
        · exact absurd hγ (not_lt.mpr (h2.2 hu))
        · exact Or.inr ⟨hu, hγ⟩
      · rcases lt_or_gt_of_ne h1.2 with hγ | hγ
        · exact Or.inl ⟨hu, hγ⟩
        · exact absurd hγ (not_lt.mpr (h2.1 hu))
    · intro _; rfl

/-- Characterization of the undetermined / discarded region (Equation (10) and `γ = 0.5`). -/
lemma lowFreqGuess_eq_undetermined_iff (uTh γ : ℝ) :
    lowFreqGuess uTh γ = .undetermined ↔ uTh = 0 ∨ γ = 1 / 2 := by
  unfold lowFreqGuess
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h1
  · constructor
    · intro h; cases h
    · intro h; exact absurd h h1

/-- The repaired midpoint threshold equals the exact midpoint of the time-averaged wire AC
voltages in the `LH` and `HL` states (matching the midpoint threshold structure of Equation (12)
and the DC attack). -/
theorem midpointLowFreqThreshold_eq_avg_wireAC (p : KLJNParams) {t₀ t₁ : ℝ} (uAAC : ℝ → ℝ) :
    midpointLowFreqThreshold t₀ t₁ uAAC =
      ((1 / (t₁ - t₀)) * (∫ t in t₀..t₁, p.wireACVoltage .LH (uAAC t)) +
        (1 / (t₁ - t₀)) * (∫ t in t₀..t₁, p.wireACVoltage .HL (uAAC t))) / 2 := by
  unfold midpointLowFreqThreshold
  simp_rw [p.wireACVoltage_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum := p.acDivider_LH_add_HL
  calc
    1 / (2 * (t₁ - t₀)) * ∫ t in t₀..t₁, uAAC t
      = (1 / (t₁ - t₀) * (1 * ∫ t in t₀..t₁, uAAC t)) / 2 := by
        rw [one_div, one_div, mul_inv]; ring
    _ = (1 / (t₁ - t₀) * ((p.acDivider .LH + p.acDivider .HL) * ∫ t in t₀..t₁, uAAC t)) / 2 := by
        rw [hsum]
    _ = (1 / (t₁ - t₀) * (p.acDivider .LH * ∫ t in t₀..t₁, uAAC t) +
          1 / (t₁ - t₀) * (p.acDivider .HL * ∫ t in t₀..t₁, uAAC t)) / 2 := by ring

/-- For a constant (DC-limit) AC source `U_AAC(t) ≡ c`, the literal Equation (7) threshold is `c`
and the repaired midpoint threshold is `c / 2`. -/
lemma thresholds_const {t₀ t₁ : ℝ} (ht : t₀ < t₁) (c : ℝ) :
    literalLowFreqThreshold t₀ t₁ (fun _ ↦ c) = c ∧
      midpointLowFreqThreshold t₀ t₁ (fun _ ↦ c) = c / 2 := by
  have hne : t₁ - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
  unfold literalLowFreqThreshold midpointLowFreqThreshold
  rw [intervalIntegral.integral_const, smul_eq_mul]
  constructor <;> · field_simp [hne]

/-! ### Section 2: Exact Gaussian Exceedance and Finite-`N` Binomial Formula -/

/-- Exact single-sample exceedance probability under `gaussianReal m v`:
`P(X > uTh) = Φ((m - uTh) / σ)` where `σ = √v > 0`. -/
theorem gaussianReal_Ioi_eq_cdf {m uTh : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    (gaussianReal m v).real (Set.Ioi uTh) =
      cdf (gaussianReal 0 1) ((m - uTh) / Real.sqrt v) := by
  have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hv_eq : Real.toNNReal ((Real.sqrt v) ^ 2) = v := by
    ext
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt hv.le]
  have hcompl : (Set.Ioi uTh : Set ℝ) = (Set.Iic uTh)ᶜ := Set.compl_Iic.symm
  have hmeas : (gaussianReal m v).real (Set.Iic uTh) = gaussianLocScaleCDF uTh m (Real.sqrt v) := by
    have h1 := (gaussianLocScaleCDF_eq_measureReal_Iic hσ.le uTh m).symm
    rwa [hv_eq] at h1
  rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, hmeas]
  have hsymm := gaussianLocScaleCDF_add_symm_of_pos hσ uTh m
  rw [gaussianLocScaleCDF_of_pos hσ m uTh] at hsymm
  linarith

/-- Exact single-sample exceedance probabilities at the repaired midpoint threshold `c / 2`:
in `LH`, `P(U > c / 2) = Φ(κ c / U_eff)`, and in `HL`, `P(U > c / 2) = 1 - Φ(κ c / U_eff)`. -/
theorem singleSample_exceedance_midpoint (p : KLJNParams) (c : ℝ) :
    (gaussianReal (p.wireACVoltage .LH c) (p.wireNoiseVarNN .LH)).real (Set.Ioi (c / 2)) =
        cdf (gaussianReal 0 1) (p.resistorContrast * c / p.wireNoiseRMS .LH) ∧
      (gaussianReal (p.wireACVoltage .HL c) (p.wireNoiseVarNN .HL)).real (Set.Ioi (c / 2)) =
        1 - cdf (gaussianReal 0 1) (p.resistorContrast * c / p.wireNoiseRMS .LH) := by
  have hvLH : 0 < (p.wireNoiseVarNN .LH : ℝ) := by
    rw [p.wireNoiseVarNN_coe]; exact p.wireNoiseVar_pos .LH
  have hvHL : 0 < (p.wireNoiseVarNN .HL : ℝ) := by
    rw [p.wireNoiseVarNN_coe]; exact p.wireNoiseVar_pos .HL
  have hLH := gaussianReal_Ioi_eq_cdf (m := p.wireACVoltage .LH c) (uTh := c / 2) hvLH
  have hHL := gaussianReal_Ioi_eq_cdf (m := p.wireACVoltage .HL c) (uTh := c / 2) hvHL
  rw [p.wireACVoltage_LH_sub_half c, p.wireNoiseVarNN_coe, ← p.wireNoiseRMS_eq .LH] at hLH
  have hsubHL : p.wireACVoltage .HL c - c / 2 = -(p.resistorContrast * c) := by
    linarith [p.half_sub_wireACVoltage_HL c]
  rw [hsubHL, p.wireNoiseVarNN_coe, ← p.wireNoiseVar_LH_eq_HL, ← p.wireNoiseRMS_eq .LH] at hHL
  have hσ : 0 < p.wireNoiseRMS .LH := p.wireNoiseRMS_pos .LH
  refine ⟨hLH, ?_⟩
  rw [hHL]
  have hsymm := gaussianLocScaleCDF_add_symm_of_pos hσ (p.resistorContrast * c) 0
  rw [gaussianLocScaleCDF_of_pos hσ, gaussianLocScaleCDF_of_pos hσ, sub_zero, zero_sub] at hsymm
  linarith

private lemma pi_gaussianReal_filter_eq_cylinder {N : ℕ} (m : ℝ) (v : ℝ≥0) (uTh : ℝ)
    (S : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal m v).real
      {u : Fin N → ℝ | Finset.univ.filter (fun k : Fin N ↦ uTh < u k) = S} =
    ((gaussianReal m v).real (Set.Ioi uTh)) ^ S.card *
      (1 - (gaussianReal m v).real (Set.Ioi uTh)) ^ (N - S.card) := by
  classical
  set μ : Measure ℝ := gaussianReal m v
  set q : ℝ := μ.real (Set.Ioi uTh)
  have hset : {u : Fin N → ℝ | Finset.univ.filter (fun k : Fin N ↦ uTh < u k) = S} =
      Set.univ.pi fun k : Fin N ↦ if k ∈ S then Set.Ioi uTh else Set.Iic uTh := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_univ_pi]
    constructor
    · intro h k
      split_ifs with hk
      · exact (h k).mpr hk
      · exact not_lt.mp fun hlt ↦ hk ((h k).mp hlt)
    · intro h k
      have hk := h k
      split_ifs at hk with hmem
      · exact ⟨fun _ ↦ hmem, fun _ ↦ hk⟩
      · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hk), fun hm ↦ absurd hm hmem⟩
  rw [hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have hcompl : μ.real (Set.Iic uTh) = 1 - q := by
    have h1 : (Set.Ioi uTh : Set ℝ) = (Set.Iic uTh)ᶜ := Set.compl_Iic.symm
    have h2 : q = 1 - μ.real (Set.Iic uTh) := by
      dsimp only [q]
      rw [h1, measureReal_compl measurableSet_Iic, probReal_univ]
    linarith
  have hprod :
      (∏ k : Fin N, (μ (if k ∈ S then Set.Ioi uTh else Set.Iic uTh)).toReal) =
        ∏ k : Fin N, (if k ∈ S then q else 1 - q) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> [rfl; exact hcompl]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun k : Fin N ↦ k ∈ S)).card = S.card := by
    have : Finset.univ.filter (fun k : Fin N ↦ k ∈ S) = S := by ext x; simp
    rw [this]
  have hcard2 : (Finset.univ.filter (fun k : Fin N ↦ k ∉ S)).card = N - S.card := by
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N ↦ k ∈ S))
        (Finset.univ.filter (fun k : Fin N ↦ k ∉ S)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Finset.univ.filter (fun k : Fin N ↦ k ∈ S) ∪
        Finset.univ.filter (fun k : Fin N ↦ k ∉ S) = Finset.univ := by
      ext x; simp [em]
    have hsum : (Finset.univ.filter (fun k : Fin N ↦ k ∈ S)).card +
        (Finset.univ.filter (fun k : Fin N ↦ k ∉ S)).card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  rw [hcard1, hcard2]

private lemma pi_gaussianReal_card_filter_eq_sum {N : ℕ} (m : ℝ) (v : ℝ≥0) (uTh : ℝ)
    (pred : ℕ → Prop) [DecidablePred pred] :
    (Measure.pi fun _ : Fin N ↦ gaussianReal m v).real
      {u : Fin N → ℝ | pred (Finset.univ.filter (fun k : Fin N ↦ uTh < u k)).card} =
    ∑ k ∈ (Finset.range (N + 1)).filter pred,
      (N.choose k : ℝ) * ((gaussianReal m v).real (Set.Ioi uTh)) ^ k *
        (1 - (gaussianReal m v).real (Set.Ioi uTh)) ^ (N - k) := by
  classical
  set P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal m v
  set q : ℝ := (gaussianReal m v).real (Set.Ioi uTh)
  let A : Finset (Fin N) → Set (Fin N → ℝ) :=
    fun S ↦ {u : Fin N → ℝ | Finset.univ.filter (fun k : Fin N ↦ uTh < u k) = S}
  have hA_meas : ∀ S : Finset (Fin N), MeasurableSet (A S) := fun S ↦ by
    have hset : A S = Set.univ.pi fun k : Fin N ↦ if k ∈ S then Set.Ioi uTh else Set.Iic uTh := by
      ext u
      simp only [A, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_univ_pi]
      constructor
      · intro h k
        split_ifs with hk
        · exact (h k).mpr hk
        · exact not_lt.mp fun hlt ↦ hk ((h k).mp hlt)
      · intro h k
        have hk := h k
        split_ifs at hk with hmem
        · exact ⟨fun _ ↦ hmem, fun _ ↦ hk⟩
        · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hk), fun hm ↦ absurd hm hmem⟩
    rw [hset]
    exact MeasurableSet.univ_pi fun k ↦ by
      split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]
  have hA_disj : Set.PairwiseDisjoint (↑((Finset.univ : Finset (Finset (Fin N))).filter
      fun S ↦ pred S.card) : Set (Finset (Fin N))) A := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)
  have hEq : {u : Fin N → ℝ | pred (Finset.univ.filter (fun k : Fin N ↦ uTh < u k)).card} =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S ↦ pred S.card), A S := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨S, hS, hEq⟩ ↦ hEq ▸ hS⟩
  rw [hEq, measureReal_biUnion_finset hA_disj (fun S _ ↦ hA_meas S)]
  have hterm : ∀ S : Finset (Fin N), P.real (A S) = q ^ S.card * (1 - q) ^ (N - S.card) :=
    fun S ↦ pi_gaussianReal_filter_eq_cylinder m v uTh S
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (Finset.range (N + 1)).filter pred)
    (fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hS ⊢
      exact ⟨Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin N)), hS⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have hfib : ((Finset.univ : Finset (Finset (Fin N))).filter fun S ↦ pred S.card).filter
      (fun S ↦ S.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hk.2, h⟩⟩
  rw [hfib]
  have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
      q ^ S.card * (1 - q) ^ (N - S.card) = q ^ k * (1 - q) ^ (N - k) := by
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_fin, nsmul_eq_mul, mul_assoc]

private lemma pi_gaussianReal_gamma_lt_half {N : ℕ} (hN : 1 ≤ N) (m : ℝ) (v : ℝ≥0) (uTh : ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal m v).real
      {u : Fin N → ℝ | gammaStat N uTh u < 1 / 2} =
    TauCeti.binomLtTailProb N ((gaussianReal m v).real (Set.Ioi uTh)) (1 / 2) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hset : {u : Fin N → ℝ | gammaStat N uTh u < 1 / 2} =
      {u : Fin N → ℝ |
        ((Finset.univ.filter (fun k : Fin N ↦ uTh < u k)).card : ℝ) < (1 / 2 : ℝ) * N} := by
    ext u
    simp only [Set.mem_ofPred_eq, gammaStat, div_lt_iff₀ hNpos]
  rw [hset, pi_gaussianReal_card_filter_eq_sum m v uTh (fun k ↦ (k : ℝ) < (1 / 2 : ℝ) * N),
    TauCeti.binomLtTailProb_def]

private lemma pi_gaussianReal_gamma_gt_half {N : ℕ} (hN : 1 ≤ N) (m : ℝ) (v : ℝ≥0) (uTh : ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal m v).real
      {u : Fin N → ℝ | 1 / 2 < gammaStat N uTh u} =
    TauCeti.binomLtTailProb N (1 - (gaussianReal m v).real (Set.Ioi uTh)) (1 / 2) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hset : {u : Fin N → ℝ | 1 / 2 < gammaStat N uTh u} =
      {u : Fin N → ℝ |
        (1 / 2 : ℝ) * N < ((Finset.univ.filter (fun k : Fin N ↦ uTh < u k)).card : ℝ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, gammaStat, lt_div_iff₀ hNpos]
  rw [hset, pi_gaussianReal_card_filter_eq_sum m v uTh (fun k ↦ (1 / 2 : ℝ) * N < (k : ℝ)),
    TauCeti.binomLtTailProb_def]
  refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le N k), ?_⟩
    rw [Nat.cast_sub hk_le]
    linarith [hk.2]
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have h1 : k₁ ≤ N := Nat.lt_succ_iff.mp hk₁.1
    have h2 : k₂ ≤ N := Nat.lt_succ_iff.mp hk₂.1
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp hj.1
    refine ⟨N - j, ?_, Nat.sub_sub_self hj_le⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le N j), ?_⟩
    rw [Nat.cast_sub hj_le]
    linarith [hj.2]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le, sub_sub_cancel]
    ring

/-- Exact closed-form binomial formula for the low-frequency attack's correct-guessing probability
at any threshold `uTh ≠ 0` under quasi-static AC voltage `uAAC ≡ c`. -/
theorem lowFreqCorrectProb_const_eq_binom (p : KLJNParams) {N : ℕ} (hN : 1 ≤ N)
    {uTh : ℝ} (huTh : uTh ≠ 0) (c : ℝ) :
    lowFreqCorrectProb p N uTh (fun _ ↦ c) =
      if 0 < uTh then
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          (1 - (gaussianReal (p.wireACVoltage .LH c) (p.wireNoiseVarNN .LH)).real (Set.Ioi uTh))
          (1 / 2) +
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          ((gaussianReal (p.wireACVoltage .HL c) (p.wireNoiseVarNN .HL)).real (Set.Ioi uTh))
          (1 / 2)
      else
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          ((gaussianReal (p.wireACVoltage .LH c) (p.wireNoiseVarNN .LH)).real (Set.Ioi uTh))
          (1 / 2) +
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          (1 - (gaussianReal (p.wireACVoltage .HL c) (p.wireNoiseVarNN .HL)).real (Set.Ioi uTh))
          (1 / 2) := by
  unfold lowFreqCorrectProb lowFreqCorrectEvent
  simp only [EveGuess.ofSecure_LH, EveGuess.ofSecure_HL, lowFreqGuess_eq_lh_iff,
    lowFreqGuess_eq_hl_iff, KLJNParams.wireSampleMeasure_eq]
  split_ifs with hpos
  · have hnotneg : ¬ uTh < 0 := not_lt.mpr hpos.le
    have hLH : {u : Fin N → ℝ |
        (0 < uTh ∧ 1 / 2 < gammaStat N uTh u) ∨ (uTh < 0 ∧ gammaStat N uTh u < 1 / 2)} =
        {u : Fin N → ℝ | 1 / 2 < gammaStat N uTh u} := by
      ext u; simp [hpos, hnotneg]
    have hHL : {u : Fin N → ℝ |
        (0 < uTh ∧ gammaStat N uTh u < 1 / 2) ∨ (uTh < 0 ∧ 1 / 2 < gammaStat N uTh u)} =
        {u : Fin N → ℝ | gammaStat N uTh u < 1 / 2} := by
      ext u; simp [hpos, hnotneg]
    rw [hLH, hHL, pi_gaussianReal_gamma_gt_half hN, pi_gaussianReal_gamma_lt_half hN]
  · have hneg : uTh < 0 := lt_of_le_of_ne (not_lt.mp hpos) huTh
    have hLH : {u : Fin N → ℝ |
        (0 < uTh ∧ 1 / 2 < gammaStat N uTh u) ∨ (uTh < 0 ∧ gammaStat N uTh u < 1 / 2)} =
        {u : Fin N → ℝ | gammaStat N uTh u < 1 / 2} := by
      ext u; simp [hpos, hneg]
    have hHL : {u : Fin N → ℝ |
        (0 < uTh ∧ gammaStat N uTh u < 1 / 2) ∨ (uTh < 0 ∧ 1 / 2 < gammaStat N uTh u)} =
        {u : Fin N → ℝ | 1 / 2 < gammaStat N uTh u} := by
      ext u; simp [hpos, hneg]
    rw [hLH, hHL, pi_gaussianReal_gamma_lt_half hN, pi_gaussianReal_gamma_gt_half hN]

/-- Under the repaired midpoint threshold `uTh = c / 2` (`c ≠ 0`), Eve's exact low-frequency
correct-guessing probability collapses to a single binomial tail at
`q = Φ(κ · |c| / U_eff)`. -/
theorem lowFreqCorrectProb_midpoint_eq (p : KLJNParams) {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : c ≠ 0) :
    lowFreqCorrectProb p N (c / 2) (fun _ ↦ c) =
      TauCeti.binomLtTailProb N
        (1 - cdf (gaussianReal 0 1) (p.resistorContrast * |c| / p.wireNoiseRMS .LH)) (1 / 2) := by
  have hth : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
  rw [lowFreqCorrectProb_const_eq_binom p hN hth c]
  obtain ⟨hLH, hHL⟩ := singleSample_exceedance_midpoint p c
  rw [hLH, hHL]
  split_ifs with hpos
  · have hcpos : 0 < c := by linarith
    rw [abs_of_pos hcpos]
    ring
  · have hcneg : c < 0 := lt_of_le_of_ne (by linarith) hc
    rw [abs_of_neg hcneg]
    have hσ : 0 < p.wireNoiseRMS .LH := p.wireNoiseRMS_pos .LH
    have hsymm := gaussianLocScaleCDF_add_symm_of_pos hσ (p.resistorContrast * c) 0
    rw [gaussianLocScaleCDF_of_pos hσ, gaussianLocScaleCDF_of_pos hσ, sub_zero, zero_sub] at hsymm
    have heq : cdf (gaussianReal 0 1) (p.resistorContrast * c / p.wireNoiseRMS .LH) =
        1 - cdf (gaussianReal 0 1) (p.resistorContrast * -c / p.wireNoiseRMS .LH) := by
      have hneg_eq : p.resistorContrast * -c / p.wireNoiseRMS .LH =
          -(p.resistorContrast * c) / p.wireNoiseRMS .LH := by ring
      rw [hneg_eq]
      linarith
    rw [heq, sub_sub_cancel]
    ring

/-! ### Section 3: Binomial Tail Bounds and Asymptotic Limits -/

private lemma sum_binom_eq_one (N : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k) = 1 := by
  have h := add_pow r (1 - r) N
  rw [add_sub_cancel, one_pow] at h
  calc
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k)
      = ∑ k ∈ Finset.range (N + 1), r ^ k * (1 - r) ^ (N - k) * (N.choose k : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := h.symm

private lemma pow_le_binomLtTailProb_half {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) ^ N ≤ TauCeti.binomLtTailProb N r (1 / 2) := by
  classical
  rw [TauCeti.binomLtTailProb_def]
  have hmem : 0 ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (1 / 2 : ℝ) * N) := by
    simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_zero]
    exact ⟨Nat.succ_pos N, by positivity⟩
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦ (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k))
    (fun k _ ↦ by
      have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      positivity) hmem
  simpa using hle

private lemma binomLtTailProb_half_le_one_sub_pow {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.binomLtTailProb N r (1 / 2) ≤ 1 - r ^ N := by
  classical
  rw [TauCeti.binomLtTailProb_def]
  let S := (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (1 / 2 : ℝ) * (N : ℝ))
  have hmemN : N ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt]
    intro _
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hsub : insert N S ⊆ Finset.range (N + 1) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with hk0 | hk'
    · rw [hk0]; exact Finset.mem_range.mpr (Nat.lt_succ_self N)
    · exact (Finset.mem_filter.mp hk').1
  have hsum_le :
      ∑ k ∈ insert N S, (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k) ≤
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
      have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      positivity
  rw [Finset.sum_insert hmemN, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
    one_mul, sum_binom_eq_one N r] at hsum_le
  have hposN : (0 : ℝ) < N := by exact_mod_cast hN
  change ∑ k ∈ S, (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k) ≤ 1 - r ^ N
  linarith

/-- For any odd sample size `N = 2m + 1` and single-sample probability `q > 1/2`, the majority
vote succeeds with probability strictly greater than `1/2`. -/
theorem one_half_lt_binomLtTailProb_odd (m : ℕ) {q : ℝ} (hq : 1 / 2 < q) (hq1 : q ≤ 1) :
    1 / 2 < TauCeti.binomLtTailProb (2 * m + 1) (1 - q) (1 / 2) := by
  classical
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · have hle := pow_le_binomLtTailProb_half (N := 2 * m + 1) (by omega) (r := 0) le_rfl zero_le_one
    norm_num at hle ⊢
    linarith
  set N : ℕ := 2 * m + 1
  set r : ℝ := 1 - q
  have hrpos : 0 < r := sub_pos.mpr hq_lt
  have h1r : 1 - r = q := by dsimp only [r]; ring
  have htot : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * r ^ k * q ^ (N - k) = 1 := by
    simpa only [h1r] using sum_binom_eq_one N r
  let S₁ := (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (1 / 2 : ℝ) * N)
  let S₂ := (Finset.range (N + 1)).filter (fun k : ℕ ↦ ¬ (k : ℝ) < (1 / 2 : ℝ) * N)
  have hsplit : ∑ k ∈ S₁, (N.choose k : ℝ) * r ^ k * q ^ (N - k) +
      ∑ k ∈ S₂, (N.choose k : ℝ) * r ^ k * q ^ (N - k) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, htot]
  have hS₂_eq : ∑ k ∈ S₂, (N.choose k : ℝ) * r ^ k * q ^ (N - k) =
      ∑ k ∈ S₁, (N.choose k : ℝ) * r ^ (N - k) * q ^ k := by
    refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, not_lt] at hk ⊢
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
      have hkne : 2 * k ≠ N := by dsimp only [N]; omega
      have hgt : (1 / 2 : ℝ) * N < (k : ℝ) := by
        rcases eq_or_lt_of_le hk.2 with heq | hlt
        · exfalso
          have h2k : (2 * k : ℝ) = (N : ℝ) := by linarith
          exact hkne (by exact_mod_cast h2k)
        · exact hlt
      refine ⟨Nat.lt_succ_of_le (Nat.sub_le N k), ?_⟩
      rw [Nat.cast_sub hk_le]
      linarith
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have h1 : k₁ ≤ N := Nat.lt_succ_iff.mp hk₁.1
      have h2 : k₂ ≤ N := Nat.lt_succ_iff.mp hk₂.1
      omega
    · intro j hj
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp hj.1
      refine ⟨N - j, ?_, Nat.sub_sub_self hj_le⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_range, not_lt]
      refine ⟨Nat.lt_succ_of_le (Nat.sub_le N j), ?_⟩
      rw [Nat.cast_sub hj_le]
      linarith [hj.2]
    · intro k hk
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
      rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
  have hlt_sum : ∑ k ∈ S₁, (N.choose k : ℝ) * r ^ (N - k) * q ^ k <
      ∑ k ∈ S₁, (N.choose k : ℝ) * r ^ k * q ^ (N - k) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ ?_
    · refine ⟨0, ?_⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_range, Nat.cast_zero]
      exact ⟨Nat.succ_pos N, by dsimp only [N]; positivity⟩
    · intro k hk
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
      have hlt_k : k < N - k := by
        have h2k : (2 * k : ℝ) < (N : ℝ) := by linarith [hk.2]
        have h2kn : 2 * k < N := by exact_mod_cast h2k
        omega
      have hchoose : (0 : ℝ) < N.choose k := by
        exact_mod_cast Nat.choose_pos hk_le
      have hr_lt_q : r < q := by dsimp only [r]; linarith
      have hdiff_pos : 0 < (N - k) - k := by omega
      have h1 : r ^ ((N - k) - k) < q ^ ((N - k) - k) :=
        pow_lt_pow_left₀ hr_lt_q hrpos.le hdiff_pos.ne'
      have h2 : r ^ (N - k) * q ^ k = (r ^ k * q ^ k) * r ^ ((N - k) - k) := by
        rw [mul_right_comm, ← pow_add, add_tsub_cancel_of_le hlt_k.le]
      have h3 : r ^ k * q ^ (N - k) = (r ^ k * q ^ k) * q ^ ((N - k) - k) := by
        rw [mul_assoc, ← pow_add, add_tsub_cancel_of_le hlt_k.le]
      have hpow_lt : r ^ (N - k) * q ^ k < r ^ k * q ^ (N - k) := by
        rw [h2, h3]
        exact mul_lt_mul_of_pos_left h1 (by positivity)
      have hmul := mul_lt_mul_of_pos_left hpow_lt hchoose
      linarith
  have hS₁_def : TauCeti.binomLtTailProb N r (1 / 2) =
      ∑ k ∈ S₁, (N.choose k : ℝ) * r ^ k * q ^ (N - k) := by
    rw [TauCeti.binomLtTailProb_def]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [h1r]
  rw [hS₁_def]
  linarith

/-- For any odd sample size `N = 2m + 1`, the fair binomial majority tail equals `1 / 2`. -/
theorem binomLtTailProb_odd_half (m : ℕ) :
    TauCeti.binomLtTailProb (2 * m + 1) (1 / 2) (1 / 2) = 1 / 2 := by
  classical
  set N : ℕ := 2 * m + 1
  let S₁ := (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (1 / 2 : ℝ) * N)
  let S₂ := (Finset.range (N + 1)).filter (fun k : ℕ ↦ ¬ (k : ℝ) < (1 / 2 : ℝ) * N)
  have hsplit : ∑ k ∈ S₁, (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (N - k) +
      ∑ k ∈ S₂, (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (N - k) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_binom_eq_one N (1 / 2)]
  have hS₂_eq : ∑ k ∈ S₂, (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (N - k) =
      ∑ k ∈ S₁, (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (N - k) := by
    refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, not_lt] at hk ⊢
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
      have hkne : 2 * k ≠ N := by dsimp only [N]; omega
      have hgt : (1 / 2 : ℝ) * N < (k : ℝ) := by
        rcases eq_or_lt_of_le hk.2 with heq | hlt
        · exfalso
          have h2k : (2 * k : ℝ) = (N : ℝ) := by linarith
          exact hkne (by exact_mod_cast h2k)
        · exact hlt
      refine ⟨Nat.lt_succ_of_le (Nat.sub_le N k), ?_⟩
      rw [Nat.cast_sub hk_le]
      linarith
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have h1 : k₁ ≤ N := Nat.lt_succ_iff.mp hk₁.1
      have h2 : k₂ ≤ N := Nat.lt_succ_iff.mp hk₂.1
      omega
    · intro j hj
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp hj.1
      refine ⟨N - j, ?_, Nat.sub_sub_self hj_le⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_range, not_lt]
      refine ⟨Nat.lt_succ_of_le (Nat.sub_le N j), ?_⟩
      rw [Nat.cast_sub hj_le]
      linarith [hj.2]
    · intro k hk
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
      rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
      have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hhalf]
      ring
  rw [TauCeti.binomLtTailProb_def]
  change ∑ k ∈ S₁, (N.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (N - k) = 1 / 2
  linarith

private lemma tendsto_div_wireNoiseRMS_atTop_of_pos (p : KLJNParams) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ ↦ a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))
      (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun T : ℝ ↦ Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun T : ℝ ↦ Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
          (𝓝 0) (𝓝 (Real.sqrt (0 / p.tEff) * p.wireNoiseRMS .LH)) :=
        (((continuous_id.div_const p.tEff).sqrt.mul_const _).continuousAt).tendsto
      rw [zero_div, Real.sqrt_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hpos : 0 < T := hT
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hpos p.htEff)) (p.wireNoiseRMS_pos .LH)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero h1
  have hmul := Filter.Tendsto.const_mul_atTop ha hinv
  refine hmul.congr fun T ↦ ?_
  simp [div_eq_mul_inv]

private lemma tendsto_div_wireNoiseRMS_atBot_of_neg (p : KLJNParams) {a : ℝ} (ha : a < 0) :
    Tendsto (fun T : ℝ ↦ a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))
      (𝓝[>] 0) atBot := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have h := tendsto_div_wireNoiseRMS_atTop_of_pos p hpos
  have hneg := Filter.tendsto_neg_atTop_atBot.comp h
  refine hneg.congr fun T ↦ ?_
  simp [neg_div]

private lemma tendsto_div_wireNoiseRMS_zero_atTop (p : KLJNParams) (a : ℝ) :
    Tendsto (fun T : ℝ ↦ a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun T : ℝ ↦ Real.sqrt (T / p.tEff)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.atTop_div_const p.htEff tendsto_id)
  have hmul : Tendsto (fun T : ℝ ↦ Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH) atTop atTop :=
    Filter.Tendsto.atTop_mul_const (p.wireNoiseRMS_pos .LH) hsqrt
  exact tendsto_const_nhds.div_atTop hmul

private lemma tendsto_cdf_gaussianReal_atTop :
    Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) atTop (𝓝 1) := by
  have h := tendsto_gaussianLocScaleCDF_atTop 0 1
  have heq : (fun a : ℝ ↦ gaussianLocScaleCDF a 0 1) = fun a : ℝ ↦ cdf (gaussianReal 0 1) a := by
    ext a
    rw [gaussianLocScaleCDF_of_pos one_pos, sub_zero, div_one]
  rwa [heq] at h

private lemma tendsto_cdf_gaussianReal_atBot :
    Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) atBot (𝓝 0) := by
  have h := tendsto_gaussianLocScaleCDF_atBot 0 1
  have heq : (fun a : ℝ ↦ gaussianLocScaleCDF a 0 1) = fun a : ℝ ↦ cdf (gaussianReal 0 1) a := by
    ext a
    rw [gaussianLocScaleCDF_of_pos one_pos, sub_zero, div_one]
  rwa [heq] at h

private lemma continuous_cdf_gaussianReal :
    Continuous (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) := by
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fun y : ℝ ↦ cdf (gaussianReal 0 1) y) x := fun x ↦ by
    have hd := hasDerivAt_gaussianLocScaleCDF_left one_pos x 0
    have heq : (fun y : ℝ ↦ gaussianLocScaleCDF y 0 1) = fun y : ℝ ↦ cdf (gaussianReal 0 1) y := by
      ext y; rw [gaussianLocScaleCDF_of_pos one_pos, sub_zero, div_one]
    rw [heq] at hd
    exact hd.differentiableAt
  exact continuous_iff_continuousAt.mpr fun x ↦ (hdiff x).continuousAt

private lemma continuous_binomLtTailProb (N : ℕ) (δ : ℝ) :
    Continuous (fun r : ℝ ↦ TauCeti.binomLtTailProb N r δ) := by
  classical
  have hfun : (fun r : ℝ ↦ TauCeti.binomLtTailProb N r δ) = fun r : ℝ ↦
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ (k : ℝ) < δ * N),
        (N.choose k : ℝ) * r ^ k * (1 - r) ^ (N - k) := by
    ext r; exact TauCeti.binomLtTailProb_def N r δ
  rw [hfun]
  fun_prop

/-! ### Section 4: Vulnerability & Security Theorems for the Repaired Low-Frequency Attack -/

/-- Strict vulnerability of KLJN against the repaired low-frequency attack (Sections 3.1 & 4.2):
for `0 < R_L < R_H`, any nonzero quasi-static AC voltage `c ≠ 0`, and any odd sample count
`N = 2m + 1`, Eve's correct-guessing probability is strictly greater than `1/2`. -/
theorem lowFreq_strict_vulnerability_odd (p : KLJNParams) (hlt : p.rL < p.rH) (m : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    1 / 2 < lowFreqCorrectProb p (2 * m + 1) (c / 2) (fun _ ↦ c) := by
  rw [lowFreqCorrectProb_midpoint_eq p (by omega) hc]
  have harg : 0 < p.resistorContrast * |c| / p.wireNoiseRMS .LH :=
    div_pos (mul_pos (p.resistorContrast_pos hlt) (abs_pos.mpr hc)) (p.wireNoiseRMS_pos .LH)
  have hhalf_lt :
      1 / 2 < cdf (gaussianReal 0 1) (p.resistorContrast * |c| / p.wireNoiseRMS .LH) := by
    have hmono : gaussianLocScaleCDF 0 0 1 <
        gaussianLocScaleCDF (p.resistorContrast * |c| / p.wireNoiseRMS .LH) 0 1 :=
      strictMono_gaussianLocScaleCDF_left one_pos 0 harg
    rw [gaussianLocScaleCDF_self_of_pos one_pos 0, gaussianLocScaleCDF_of_pos one_pos,
      sub_zero, div_one] at hmono
    exact hmono
  exact one_half_lt_binomLtTailProb_odd m hhalf_lt (cdf_le_one _ _)

/-- Low-noise vulnerability limit (Section 4.2): for `0 < R_L < R_H`, any `N ≥ 1`, and any nonzero
quasi-static AC voltage `c ≠ 0`, as the effective noise temperature `T_eff → 0⁺` (equivalently
`U_eff → 0⁺`), Eve's repaired low-frequency correct-guessing probability converges to `1`. -/
theorem tendsto_lowFreqCorrectProb_one_as_temp_zero (p : KLJNParams) (hlt : p.rL < p.rH)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) N (c / 2) (fun _ ↦ c) else 0)
      (𝓝[>] 0) (𝓝 1) := by
  set a : ℝ := p.resistorContrast * |c|
  have ha : 0 < a := mul_pos (p.resistorContrast_pos hlt) (abs_pos.mpr hc)
  have hq : Tendsto
      (fun T : ℝ ↦ cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_cdf_gaussianReal_atTop.comp (tendsto_div_wireNoiseRMS_atTop_of_pos p ha)
  have hpow : Tendsto
      (fun T : ℝ ↦
        (cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) ^ N)
      (𝓝[>] 0) (𝓝 1) := by
    simpa [one_pow] using hq.pow N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos, lowFreqCorrectProb_midpoint_eq (p.withTemp T hpos) hN hc,
      p.resistorContrast_withTemp T hpos, p.wireNoiseRMS_withTemp .LH T hpos]
    set x := a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
    have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg (gaussianReal 0 1) x
    have hcdf_le : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one (gaussianReal 0 1) x
    have hle := pow_le_binomLtTailProb_half hN (r := 1 - cdf (gaussianReal 0 1) x)
      (by linarith) (by linarith)
    simpa [sub_sub_cancel] using hle
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos, lowFreqCorrectProb_midpoint_eq (p.withTemp T hpos) hN hc]
    set x := (p.withTemp T hpos).resistorContrast * |c| / (p.withTemp T hpos).wireNoiseRMS .LH
    have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg (gaussianReal 0 1) x
    have hcdf_le : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one (gaussianReal 0 1) x
    exact TauCeti.binomLtTailProb_le_one (by linarith) (by linarith) (1 / 2)

/-- High-noise security limit (Section 4.2 and Section 5(iii)): for any odd sample count
`N = 2m + 1` and any `c ≠ 0`, as `T_eff → ∞` (equivalently `U_eff → ∞`), Eve's repaired
low-frequency correct-guessing probability converges to `1/2` (perfect security). -/
theorem tendsto_lowFreqCorrectProb_half_as_temp_atTop (p : KLJNParams) (m : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) (2 * m + 1) (c / 2) (fun _ ↦ c) else 0)
      atTop (𝓝 (1 / 2)) := by
  set a : ℝ := p.resistorContrast * |c|
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h := gaussianLocScaleCDF_self_of_pos one_pos 0
    rw [gaussianLocScaleCDF_of_pos one_pos, sub_zero, zero_div] at h
    exact h
  have h0 : Tendsto
      (fun T : ℝ ↦ cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      atTop (𝓝 (1 / 2)) := by
    rw [← hcdf0]
    exact (continuous_cdf_gaussianReal.continuousAt.tendsto).comp
      (tendsto_div_wireNoiseRMS_zero_atTop p a)
  have hq : Tendsto
      (fun T : ℝ ↦ 1 - cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      atTop (𝓝 (1 / 2)) := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [← hhalf]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hcont : Tendsto (fun r : ℝ ↦ TauCeti.binomLtTailProb (2 * m + 1) r (1 / 2))
      (𝓝 (1 / 2)) (𝓝 (1 / 2)) := by
    have h := (continuous_binomLtTailProb (2 * m + 1) (1 / 2)).continuousAt (x := 1 / 2)
    rw [ContinuousAt, binomLtTailProb_odd_half m] at h
    exact h
  have hbin : Tendsto
      (fun T : ℝ ↦ TauCeti.binomLtTailProb (2 * m + 1)
        (1 - cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      atTop (𝓝 (1 / 2)) :=
    hcont.comp hq
  have hcongr :
      (fun T : ℝ ↦ TauCeti.binomLtTailProb (2 * m + 1)
        (1 - cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      =ᶠ[atTop]
      (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) (2 * m + 1) (c / 2) (fun _ ↦ c) else 0) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    symm
    rw [dite_eq_left hT, lowFreqCorrectProb_midpoint_eq (p.withTemp T hT) (by omega) hc,
      p.resistorContrast_withTemp T hT, p.wireNoiseRMS_withTemp .LH T hT]
  exact hbin.congr' hcongr

/-! ### Section 5: Formalization Notes — Counterexamples to Literal Eq. (7) and Line 37 -/

/-- Formalization Note (`paper.md:126`, Equation (7)): for EVERY `p : KLJNParams` with `R_L < R_H`,
every constant positive AC voltage `U_AAC(t) ≡ c > 0`, every bit interval `t₀ < t₁`, and every
`N ≥ 1`, BOTH wire AC voltages `U_AC^LH` and `U_AC^HL` lie strictly below the literal Equation (7)
threshold `c`, so noiseless Eve computes `γ = 0 < 0.5` and guesses `HL` in BOTH states. By
contrast, the repaired midpoint threshold `c / 2` separates `U_AC^HL < c / 2 < U_AC^LH` and
identifies both noiseless states correctly. -/
theorem literal_eq7_fails_to_separate_LH_HL (p : KLJNParams) (hlt : p.rL < p.rH)
    {t₀ t₁ c : ℝ} (ht : t₀ < t₁) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    let uLit := literalLowFreqThreshold t₀ t₁ (fun _ ↦ c)
    let uMid := midpointLowFreqThreshold t₀ t₁ (fun _ ↦ c)
    uLit = c ∧
      p.wireACVoltage .LH c < uLit ∧
      p.wireACVoltage .HL c < uLit ∧
      lowFreqGuess uLit (gammaStat N uLit (fun _ ↦ p.wireACVoltage .LH c)) = .hl ∧
      lowFreqGuess uLit (gammaStat N uLit (fun _ ↦ p.wireACVoltage .HL c)) = .hl ∧
      lowFreqGuess uMid (gammaStat N uMid (fun _ ↦ p.wireACVoltage .LH c)) = .lh ∧
      lowFreqGuess uMid (gammaStat N uMid (fun _ ↦ p.wireACVoltage .HL c)) = .hl := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hlit, hmid⟩ := thresholds_const ht c
  have hLH_lt : p.wireACVoltage .LH c < c := by
    rw [p.wireACVoltage_eq]
    nlinarith [p.acDivider_lt_one .LH]
  have hHL_lt : p.wireACVoltage .HL c < c := by
    rw [p.wireACVoltage_eq]
    nlinarith [p.acDivider_lt_one .HL]
  have hκ : 0 < p.resistorContrast := p.resistorContrast_pos hlt
  have hmid_lt_LH : c / 2 < p.wireACVoltage .LH c := by
    linarith [p.wireACVoltage_LH_sub_half c, mul_pos hκ hc]
  have hHL_lt_mid : p.wireACVoltage .HL c < c / 2 := by
    linarith [p.half_sub_wireACVoltage_HL c, mul_pos hκ hc]
  have hgamma_zero : ∀ t y : ℝ, y < t → gammaStat N t (fun _ : Fin N ↦ y) = 0 := fun t y hy ↦ by
    classical
    unfold gammaStat
    have hempty : Finset.univ.filter (fun _ : Fin N ↦ t < y) = ∅ := by
      ext k; simp [not_lt.mpr hy.le]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hgamma_one : ∀ t y : ℝ, t < y → gammaStat N t (fun _ : Fin N ↦ y) = 1 := fun t y hy ↦ by
    classical
    unfold gammaStat
    have hall : Finset.univ.filter (fun _ : Fin N ↦ t < y) = Finset.univ := by
      ext k; simp [hy]
    rw [hall, Finset.card_univ, Fintype.card_fin, div_self hNne]
  refine ⟨hlit, hlit.symm ▸ hLH_lt, hlit.symm ▸ hHL_lt, ?_, ?_, ?_, ?_⟩
  · rw [hlit, hgamma_zero c _ hLH_lt, lowFreqGuess_eq_hl_iff]
    exact Or.inl ⟨hc, by norm_num⟩
  · rw [hlit, hgamma_zero c _ hHL_lt, lowFreqGuess_eq_hl_iff]
    exact Or.inl ⟨hc, by norm_num⟩
  · rw [hmid, hgamma_one (c / 2) _ hmid_lt_LH, lowFreqGuess_eq_lh_iff]
    exact Or.inl ⟨by linarith, by norm_num⟩
  · rw [hmid, hgamma_zero (c / 2) _ hHL_lt_mid, lowFreqGuess_eq_hl_iff]
    exact Or.inl ⟨by linarith, by norm_num⟩

/-- Formalization Note (`paper.md:126`, Equation (7), probabilistic low-noise refutation):
under literal Equation (7) (`uTh = c > 0`), for EVERY `p : KLJNParams` (including `R_L < R_H`) and
every `N ≥ 1`, as `T_eff → 0⁺` (`U_eff → 0⁺`), Eve's correct-guessing probability converges to `1/2`
rather than `1` (refuting the Section 4.2 claim that Equations (6)–(10) achieve `p = 1` at low
noise). -/
theorem literal_eq7_lowNoise_tendsto_half (p : KLJNParams) {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) N c (fun _ ↦ c) else 0)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  set dLH : ℝ := p.wireACVoltage .LH c - c
  set dHL : ℝ := p.wireACVoltage .HL c - c
  have hdLH : dLH < 0 := by
    dsimp only [dLH]; rw [p.wireACVoltage_eq]; nlinarith [p.acDivider_lt_one .LH]
  have hdHL : dHL < 0 := by
    dsimp only [dHL]; rw [p.wireACVoltage_eq]; nlinarith [p.acDivider_lt_one .HL]
  have hqLH : Tendsto
      (fun T : ℝ ↦ cdf (gaussianReal 0 1) (dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_cdf_gaussianReal_atBot.comp (tendsto_div_wireNoiseRMS_atBot_of_neg p hdLH)
  have hqHL : Tendsto
      (fun T : ℝ ↦ cdf (gaussianReal 0 1) (dHL / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_cdf_gaussianReal_atBot.comp (tendsto_div_wireNoiseRMS_atBot_of_neg p hdHL)
  have htermLH : Tendsto
      (fun T : ℝ ↦ TauCeti.binomLtTailProb N
        (1 - cdf (gaussianReal 0 1) (dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto
        (fun T : ℝ ↦
          1 - (1 - cdf (gaussianReal 0 1)
            (dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) ^ N)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hqLH).pow N)
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1
      simpa [sub_zero, one_pow, sub_self] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with T _
      set x := dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
      have hnn := cdf_nonneg (gaussianReal 0 1) x
      have hle := cdf_le_one (gaussianReal 0 1) x
      exact TauCeti.binomLtTailProb_nonneg (by linarith) (by linarith) (1 / 2)
    · filter_upwards [self_mem_nhdsWithin] with T _
      set x := dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
      have hnn := cdf_nonneg (gaussianReal 0 1) x
      have hle := cdf_le_one (gaussianReal 0 1) x
      exact binomLtTailProb_half_le_one_sub_pow hN (by linarith) (by linarith)
  have htermHL : Tendsto
      (fun T : ℝ ↦ TauCeti.binomLtTailProb N
        (cdf (gaussianReal 0 1) (dHL / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have hlower : Tendsto
        (fun T : ℝ ↦
          (1 - cdf (gaussianReal 0 1) (dHL / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) ^ N)
        (𝓝[>] 0) (𝓝 1) := by
      simpa [sub_zero, one_pow] using (tendsto_const_nhds (x := (1 : ℝ)).sub hqHL).pow N
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with T _
      exact pow_le_binomLtTailProb_half hN (cdf_nonneg _ _) (cdf_le_one _ _)
    · filter_upwards [self_mem_nhdsWithin] with T _
      exact TauCeti.binomLtTailProb_le_one (cdf_nonneg _ _) (cdf_le_one _ _) (1 / 2)
  have hcomb : Tendsto (fun T : ℝ ↦
      (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
        (1 - cdf (gaussianReal 0 1) (dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2) +
      (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
        (cdf (gaussianReal 0 1) (dHL / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h := (htermLH.const_mul (1 / 2 : ℝ)).add (htermHL.const_mul (1 / 2 : ℝ))
    simpa [mul_zero, mul_one, zero_add] using h
  have hcongr :
      (fun T : ℝ ↦
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          (1 - cdf (gaussianReal 0 1)
            (dLH / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2) +
        (1 / 2 : ℝ) * TauCeti.binomLtTailProb N
          (cdf (gaussianReal 0 1) (dHL / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) (1 / 2))
      =ᶠ[𝓝[>] 0]
      (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) N c (fun _ ↦ c) else 0) := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    symm
    rw [dite_eq_left hpos, lowFreqCorrectProb_const_eq_binom (p.withTemp T hpos) hN hc.ne' c,
      ite_eq_left hc]
    have hvLH : 0 < ((p.withTemp T hpos).wireNoiseVarNN .LH : ℝ) := by
      rw [(p.withTemp T hpos).wireNoiseVarNN_coe]; exact (p.withTemp T hpos).wireNoiseVar_pos .LH
    have hvHL : 0 < ((p.withTemp T hpos).wireNoiseVarNN .HL : ℝ) := by
      rw [(p.withTemp T hpos).wireNoiseVarNN_coe]; exact (p.withTemp T hpos).wireNoiseVar_pos .HL
    rw [gaussianReal_Ioi_eq_cdf hvLH, gaussianReal_Ioi_eq_cdf hvHL,
      (p.withTemp T hpos).wireNoiseVarNN_coe, (p.withTemp T hpos).wireNoiseVarNN_coe,
      ← (p.withTemp T hpos).wireNoiseVar_LH_eq_HL, p.wireACVoltage_withTemp,
      p.wireACVoltage_withTemp, ← (p.withTemp T hpos).wireNoiseRMS_eq .LH,
      p.wireNoiseRMS_withTemp .LH T hpos]
  exact hcomb.congr' hcongr

/-- Formalization Note (`paper.md:37`, Section 1.1 resistor ordering `R_L > R_H`): when `R_H < R_L`,
even with the repaired midpoint threshold `c / 2` (`c ≠ 0`), Equations (8)–(9) are inverted and
Eve's correct-guessing probability converges to `0` as `T_eff → 0⁺` (rather than `1`). -/
theorem literal_rL_gt_rH_inverts_lowFreq_attack (p : KLJNParams) (hgt : p.rH < p.rL)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        lowFreqCorrectProb (p.withTemp T hT) N (c / 2) (fun _ ↦ c) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  set a : ℝ := p.resistorContrast * |c|
  have ha : a < 0 := by
    have hκ : p.resistorContrast < 0 := by
      rw [p.resistorContrast_eq]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hgt) (by linarith [p.hrL, p.hrH])
    exact mul_neg_of_neg_of_pos hκ (abs_pos.mpr hc)
  have hq : Tendsto
      (fun T : ℝ ↦ cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_cdf_gaussianReal_atBot.comp (tendsto_div_wireNoiseRMS_atBot_of_neg p ha)
  have hupper : Tendsto
      (fun T : ℝ ↦
        1 - (1 - cdf (gaussianReal 0 1) (a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH))) ^ N)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hq).pow N)
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1
    simpa [sub_zero, one_pow, sub_self] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos, lowFreqCorrectProb_midpoint_eq (p.withTemp T hpos) hN hc]
    set x := (p.withTemp T hpos).resistorContrast * |c| / (p.withTemp T hpos).wireNoiseRMS .LH
    have hnn := cdf_nonneg (gaussianReal 0 1) x
    have hle := cdf_le_one (gaussianReal 0 1) x
    exact TauCeti.binomLtTailProb_nonneg (by linarith) (by linarith) (1 / 2)
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos, lowFreqCorrectProb_midpoint_eq (p.withTemp T hpos) hN hc,
      p.resistorContrast_withTemp T hpos, p.wireNoiseRMS_withTemp .LH T hpos]
    set x := a / (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)
    have hnn := cdf_nonneg (gaussianReal 0 1) x
    have hle := cdf_le_one (gaussianReal 0 1) x
    exact binomLtTailProb_half_le_one_sub_pow hN (by linarith) (by linarith)

/-! ### Section 6: Failure of the Low-Frequency Attack in the High-Frequency Limit (§3.2) -/

/-- Exact integral of a sinusoidal AC voltage `A cos(2π f_A t + φ)` over a bit exchange period
`[t₀, t₁]`. -/
theorem intervalIntegral_sinusoidal_ac (A φ : ℝ) {fA : ℝ} (hfA : fA ≠ 0) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, A * Real.cos (2 * Real.pi * fA * t + φ) =
      (A / (2 * Real.pi * fA)) *
        (Real.sin (2 * Real.pi * fA * t₁ + φ) - Real.sin (2 * Real.pi * fA * t₀ + φ)) := by
  have hω : 2 * Real.pi * fA ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hfA
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun x ↦ (A / (2 * Real.pi * fA)) * Real.sin (2 * Real.pi * fA * x + φ))
        (A * Real.cos (2 * Real.pi * fA * t + φ)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x ↦ 2 * Real.pi * fA * x + φ) (2 * Real.pi * fA) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi * fA)).add_const φ
    have hsin : HasDerivAt (fun x ↦ Real.sin (2 * Real.pi * fA * x + φ))
        (Real.cos (2 * Real.pi * fA * t + φ) * (2 * Real.pi * fA)) t :=
      hlin.sin
    have hmul := hsin.const_mul (A / (2 * Real.pi * fA))
    exact hmul.congr_deriv (by field_simp [hω])
  have hint : IntervalIntegrable (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)) volume t₀ t₁ :=
    Continuous.intervalIntegrable (by fun_prop) t₀ t₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Complete failure of the low-frequency attack at integer frequency ratios `f_A / f_C = k ∈ ℤ`
(as in Section 4.3 where `f_C = 500 Hz` and `f_A ∈ {2, 16, 32} kHz`): both the literal and
repaired thresholds vanish identically, so Equation (10) discards every bit as undetermined. -/
theorem lowFreq_fails_at_integer_cycles (A φ : ℝ) {fA t₀ t₁ : ℝ} (hfA : fA ≠ 0)
    {k : ℤ} (hcycles : fA * (t₁ - t₀) = k) (γ : ℝ) :
    literalLowFreqThreshold t₀ t₁ (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)) = 0 ∧
      midpointLowFreqThreshold t₀ t₁ (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)) = 0 ∧
      lowFreqGuess
        (midpointLowFreqThreshold t₀ t₁ (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)))
        γ = .undetermined := by
  have hint0 : ∫ t in t₀..t₁, A * Real.cos (2 * Real.pi * fA * t + φ) = 0 := by
    rw [intervalIntegral_sinusoidal_ac A φ hfA t₀ t₁]
    have hshift : 2 * Real.pi * fA * t₁ + φ =
        (2 * Real.pi * fA * t₀ + φ) + (k : ℝ) * (2 * Real.pi) := by
      have : fA * t₁ = fA * t₀ + k := by linarith
      calc
        2 * Real.pi * fA * t₁ + φ = 2 * Real.pi * (fA * t₁) + φ := by ring
        _ = 2 * Real.pi * (fA * t₀ + k) + φ := by rw [this]
        _ = (2 * Real.pi * fA * t₀ + φ) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hshift, Real.sin_add_int_mul_two_pi, sub_self, mul_zero]
  have hlit : literalLowFreqThreshold t₀ t₁
      (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)) = 0 := by
    unfold literalLowFreqThreshold; rw [hint0, mul_zero]
  have hmid : midpointLowFreqThreshold t₀ t₁
      (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ)) = 0 := by
    unfold midpointLowFreqThreshold; rw [hint0, mul_zero]
  refine ⟨hlit, hmid, ?_⟩
  rw [hmid, lowFreqGuess_eq_undetermined_iff]
  exact Or.inl rfl

/-- Universal high-frequency decay bound for the low-frequency threshold: for any `f_A > 0` and
bit period `τ = t₁ - t₀ > 0`, `|U_th^*| ≤ |A| / (2π f_A τ)`, which tends to `0` as
`f_A / f_C = f_A τ → ∞` (explaining Section 3.2's remark that the low-frequency procedure breaks
down in the high-frequency limit). -/
theorem abs_midpointLowFreqThreshold_cos_le (A φ : ℝ) {fA t₀ t₁ : ℝ}
    (hfA : 0 < fA) (ht : t₀ < t₁) :
    |midpointLowFreqThreshold t₀ t₁ (fun t ↦ A * Real.cos (2 * Real.pi * fA * t + φ))| ≤
      |A| / (2 * Real.pi * fA * (t₁ - t₀)) := by
  unfold midpointLowFreqThreshold
  rw [intervalIntegral_sinusoidal_ac A φ hfA.ne' t₀ t₁]
  have hτ : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hω : 0 < 2 * Real.pi * fA := by positivity
  have hsin :
      |Real.sin (2 * Real.pi * fA * t₁ + φ) - Real.sin (2 * Real.pi * fA * t₀ + φ)| ≤ 2 := by
    calc
      |Real.sin (2 * Real.pi * fA * t₁ + φ) - Real.sin (2 * Real.pi * fA * t₀ + φ)|
        ≤ |Real.sin (2 * Real.pi * fA * t₁ + φ)| + |Real.sin (2 * Real.pi * fA * t₀ + φ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_of_pos (by positivity : 0 < 2 * (t₁ - t₀)),
    abs_of_pos hω]
  calc
    1 / (2 * (t₁ - t₀)) * (|A| / (2 * Real.pi * fA) *
        |Real.sin (2 * Real.pi * fA * t₁ + φ) - Real.sin (2 * Real.pi * fA * t₀ + φ)|)
      ≤ 1 / (2 * (t₁ - t₀)) * (|A| / (2 * Real.pi * fA) * 2) := by
        gcongr
    _ = |A| / (2 * Real.pi * fA * (t₁ - t₀)) := by
        field_simp [hτ.ne', hω.ne']

end Papers.arxiv_2005_11002
