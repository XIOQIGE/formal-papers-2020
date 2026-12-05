module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.CopyInput
public import Papers.arxiv_2012_10351.ProbHelpers
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Counterexamples for Source Discrepancies in `arXiv:2012.10351v1`

Compiling counterexamples on canonical objects from `NetworkDefs`, `ProbHelpers`, and `CopyInput`
for three discrepancies in `UADNNs.tex` (`arXiv:2012.10351v1`):

1. **One-sided left derivative sign (`UADNNs.tex:1007`)**:
   Eq. (34) writes $\sigma_- := \lim_{\alpha \downarrow 0} (\sigma_0(-\alpha)
   - \sigma_0(0)) / \alpha$ without the negative sign in the denominator. Under this literal
   formula, `id` gives $\sigma_- + \sigma_+ = -1 + 1 = 0$ (contrary to Example at
   `UADNNs.tex:1032` and undefined in `(1060)`), while `abs` satisfies all stated assumptions of
   `lem:Main-average_stepping_stone` and `th:main-average` ($\sigma_- = \sigma_+ = 1$,
   $\sigma_- + \sigma_+ = 2 \neq 0$, $4(|\sigma_-| + |\sigma_+|) / |\sigma_- + \sigma_+| = 4 < 5$)
   yet produces $\Xi^\ell(1) = 0$ for all $\alpha > 0, N \ge 1$ while $\Psi_1(1) = 1$. Under the
   corrected one-sided derivative `HasDerivWithinAt σ₀ σ_- (Set.Iic 0) 0`, `id` has
   $\sigma_\pm = 1$ and `abs` has $\sigma_- + \sigma_+ = 0$.
2. **Unbounded weighted oscillation on $\mathcal{E}_{F, N}(\delta_1)$ (`UADNNs.tex:2465–2511`)**:
   On the alternating filter $F_i = \mathbf{1}_{\mathrm{Even}(i)}$ (mean $E_F = 1/2$,
   occurring with positive probability $2^{-2N}$ under i.i.d. $\mathrm{Bernoulli}(1/2)$), the
   event $\mathcal{E}_{F, N}(\delta_1)$ holds with zero error for every $\delta_1 > 0$, yet the
   weighted oscillation in `(2499)–(2510)` equals $\alpha / 2$ for $\sigma_0 = \mathrm{ReLU}$
   (satisfying all repaired hypotheses) and $\alpha$ for $\sigma_0 = |\cdot|$ (and $\alpha / 2$
   for $\sigma_0 = \mathrm{id}$ with alternating $G_i$), refuting any $C_1 \delta_1$ bound with
   $C_1$ independent of $\delta_1$ and $N$.
3. **Quantifier order in Section 1.4 Intro Lemma (`UADNNs.tex:285–305`)**:
   Literally read, the Section 1.4 Intro Lemma quantifies `∀ K > 0, ∃ δ > 0` before convergence in
   probability (`∀ ρ > 0, P[sup > ρ] → 0`), making `δ` independent of `ρ`. For `m = n = 1`,
   `σ = id`, `W = 1`, `b = 0`, `F = 1`, `K = 1`, and any `δ > 0`, choosing `ρ = δ / 4`, `x = 0`,
   and `xtilde i = δ / 2 ∈ B(0, δ)` gives supremum error `≥ δ / 2 > ρ` with probability `1` for
   all `N ≥ 1`. Pairing `{ρ : ℝ} (hρ : 0 < ρ)` before `∃ δ > 0` (`lem_copy_input_intro`,
   matching `lem:copy-input` at `UADNNs.tex:925`) restores validity.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2012_10351

private theorem ofLp_sum_fin1 {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 1)) (k : Fin 1) :
    (∑ i ∈ s, f i).ofLp k = ∑ i ∈ s, (f i).ofLp k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-! ### Discrepancy 1: Literal Left Slope Formula at `UADNNs.tex:1007` -/

section LiteralLeftSlope

/-- Literal one-sided left slope as written in `UADNNs.tex:1007`:
`lim_{α → 0⁺} (σ₀ (-α) - σ₀ 0) / α`. -/
def literalLeftSlope (σ₀ : ℝ → ℝ) (l : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ (σ₀ (-α) - σ₀ 0) / α) (𝓝[>] 0) (𝓝 l)

/-- Definitional characterization of `literalLeftSlope`. -/
theorem literalLeftSlope_iff (σ₀ : ℝ → ℝ) (l : ℝ) :
    literalLeftSlope σ₀ l ↔
      Tendsto (fun α : ℝ ↦ (σ₀ (-α) - σ₀ 0) / α) (𝓝[>] 0) (𝓝 l) :=
  Iff.rfl

/-- Literal one-sided right slope as written in `UADNNs.tex:1011`:
`lim_{α → 0⁺} (σ₀ α - σ₀ 0) / α`. -/
def literalRightSlope (σ₀ : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ (σ₀ α - σ₀ 0) / α) (𝓝[>] 0) (𝓝 r)

/-- Definitional characterization of `literalRightSlope`. -/
theorem literalRightSlope_iff (σ₀ : ℝ → ℝ) (r : ℝ) :
    literalRightSlope σ₀ r ↔
      Tendsto (fun α : ℝ ↦ (σ₀ α - σ₀ 0) / α) (𝓝[>] 0) (𝓝 r) :=
  Iff.rfl

/-- Under `literalLeftSlope`, `σ₀ = id` has `σ_- = -1` and `σ_+ = 1`, giving `σ_- + σ_+ = 0`. -/
theorem erratum_literalLeftSlope_id :
    literalLeftSlope id (-1) ∧ literalRightSlope id 1 ∧ ((-1 : ℝ) + 1 = 0) := by
  refine ⟨?_, ?_, by norm_num⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp [hα.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp [hα.ne']

/-- Sum of `(-1) ^ i` over `Fin (2 * N)` vanishes for every `N : ℕ`. -/
theorem sum_neg_one_pow_fin_two_mul (N : ℕ) :
    ∑ i : Fin (2 * N), (-1 : ℝ) ^ (i : ℕ) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit := Fin.sum_univ_add (a := 2 * N) (b := 2)
      (fun i : Fin (2 * N + 2) ↦ (-1 : ℝ) ^ (i : ℕ))
    change ∑ i : Fin (2 * N + 2), (-1 : ℝ) ^ (i : ℕ) = 0
    rw [hsplit, Fin.sum_univ_two]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one, add_zero]
    rw [ih]
    have heven : (-1 : ℝ) ^ (2 * N) = 1 := Even.neg_one_pow ⟨N, two_mul N⟩
    have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := Odd.neg_one_pow ⟨N, rfl⟩
    rw [heven, hodd]
    norm_num

/-- Scalar precomposition `Ξ^ℓ(x)` from `UADNNs.tex:1042–1060` instantiated with `σ₀ = abs`,
`σ_- = 1`, `σ_+ = 1`, `W^{(1)} = 1`, `b^{(1)} = 0`, `σ₁ = id`, and deterministic `F = G = 1`. -/
noncomputable def Xi_abs (α : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
    (-1 : ℝ) ^ (i : ℕ) * (1 / (α * (1 + 1) * 1 * 1)) * abs ((-1 : ℝ) ^ (i : ℕ) * α * x)

/-- Definitional equation for `Xi_abs`. -/
theorem Xi_abs_def (α : ℝ) (N : ℕ) (x : ℝ) :
    Xi_abs α N x = (N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
      (-1 : ℝ) ^ (i : ℕ) * (1 / (α * (1 + 1) * 1 * 1)) * abs ((-1 : ℝ) ^ (i : ℕ) * α * x) :=
  rfl

/-- For every `α`, `N`, and `x`, `Xi_abs α N x = 0` due to exact cancellation of `(-1)^i`. -/
theorem Xi_abs_eq_zero (α : ℝ) (N : ℕ) (x : ℝ) : Xi_abs α N x = 0 := by
  rw [Xi_abs_def]
  have hterm : ∀ i : Fin (2 * N),
      (-1 : ℝ) ^ (i : ℕ) * (1 / (α * (1 + 1) * 1 * 1)) * abs ((-1 : ℝ) ^ (i : ℕ) * α * x) =
        (-1 : ℝ) ^ (i : ℕ) * ((1 / (α * (1 + 1) * 1 * 1)) * |α * x|) := by
    intro i
    rw [mul_assoc ((-1 : ℝ) ^ (i : ℕ)) α x, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul, sum_neg_one_pow_fin_two_mul, zero_mul, mul_zero]

/-- One-layer identity `FeedforwardNet 1` with `L = 1`, `W^{(1)} = 1`, `b^{(1)} = 0`, and
`σ₁ = id`. -/
noncomputable def unitIdNet : FeedforwardNet 1 where
  L := 1
  hL := Nat.zero_lt_one
  dims _ := 1
  h_in := rfl
  h_out := rfl
  σ _ := id
  hσ _ := continuous_id
  W _ := 1
  b _ := 0

/-- Evaluation of `unitIdNet` at `x : EuclideanSpace ℝ (Fin 1)` equals `x.ofLp 0`. -/
@[simp]
theorem unitIdNet_eval (x : EuclideanSpace ℝ (Fin 1)) :
    unitIdNet.eval x = x.ofLp 0 := by
  have hunfold : unitIdNet.eval x =
      (applyActivation id
        (matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (WithLp.toLp 2 (fun i : Fin 1 ↦ x.ofLp (Fin.cast rfl i))) + 0)).ofLp
        ⟨0, Nat.zero_lt_one⟩ := rfl
  rw [hunfold]
  simp

/-- Unit vector `(1) ∈ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitOneVec : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

@[simp]
theorem unitOneVec_apply (i : Fin 1) : unitOneVec.ofLp i = 1 := rfl

/-- `unitOneVec` lies in the closed unit ball `closedBall 0 1` (`R = 1`). -/
theorem unitOneVec_mem_closedBall :
    unitOneVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  simp

/-- Euclidean-space `FeedforwardNet` wrapper for `Xi_abs` using `matVecMul`, `applyActivation`,
and Hadamard product `⊙` with deterministic filters `F = G = 1`. -/
noncomputable def xiAbsVec (α : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (applyActivation id
    ((N : ℝ)⁻¹ • (∑ i : Fin (2 * N),
      ((-1 : ℝ) ^ (i : ℕ)) •
        matVecMul ((1 / (α * (1 + 1) * 1 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⊙ 1)
          (applyActivation abs
            (((-1 : ℝ) ^ (i : ℕ) * α) •
              matVecMul ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) x))) + 0)).ofLp
    ⟨0, Nat.zero_lt_one⟩

/-- Evaluation of `xiAbsVec α N x` coincides with `Xi_abs α N (x.ofLp 0)`. -/
theorem xiAbsVec_eq_Xi_abs (α : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    xiAbsVec α N x = Xi_abs α N (x.ofLp 0) := by
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) = 1 := by
    ext r c; fin_cases r; fin_cases c; simp
  have hV : ((1 / (α * (1 + 1) * 1 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⊙ 1) =
      1 / (α * (1 + 1) * 1 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r c; fin_cases r; fin_cases c; simp
  rw [xiAbsVec, h1, hV]
  simp only [applyActivation_apply, id_eq, matVecMul_one, add_zero]
  change (N : ℝ)⁻¹ * (∑ i : Fin (2 * N),
    ((-1 : ℝ) ^ (i : ℕ)) •
      matVecMul (1 / (α * (1 + 1) * 1 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (applyActivation abs (((-1 : ℝ) ^ (i : ℕ) * α) • x))).ofLp ⟨0, Nat.zero_lt_one⟩ =
    Xi_abs α N (x.ofLp 0)
  rw [ofLp_sum_fin1, Xi_abs_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  have hentry : ((1 / (α * (1 + 1) * 1 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0) =
      1 / (α * (1 + 1) * 1 * 1) := by
    simp [Matrix.smul_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, matVecMul_apply, Fin.sum_univ_one,
    applyActivation_apply, hzero, hentry]
  ring

/-- `xiAbsVec α N x = 0` everywhere on `EuclideanSpace ℝ (Fin 1)`. -/
theorem xiAbsVec_eq_zero (α : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    xiAbsVec α N x = 0 := by
  rw [xiAbsVec_eq_Xi_abs, Xi_abs_eq_zero]

/-- Counterexample witnessing that under `literalLeftSlope` (`UADNNs.tex:1007`), `σ₀ = abs`
satisfies continuity, `σ₀(0) = 0`, `σ_- = σ_+ = 1`, `σ_- + σ_+ ≠ 0`, and
`4 (|σ_-| + |σ_+|) / |σ_- + σ_+| = 4 < 5` (`Q = 5`), yet `Xi_abs α N 1 = 0` while
`Ψ₁(1) = 1` for all `α > 0` and `N ≥ 1`. -/
theorem erratum_literalLeftSlope_abs_counterexample :
    Continuous (abs : ℝ → ℝ) ∧ abs (0 : ℝ) = 0 ∧
      literalLeftSlope abs 1 ∧ literalRightSlope abs 1 ∧
      ((1 : ℝ) + 1 ≠ 0) ∧ 4 * (|(1 : ℝ)| + |(1 : ℝ)|) / |(1 : ℝ) + 1| < 5 ∧
      unitOneVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      ∀ (α : ℝ), 0 < α → ∀ (N : ℕ), 1 ≤ N →
        Xi_abs α N 1 = 0 ∧ unitIdNet.eval unitOneVec = 1 ∧
          |Xi_abs α N 1 - 1| = 1 ∧ xiAbsVec α N unitOneVec = 0 ∧
          |xiAbsVec α N unitOneVec - unitIdNet.eval unitOneVec| = 1 := by
  refine ⟨continuous_abs, abs_zero, ?_, ?_, by norm_num, by norm_num,
    unitOneVec_mem_closedBall, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp [abs_of_pos hα, div_self hα.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp [abs_of_pos hα, div_self hα.ne']
  · intro α _ N _
    refine ⟨Xi_abs_eq_zero α N 1, ?_, ?_, xiAbsVec_eq_zero α N unitOneVec, ?_⟩
    · simp
    · rw [Xi_abs_eq_zero]
      norm_num
    · rw [xiAbsVec_eq_zero, unitIdNet_eval, unitOneVec_apply]
      norm_num

/-- Under the repaired one-sided derivatives `HasDerivWithinAt σ₀ σ_- (Iic 0) 0` and
`HasDerivWithinAt σ₀ σ_+ (Ici 0) 0`, `id` satisfies `σ_- = 1`, `σ_+ = 1`, `σ_- + σ_+ ≠ 0`, and
`4 (|1| + |1|) / |1 + 1| < 5`. -/
theorem repaired_slope_id :
    HasDerivWithinAt id 1 (Iic (0 : ℝ)) 0 ∧ HasDerivWithinAt id 1 (Ici (0 : ℝ)) 0 ∧
      ((1 : ℝ) + 1 ≠ 0) ∧ 4 * (|(1 : ℝ)| + |(1 : ℝ)|) / |(1 : ℝ) + 1| < 5 := by
  refine ⟨(hasDerivAt_id (0 : ℝ)).hasDerivWithinAt,
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt, by norm_num, by norm_num⟩

/-- Under the repaired one-sided derivatives `HasDerivWithinAt σ₀ σ_- (Iic 0) 0` and
`HasDerivWithinAt σ₀ σ_+ (Ici 0) 0`, `abs` has `σ_- = -1` and `σ_+ = 1`, so `σ_- + σ_+ = 0`
is properly excluded by `σ_- + σ_+ ≠ 0`. -/
theorem repaired_slope_abs :
    HasDerivWithinAt abs (-1) (Iic (0 : ℝ)) 0 ∧ HasDerivWithinAt abs 1 (Ici (0 : ℝ)) 0 ∧
      ((-1 : ℝ) + 1 = 0) := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr
      (fun x (hx : x ≤ 0) ↦ abs_of_nonpos hx) (by simp)
  · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun x (hx : 0 ≤ x) ↦ abs_of_nonneg hx) abs_zero

end LiteralLeftSlope

/-! ### Discrepancy 2: Weighted Oscillation Bound at `UADNNs.tex:2465–2511` -/

section AlternatingOscillation

/-- Alternating `{0, 1}`-valued filter sequence `1` on even indices and `0` on odd indices. -/
def alternatingFilter (i : ℕ) : ℝ := if Even i then 1 else 0

/-- Definitional equation for `alternatingFilter`. -/
theorem alternatingFilter_def (i : ℕ) :
    alternatingFilter i = if Even i then 1 else 0 := rfl

@[simp]
theorem alternatingFilter_even {i : ℕ} (hi : Even i) : alternatingFilter i = 1 := by
  simp [alternatingFilter, hi]

@[simp]
theorem alternatingFilter_odd {i : ℕ} (hi : Odd i) : alternatingFilter i = 0 := by
  simp [alternatingFilter, Nat.not_even_iff_odd.mpr hi]

theorem isBinaryVec_alternatingFilter (n : ℕ) :
    IsBinaryVec (fun i : Fin n ↦ alternatingFilter i.1) := by
  intro i
  by_cases hi : Even i.1
  · exact Or.inr (alternatingFilter_even hi)
  · exact Or.inl (alternatingFilter_odd (Nat.not_even_iff_odd.mp hi))

/-- Alternating `Bool` outcome `true` at even indices and `false` at odd indices. -/
def alternatingBoolSeq (N : ℕ) : Fin (2 * N) → Bool :=
  fun i ↦ decide (Even (i : ℕ))

@[simp]
theorem boolToReal_alternatingBoolSeq {N : ℕ} (i : Fin (2 * N)) :
    boolToReal (alternatingBoolSeq N i) = alternatingFilter i.1 := by
  by_cases hi : Even i.1 <;> simp [alternatingBoolSeq, alternatingFilter, hi]

/-- Parameter `1 / 2` in `unitInterval` for fair Bernoulli dropout filters. -/
noncomputable def halfUnitInterval : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem halfUnitInterval_coe : (halfUnitInterval : ℝ) = 1 / 2 := rfl

/-- Each coordinate under `bernoulliPiMeasure (fun _ ↦ halfUnitInterval)` has mean `1 / 2`. -/
theorem integral_boolToReal_half (N : ℕ) (i : Fin (2 * N)) :
    ∫ ω : Fin (2 * N) → Bool, boolToReal (ω i)
      ∂bernoulliPiMeasure (fun _ : Fin (2 * N) ↦ halfUnitInterval) = 1 / 2 := by
  rw [integral_boolToReal_bernoulliPiMeasure, halfUnitInterval_coe]

/-- Single-outcome mass `(1 / 2)` under `bernoulliBoolMeasure halfUnitInterval`. -/
theorem bernoulliBoolMeasure_half_singleton (b : Bool) :
    bernoulliBoolMeasure halfUnitInterval {b} = (1 / 2 : ℝ≥0∞) := by
  have htrue : bernoulliBoolMeasure halfUnitInterval {true} = (1 / 2 : ℝ≥0∞) := by
    rw [bernoulliBoolMeasure_singleton_true, ← ENNReal.ofReal_coe_nnreal]
    have hval : (unitInterval.toNNReal halfUnitInterval : ℝ) = (2 : ℝ)⁻¹ := by
      change (1 / 2 : ℝ) = (2 : ℝ)⁻¹
      norm_num
    rw [hval, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  cases b
  · have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext x; cases x <;> simp
    rw [hcompl, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_univ, htrue]
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
  · exact htrue

/-- Under i.i.d. `Bernoulli(1/2)` product measure on `Fin (2 * N) → Bool`, the alternating outcome
`fun i ↦ alternatingFilter i.1` occurs with strictly positive probability `(1 / 2) ^ (2 * N)`. -/
theorem bernoulliPiMeasure_alternating_eq (N : ℕ) :
    bernoulliPiMeasure (fun _ : Fin (2 * N) ↦ halfUnitInterval)
      {ω : Fin (2 * N) → Bool | (fun i ↦ boolToReal (ω i)) = fun i ↦ alternatingFilter i.1} =
      (1 / 2 : ℝ≥0∞) ^ (2 * N) := by
  have heq : {ω : Fin (2 * N) → Bool |
        (fun i ↦ boolToReal (ω i)) = fun i ↦ alternatingFilter i.1} =
      Set.univ.pi (fun i : Fin (2 * N) ↦ ({alternatingBoolSeq N i} : Set Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro h i
      have hi := congrFun h i
      rw [← boolToReal_alternatingBoolSeq i] at hi
      cases hω : ω i <;> cases ha : alternatingBoolSeq N i <;>
        simp_all
    · intro h
      ext i
      rw [h i, boolToReal_alternatingBoolSeq]
  have hpi : bernoulliPiMeasure (fun _ : Fin (2 * N) ↦ halfUnitInterval) =
      Measure.pi (fun _ : Fin (2 * N) ↦ bernoulliBoolMeasure halfUnitInterval) := rfl
  rw [heq, hpi, Measure.pi_pi]
  simp [bernoulliBoolMeasure_half_singleton]

/-- Strictly positive probability `(1 / 2) ^ (2 * N) > 0` for the alternating filter under i.i.d.
`Bernoulli(1/2)`. -/
theorem bernoulliPiMeasure_alternating_pos (N : ℕ) :
    0 < bernoulliPiMeasure (fun _ : Fin (2 * N) ↦ halfUnitInterval)
      {ω : Fin (2 * N) → Bool | (fun i ↦ boolToReal (ω i)) = fun i ↦ alternatingFilter i.1} := by
  rw [bernoulliPiMeasure_alternating_eq]
  exact ENNReal.pow_pos (by norm_num) (2 * N)

/-- Exact normalized centered value `F_i / (1 / 2) - 1 = (-1) ^ i` for `alternatingFilter`. -/
theorem alternatingFilter_div_half_sub_one (i : ℕ) :
    alternatingFilter i / (1 / 2) - 1 = (-1 : ℝ) ^ i := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [alternatingFilter_even hi, hi.neg_one_pow]
    norm_num
  · rw [alternatingFilter_odd hi, hi.neg_one_pow]
    norm_num

/-- On `alternatingFilter`, the empirical average in `ℰ_{F, N}(δ₁)` (`UADNNs.tex:2470`) has zero
deviation from `1` for every `N ≥ 1`. -/
theorem alternatingFilter_mean_err_zero {N : ℕ} (hN : 1 ≤ N) :
    |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), alternatingFilter i.1 / (1 / 2)) - 1| = 0 := by
  have hsum : ∑ i : Fin (2 * N), alternatingFilter i.1 / (1 / 2) = (2 * N : ℝ) := by
    have hpt : ∀ i : Fin (2 * N), alternatingFilter i.1 / (1 / 2) = (-1 : ℝ) ^ (i : ℕ) + 1 := by
      intro i
      linarith [alternatingFilter_div_half_sub_one i.1]
    simp_rw [hpt, Finset.sum_add_distrib, sum_neg_one_pow_fin_two_mul, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  rw [hsum, inv_mul_cancel₀ hNpos.ne', sub_self, abs_zero]

/-- Centered average variant `|(2N)⁻¹ ∑ (F_i / (1/2) - 1)| = 0` for all `N : ℕ`. -/
theorem alternatingFilter_mean_diff_err_zero (N : ℕ) :
    |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N), (alternatingFilter i.1 / (1 / 2) - 1)| = 0 := by
  simp_rw [alternatingFilter_div_half_sub_one, sum_neg_one_pow_fin_two_mul, mul_zero, abs_zero]

/-- Therefore `alternatingFilter` lies in `ℰ_{F, N}(δ₁)` for every `δ₁ > 0` and `N ≥ 1`. -/
theorem alternatingFilter_mem_event {N : ℕ} (hN : 1 ≤ N) {δ₁ : ℝ} (hδ : 0 < δ₁) :
    |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), alternatingFilter i.1 / (1 / 2)) - 1| < δ₁ := by
  rw [alternatingFilter_mean_err_zero hN]
  exact hδ

/-- Sum of `if Even i then α else 0` over `Fin (2 * N)` equals `N * α`. -/
theorem sum_even_ite_fin_two_mul (N : ℕ) (α : ℝ) :
    ∑ i : Fin (2 * N), (if Even (i : ℕ) then α else 0) = (N : ℝ) * α := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit := Fin.sum_univ_add (a := 2 * N) (b := 2)
      (fun i : Fin (2 * N + 2) ↦ if Even (i : ℕ) then α else 0)
    change ∑ i : Fin (2 * N + 2), (if Even (i : ℕ) then α else 0) = ((N + 1 : ℕ) : ℝ) * α
    rw [hsplit, Fin.sum_univ_two]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one, add_zero]
    rw [ih]
    have heven : Even (2 * N) := ⟨N, two_mul N⟩
    have hodd : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
    simp [heven, hodd]
    ring

/-- With `σ₀ = abs`, `G = 1`, `x = 1`, and `α > 0`, the weighted sum in `UADNNs.tex:2499–2508`
evaluated on `alternatingFilter` equals `α` for every `N ≥ 1`. -/
theorem alternatingFilter_abs_weighted_err {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        abs ((-1 : ℝ) ^ (i : ℕ) * α * 1)| = α := by
  have hterm : ∀ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        abs ((-1 : ℝ) ^ (i : ℕ) * α * 1) = α := by
    intro i
    rw [alternatingFilter_div_half_sub_one, mul_assoc ((-1 : ℝ) ^ (i : ℕ)) α 1,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one, abs_of_pos hα]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul]
      exact Even.neg_one_pow ⟨i.1, two_mul i.1⟩
    rw [hsq, one_mul]
  have hNpos : (0 : ℝ) < N := by positivity
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hNpos.ne'), one_mul, abs_of_pos hα]

/-- With `σ₀ = relu` (which satisfies every repaired hypothesis of
`lem:Main-average_stepping_stone` and `th:main-average`), `G = 1`, `x = 1`, and `α > 0`, the
weighted sum in `UADNNs.tex:2499–2508` evaluated on `alternatingFilter` equals `α / 2`. -/
theorem alternatingFilter_relu_weighted_err {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        relu ((-1 : ℝ) ^ (i : ℕ) * α * 1)| = α / 2 := by
  have hterm : ∀ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        relu ((-1 : ℝ) ^ (i : ℕ) * α * 1) = if Even (i : ℕ) then α else 0 := by
    intro i
    rw [alternatingFilter_div_half_sub_one]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul]
      exact Even.neg_one_pow ⟨i.1, two_mul i.1⟩
    rw [hsq, one_mul]
    rcases Nat.even_or_odd (i : ℕ) with hi | hi
    · simp [hi, hi.neg_one_pow, relu_of_nonneg hα.le]
    · have hne : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hi
      have hneg : -α ≤ 0 := by linarith
      simp [hne, hi.neg_one_pow, relu_of_nonpos hneg]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  simp_rw [hterm, sum_even_ite_fin_two_mul]
  have hcalc : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * α) = α / 2 := by
    field_simp [hNne]
  rw [hcalc, abs_of_pos (half_pos hα)]

/-- With `σ₀ = id`, `x = 1`, and oscillating `G_i = alternatingFilter i.1` (mean `E_G = 1 / 2`),
the weighted sum in `UADNNs.tex:2499–2508` equals `α / 2` for every `N ≥ 1`. -/
theorem alternatingFilter_id_oscillatingG_weighted_err {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 1 ≤ N) :
    |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        id ((-1 : ℝ) ^ (i : ℕ) * α * alternatingFilter i.1 * 1)| = α / 2 := by
  have hterm : ∀ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        id ((-1 : ℝ) ^ (i : ℕ) * α * alternatingFilter i.1 * 1) =
        if Even (i : ℕ) then α else 0 := by
    intro i
    rw [alternatingFilter_div_half_sub_one, id_eq]
    rcases Nat.even_or_odd (i : ℕ) with hi | hi
    · simp [hi, hi.neg_one_pow]
    · rw [alternatingFilter_odd hi]
      simp [Nat.not_even_iff_odd.mpr hi]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  simp_rw [hterm, sum_even_ite_fin_two_mul]
  have hcalc : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * α) = α / 2 := by
    field_simp [hNne]
  rw [hcalc, abs_of_pos (half_pos hα)]

/-- Note: for `σ₀ = id` with constant `G = 1`, `(-1)^i id((-1)^i α) = α` is constant in `i`, so
the alternating sum vanishes identically; the non-vanishing counterexample arises for non-odd
activations (`relu`, `abs`) or oscillating `G`. -/
theorem alternatingFilter_id_unitG_weighted_err (α : ℝ) (N : ℕ) :
    |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        id ((-1 : ℝ) ^ (i : ℕ) * α * 1)| = 0 := by
  have hterm : ∀ i : Fin (2 * N),
      (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
        id ((-1 : ℝ) ^ (i : ℕ) * α * 1) = (-1 : ℝ) ^ (i : ℕ) * α := by
    intro i
    rw [alternatingFilter_div_half_sub_one, id_eq]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul]
      exact Even.neg_one_pow ⟨i.1, two_mul i.1⟩
    calc (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * α * 1)
        = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ) * α) := by ring
      _ = (-1 : ℝ) ^ (i : ℕ) * α := by rw [hsq, one_mul]
  simp_rw [hterm, ← Finset.sum_mul, sum_neg_one_pow_fin_two_mul, zero_mul, mul_zero, abs_zero]

/-- Refutation of `UADNNs.tex:2476–2511` for `σ₀ = abs` (`G = 1`): even for fixed `α > 0`, no
constant `C₁ > 0` independent of `δ₁` and `N` can bound the weighted sum by `C₁ * δ₁` on
`ℰ_{F, N}(δ₁)`. -/
theorem erratum_oscillation_bound_false_abs :
    ∀ (α : ℝ), 0 < α →
      ¬ ∃ C₁ > 0, ∀ (δ₁ : ℝ), 0 < δ₁ → ∀ (N : ℕ), 1 ≤ N →
        ∀ (F : Fin (2 * N) → ℝ),
          |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), F i / (1 / 2)) - 1| < δ₁ →
          |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
            (F i / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) * abs ((-1 : ℝ) ^ (i : ℕ) * α * 1)| ≤
              C₁ * δ₁ := by
  intro α hα ⟨C₁, hC₁, hbd⟩
  have hδ : 0 < α / (2 * C₁) := by positivity
  have hmem := alternatingFilter_mem_event (N := 1) le_rfl hδ
  have hle := hbd (α / (2 * C₁)) hδ 1 le_rfl (fun i ↦ alternatingFilter i.1) hmem
  rw [alternatingFilter_abs_weighted_err hα le_rfl] at hle
  have hmul : C₁ * (α / (2 * C₁)) = α / 2 := by
    field_simp [hC₁.ne']
  linarith

/-- Refutation of `UADNNs.tex:2476–2511` for `σ₀ = relu` (`G = 1`), where `σ₀ = relu` satisfies
every hypothesis of `lem:Main-average_stepping_stone` and `th:main-average`. -/
theorem erratum_oscillation_bound_false_relu :
    ∀ (α : ℝ), 0 < α →
      ¬ ∃ C₁ > 0, ∀ (δ₁ : ℝ), 0 < δ₁ → ∀ (N : ℕ), 1 ≤ N →
        ∀ (F : Fin (2 * N) → ℝ),
          |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), F i / (1 / 2)) - 1| < δ₁ →
          |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
            (F i / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) * relu ((-1 : ℝ) ^ (i : ℕ) * α * 1)| ≤
              C₁ * δ₁ := by
  intro α hα ⟨C₁, hC₁, hbd⟩
  have hδ : 0 < α / (4 * C₁) := by positivity
  have hmem := alternatingFilter_mem_event (N := 1) le_rfl hδ
  have hle := hbd (α / (4 * C₁)) hδ 1 le_rfl (fun i ↦ alternatingFilter i.1) hmem
  rw [alternatingFilter_relu_weighted_err hα le_rfl] at hle
  have hmul : C₁ * (α / (4 * C₁)) = α / 4 := by
    field_simp [hC₁.ne']
  linarith

/-- Refutation of `UADNNs.tex:2476–2511` for `σ₀ = id` when `G_i` also oscillates as
`alternatingFilter i.1` (`E_G = 1 / 2`). -/
theorem erratum_oscillation_bound_false_id_oscillatingG :
    ∀ (α : ℝ), 0 < α →
      ¬ ∃ C₁ > 0, ∀ (δ₁ : ℝ), 0 < δ₁ → ∀ (N : ℕ), 1 ≤ N →
        ∀ (F G : Fin (2 * N) → ℝ),
          |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), F i / (1 / 2)) - 1| < δ₁ →
          |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
            (F i / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
              id ((-1 : ℝ) ^ (i : ℕ) * α * G i * 1)| ≤ C₁ * δ₁ := by
  intro α hα ⟨C₁, hC₁, hbd⟩
  have hδ : 0 < α / (4 * C₁) := by positivity
  have hmem := alternatingFilter_mem_event (N := 1) le_rfl hδ
  have hle := hbd (α / (4 * C₁)) hδ 1 le_rfl
    (fun i ↦ alternatingFilter i.1) (fun i ↦ alternatingFilter i.1) hmem
  rw [alternatingFilter_id_oscillatingG_weighted_err hα le_rfl] at hle
  have hmul : C₁ * (α / (4 * C₁)) = α / 4 := by
    field_simp [hC₁.ne']
  linarith

/-- On the canonical i.i.d. `Bernoulli(1/2)` product probability space, for every `α > 0`,
`C₁ > 0`, `N ≥ 1`, and `δ₁ = α / (4 * C₁)`, the event where `ℰ_{F, N}(δ₁)` holds AND the
weighted `relu` sum strictly exceeds `C₁ * δ₁` has strictly positive probability
`≥ (1 / 2) ^ (2 * N)`. -/
theorem bernoulli_oscillation_counterexample_pos_prob {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    {N : ℕ} (hN : 1 ≤ N) :
    0 < bernoulliPiMeasure (fun _ : Fin (2 * N) ↦ halfUnitInterval)
      {ω : Fin (2 * N) → Bool |
        |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), boolToReal (ω i) / (1 / 2)) - 1| <
          α / (4 * C₁) ∧
        C₁ * (α / (4 * C₁)) <
          |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
            (boolToReal (ω i) / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
              relu ((-1 : ℝ) ^ (i : ℕ) * α * 1)|} := by
  refine (bernoulliPiMeasure_alternating_pos N).trans_le (measure_mono ?_)
  intro ω hω
  change (fun i ↦ boolToReal (ω i)) = fun i ↦ alternatingFilter i.1 at hω
  have hrew : ∀ i : Fin (2 * N), boolToReal (ω i) = alternatingFilter i.1 :=
    fun i ↦ congrFun hω i
  have hδ : 0 < α / (4 * C₁) := by positivity
  have h1 : |(2 * N : ℝ)⁻¹ * (∑ i : Fin (2 * N), boolToReal (ω i) / (1 / 2)) - 1| <
      α / (4 * C₁) := by
    simp_rw [hrew]
    exact alternatingFilter_mem_event hN hδ
  have h2 : C₁ * (α / (4 * C₁)) <
      |(2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
        (boolToReal (ω i) / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
          relu ((-1 : ℝ) ^ (i : ℕ) * α * 1)| := by
    have hmul : C₁ * (α / (4 * C₁)) = α / 4 := by field_simp [hC₁.ne']
    have hval := alternatingFilter_relu_weighted_err hα hN
    simp_rw [hrew]
    rw [hmul, hval]
    linarith
  exact ⟨h1, h2⟩

/-- Matrix-vector `EuclideanSpace ℝ (Fin 1)` realization of the `UADNNs.tex:2499–2508` bracket
using `matVecMul`, `applyActivation`, and Hadamard filtering `⊙`. -/
noncomputable def matrixBracketVec (σ₀ : ℝ → ℝ) (N : ℕ)
    (F G : Fin (2 * N) → Matrix (Fin 1) (Fin 1) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((2 * N : ℝ)⁻¹ • ∑ i : Fin (2 * N),
    ((F i 0 0 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ)) •
      applyActivation σ₀
        (((-1 : ℝ) ^ (i : ℕ) * α) • matVecMul ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ G i) x)).ofLp
    ⟨0, Nat.zero_lt_one⟩

/-- On deterministic `G = 1`, `x = unitOneVec`, and `F i = alternatingFilter i.1 • 1`,
`|matrixBracketVec relu ...| = α / 2` and `|matrixBracketVec abs ...| = α`. -/
theorem matrixBracketVec_alternating_eq {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    |matrixBracketVec relu N
        (fun i : Fin (2 * N) ↦ alternatingFilter i.1 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ 1) α unitOneVec| = α / 2 ∧
    |matrixBracketVec abs N
        (fun i : Fin (2 * N) ↦ alternatingFilter i.1 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ 1) α unitOneVec| = α := by
  have hrew : ∀ σ₀ : ℝ → ℝ,
      matrixBracketVec σ₀ N
        (fun i : Fin (2 * N) ↦ alternatingFilter i.1 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ 1) α unitOneVec =
      (2 * N : ℝ)⁻¹ * ∑ i : Fin (2 * N),
        (alternatingFilter i.1 / (1 / 2) - 1) * (-1 : ℝ) ^ (i : ℕ) *
          σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * 1) := by
    intro σ₀
    have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) = 1 := by
      ext r c; fin_cases r; fin_cases c; simp
    rw [matrixBracketVec]
    simp only [h1, matVecMul_one, PiLp.smul_apply, smul_eq_mul]
    rw [ofLp_sum_fin1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_assoc]
  rw [hrew relu, hrew abs]
  exact ⟨alternatingFilter_relu_weighted_err hα hN, alternatingFilter_abs_weighted_err hα hN⟩

end AlternatingOscillation

/-! ### Discrepancy 3: Quantifier Order in Section 1.4 Intro Lemma (`UADNNs.tex:285–305`) -/

section IntroLemmaQuantifierOrder

/-- Literal open-ball supremum from `UADNNs.tex:290–298` over `x ∈ closedBall 0 K` and
`xtilde ∈ (ball x δ)^N`. -/
noncomputable def openBallCopyInputSup {m n : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (K δ : ℝ) (N : ℕ) (F : Fin N → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let dom : Set (EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n))) :=
    {p | p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.ball p.1 δ}
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
    ‖σ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (p.2 i)) + b) -
      σ (matVecMul W p.1 + b)‖) '' dom)

private lemma norm_unitOneVec : ‖unitOneVec‖ = 1 := by
  have hsq : ‖unitOneVec‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg unitOneVec]

private lemma bddAbove_id_one_copyInput_dom {K δ : ℝ} (N : ℕ) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × (Fin N → EuclideanSpace ℝ (Fin 1)) ↦
      ‖id (((N : ℝ)⁻¹ • ∑ i : Fin N,
          matVecMul ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) (p.2 i)) + 0) -
        id (matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 + 0)‖) ''
      {p | p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.closedBall p.1 δ}) := by
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) = 1 := by
    ext r c; fin_cases r; fin_cases c; simp
  refine ⟨max K 0 + max δ 0 + max K 0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp1 : ‖p.1‖ ≤ max K 0 := by
    have hmem : ‖p.1‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
    exact hmem.trans (le_max_left K 0)
  have hp2 : ∀ i : Fin N, ‖p.2 i‖ ≤ max K 0 + max δ 0 := fun i ↦ by
    have hdist : ‖p.2 i - p.1‖ ≤ δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2 i
    calc ‖p.2 i‖ = ‖p.1 + (p.2 i - p.1)‖ := by abel_nf
      _ ≤ ‖p.1‖ + ‖p.2 i - p.1‖ := norm_add_le _ _
      _ ≤ max K 0 + max δ 0 := add_le_add hp1 (hdist.trans (le_max_left δ 0))
  simp only [id_eq, h1, matVecMul_one, add_zero]
  have havg : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, p.2 i‖ ≤ max K 0 + max δ 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      positivity
    · have hsum : ‖∑ i : Fin N, p.2 i‖ ≤ (N : ℝ) * (max K 0 + max δ 0) :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ hp2 i).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, p.2 i‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (max K 0 + max δ 0)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
        _ = max K 0 + max δ 0 := by field_simp [hNpos.ne']
  calc ‖(N : ℝ)⁻¹ • ∑ i : Fin N, p.2 i - p.1‖
      ≤ ‖(N : ℝ)⁻¹ • ∑ i : Fin N, p.2 i‖ + ‖p.1‖ := norm_sub_le _ _
    _ ≤ max K 0 + max δ 0 + max K 0 := add_le_add havg hp1

private lemma half_delta_le_openBallCopyInputSup {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    δ / 2 ≤ openBallCopyInputSup id (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 δ N (fun _ ↦ 1) := by
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) = 1 := by
    ext r c; fin_cases r; fin_cases c; simp
  let p₀ : EuclideanSpace ℝ (Fin 1) × (Fin N → EuclideanSpace ℝ (Fin 1)) :=
    (0, fun _ ↦ (δ / 2) • unitOneVec)
  have hp₀ : p₀ ∈ {p : EuclideanSpace ℝ (Fin 1) × (Fin N → EuclideanSpace ℝ (Fin 1)) |
      p.1 ∈ Metric.closedBall 0 1 ∧ ∀ i : Fin N, p.2 i ∈ Metric.ball p.1 δ} := by
    refine ⟨by simp [p₀], fun i ↦ ?_⟩
    change dist ((δ / 2) • unitOneVec) 0 < δ
    rw [dist_zero_right, norm_smul, norm_unitOneVec, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    linarith
  have hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × (Fin N → EuclideanSpace ℝ (Fin 1)) ↦
      ‖id (((N : ℝ)⁻¹ • ∑ i : Fin N,
          matVecMul ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) (p.2 i)) + 0) -
        id (matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 + 0)‖) ''
      {p | p.1 ∈ Metric.closedBall 0 1 ∧ ∀ i : Fin N, p.2 i ∈ Metric.ball p.1 δ}) := by
    refine (bddAbove_id_one_copyInput_dom (K := 1) (δ := δ) N).mono ?_
    rintro y ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨hp1, fun i ↦ Metric.ball_subset_closedBall (hp2 i)⟩, rfl⟩
  have hle := le_csSup hbdd ⟨p₀, hp₀, rfl⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heval :
      ‖id (((N : ℝ)⁻¹ • ∑ i : Fin N,
          matVecMul ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊙ 1) (p₀.2 i)) + 0) -
        id (matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) p₀.1 + 0)‖ = δ / 2 := by
    simp only [p₀, id_eq, h1, matVecMul_one, add_zero, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ N ((δ / 2) • unitOneVec), smul_smul, smul_smul]
    have hmul : (N : ℝ)⁻¹ * (N : ℝ) * (δ / 2) = δ / 2 := by field_simp [hNpos.ne']
    rw [hmul, norm_smul, norm_unitOneVec, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
  rw [openBallCopyInputSup]
  linarith [hle, heval]

private lemma openBallCopyInputSup_le_copyInputSup {m n : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (K δ : ℝ) (N : ℕ) (F : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      ‖σ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (p.2 i)) + b) -
        σ (matVecMul W p.1 + b)‖) ''
      {p | p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.closedBall p.1 δ})) :
    openBallCopyInputSup σ V W b K δ N F ≤ copyInputSup σ V W b K δ N F := by
  by_cases hne : ((fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      ‖σ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (p.2 i)) + b) -
        σ (matVecMul W p.1 + b)‖) ''
      {p | p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.ball p.1 δ}).Nonempty
  · refine csSup_le_csSup hbdd hne ?_
    rintro y ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨hp1, fun i ↦ Metric.ball_subset_closedBall (hp2 i)⟩, rfl⟩
  · rw [openBallCopyInputSup, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

private lemma iIndepFun_const_dirac {ι : Type*} {β : Type*} [MeasurableSpace β]
    (b : β) : iIndepFun (fun (_ : ι) (_ : PUnit) ↦ b) (Measure.dirac PUnit.unit) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, b ∈ sets i
  · have hpre : ∀ i ∈ S, (fun _ : PUnit ↦ b) ⁻¹' sets i = Set.univ := fun i hi ↦ by
      ext ⟨⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hmem i hi⟩
    have hinter : (⋂ i ∈ S, (fun _ : PUnit ↦ b) ⁻¹' sets i) = Set.univ := by
      ext ⟨⟩; simpa using hmem
    rw [hinter, measure_univ]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [hpre i hi, measure_univ]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hnot⟩ := hmem
    have hpre₀ : (fun _ : PUnit ↦ b) ⁻¹' sets i₀ = ∅ := by
      ext ⟨⟩; exact ⟨fun h ↦ hnot h, False.elim⟩
    have hinter : (⋂ i ∈ S, (fun _ : PUnit ↦ b) ⁻¹' sets i) = ∅ := by
      ext ⟨⟩; exact ⟨fun h ↦ hnot ((Set.mem_iInter₂.mp h) i₀ hi₀), False.elim⟩
    rw [hinter, measure_empty]
    symm
    exact Finset.prod_eq_zero hi₀ (by rw [hpre₀, measure_empty])

/-- Refutation of the literal quantifier order in the Section 1.4 Intro Lemma
(`UADNNs.tex:285–305`) on open balls `B(x, δ)^N`: for `m = n = 1`, `σ = id`, `W = 1`, `b = 0`,
i.i.d. `{0,1}` filters `F ≡ 1` on `PUnit`, and `K = 1`, all standing hypotheses hold yet
`∃ δ > 0, ∀ ρ > 0, P[openBallCopyInputSup > ρ] → 0` fails. -/
theorem erratum_intro_lemma_literal_openBall :
    let P : Measure PUnit := Measure.dirac PUnit.unit
    let F : ℕ → PUnit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    Continuous (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ∧
      (∀ i, Measurable (F i)) ∧
      iIndepFun F P ∧
      (∀ i, IdentDistrib (F i) (F 0) P P) ∧
      (∀ᵐ ω ∂P, ∀ r c, F 0 ω r c = 0 ∨ F 0 ω r c = 1) ∧
      (0 : ℝ) < 1 ∧
      ¬ ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ →
        Tendsto (fun N : ℕ ↦ P.real {ω | ρ <
          openBallCopyInputSup id W (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) b 1 δ N
            (fun i : Fin N ↦ F i.1 ω)}) atTop (𝓝 0) := by
  intro P F W b
  refine ⟨continuous_id, fun _ ↦ measurable_const, iIndepFun_const_dirac 1,
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    Eventually.of_forall (fun _ r c ↦ by fin_cases r; fin_cases c; exact Or.inr (by simp [F])),
    zero_lt_one, ?_⟩
  rintro ⟨δ, hδ, hlim⟩
  have hEF : (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) = 1 := by
    ext r c; fin_cases r; fin_cases c
    simp [W, F, P]
  have htend := hlim (δ / 4) (by positivity)
  rw [hEF] at htend
  have hevent : ∀ N : ℕ, 1 ≤ N →
      P.real {ω : PUnit | δ / 4 <
        openBallCopyInputSup id W (1 : Matrix (Fin 1) (Fin 1) ℝ) b 1 δ N
          (fun i : Fin N ↦ F i.1 ω)} = 1 := by
    intro N hN
    have hsup := half_delta_le_openBallCopyInputSup hδ hN
    have hset : {ω : PUnit | δ / 4 <
        openBallCopyInputSup id W (1 : Matrix (Fin 1) (Fin 1) ℝ) b 1 δ N
          (fun i : Fin N ↦ F i.1 ω)} = Set.univ := by
      ext ω
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change δ / 4 < openBallCopyInputSup id 1 1 0 1 δ N (fun _ ↦ 1)
      linarith
    rw [hset, measureReal_def]
    simp [P]
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    htend.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ hevent N hN⟩)
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- Same quantifier-order refutation of `UADNNs.tex:285–305` expressed directly in terms of
`copyInputSup` (`CopyInput.lean:56`). -/
theorem erratum_intro_lemma_literal_copyInputSup :
    let P : Measure PUnit := Measure.dirac PUnit.unit
    let F : ℕ → PUnit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    ¬ ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun N : ℕ ↦ P.real {ω | ρ <
        copyInputSup id W (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) b 1 δ N
          (fun i : Fin N ↦ F i.1 ω)}) atTop (𝓝 0) := by
  intro P F W b ⟨δ, hδ, hlim⟩
  have hEF : (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) = 1 := by
    ext r c; fin_cases r; fin_cases c
    simp [W, F, P]
  have htend := hlim (δ / 4) (by positivity)
  rw [hEF] at htend
  have hevent : ∀ N : ℕ, 1 ≤ N →
      P.real {ω : PUnit | δ / 4 <
        copyInputSup id W (1 : Matrix (Fin 1) (Fin 1) ℝ) b 1 δ N
          (fun i : Fin N ↦ F i.1 ω)} = 1 := by
    intro N hN
    have hsup1 := half_delta_le_openBallCopyInputSup hδ hN
    have hsup2 : openBallCopyInputSup id (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 δ N (fun _ ↦ 1) ≤
        copyInputSup id (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 δ N (fun _ ↦ 1) :=
      openBallCopyInputSup_le_copyInputSup id 1 1 0 1 δ N (fun _ ↦ 1)
        (bddAbove_id_one_copyInput_dom N)
    have hset : {ω : PUnit | δ / 4 <
        copyInputSup id W (1 : Matrix (Fin 1) (Fin 1) ℝ) b 1 δ N
          (fun i : Fin N ↦ F i.1 ω)} = Set.univ := by
      ext ω
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change δ / 4 < copyInputSup id 1 1 0 1 δ N (fun _ ↦ 1)
      linarith
    rw [hset, measureReal_def]
    simp [P]
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    htend.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ hevent N hN⟩)
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

end IntroLemmaQuantifierOrder

end Papers.arxiv_2012_10351
