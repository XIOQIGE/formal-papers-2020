module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs
public import Papers.arxiv_2012_08966.StoppedBrownian

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Stopped-Grid Bridge and Exact Moments for Renewal Sampling (`arXiv:2012.08966`)

Stopped-grid embedding (`renewalCoeff`, `renewalGrid`), exact Gamma/Exponential block moments
(`integral_pow_renewalTime_eq`, `integral_renewalTime_succ_sq_mul_eq`,
`integral_bracketStat_eq_renewal`, `integral_bracketStat_diag_eq_renewal`,
`integral_bracketStat_offdiag_term_eq_renewal`, `integral_sq_bracketStat_eq_renewal`), and the
`O(1 / N)` bracket `L^2` rate (`integral_sq_bracketStat_sub_le_renewal`) for renewal sampling
(`IsRenewalIncrements`), proved under standard Lean axioms.

## Source correspondence

`RandomTimes-ARXIV.tex` (`arXiv:2012.08966v1`, 2020-12-16):
- Section 2.1 & Section 3 (`\label{rp}`, `\label{DN-js}`, lines 376–440): `renewalCoeff`,
  `renewalGrid`, `stoppedIncSum_renewalGrid`, `stoppedIncBracket_renewalGrid`.
- Appendix proof of `\label{L2-conv}` (`\label{RS-E1}`, `\label{RS-E2}`, `\label{lim1}`,
  `\label{lim2}`, lines 956–1103): exact renewal moments and `L^2` bracket convergence rate.

## Formalization notes

In `RandomTimes-ARXIV.tex` line 1018 (Equation (36), `\label{lim1}`), the diagonal sum
`Q_N^{(I)} - Q_N^{(II)} + Q_N^{(III)}` drops an overall factor of `2`: the exact identity is
`(2 * ∑_{j=0}^{m-1} (j^4 + 18 j^3 + 119 j^2 + 342 j + 360)) / N^6` (e.g. at `m = N = 1`,
`E[τ_1^6] = 6! = 720 = 2 * 360`). This does not affect the `O(1 / N)` convergence rate.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

/-! ### 1. Stopped-grid bridge for renewal sampling -/

section GridBridge
variable {Ω : Type*}

/-- Coefficient map `(x i.succ : ℝ)` embedding `bracketStat` and `N * numStat`. -/
@[expose] def renewalCoeff (m : ℕ) (x : Fin (m + 1) → ℝ≥0) (i : Fin m) : ℝ := (x i.succ : ℝ)

/-- Definitional expansion of `renewalCoeff`. -/
theorem renewalCoeff_def (m : ℕ) : renewalCoeff m = fun x i ↦ (x i.succ : ℝ) := rfl

/-- Pointwise evaluation of `renewalCoeff`. -/
@[simp, grind =] theorem renewalCoeff_apply (m : ℕ) (x : Fin (m + 1) → ℝ≥0) (i : Fin m) :
    renewalCoeff m x i = (x i.succ : ℝ) := rfl

/-- Finite observation grid `Fin (m + 1) → ℝ≥0` of renewal times. -/
@[expose] def renewalGrid (N m : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) (i : Fin (m + 1)) : ℝ≥0 :=
  renewalTime N i.1 t ω

/-- Definitional expansion of `renewalGrid`. -/
theorem renewalGrid_def (N m : ℕ) (t : ℕ → ℕ → Ω → ℝ) :
    renewalGrid N m t = fun ω i ↦ renewalTime N i.1 t ω := rfl

/-- Pointwise evaluation of `renewalGrid`. -/
@[simp, grind =] theorem renewalGrid_apply (N m : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) (i : Fin (m + 1)) :
    renewalGrid N m t ω i = renewalTime N i.1 t ω := rfl

/-- Measurability of the coefficient map `renewalCoeff m`. -/
theorem measurable_renewalCoeff (m : ℕ) : Measurable (renewalCoeff m) :=
  measurable_pi_iff.mpr fun i ↦ NNReal.continuous_coe.measurable.comp (measurable_pi_apply i.succ)

/-- Identification of `stoppedIncSum` along `renewalGrid` with `(N : ℝ) * numStat`. -/
theorem stoppedIncSum_renewalGrid {N m : ℕ} (hN : 1 ≤ N) (W : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    stoppedIncSum m (renewalCoeff m) W (renewalGrid N m t) ω =
      (N : ℝ) * numStat N m W (renewalTime N · t) ω := by
  rw [stoppedIncSum_apply, mul_numStat_eq_sum (Nat.ne_of_gt hN)]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (renewalTime N (i + 1) t ω : ℝ) *
    (W (renewalTime N (i + 1) t ω) ω - W (renewalTime N i t ω) ω)) m

/-- Identification of `stoppedIncBracket` along `renewalGrid` with `bracketStat`. -/
theorem stoppedIncBracket_renewalGrid (N m : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    stoppedIncBracket m (renewalCoeff m) (renewalGrid N m t ω) =
      bracketStat m (renewalTime N · t) ω := by
  rw [stoppedIncBracket_apply, bracketStat_def]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (renewalTime N (i + 1) t ω : ℝ) ^ 2 *
    ((renewalTime N (i + 1) t ω : ℝ) - (renewalTime N i t ω : ℝ))) m
end GridBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {t : ℕ → ℕ → Ω → ℝ}

/-- Almost-everywhere measurability of `renewalGrid N m t` for `1 ≤ N`. -/
theorem aemeasurable_renewalGrid (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (renewalGrid N m t) P :=
  aemeasurable_pi_iff.mpr fun i ↦ ht.aemeasurable_renewalTime hN (i := i.1)

/-- Almost-everywhere monotonicity of `renewalGrid N m t` for `1 ≤ N`. -/
theorem ae_monotone_renewalGrid (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, Monotone (renewalGrid N m t ω) :=
  (ht.ae_strictMono_renewalTime hN).mono fun _ hω _ _ hij ↦ hω.monotone hij

/-- Independence between `renewalGrid N m t` (`1 ≤ N`) and the Brownian motion `W`. -/
theorem indepFun_renewalGrid (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {N m : ℕ} (hN : 1 ≤ N) : IndepFun (renewalGrid N m t) (fun ω s ↦ W s ω) P := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  let proj : (ℕ → ℝ) → Fin (m + 1) → ℝ≥0 :=
    fun v i ↦ ∑ j ∈ Finset.range i.1, Real.toNNReal (v j)
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum _ fun j _ ↦
      continuous_real_toNNReal.measurable.comp (measurable_pi_apply j)
  rw [show renewalGrid N m t = proj ∘ (fun ω j ↦ t N (j + 1) ω) by
    ext ω i; simp [renewalGrid_apply, renewalTime_def, proj]]
  exact (hind N hN).comp hproj_meas measurable_id

/-- Almost-everywhere measurability of `bracketStat m (renewalTime N · t)` for `1 ≤ N`. -/
theorem aemeasurable_bracketStat_renewal (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (fun ω ↦ bracketStat m (renewalTime N · t) ω) P := by
  simp_rw [← stoppedIncBracket_renewalGrid N m t]
  exact aemeasurable_stoppedIncBracket (aemeasurable_renewalGrid ht hN) (measurable_renewalCoeff m)

/-- Almost-everywhere measurability of `lse m` under renewal sampling for `1 ≤ N`. -/
theorem aemeasurable_lse_renewal (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    {N m : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    AEMeasurable (fun ω ↦ lse m (renewalTime N · t) (regObs a W (renewalTime N · t)) ω) P := by
  obtain ⟨γW, hγ_meas, -, hγ_ae, -⟩ := exists_clean_brownian_continuousMap.{_, 0} hW
  have hτ_aem (i : ℕ) : AEMeasurable (fun ω ↦ (renewalTime N i t ω : ℝ)) P :=
    NNReal.continuous_coe.measurable.comp_aemeasurable (ht.aemeasurable_renewalTime hN (i := i))
  have heval_aem (i : ℕ) : AEMeasurable (fun ω ↦ W (renewalTime N i t ω) ω) P :=
    (continuous_eval.measurable.comp_aemeasurable
      (hγ_meas.aemeasurable.prodMk (ht.aemeasurable_renewalTime hN (i := i)))).congr
      (hγ_ae.mono fun _ hω ↦ by simp [hω])
  simp_rw [lse_def]
  refine AEMeasurable.div (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hτ_aem (i + 1)).mul ?_)
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hτ_aem (i + 1)).pow_const 2)
  rw [show regObs a W (renewalTime N · t) i = fun ω ↦ a * (renewalTime N (i + 1) t ω : ℝ) +
      (W (renewalTime N (i + 1) t ω) ω - W (renewalTime N i t ω) ω) from
    funext fun ω ↦ regObs_def a W (renewalTime N · t) i ω]
  exact ((hτ_aem (i + 1)).const_mul a).add ((heval_aem (i + 1)).sub (heval_aem i))

/-! ### 2. Exact Gamma/Exponential block moments for renewal times -/

section BlockMoments
private lemma memLp_finset_sum_fun {ι : Type*}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma memLp_pow_of_memLp
    {f : Ω → ℝ} {k p : ℕ} (hk : k ≠ 0) (hp : p ≠ 0) (hf : MemLp f ((p * k : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ f ω ^ k) p P := by
  have hpk : ((p * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp hk)
  rw [MemLp, ← Pi.pow_def, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top _) (hf.aestronglyMeasurable.pow k)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω ↦ ?_))
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpk
      (ENNReal.natCast_ne_top _) hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top)
  simp only [Pi.pow_apply, Real.eNorm_eq_ofReal_abs, abs_pow, ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, mul_comm (k : ℝ)]
private lemma memLp_mul_of_memLp_two_mul
    {f g : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) P)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) P) : MemLp (fun ω ↦ f ω * g ω) p P := by
  refine ((memLp_pow_of_memLp (k := 2) two_ne_zero hp (by simpa [mul_comm] using hf)).add
    (memLp_pow_of_memLp (k := 2) two_ne_zero hp (by simpa [mul_comm] using hg))).of_le
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (add_nonneg (sq_nonneg (f ω)) (sq_nonneg (g ω)))]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
private lemma integrable_pow_of_memLp
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k P) : Integrable (fun ω ↦ f ω ^ k) P :=
  memLp_one_iff_integrable.mp (by simpa using memLp_pow_of_memLp hk one_ne_zero (by simpa using hf))
private lemma integrable_pow_mul_pow_of_memLp
    {f g : Ω → ℝ} {k₁ k₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hf : MemLp f ((2 * k₁ : ℕ) : ℝ≥0∞) P) (hg : MemLp g ((2 * k₂ : ℕ) : ℝ≥0∞) P) :
    Integrable (fun ω ↦ f ω ^ k₁ * g ω ^ k₂) P :=
  memLp_one_iff_integrable.mp (by
    simpa using memLp_mul_of_memLp_two_mul one_ne_zero
      (memLp_pow_of_memLp hk₁ two_ne_zero (by simpa [mul_comm] using hf))
      (memLp_pow_of_memLp hk₂ two_ne_zero (by simpa [mul_comm] using hg)))
private lemma integral_add3_const_mul
    {f₁ f₂ f₃ : Ω → ℝ} (c₁ c₂ c₃ : ℝ)
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) ∂P =
      c₁ * (∫ ω, f₁ ω ∂P) + c₂ * (∫ ω, f₂ ω ∂P) + c₃ * (∫ ω, f₃ ω ∂P) := by
  rw [integral_add (f := fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω) (g := fun ω ↦ c₃ * f₃ ω)
      ((h₁.const_mul c₁).add (h₂.const_mul c₂)) (h₃.const_mul c₃),
    integral_add (f := fun ω ↦ c₁ * f₁ ω) (g := fun ω ↦ c₂ * f₂ ω)
      (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
private lemma integral_add5_const_mul
    {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) :
    ∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) ∂P =
      c₁ * (∫ ω, f₁ ω ∂P) + c₂ * (∫ ω, f₂ ω ∂P) + c₃ * (∫ ω, f₃ ω ∂P) +
        c₄ * (∫ ω, f₄ ω ∂P) + c₅ * (∫ ω, f₅ ω ∂P) := by
  have h123 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) P :=
    ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)
  rw [show (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) =
        fun ω ↦ 1 * (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) + c₄ * f₄ ω + c₅ * f₅ ω by ext ω; ring,
      integral_add3_const_mul 1 c₄ c₅ h123 h₄ h₅, integral_add3_const_mul c₁ c₂ c₃ h₁ h₂ h₃,
      one_mul]
private lemma indepFun_finset_sum_of_disjoint
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) (hX_aem : ∀ r, AEMeasurable (X r) P)
    {A B : Finset ℕ} (hdisj : Disjoint A B) :
    IndepFun (fun ω ↦ ∑ r ∈ A, X r ω) (fun ω ↦ ∑ r ∈ B, X r ω) P := by
  rw [show (fun ω ↦ ∑ r ∈ A, X r ω) = (fun v : A → ℝ ↦ ∑ r, v r) ∘ fun ω (r : A) ↦ X r.1 ω from
      funext fun ω ↦ (Finset.sum_coe_sort A (fun r ↦ X r ω)).symm,
    show (fun ω ↦ ∑ r ∈ B, X r ω) = (fun w : B → ℝ ↦ ∑ r, w r) ∘ fun ω (r : B) ↦ X r.1 ω from
      funext fun ω ↦ (Finset.sum_coe_sort B (fun r ↦ X r ω)).symm]
  exact (hX.indepFun_finset₀ A B hdisj hX_aem).comp
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
private lemma indepFun_integral_mul_eq
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
  hXY.integral_fun_comp_mul_comp (f := fun x ↦ x) (g := fun y ↦ y)
    hX hY aemeasurable_id.aestronglyMeasurable aemeasurable_id.aestronglyMeasurable
private def blockSum (N : ℕ) (t : ℕ → ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.Ico a b, t N (r + 1) ω
private lemma aemeasurable_blockSum (ht : IsRenewalIncrements P t) {N a b : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (blockSum N t a b) P :=
  Finset.aemeasurable_fun_sum _ fun r _ ↦ (ht.hasLaw hN (Nat.succ_pos r)).aemeasurable
private lemma hasLaw_blockSum_gammaMeasure (ht : IsRenewalIncrements P t) {N a b : ℕ}
    (hN : 1 ≤ N) (hab : a < b) :
    HasLaw (blockSum N t a b) (gammaMeasure ((b - a : ℕ) : ℝ) (N : ℝ)) P := by
  have hlaw := (ht.iIndepFun hN).hasLaw_sum_gammaMeasure (Nat.cast_pos.mpr hN)
    (Finset.nonempty_Ico.mpr hab) (fun _ _ ↦ one_pos) fun r _ ↦ ht.hasLaw hN (Nat.succ_pos r)
  rwa [show (∑ _ ∈ Finset.Ico a b, (1 : ℝ)) = ((b - a : ℕ) : ℝ) by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]] at hlaw
private lemma integrable_pow_blockSum (ht : IsRenewalIncrements P t) {N a b : ℕ}
    (hN : 1 ≤ N) (k : ℕ) : Integrable (fun ω ↦ blockSum N t a b ω ^ k) P := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  rcases le_or_gt b a with hba | hab
  · rw [show (fun ω ↦ blockSum N t a b ω ^ k) = fun _ ↦ (0 : ℝ) ^ k by
      ext ω; simp [blockSum, Finset.Ico_eq_empty_of_le hba]]
    exact integrable_const _
  · have hlaw := hasLaw_blockSum_gammaMeasure ht hN hab
    exact (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      hlaw.aemeasurable).mp (hlaw.map_eq ▸ integrable_pow_gammaMeasure
        (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)) (Nat.cast_pos.mpr hN) k)
private lemma gamma_add_nat_div_gamma {x : ℝ} (hx : 0 < x) : ∀ k : ℕ,
    Real.Gamma (x + (k : ℝ)) / Real.Gamma x = ∏ r ∈ Finset.range k, (x + (r : ℝ))
  | 0 => by simp [div_self (Real.Gamma_pos_of_pos hx).ne']
  | k + 1 => by
      rw [show x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Finset.prod_range_succ, mul_div_assoc,
        gamma_add_nat_div_gamma hx k, mul_comm]
private lemma integral_pow_blockSum_eq (ht : IsRenewalIncrements P t) {N a b : ℕ}
    (hN : 1 ≤ N) (hab : a < b) (k : ℕ) :
    ∫ ω, blockSum N t a b ω ^ k ∂P =
      (∏ r ∈ Finset.range k, (((b - a : ℕ) : ℝ) + (r : ℝ))) / (N : ℝ) ^ k := by
  have hlaw := hasLaw_blockSum_gammaMeasure ht hN hab
  have ha : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  rw [← integral_map (f := fun x : ℝ ↦ x ^ k) hlaw.aemeasurable
    (measurable_id.pow_const k).aestronglyMeasurable, hlaw.map_eq,
    integral_pow_gammaMeasure ha (Nat.cast_pos.mpr hN) k, ← div_div, gamma_add_nat_div_gamma ha k]
private lemma integral_pow_blockSum_of_le (ht : IsRenewalIncrements P t) {N a b : ℕ}
    (hN : 1 ≤ N) (hab : a ≤ b) (k : ℕ) :
    ∫ ω, blockSum N t a b ω ^ k ∂P =
      (∏ r ∈ Finset.range k, (((b : ℝ) - (a : ℝ)) + (r : ℝ))) / (N : ℝ) ^ k := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [show (fun ω ↦ blockSum N t a a ω ^ k) = fun _ ↦ (0 : ℝ) ^ k by ext ω; simp [blockSum]]
    rcases eq_or_ne k 0 with rfl | hk
    · have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Finset.prod_range_succ']; simp [zero_pow (Nat.succ_ne_zero m)]
  · rw [integral_pow_blockSum_eq ht hN hlt k, Nat.cast_sub hab]

/-- Exact `k`-th raw moment of `renewalTime N i t`: `E[τ_i^k] = (∏_{r=0}^{k-1} (i + r)) / N^k`. -/
theorem integral_pow_renewalTime_eq (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) (k : ℕ) :
    ∫ ω, (renewalTime N i t ω : ℝ) ^ k ∂P =
      (∏ r ∈ Finset.range k, ((i : ℝ) + (r : ℝ))) / (N : ℝ) ^ k := by
  have hae : (fun ω ↦ (renewalTime N i t ω : ℝ) ^ k) =ᵐ[P] fun ω ↦ blockSum N t 0 i ω ^ k :=
    (ht.ae_renewalTime_coe hN (i := i)).mono fun ω hω ↦ by
      simp [blockSum, Nat.Ico_zero_eq_range, hω]
  rw [integral_congr_ae hae,
    integral_pow_blockSum_eq ht hN (Nat.pos_of_ne_zero (Nat.ne_of_gt hi)) k]
  simp
private lemma integral_blockSum_pow_mul_pow (ht : IsRenewalIncrements P t)
    {N a₁ b₁ a₂ b₂ : ℕ} (hN : 1 ≤ N) (hb : b₁ ≤ a₂) (p q : ℕ) :
    Integrable (fun ω ↦ blockSum N t a₁ b₁ ω ^ p * blockSum N t a₂ b₂ ω ^ q) P ∧
    ∫ ω, blockSum N t a₁ b₁ ω ^ p * blockSum N t a₂ b₂ ω ^ q ∂P =
      (∫ ω, blockSum N t a₁ b₁ ω ^ p ∂P) * (∫ ω, blockSum N t a₂ b₂ ω ^ q ∂P) := by
  have hind : IndepFun (blockSum N t a₁ b₁) (blockSum N t a₂ b₂) P :=
    indepFun_finset_sum_of_disjoint (ht.iIndepFun hN)
      (fun r ↦ (ht.hasLaw hN (Nat.succ_pos r)).aemeasurable)
      (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Ico] at hx1 hx2; omega)
  refine ⟨(hind.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integrable_mul
      (integrable_pow_blockSum ht hN p) (integrable_pow_blockSum ht hN q),
    hind.integral_fun_comp_mul_comp (aemeasurable_blockSum ht hN)
      (aemeasurable_blockSum ht hN) (measurable_id.pow_const p).aestronglyMeasurable
      (measurable_id.pow_const q).aestronglyMeasurable⟩
private lemma integral_blockSum_succ_pow (ht : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    ∫ ω, blockSum N t j (j + 1) ω ^ q ∂P = (Nat.factorial q : ℝ) / (N : ℝ) ^ q := by
  rw [integral_pow_blockSum_eq ht hN (Nat.lt_succ_self j) q]; congr 1
  simp_rw [show (((j + 1 - j : ℕ) : ℝ)) = 1 by simp]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
private lemma integral_blockSum_head_tail_pow_mul (ht : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) (p q : ℕ) :
    Integrable (fun ω ↦ blockSum N t 0 j ω ^ p * blockSum N t j (j + 1) ω ^ q) P ∧
    ∫ ω, blockSum N t 0 j ω ^ p * blockSum N t j (j + 1) ω ^ q ∂P =
      ((∏ r ∈ Finset.range p, ((j : ℝ) + (r : ℝ))) * (Nat.factorial q : ℝ)) /
        (N : ℝ) ^ (p + q) := by
  have h := integral_blockSum_pow_mul_pow (a₁ := 0) (b₂ := j + 1) ht hN (le_rfl : j ≤ j) p q
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_pow_blockSum_of_le ht hN (Nat.zero_le j) p,
    integral_blockSum_succ_pow ht hN q, div_mul_div_comm, pow_add]
  simp only [Nat.cast_zero, sub_zero]
private lemma ae_renewalTime_succ_eq_blockSum_add (ht : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, (renewalTime N j t ω : ℝ) = blockSum N t 0 j ω ∧
      (renewalTime N (j + 1) t ω : ℝ) = blockSum N t 0 j ω + blockSum N t j (j + 1) ω := by
  filter_upwards [ht.ae_forall_renewalTime_coe hN] with ω hω
  refine ⟨by simp [hω j, blockSum, Nat.Ico_zero_eq_range], ?_⟩
  rw [hω (j + 1), Finset.sum_range_succ]
  simp [blockSum, Nat.Ico_zero_eq_range, Nat.Ico_succ_singleton]

/-- Cross-moment `E[τ_{j+1}^2 τ_j] = j (j + 2) (j + 3) / N^3` for `1 ≤ N`. -/
theorem integral_renewalTime_succ_sq_mul_eq (ht : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) :
    ∫ ω, (renewalTime N (j + 1) t ω : ℝ) ^ 2 * (renewalTime N j t ω : ℝ) ∂P =
      (j : ℝ) * ((j : ℝ) + 2) * ((j : ℝ) + 3) / (N : ℝ) ^ 3 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hm (p q : ℕ) := integral_blockSum_head_tail_pow_mul (j := j) ht hN p q
  have hae : (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 2 * (renewalTime N j t ω : ℝ)) =ᵐ[P]
      fun ω ↦ 1 * blockSum N t 0 j ω ^ 3 +
        2 * (blockSum N t 0 j ω ^ 2 * blockSum N t j (j + 1) ω ^ 1) +
        1 * (blockSum N t 0 j ω ^ 1 * blockSum N t j (j + 1) ω ^ 2) :=
    (ae_renewalTime_succ_eq_blockSum_add ht hN (j := j)).mono fun _ ⟨h0, h1⟩ ↦ by
      dsimp only; rw [h0, h1]; ring
  rw [integral_congr_ae hae,
    integral_add3_const_mul 1 2 1 (integrable_pow_blockSum ht hN 3) (hm 2 1).1 (hm 1 2).1,
    integral_pow_blockSum_of_le ht hN (Nat.zero_le j) 3, (hm 2 1).2, (hm 1 2).2]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero, add_zero, one_mul]; field_simp; ring
private lemma integral_bracket_term_eq (ht : IsRenewalIncrements P t) {N j : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) ∂P =
      ((j : ℝ) + 2) * ((j : ℝ) + 3) / (N : ℝ) ^ 3 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h21 : Integrable (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
      (renewalTime N j t ω : ℝ)) P :=
    (integrable_pow_mul_pow_of_memLp (k₁ := 2) (k₂ := 1) (by norm_num) (by norm_num)
      (ht.memLp_renewalTime hN (j + 1) 4) (ht.memLp_renewalTime hN j 2)).congr
      (ae_of_all _ fun _ ↦ by simp only [pow_one])
  rw [show (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ))) =
      fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 3 -
        (renewalTime N (j + 1) t ω : ℝ) ^ 2 * (renewalTime N j t ω : ℝ) by ext ω; ring,
    integral_sub (integrable_pow_of_memLp (by norm_num) (ht.memLp_renewalTime hN (j + 1) 3)) h21,
    integral_pow_renewalTime_eq ht hN (Nat.succ_pos j) 3,
    integral_renewalTime_succ_sq_mul_eq ht hN]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_succ, Nat.cast_zero,
    add_zero, one_mul]; field_simp; ring

/-- Expected conditional quadratic variation bracket under renewal sampling:
`E[Q_N] = (∑_{j=0}^{m-1} (j + 2)(j + 3)) / N^3`. -/
theorem integral_bracketStat_eq_renewal (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    ∫ ω, bracketStat m (renewalTime N · t) ω ∂P =
      (∑ j ∈ Finset.range m, ((j : ℝ) + 2) * ((j : ℝ) + 3)) / (N : ℝ) ^ 3 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure; simp_rw [bracketStat_def]
  rw [integral_finsetSum _ fun j _ ↦ memLp_one_iff_integrable.mp (by
      simpa using memLp_mul_of_memLp_two_mul one_ne_zero
        (memLp_pow_of_memLp (k := 2) two_ne_zero two_ne_zero (ht.memLp_renewalTime hN (j + 1) 4))
        ((ht.memLp_renewalTime hN (j + 1) 2).sub (ht.memLp_renewalTime hN j 2))), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ integral_bracket_term_eq ht hN

/-- Diagonal fourth-order bracket moment under renewal sampling:
`E[∑_{j=0}^{m-1} τ_{j+1}^4 (τ_{j+1} - τ_j)^2] =`
`(2 * ∑_{j=0}^{m-1} (j^4 + 18 j^3 + 119 j^2 + 342 j + 360)) / N^6`. -/
theorem integral_bracketStat_diag_eq_renewal (ht : IsRenewalIncrements P t) {N m : ℕ}
    (hN : 1 ≤ N) :
    ∫ ω, (∑ j ∈ Finset.range m,
        (renewalTime N (j + 1) t ω : ℝ) ^ 4 *
          ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) ^ 2) ∂P =
      (2 * ∑ j ∈ Finset.range m,
        ((j : ℝ) ^ 4 + 18 * (j : ℝ) ^ 3 + 119 * (j : ℝ) ^ 2 + 342 * (j : ℝ) + 360)) /
        (N : ℝ) ^ 6 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hterm_int (j : ℕ) : Integrable (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 4 *
      ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) ^ 2) P :=
    integrable_pow_mul_pow_of_memLp (k₁ := 4) (k₂ := 2) (by norm_num) (by norm_num)
      (ht.memLp_renewalTime hN (j + 1) 8)
      ((ht.memLp_renewalTime hN (j + 1) 4).sub (ht.memLp_renewalTime hN j 4))
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm (p q : ℕ) := integral_blockSum_head_tail_pow_mul (j := j) ht hN p q
  have hae : (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 4 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) ^ 2) =ᵐ[P]
      fun ω ↦ 1 * (blockSum N t 0 j ω ^ 4 * blockSum N t j (j + 1) ω ^ 2) +
        4 * (blockSum N t 0 j ω ^ 3 * blockSum N t j (j + 1) ω ^ 3) +
        6 * (blockSum N t 0 j ω ^ 2 * blockSum N t j (j + 1) ω ^ 4) +
        4 * (blockSum N t 0 j ω ^ 1 * blockSum N t j (j + 1) ω ^ 5) +
        1 * blockSum N t j (j + 1) ω ^ 6 :=
    (ae_renewalTime_succ_eq_blockSum_add ht hN (j := j)).mono fun _ ⟨h0, h1⟩ ↦ by
      dsimp only; rw [h0, h1]; ring
  rw [integral_congr_ae hae,
    integral_add5_const_mul 1 4 6 4 1 (hm 4 2).1 (hm 3 3).1 (hm 2 4).1 (hm 1 5).1
      (integrable_pow_blockSum ht hN 6),
    (hm 4 2).2, (hm 3 3).2, (hm 2 4).2, (hm 1 5).2, integral_blockSum_succ_pow ht hN 6]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero, one_mul]; field_simp; ring

private lemma integral_mul_add_blockSum_succ_sq_mul (ht : IsRenewalIncrements P t)
    {N k : ℕ} (hN : 1 ≤ N) {F G : Ω → ℝ} (hF_aem : AEMeasurable F P) (hG_aem : AEMeasurable G P)
    (hind : IndepFun (fun ω ↦ (F ω, G ω)) (blockSum N t k (k + 1)) P)
    (hF : Integrable F P) (hFG1 : Integrable (fun ω ↦ F ω * G ω) P)
    (hFG2 : Integrable (fun ω ↦ F ω * G ω ^ 2) P) :
    let D := blockSum N t k (k + 1)
    Integrable (fun ω ↦ F ω * ((G ω + D ω) ^ 2 * D ω)) P ∧
    ∫ ω, F ω * ((G ω + D ω) ^ 2 * D ω) ∂P =
      (∫ ω, F ω * G ω ^ 2 ∂P) * (1 / (N : ℝ)) +
        2 * (∫ ω, F ω * G ω ∂P) * (2 / (N : ℝ) ^ 2) + (∫ ω, F ω ∂P) * (6 / (N : ℝ) ^ 3) := by
  intro D
  have hind1 : IndepFun (fun ω ↦ F ω * G ω ^ 2) D P :=
    hind.comp (measurable_fst.mul (measurable_snd.pow_const 2)) measurable_id
  have hind2 : IndepFun (fun ω ↦ F ω * G ω) (fun ω ↦ D ω ^ 2) P :=
    hind.comp (measurable_fst.mul measurable_snd) (measurable_id.pow_const 2)
  have hind3 : IndepFun F (fun ω ↦ D ω ^ 3) P :=
    hind.comp measurable_fst (measurable_id.pow_const 3)
  have ht1 := hind1.integrable_mul hFG2 (by simpa using integrable_pow_blockSum ht hN 1)
  have ht2 := hind2.integrable_mul hFG1 (integrable_pow_blockSum ht hN 2)
  have ht3 := hind3.integrable_mul hF (integrable_pow_blockSum ht hN 3)
  rw [show (fun ω ↦ F ω * ((G ω + D ω) ^ 2 * D ω)) =
      fun ω ↦ 1 * ((F ω * G ω ^ 2) * D ω) + 2 * ((F ω * G ω) * D ω ^ 2) + 1 * (F ω * D ω ^ 3) by
        ext ω; ring]
  refine ⟨((ht1.const_mul 1).add (ht2.const_mul 2)).add (ht3.const_mul 1), ?_⟩
  rw [integral_add3_const_mul (f₁ := fun ω ↦ (F ω * G ω ^ 2) * D ω)
      (f₂ := fun ω ↦ (F ω * G ω) * D ω ^ 2) (f₃ := fun ω ↦ F ω * D ω ^ 3) 1 2 1 ht1 ht2 ht3,
    indepFun_integral_mul_eq hind1 (hF_aem.mul (hG_aem.pow_const 2)) (aemeasurable_blockSum ht hN),
    indepFun_integral_mul_eq hind2 (hF_aem.mul hG_aem) ((aemeasurable_blockSum ht hN).pow_const 2),
    indepFun_integral_mul_eq hind3 hF_aem ((aemeasurable_blockSum ht hN).pow_const 3),
    show ∫ ω, D ω ∂P = 1 / (N : ℝ) by simpa [D] using integral_blockSum_succ_pow ht hN 1,
    integral_blockSum_succ_pow ht hN 2, integral_blockSum_succ_pow ht hN 3]
  norm_num; ring
private lemma integral_mul_add_blockSum_sq (ht : IsRenewalIncrements P t)
    {N a₃ b₃ : ℕ} (hN : 1 ≤ N) (hab₃ : a₃ ≤ b₃) {F U : Ω → ℝ}
    (hF_aem : AEMeasurable F P) (hU_aem : AEMeasurable U P)
    (hind : IndepFun (fun ω ↦ (F ω, U ω)) (blockSum N t a₃ b₃) P)
    (hF : Integrable F P) (hFU1 : Integrable (fun ω ↦ F ω * U ω) P)
    (hFU2 : Integrable (fun ω ↦ F ω * U ω ^ 2) P) :
    let C := blockSum N t a₃ b₃; let Δ : ℝ := (b₃ : ℝ) - (a₃ : ℝ)
    Integrable (fun ω ↦ F ω * (U ω + C ω)) P ∧ Integrable (fun ω ↦ F ω * (U ω + C ω) ^ 2) P ∧
    ∫ ω, F ω * (U ω + C ω) ∂P = (∫ ω, F ω * U ω ∂P) + (∫ ω, F ω ∂P) * (Δ / (N : ℝ)) ∧
    ∫ ω, F ω * (U ω + C ω) ^ 2 ∂P =
      (∫ ω, F ω * U ω ^ 2 ∂P) + 2 * (∫ ω, F ω * U ω ∂P) * (Δ / (N : ℝ)) +
        (∫ ω, F ω ∂P) * (Δ * (Δ + 1) / (N : ℝ) ^ 2) := by
  intro C Δ
  have hC1 : Integrable C P := by simpa using integrable_pow_blockSum ht hN 1
  have hind1 : IndepFun F C P := hind.comp measurable_fst measurable_id
  have hind2 : IndepFun (fun ω ↦ F ω * U ω) C P :=
    hind.comp (measurable_fst.mul measurable_snd) measurable_id
  have hind3 : IndepFun F (fun ω ↦ C ω ^ 2) P :=
    hind.comp measurable_fst (measurable_id.pow_const 2)
  have hFC_int := hind1.integrable_mul hF hC1; have hFUC_int := hind2.integrable_mul hFU1 hC1
  have hFC2_int := hind3.integrable_mul hF (integrable_pow_blockSum ht hN 2)
  have hEC1 : ∫ ω, C ω ∂P = Δ / (N : ℝ) := by
    simpa [C, Δ] using integral_pow_blockSum_of_le ht hN hab₃ 1
  rw [show (fun ω ↦ F ω * (U ω + C ω)) = fun ω ↦ F ω * U ω + F ω * C ω by ext ω; ring,
    show (fun ω ↦ F ω * (U ω + C ω) ^ 2) =
      fun ω ↦ 1 * (F ω * U ω ^ 2) + 2 * ((F ω * U ω) * C ω) + 1 * (F ω * C ω ^ 2) by ext ω; ring]
  refine ⟨hFU1.add hFC_int,
    ((hFU2.const_mul 1).add (hFUC_int.const_mul 2)).add (hFC2_int.const_mul 1),
    by rw [integral_add (f := fun ω ↦ F ω * U ω) (g := fun ω ↦ F ω * C ω) hFU1 hFC_int,
        indepFun_integral_mul_eq hind1 hF_aem (aemeasurable_blockSum ht hN), hEC1], ?_⟩
  rw [integral_add3_const_mul (f₁ := fun ω ↦ F ω * U ω ^ 2) (f₂ := fun ω ↦ (F ω * U ω) * C ω)
      (f₃ := fun ω ↦ F ω * C ω ^ 2) 1 2 1 hFU2 hFUC_int hFC2_int,
    indepFun_integral_mul_eq hind2 (hF_aem.mul hU_aem) (aemeasurable_blockSum ht hN),
    indepFun_integral_mul_eq hind3 hF_aem ((aemeasurable_blockSum ht hN).pow_const 2), hEC1,
    show ∫ ω, C ω ^ 2 ∂P = Δ * (Δ + 1) / (N : ℝ) ^ 2 by
      simpa [C, Δ, Finset.prod_range_succ, Finset.prod_range_zero] using
        integral_pow_blockSum_of_le ht hN hab₃ 2]; ring
private lemma integral_add_blockSum_succ_pow_two_three_four (ht : IsRenewalIncrements P t)
    {N j : ℕ} (hN : 1 ≤ N) :
    let U := blockSum N t 0 (j + 1)
    let V := fun ω ↦ blockSum N t 0 (j + 1) ω ^ 2 * blockSum N t j (j + 1) ω
    Integrable V P ∧ Integrable (fun ω ↦ V ω * U ω) P ∧ Integrable (fun ω ↦ V ω * U ω ^ 2) P ∧
    ∫ ω, V ω ∂P = ((j : ℝ) + 2) * ((j : ℝ) + 3) / (N : ℝ) ^ 3 ∧
    ∫ ω, V ω * U ω ∂P = ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) / (N : ℝ) ^ 4 ∧
    ∫ ω, V ω * U ω ^ 2 ∂P =
      ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * ((j : ℝ) + 5) / (N : ℝ) ^ 5 := by
  intro U V
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let A := blockSum N t 0 j; let B := blockSum N t j (j + 1)
  have hU_eq : U = fun ω ↦ A ω + B ω := funext fun ω ↦
    (Finset.sum_Ico_consecutive (fun r ↦ t N (r + 1) ω) (Nat.zero_le j) (Nat.le_succ j)).symm
  have hV_eq : V = fun ω ↦ 1 * (A ω ^ 2 * B ω ^ 1) + 2 * (A ω ^ 1 * B ω ^ 2) + 1 * B ω ^ 3 :=
    funext fun ω ↦ by change U ω ^ 2 * B ω = _; rw [hU_eq]; ring
  have hVU_eq : (fun ω ↦ V ω * U ω) = fun ω ↦ 1 * (A ω ^ 3 * B ω ^ 1) +
      3 * (A ω ^ 2 * B ω ^ 2) + 3 * (A ω ^ 1 * B ω ^ 3) + 1 * B ω ^ 4 :=
    funext fun ω ↦ by change (U ω ^ 2 * B ω) * U ω = _; rw [hU_eq]; ring
  have hVU2_eq : (fun ω ↦ V ω * U ω ^ 2) = fun ω ↦ 1 * (A ω ^ 4 * B ω ^ 1) +
      4 * (A ω ^ 3 * B ω ^ 2) + 6 * (A ω ^ 2 * B ω ^ 3) + 4 * (A ω ^ 1 * B ω ^ 4) + 1 * B ω ^ 5 :=
    funext fun ω ↦ by change (U ω ^ 2 * B ω) * U ω ^ 2 = _; rw [hU_eq]; ring
  have hm (p q : ℕ) := integral_blockSum_head_tail_pow_mul (j := j) ht hN p q
  have hVU_int1 :=
    (((hm 3 1).1.const_mul 1).add ((hm 2 2).1.const_mul 3)).add ((hm 1 3).1.const_mul 3)
  refine ⟨hV_eq ▸ (((hm 2 1).1.const_mul 1).add ((hm 1 2).1.const_mul 2)).add
      ((integrable_pow_blockSum ht hN 3).const_mul 1),
    hVU_eq ▸ hVU_int1.add ((integrable_pow_blockSum ht hN 4).const_mul 1),
    hVU2_eq ▸ (((((hm 4 1).1.const_mul 1).add ((hm 3 2).1.const_mul 4)).add
      ((hm 2 3).1.const_mul 6)).add ((hm 1 4).1.const_mul 4)).add
      ((integrable_pow_blockSum ht hN 5).const_mul 1), ?_, ?_, ?_⟩
  · rw [hV_eq]; dsimp only [A, B]
    rw [integral_add3_const_mul 1 2 1 (hm 2 1).1 (hm 1 2).1 (integrable_pow_blockSum ht hN 3),
      (hm 2 1).2, (hm 1 2).2, integral_blockSum_succ_pow ht hN 3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_zero, add_zero, one_mul]; field_simp; ring
  · rw [hVU_eq]; dsimp only [A, B]
    rw [integral_add (f := fun ω ↦ 1 * (blockSum N t 0 j ω ^ 3 * blockSum N t j (j + 1) ω ^ 1) +
        3 * (blockSum N t 0 j ω ^ 2 * blockSum N t j (j + 1) ω ^ 2) +
        3 * (blockSum N t 0 j ω ^ 1 * blockSum N t j (j + 1) ω ^ 3))
        (g := fun ω ↦ 1 * blockSum N t j (j + 1) ω ^ 4)
        hVU_int1 ((integrable_pow_blockSum ht hN 4).const_mul 1),
      integral_add3_const_mul 1 3 3 (hm 3 1).1 (hm 2 2).1 (hm 1 3).1, integral_const_mul,
      (hm 3 1).2, (hm 2 2).2, (hm 1 3).2, integral_blockSum_succ_pow ht hN 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero, one_mul]; field_simp; ring
  · rw [hVU2_eq]; dsimp only [A, B]
    rw [integral_add5_const_mul 1 4 6 4 1 (hm 4 1).1 (hm 3 2).1 (hm 2 3).1 (hm 1 4).1
        (integrable_pow_blockSum ht hN 5),
      (hm 4 1).2, (hm 3 2).2, (hm 2 3).2, (hm 1 4).2, integral_blockSum_succ_pow ht hN 5]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero, one_mul]; field_simp; ring
private lemma indepFun_blockSum_head_prefix (ht : IsRenewalIncrements P t) {N j k b : ℕ}
    (hN : 1 ≤ N) (hjk : j + 1 ≤ k) :
    IndepFun (fun ω ↦ (blockSum N t 0 (j + 1) ω ^ 2 * blockSum N t j (j + 1) ω,
      blockSum N t 0 k ω)) (blockSum N t k b) P := by
  have hi := (ht.iIndepFun hN).indepFun_finset₀ (Finset.Ico 0 k) (Finset.Ico k b)
    (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Ico] at hx1 hx2; omega)
    fun r ↦ (ht.hasLaw hN (Nat.succ_pos r)).aemeasurable
  let idx_j : Finset.Ico 0 k := ⟨j, Finset.mem_Ico.mpr ⟨Nat.zero_le j, Nat.lt_of_succ_le hjk⟩⟩
  rw [show (fun ω ↦ (blockSum N t 0 (j + 1) ω ^ 2 * blockSum N t j (j + 1) ω,
      blockSum N t 0 k ω)) =
      (fun v : Finset.Ico 0 k → ℝ ↦ ((∑ r ∈ (Finset.Ico 0 (j + 1)).attach,
        v ⟨r.1, Finset.Ico_subset_Ico_right hjk r.2⟩) ^ 2 * v idx_j, ∑ r, v r)) ∘
        fun ω (r : Finset.Ico 0 k) ↦ t N (r.1 + 1) ω by
      refine funext fun ω ↦ Prod.ext ?_ ?_
      · simp only [Function.comp_apply, idx_j, blockSum, Nat.Ico_succ_singleton,
          Finset.sum_singleton]
        rw [Finset.sum_attach (Finset.Ico 0 (j + 1)) (fun r ↦ t N (r + 1) ω)]
      · simp only [Function.comp_apply, blockSum]
        exact (Finset.sum_coe_sort (Finset.Ico 0 k) (fun r ↦ t N (r + 1) ω)).symm,
    show blockSum N t k b = (fun w : Finset.Ico k b → ℝ ↦ ∑ r, w r) ∘
      fun ω (r : Finset.Ico k b) ↦ t N (r.1 + 1) ω by
        ext ω; exact (Finset.sum_coe_sort (Finset.Ico k b) (fun r ↦ t N (r + 1) ω)).symm]
  exact hi.comp ((((Finset.measurable_sum _ fun (r : Finset.Ico 0 (j + 1)) _ ↦
      measurable_pi_apply (⟨r.1, Finset.Ico_subset_Ico_right hjk r.2⟩ :
        Finset.Ico 0 k)).pow_const 2).mul (measurable_pi_apply idx_j)).prodMk
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r))
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)

/-- Off-diagonal fourth-order bracket cross-moment under renewal sampling for `j < k`:
`E[(τ_{j+1}^2 (τ_{j+1} - τ_j)) (τ_{k+1}^2 (τ_{k+1} - τ_k))] =`
`(j + 2)(j + 3)(k + 5)(k + 6) / N^6`. -/
theorem integral_bracketStat_offdiag_term_eq_renewal (ht : IsRenewalIncrements P t)
    {N j k : ℕ} (hN : 1 ≤ N) (hjk : j < k) :
    ∫ ω, ((renewalTime N (j + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ))) *
      ((renewalTime N (k + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (k + 1) t ω : ℝ) - (renewalTime N k t ω : ℝ))) ∂P =
      ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((k : ℝ) + 5) * ((k : ℝ) + 6) / (N : ℝ) ^ 6 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hj1_le_k : j + 1 ≤ k := Nat.succ_le_of_lt hjk
  let U := blockSum N t 0 (j + 1)
  let V := fun ω ↦ blockSum N t 0 (j + 1) ω ^ 2 * blockSum N t j (j + 1) ω
  let C := blockSum N t (j + 1) k; let D := blockSum N t k (k + 1)
  have hU_aem : AEMeasurable U P := aemeasurable_blockSum ht hN
  have hV_aem : AEMeasurable V P :=
    ((aemeasurable_blockSum ht hN).pow_const 2).mul (aemeasurable_blockSum ht hN)
  have hbase := integral_add_blockSum_succ_pow_two_three_four ht hN (j := j)
  have hC_step := integral_mul_add_blockSum_sq ht hN hj1_le_k hV_aem hU_aem
    (indepFun_blockSum_head_prefix ht hN le_rfl) hbase.1 hbase.2.1 hbase.2.2.1
  have hUC : (fun ω ↦ U ω + C ω) = blockSum N t 0 k := funext fun ω ↦
    Finset.sum_Ico_consecutive (fun r ↦ t N (r + 1) ω) (Nat.zero_le (j + 1)) hj1_le_k
  have hD_step := integral_mul_add_blockSum_succ_sq_mul ht hN (k := k) hV_aem
    (hU_aem.add (aemeasurable_blockSum ht hN))
    (by
      rw [show U + C = blockSum N t 0 k from hUC]
      exact indepFun_blockSum_head_prefix ht hN hj1_le_k)
    hbase.1 hC_step.1 hC_step.2.1
  have hae : (fun ω ↦ ((renewalTime N (j + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ))) *
      ((renewalTime N (k + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (k + 1) t ω : ℝ) - (renewalTime N k t ω : ℝ)))) =ᵐ[P]
      fun ω ↦ V ω * (((U + C) ω + D ω) ^ 2 * D ω) := by
    filter_upwards [ht.ae_forall_renewalTime_coe hN] with ω hω
    have hsplit (a b : ℕ) (hab : a ≤ b) : blockSum N t 0 a ω + blockSum N t a b ω =
        blockSum N t 0 b ω :=
      Finset.sum_Ico_consecutive (fun r ↦ t N (r + 1) ω) (Nat.zero_le a) hab
    have hdiff (n : ℕ) : (renewalTime N (n + 1) t ω : ℝ) - (renewalTime N n t ω : ℝ) =
        blockSum N t n (n + 1) ω := by
      rw [hω (n + 1), hω n, Finset.sum_range_succ, add_sub_cancel_left]
      simp [blockSum, Nat.Ico_succ_singleton]
    dsimp only [V, U, C, D, Pi.add_apply]
    rw [hdiff j, hdiff k, hω (j + 1), hω (k + 1)]
    simp only [← Nat.Ico_zero_eq_range]
    rw [show ∑ r ∈ Finset.Ico 0 (j + 1), t N (r + 1) ω = blockSum N t 0 (j + 1) ω from rfl,
      show ∑ r ∈ Finset.Ico 0 (k + 1), t N (r + 1) ω = blockSum N t 0 (k + 1) ω from rfl,
      ← hsplit k (k + 1) (Nat.le_succ k), ← hsplit (j + 1) k hj1_le_k]
  rw [integral_congr_ae hae, hD_step.2]
  have hUC1 : (fun ω ↦ V ω * (U + C) ω) = fun ω ↦ V ω * (U ω + C ω) := rfl
  have hUC2 : (fun ω ↦ V ω * (U + C) ω ^ 2) = fun ω ↦ V ω * (U ω + C ω) ^ 2 := rfl
  rw [hUC1, hUC2, hC_step.2.2.2, hC_step.2.2.1, hbase.2.2.2.2.2, hbase.2.2.2.2.1, hbase.2.2.2.1]
  push_cast; field_simp; ring
private lemma memLp_bracketTerm (ht : IsRenewalIncrements P t) {N j : ℕ} (hN : 1 ≤ N) :
    MemLp (fun ω ↦ (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
      ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ))) 2 P :=
  memLp_mul_of_memLp_two_mul two_ne_zero
    (memLp_pow_of_memLp (k := 2) two_ne_zero (by norm_num) (ht.memLp_renewalTime hN (j + 1) 8))
    ((ht.memLp_renewalTime hN (j + 1) 4).sub (ht.memLp_renewalTime hN j 4))
private lemma memLp_bracketStat (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    MemLp (fun ω ↦ bracketStat m (renewalTime N · t) ω) 2 P := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  rw [show (fun ω ↦ bracketStat m (renewalTime N · t) ω) =
      fun ω ↦ ∑ j ∈ Finset.range m, (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) by
      ext ω; simp [bracketStat_def]]
  exact memLp_finset_sum_fun _ fun j _ ↦ memLp_bracketTerm ht hN

/-- Integrability of `bracketStat m (renewalTime N · t)` for `1 ≤ N`. -/
theorem integrable_bracketStat_renewal (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ bracketStat m (renewalTime N · t) ω) P := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  exact (memLp_bracketStat ht hN).integrable one_le_two

/-- Integrability of `bracketStat m (renewalTime N · t) ^ 2` for `1 ≤ N`. -/
theorem integrable_sq_bracketStat_renewal (ht : IsRenewalIncrements P t) {N m : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ bracketStat m (renewalTime N · t) ω ^ 2) P :=
  (memLp_two_iff_integrable_sq (memLp_bracketStat ht hN).aestronglyMeasurable).mp
    (memLp_bracketStat ht hN)
private lemma sq_sum_range_eq_diag_add_two_mul_offdiag (a : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, a j) ^ 2 =
      (∑ j ∈ Finset.range m, a j ^ 2) +
        2 * ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, a j * a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_assoc 2, Finset.sum_mul]; ring

/-- Exact second moment of the conditional quadratic variation bracket under renewal sampling:
`E[Q_N^2] = (2 * ∑_{j=0}^{m-1} (j^4 + 18 j^3 + 119 j^2 + 342 j + 360)) / N^6 +`
`2 * (∑_{k=0}^{m-1} ∑_{j=0}^{k-1} (j + 2)(j + 3)(k + 5)(k + 6)) / N^6`. -/
theorem integral_sq_bracketStat_eq_renewal (ht : IsRenewalIncrements P t) {N m : ℕ}
    (hN : 1 ≤ N) :
    ∫ ω, bracketStat m (renewalTime N · t) ω ^ 2 ∂P =
      (2 * ∑ j ∈ Finset.range m,
        ((j : ℝ) ^ 4 + 18 * (j : ℝ) ^ 3 + 119 * (j : ℝ) ^ 2 + 342 * (j : ℝ) + 360)) /
        (N : ℝ) ^ 6 +
      2 * (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k,
        ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) /
        (N : ℝ) ^ 6 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  let B (j : ℕ) (ω : Ω) : ℝ :=
    (renewalTime N (j + 1) t ω : ℝ) ^ 2 *
      ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ))
  have hoff_int (k j : ℕ) : Integrable (fun ω ↦ B j ω * B k ω) P :=
    ((memLp_bracketTerm ht hN).fun_mul (memLp_bracketTerm ht hN)).integrable le_rfl
  rw [show (fun ω ↦ bracketStat m (renewalTime N · t) ω ^ 2) =
      fun ω ↦ (∑ j ∈ Finset.range m, B j ω ^ 2) +
        2 * ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, B j ω * B k ω from
        funext fun ω ↦ by
          simp only [bracketStat_def]; exact sq_sum_range_eq_diag_add_two_mul_offdiag _ m,
    integral_add (integrable_finsetSum _ fun j _ ↦
      (memLp_two_iff_integrable_sq (memLp_bracketTerm ht hN (j := j)).aestronglyMeasurable).mp
        (memLp_bracketTerm ht hN))
      ((integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun j _ ↦ hoff_int k j).const_mul 2),
    integral_const_mul,
    show (fun ω ↦ ∑ j ∈ Finset.range m, B j ω ^ 2) =
      fun ω ↦ ∑ j ∈ Finset.range m, (renewalTime N (j + 1) t ω : ℝ) ^ 4 *
        ((renewalTime N (j + 1) t ω : ℝ) - (renewalTime N j t ω : ℝ)) ^ 2 from
        funext fun ω ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [B]; ring,
    integral_bracketStat_diag_eq_renewal ht hN,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hoff_int k j]
  congr 1; rw [mul_div_assoc]; congr 1; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hoff_int k j, Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj ↦
    integral_bracketStat_offdiag_term_eq_renewal ht hN (Finset.mem_range.mp hj)
private lemma three_mul_sum_range_add_two_mul_add_three : ∀ m : ℕ,
    3 * ∑ j ∈ Finset.range m, ((j : ℝ) + 2) * ((j : ℝ) + 3) =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) - 6
  | 0 => by norm_num
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, three_mul_sum_range_add_two_mul_add_three m]
      push_cast; ring
private lemma poly4_le_sum_coeff_mul_pow_four {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y)
    (a₄ a₃ a₂ a₁ a₀ : ℝ) (ha₄ : 0 ≤ a₄) (ha₃ : 0 ≤ a₃) (ha₂ : 0 ≤ a₂)
    (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) :
    a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ ≤ (a₄ + a₃ + a₂ + a₁ + a₀) * y ^ 4 := by
  have hp (k : ℕ) (hk : k ≤ 4) : x ^ k ≤ y ^ 4 :=
    (pow_le_pow_left₀ hx hxy k).trans (pow_le_pow_right₀ hy hk)
  have h1 := hp 1 (by norm_num); have h0 := hp 0 (by norm_num)
  simp only [pow_one, pow_zero] at h1 h0
  nlinarith [hp 4 le_rfl, hp 3 (by norm_num), hp 2 (by norm_num)]
private lemma six_mul_sum_range_pow_five_bounds (m : ℕ) :
    0 ≤ (m : ℝ) ^ 6 - 6 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 5 ∧
    (m : ℝ) ^ 6 - 6 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 5 ≤ 57 * (m : ℝ) ^ 5 := by
  have htel : (m : ℝ) ^ 6 = ∑ k ∈ Finset.range m, (((k : ℝ) + 1) ^ 6 - (k : ℝ) ^ 6) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  have hid (k : ℕ) : ((k : ℝ) + 1) ^ 6 - (k : ℝ) ^ 6 - 6 * (k : ℝ) ^ 5 =
      15 * (k : ℝ) ^ 4 + 20 * (k : ℝ) ^ 3 + 15 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 1 := by ring
  rw [htel, Finset.mul_sum, ← Finset.sum_sub_distrib]; simp_rw [hid]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  have hsum : ∑ k ∈ Finset.range m,
      (15 * (k : ℝ) ^ 4 + 20 * (k : ℝ) ^ 3 + 15 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 1) ≤
      ∑ _ ∈ Finset.range m, 57 * (m : ℝ) ^ 4 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk)
    linarith [poly4_le_sum_coeff_mul_pow_four (Nat.cast_nonneg k)
      (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hm1 15 20 15 6 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one]
  exact hsum.trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
private lemma sum_range_poly4_le {m N : ℕ} (hN : 1 ≤ N) (hmN : (m : ℝ) ≤ (N : ℝ))
    (a₄ a₃ a₂ a₁ a₀ : ℝ) (ha₄ : 0 ≤ a₄) (ha₃ : 0 ≤ a₃) (ha₂ : 0 ≤ a₂)
    (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) :
    ∑ k ∈ Finset.range m,
        (a₄ * (k : ℝ) ^ 4 + a₃ * (k : ℝ) ^ 3 + a₂ * (k : ℝ) ^ 2 + a₁ * (k : ℝ) + a₀) ≤
      (a₄ + a₃ + a₂ + a₁ + a₀) * (N : ℝ) ^ 5 := by
  refine (Finset.sum_le_sum fun k hk ↦ poly4_le_sum_coeff_mul_pow_four (Nat.cast_nonneg k)
    ((Nat.cast_le.mpr (Finset.mem_range.mp hk).le).trans hmN) (Nat.one_le_cast.mpr hN)
    a₄ a₃ a₂ a₁ a₀ ha₄ ha₃ ha₂ ha₁ ha₀).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hmN (by positivity)).trans_eq (by ring)
private lemma abs_pow_sub_pow_le {x y B : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxB : x ≤ B)
    (hyB : y ≤ B) (hxy : |x - y| ≤ 1) :
    ∀ n : ℕ, |x ^ (n + 1) - y ^ (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) * B ^ n
  | 0 => by simpa using hxy
  | n + 1 => by
      have hB0 : 0 ≤ B := hx0.trans hxB
      have ih := abs_pow_sub_pow_le hx0 hy0 hxB hyB hxy n
      calc |x ^ (n + 2) - y ^ (n + 2)|
          ≤ |x ^ (n + 1) - y ^ (n + 1)| * |x| + |y ^ (n + 1)| * |x - y| := by
            rw [show x ^ (n + 2) - y ^ (n + 2) =
              (x ^ (n + 1) - y ^ (n + 1)) * x + y ^ (n + 1) * (x - y) by ring]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (((n + 1 : ℕ) : ℝ) * B ^ n) * B + B ^ (n + 1) * 1 := by
            rw [abs_of_nonneg hx0, abs_pow, abs_of_nonneg hy0]; gcongr
        _ = ((n + 2 : ℕ) : ℝ) * B ^ (n + 1) := by push_cast; ring
private lemma integral_sq_sub_const_eq
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX : Integrable X P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P - c ^ 2) - 2 * c * (∫ ω, X ω ∂P - c) := by
  rw [show (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ 1 * X ω ^ 2 + (-2 * c) * X ω + 1 * c ^ 2 by
      ext ω; ring,
    integral_add3_const_mul 1 (-2 * c) 1 hX2 hX (integrable_const _), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring

/-- `L^2` convergence rate `O(1 / N)` for the renewal conditional quadratic variation bracket:
`E[(Q_N - α^3 / 3)^2] ≤ C / N` for all `N ≥ 1` and `0 < α ≤ 1`. -/
theorem integral_sq_bracketStat_sub_le_renewal (ht : IsRenewalIncrements P t) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3) ^ 2 ∂P ≤
        C / (N : ℝ) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  refine ⟨2300, by norm_num, fun N hN ↦ ?_⟩
  let m := obsCount α N
  let Q := fun ω ↦ bracketStat m (renewalTime N · t) ω
  let c : ℝ := α ^ 3 / 3
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hαN_nn : 0 ≤ α * (N : ℝ) := mul_nonneg hα0.le hNr_pos.le
  have hαN_le : α * (N : ℝ) ≤ (N : ℝ) := by nlinarith
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) := (Nat.floor_le hαN_nn).trans hαN_le
  have hm_diff_le1 : |(m : ℝ) - α * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by
    dsimp only [m]; rw [obsCount_def]; linarith [(Nat.sub_one_lt_floor (α * (N : ℝ))).le], by
    dsimp only [m]; rw [obsCount_def]; linarith [Nat.floor_le hαN_nn]⟩
  have hEQ_diff : |∫ ω, Q ω ∂P - c| ≤ 7 / (N : ℝ) := by
    rw [integral_bracketStat_eq_renewal ht hN,
      ← mul_div_mul_left _ ((N : ℝ) ^ 3) (by norm_num : (3 : ℝ) ≠ 0),
      three_mul_sum_range_add_two_mul_add_three,
      show (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) - 6) / (3 * (N : ℝ) ^ 3) - c =
        (6 * (m : ℝ) ^ 2 + 11 * (m : ℝ)) / (3 * (N : ℝ) ^ 3) +
          ((m : ℝ) ^ 3 - (α * (N : ℝ)) ^ 3) / (3 * (N : ℝ) ^ 3) by dsimp only [c]; field_simp; ring]
    have h1 : |(6 * (m : ℝ) ^ 2 + 11 * (m : ℝ)) / (3 * (N : ℝ) ^ 3)| ≤ 17 / (3 * (N : ℝ)) := by
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hNr_pos 3, show (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 by gcongr,
        hm_le_N.trans (le_self_pow₀ hNr_ge1 (by norm_num : 2 ≠ 0))]
    have h2 : |((m : ℝ) ^ 3 - (α * (N : ℝ)) ^ 3) / (3 * (N : ℝ) ^ 3)| ≤ 1 / (N : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * (N : ℝ) ^ 3),
        div_le_div_iff₀ (by positivity) hNr_pos]
      have h3 := abs_pow_sub_pow_le hm_nonneg hαN_nn hm_le_N hαN_le hm_diff_le1 2
      norm_num at h3; nlinarith [pow_pos hNr_pos 3]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [div_add_div _ _ (by positivity) hNr_pos.ne', div_le_div_iff₀ (by positivity) hNr_pos]
    nlinarith
  have hdiag_le : 0 ≤ (2 * ∑ j ∈ Finset.range m,
      ((j : ℝ) ^ 4 + 18 * (j : ℝ) ^ 3 + 119 * (j : ℝ) ^ 2 + 342 * (j : ℝ) + 360)) /
      (N : ℝ) ^ 6 ∧
      (2 * ∑ j ∈ Finset.range m,
        ((j : ℝ) ^ 4 + 18 * (j : ℝ) ^ 3 + 119 * (j : ℝ) ^ 2 + 342 * (j : ℝ) + 360)) /
        (N : ℝ) ^ 6 ≤ 1680 / (N : ℝ) := by
    refine ⟨div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (by positivity), ?_⟩
    rw [div_le_div_iff₀ (by positivity) hNr_pos]
    have hsum_le := sum_range_poly4_le hN hm_le_N 1 18 119 342 360
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul] at hsum_le; nlinarith [pow_pos hNr_pos 5]
  have hoff_diff : |2 * (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k,
      ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) / (N : ℝ) ^ 6 - c ^ 2| ≤
      520 / (N : ℝ) := by
    have hinner (k : ℕ) : ∑ j ∈ Finset.range k,
        ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((k : ℝ) + 5) * ((k : ℝ) + 6) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) - 6) *
          ((k : ℝ) + 5) * ((k : ℝ) + 6) / 3 := by
      rw [show (∑ j ∈ Finset.range k,
          ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) =
          (3 * ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * ((j : ℝ) + 3)) *
            (((k : ℝ) + 5) * ((k : ℝ) + 6)) / 3 by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        three_mul_sum_range_add_two_mul_add_three]; ring
    simp_rw [hinner, ← Finset.sum_div]
    set S_poly : ℝ := ∑ k ∈ Finset.range m,
      (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) - 6) * ((k : ℝ) + 5) * ((k : ℝ) + 6)
    set S_five : ℝ := ∑ k ∈ Finset.range m, (k : ℝ) ^ 5
    have hpoly_sub : 0 ≤ S_poly - S_five ∧ S_poly - S_five ≤ 755 * (N : ℝ) ^ 5 := by
      rw [show S_poly - S_five = ∑ k ∈ Finset.range m,
          (17 * (k : ℝ) ^ 4 + 107 * (k : ℝ) ^ 3 + 301 * (k : ℝ) ^ 2 + 330 * (k : ℝ) + 0) by
            dsimp only [S_poly, S_five]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
      linarith [sum_range_poly4_le hN hm_le_N 17 107 301 330 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl]
    have hfive := six_mul_sum_range_pow_five_bounds m
    rw [show 2 * (S_poly / 3) / (N : ℝ) ^ 6 - c ^ 2 = (2 / 3) * (S_poly - S_five) / (N : ℝ) ^ 6 -
        (1 / 9) * ((m : ℝ) ^ 6 - 6 * S_five) / (N : ℝ) ^ 6 +
        ((m : ℝ) ^ 6 - (α * (N : ℝ)) ^ 6) / (9 * (N : ℝ) ^ 6) by dsimp only [c]; field_simp; ring]
    have ht1 : |(2 / 3 : ℝ) * (S_poly - S_five) / (N : ℝ) ^ 6| ≤ 504 / (N : ℝ) := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hpoly_sub.1) (by positivity)),
        div_le_div_iff₀ (by positivity) hNr_pos]
      nlinarith [hpoly_sub.2, pow_pos hNr_pos 6]
    have ht2 : |(1 / 9 : ℝ) * ((m : ℝ) ^ 6 - 6 * S_five) / (N : ℝ) ^ 6| ≤ 7 / (N : ℝ) := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hfive.1) (by positivity)),
        div_le_div_iff₀ (by positivity) hNr_pos]
      have hm5 : (m : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := by gcongr
      nlinarith [hfive.2, pow_pos hNr_pos 6]
    have ht3 : |((m : ℝ) ^ 6 - (α * (N : ℝ)) ^ 6) / (9 * (N : ℝ) ^ 6)| ≤ 1 / (N : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 9 * (N : ℝ) ^ 6),
        div_le_div_iff₀ (by positivity) hNr_pos]
      have hm6 := abs_pow_sub_pow_le hm_nonneg hαN_nn hm_le_N hαN_le hm_diff_le1 5
      norm_num at hm6; nlinarith [pow_pos hNr_pos 6]
    refine ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)).trans ?_
    rw [← add_div, ← add_div]; gcongr; norm_num
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  have hc_le1 : c ≤ 1 := by dsimp only [c]; nlinarith [sq_nonneg α]
  refine (le_abs_self _).trans ((integral_sq_sub_const_eq
    (integrable_sq_bracketStat_renewal ht hN) (integrable_bracketStat_renewal ht hN) c) ▸
    (abs_sub _ _).trans ?_)
  have hQ2 : |∫ ω, Q ω ^ 2 ∂P - c ^ 2| ≤ 2200 / (N : ℝ) := by
    rw [integral_sq_bracketStat_eq_renewal ht hN, add_sub_assoc]
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hdiag_le.1]
    linarith [hdiag_le.2, hoff_diff,
      show (1680 : ℝ) / (N : ℝ) + 520 / (N : ℝ) = 2200 / (N : ℝ) by ring]
  have hcr : |2 * c * (∫ ω, Q ω ∂P - c)| ≤ 14 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left hEQ_diff (by linarith)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 2 * c ≤ 2) (by positivity)).trans_eq (by ring))
  linarith [hQ2, hcr, show (2200 : ℝ) / (N : ℝ) + 14 / (N : ℝ) ≤ 2300 / (N : ℝ) by
    rw [← add_div]; gcongr; norm_num]

end BlockMoments

end Papers.arxiv_2012_08966

end
