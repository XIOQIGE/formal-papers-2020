module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Dheyab Khalaf, Xiangjun Wang,
   "Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients",
   arXiv:2009.06449v1, https://arxiv.org/abs/2009.06449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2009_06449.PicardBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Monotone Dominating Sequence (Repaired Lemma 3.4)

Formalizes the repaired global monotone dominating sequence $\psi_k(t) \downarrow 0$ on $[0, T]$ for
Lemma 3.4 (`main.tex` lines 411–465) of Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra
integral equations with jumps and non-Lipschitz coefficients* (`arXiv:2009.06449v1`).

## Main declarations

* `Papers.arxiv_2009_06449.dominatingPsi`,
  `Papers.arxiv_2009_06449.dominatingPsi_nonneg`,
  `Papers.arxiv_2009_06449.dominatingPsi_le`,
  `Papers.arxiv_2009_06449.dominatingPsi_antitone`:
  repaired global dominating sequence `ψ_k : ℝ → ℝ` on `[0, T]` with `ψ₀(t) = max(4 C₁, 0)` and
  `ψ_{k+1}(t) = min(max(4 C₁, 0), 9 T̃ max(λ(t), 0) ∫_0^t κ(ψ_k(s)) ds)`, satisfying
  `0 ≤ ψ_{k+1}(t) ≤ ψ_k(t) ≤ max(4 C₁, 0)` globally on `[0, T]`.
* `Papers.arxiv_2009_06449.picardIterate_diff_le_dominatingPsi`:
  global domination `E‖x^{k+m}(t) - x^k(t)‖² ≤ ψ_k(t)` for all `k, m : ℕ` and `t ∈ [0, T]` without
  restricting to a small subinterval `[0, v]`.
* `Papers.arxiv_2009_06449.tendsto_dominatingPsi_zero`,
  `Papers.arxiv_2009_06449.tendsto_integral_dominatingPsi_zero`:
  pointwise convergence `ψ_k(t) → 0` for all `t ∈ [0, T]` and `L¹((0, T])` convergence
  `∫_{t ∈ (0, T]} ψ_k(t) dt → 0` via monotone convergence, Lebesgue dominated convergence, and the
  outer-$L^1$ Bihari–Osgood uniqueness theorem (`bihari_osgood_outer_weight`).

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Lemma 3.4 (lines 411–465, compiled Eq. (9)): `dominatingPsi`, `dominatingPsi_antitone`,
    `picardIterate_diff_le_dominatingPsi`, `tendsto_dominatingPsi_zero`,
    `tendsto_integral_dominatingPsi_zero`.

## Formalization notes

* Before Lemma 3.4 (`main.tex` lines 411–419), the paper chooses a cutoff `v ∈ [0, T]` with
  `κ(C₃ t) ≤ C₃` on `[0, v]` while explicitly overwriting the nonlinear Osgood modulus `κ` with the
  linear function `κ(η) = C₂ η` (line 411, treating `C₂ := 12 T̃ λ(t)` from line 408 as a constant
  even though `λ ∈ L²([0, T])` depends on `t` and need not be bounded), Lemma 3.4 (lines 421–426,
  compiled Eq. (9)) collides quantifiers and bounds the running-supremum sequence `ψ_{k,m}` from
  Lemma 3.3, and line 511 extends existence from `[0, v]` to `[0, T]` "by iteration", which does
  not directly close non-autonomous Volterra kernels. Combining the uniform Lemma 3.2 bound
  `E‖x^{k+m}(t) - x^k(t)‖² ≤ 4 C₁` at every `k` with the repaired Lemma 3.3 fixed-time Volterra
  recursion via `ψ_{k+1}(t) = min(max(4 C₁, 0), 9 T̃ max(λ(t), 0) ∫_0^t κ(ψ_k(s)) ds)` yields
  `ψ_{k+1} ≤ ψ_k` and `ψ_k → 0` globally on `[0, T]` for arbitrary `λ ∈ L²([0, T])` and general
  concave Osgood `κ`.
See `README.md` (`## Formalization Notes`) for full details.
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

section DominatingSequence

/-- Integrability `IntegrableOn lam (Icc 0 T)` extracted from `AssumptionsH2.memLp_lam`. -/
lemma AssumptionsH2.integrableOn_lam {n : ℕ} {coef : SVIECoefficients n}
    {ν : Measure (JumpSpace n)} {T : ℝ≥0} {lam κ : ℝ → ℝ}
    (hH2 : AssumptionsH2 coef ν T lam κ) :
    IntegrableOn lam (Set.Icc (0 : ℝ) (T : ℝ)) := by
  have : Fact (volume (Set.Icc (0 : ℝ) (T : ℝ)) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact hH2.memLp_lam.integrable one_le_two

/-- Integrability of `t ↦ max (lam t) 0` on `Icc 0 T` under `AssumptionsH2`. -/
lemma AssumptionsH2.integrableOn_max_lam_zero {n : ℕ} {coef : SVIECoefficients n}
    {ν : Measure (JumpSpace n)} {T : ℝ≥0} {lam κ : ℝ → ℝ}
    (hH2 : AssumptionsH2 coef ν T lam κ) :
    IntegrableOn (fun r ↦ max (lam r) 0) (Set.Icc (0 : ℝ) (T : ℝ)) := by
  have h1 := hH2.integrableOn_lam
  refine Integrable.mono' h1.norm
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- **Repaired global dominating sequence $\psi_k : \mathbb{R} \to \mathbb{R}$** (`main.tex` lines
418–425):
* `ψ₀(t) = max(4 C₁, 0)` on `[0, T]` (`0` outside `[0, T]`),
* `ψ_{k+1}(t) = min(max(4 C₁, 0), 9 T̃ max(λ(t), 0) ∫_0^t κ(ψ_k(s)) ds)` on `[0, T]` (`0` outside
  `[0, T]`). -/
def dominatingPsi (T : ℝ≥0) (C₁ : ℝ) (lam κ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ if t ∈ Set.Icc (0 : ℝ) (T : ℝ) then max (4 * C₁) 0 else 0
  | k + 1 => fun t ↦
      if t ∈ Set.Icc (0 : ℝ) (T : ℝ) then
        min (max (4 * C₁) 0)
          (9 * tildeT T * max (lam t) 0 * ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s))
      else 0

private lemma intervalIntegrable_of_integrableOn_Icc {g : ℝ → ℝ} {T t : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 T)) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))

private lemma dominatingPsi_nonneg_and_bdd (T : ℝ≥0) (C₁ : ℝ) (lam : ℝ → ℝ) {κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ) :
    ∀ k t, 0 ≤ dominatingPsi T C₁ lam κ k t ∧ dominatingPsi T C₁ lam κ k t ≤ max (4 * C₁) 0 := by
  have hκ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ κ r := by
    rw [← hκ.2.2.1]
    exact hκ.2.1 self_mem_Ici hr hr
  intro k
  induction k with
  | zero =>
    intro t
    dsimp [dominatingPsi]
    split_ifs
    · exact ⟨le_max_right _ _, le_rfl⟩
    · exact ⟨le_rfl, le_max_right _ _⟩
  | succ k ih =>
    intro t
    dsimp [dominatingPsi]
    split_ifs with ht
    · refine ⟨le_min (le_max_right _ _) ?_, min_le_left _ _⟩
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) (le_max_right _ _))
        (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hκ_nn _ (ih s).1)
    · exact ⟨le_rfl, le_max_right _ _⟩

/-- Every `dominatingPsi T C₁ lam κ k` is nonnegative everywhere. -/
theorem dominatingPsi_nonneg (T : ℝ≥0) (C₁ : ℝ) (lam : ℝ → ℝ) {κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ) (k : ℕ) (t : ℝ) :
    0 ≤ dominatingPsi T C₁ lam κ k t :=
  (dominatingPsi_nonneg_and_bdd T C₁ lam hκ k t).1

/-- Every `dominatingPsi T C₁ lam κ k` is uniformly bounded above by `max (4 * C₁) 0`. -/
theorem dominatingPsi_le (T : ℝ≥0) (C₁ : ℝ) (lam : ℝ → ℝ) {κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ) (k : ℕ) (t : ℝ) :
    dominatingPsi T C₁ lam κ k t ≤ max (4 * C₁) 0 :=
  (dominatingPsi_nonneg_and_bdd T C₁ lam hκ k t).2

/-- Every `dominatingPsi T C₁ lam κ k` is `AEStronglyMeasurable` on `Icc 0 T` whenever
`max (lam ·) 0` is integrable on `Icc 0 T`. -/
theorem aestronglyMeasurable_dominatingPsi {T : ℝ≥0} {C₁ : ℝ} {lam κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ)
    (hlam_int : IntegrableOn (fun r ↦ max (lam r) 0) (Set.Icc (0 : ℝ) (T : ℝ))) :
    ∀ k : ℕ, AEStronglyMeasurable (dominatingPsi T C₁ lam κ k)
      (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) := by
  intro k
  induction k with
  | zero =>
    refine (aestronglyMeasurable_const (b := max (4 * C₁) 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [dominatingPsi, ht]
  | succ k ih =>
    have hκ_int : IntegrableOn (fun s ↦ κ (dominatingPsi T C₁ lam κ k s))
        (Set.Icc (0 : ℝ) (T : ℝ)) :=
      hκ.integrableOn_comp_Icc ih (.of_forall (dominatingPsi_nonneg T C₁ lam hκ k))
        ⟨max (4 * C₁) 0, .of_forall (dominatingPsi_le T C₁ lam hκ k)⟩
    have hprim_cont : ContinuousOn
        (fun t ↦ ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s))
        (Set.Icc (0 : ℝ) (T : ℝ)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le (NNReal.coe_nonneg T) ▸ hκ_int)
      rwa [uIcc_of_le (NNReal.coe_nonneg T)] at hc
    have hprim_meas : AEStronglyMeasurable
        (fun t ↦ ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s))
        (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
      hprim_cont.aestronglyMeasurable measurableSet_Icc
    have hprod_meas : AEStronglyMeasurable
        (fun t ↦ 9 * tildeT T * max (lam t) 0 * ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s))
        (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
      (hlam_int.aestronglyMeasurable.const_mul (9 * tildeT T)).mul hprim_meas
    have hrhs_meas : AEStronglyMeasurable
        (fun t ↦ min (max (4 * C₁) 0)
          (9 * tildeT T * max (lam t) 0 * ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s)))
        (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
      (continuous_const.min continuous_id).comp_aestronglyMeasurable hprod_meas
    refine hrhs_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [dominatingPsi, ht]

/-- **Stepwise monotonicity of `dominatingPsi`** (`main.tex` lines 429–448):
`ψ_{k+1}(t) ≤ ψ_k(t)` for all `k : ℕ` and `t : ℝ`, hence `k ↦ ψ_k(t)` is `Antitone`. -/
theorem dominatingPsi_antitone {T : ℝ≥0} {C₁ : ℝ} {lam κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ)
    (hlam_int : IntegrableOn (fun r ↦ max (lam r) 0) (Set.Icc (0 : ℝ) (T : ℝ))) :
    ∀ t : ℝ, Antitone (fun k ↦ dominatingPsi T C₁ lam κ k t) := by
  have hstep : ∀ (k : ℕ) (t : ℝ),
      dominatingPsi T C₁ lam κ (k + 1) t ≤ dominatingPsi T C₁ lam κ k t := by
    intro k
    induction k with
    | zero =>
      intro t
      dsimp [dominatingPsi]
      split_ifs with ht
      · exact min_le_left _ _
      · exact le_rfl
    | succ k ih =>
      intro t
      dsimp [dominatingPsi]
      split_ifs with ht
      · refine min_le_min_left (max (4 * C₁) 0) ?_
        have hfac_nn : 0 ≤ 9 * tildeT T * max (lam t) 0 :=
          mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) (le_max_right _ _)
        refine mul_le_mul_of_nonneg_left ?_ hfac_nn
        have hκk_int : IntegrableOn (fun s ↦ κ (dominatingPsi T C₁ lam κ k s))
            (Set.Icc (0 : ℝ) (T : ℝ)) :=
          hκ.integrableOn_comp_Icc (aestronglyMeasurable_dominatingPsi hκ hlam_int k)
            (.of_forall (dominatingPsi_nonneg T C₁ lam hκ k))
            ⟨max (4 * C₁) 0, .of_forall (dominatingPsi_le T C₁ lam hκ k)⟩
        have hκk1_int : IntegrableOn (fun s ↦ κ (dominatingPsi T C₁ lam κ (k + 1) s))
            (Set.Icc (0 : ℝ) (T : ℝ)) :=
          hκ.integrableOn_comp_Icc (aestronglyMeasurable_dominatingPsi hκ hlam_int (k + 1))
            (.of_forall (dominatingPsi_nonneg T C₁ lam hκ (k + 1)))
            ⟨max (4 * C₁) 0, .of_forall (dominatingPsi_le T C₁ lam hκ (k + 1))⟩
        exact intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_of_integrableOn_Icc hκk1_int ht)
          (intervalIntegrable_of_integrableOn_Icc hκk_int ht)
          fun s _ ↦ hκ.2.1 (dominatingPsi_nonneg T C₁ lam hκ (k + 1) s)
            (dominatingPsi_nonneg T C₁ lam hκ k s) (ih s)
      · exact le_rfl
  exact fun t ↦ antitone_nat_of_succ_le fun k ↦ hstep k t

/-- **Global Picard difference domination** (`main.tex` lines 421–448):
for `C₁ = 4 (1 + max Mφ 0) exp(12 C T̃²)` and all `k, m : ℕ` and `t ∈ [0, T]`,
`E‖x^{k+m}(t) - x^k(t)‖² ≤ ψ_k(t)`. -/
theorem picardIterate_diff_le_dominatingPsi {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ Mφ) :
    let C₁ := 4 * (1 + max Mφ 0) * Real.exp (12 * C * tildeT T ^ 2)
    ∀ (k m : ℕ) {t : ℝ≥0}, t ≤ T →
      ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m) t ω -
            picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k t ω‖ ^ 2 ∂P ≤
        dominatingPsi T C₁ lam κ k (t : ℝ) := by
  have := hN.isProbabilityMeasure
  intro C₁
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have h4C₁_bound : ∀ (j m : ℕ) {t : ℝ≥0}, t ≤ T →
      ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω -
            picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω‖ ^ 2 ∂P ≤
        max (4 * C₁) 0 := by
    intro j m t ht
    have hj := lemma_3_2_uniform_l2_bound hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j ht
    have hjm := lemma_3_2_uniform_l2_bound hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) ht
    have hj_lp := memLp_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j ht
    have hjm_lp := memLp_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) ht
    have hsum_int : Integrable (fun ω ↦
        ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω‖ ^ 2 +
        ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω‖ ^ 2) P :=
      hjm_lp.norm.integrable_sq.add hj_lp.norm.integrable_sq
    have hle2 : ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω -
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω‖ ^ 2 ∂P ≤
        2 * (∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω‖ ^ 2 ∂P +
          ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω‖ ^ 2 ∂P) := by
      have hsub_lp : MemLp (fun ω ↦
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω -
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω) 2 P :=
        hjm_lp.sub hj_lp
      have h1 := integral_mono hsub_lp.norm.integrable_sq (hsum_int.const_mul 2)
        fun ω ↦ by
          dsimp only
          have htr := norm_sub_le
            (picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω)
            (picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
          nlinarith [sq_nonneg
            (‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (j + m) t ω‖ -
              ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd j t ω‖)]
      rwa [integral_const_mul, integral_add hjm_lp.norm.integrable_sq hj_lp.norm.integrable_sq]
        at h1
    refine (hle2.trans ?_).trans (le_max_left (4 * C₁) 0)
    dsimp [C₁] at hj hjm ⊢
    linarith
  intro k
  induction k with
  | zero =>
    intro m t ht
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    simpa [dominatingPsi, ht_mem] using h4C₁_bound 0 m ht
  | succ k ih =>
    intro m t ht
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    dsimp only [dominatingPsi]
    simp only [ht_mem, ↓reduceIte]
    refine le_min (h4C₁_bound (k + 1) m ht) ?_
    have hrec : ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m + 1) t ω -
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + 1) t ω‖ ^ 2 ∂P ≤
        9 * tildeT T * max (lam (t : ℝ)) 0 *
          ∫ r in (0 : ℝ)..(t : ℝ),
            κ (∫ ω,
              ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd
                  (k + m) (Real.toNNReal r) ω -
                picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd
                  k (Real.toNNReal r) ω‖ ^ 2 ∂P) :=
      picardIterate_diff_l2_le hW hc hN hH φ hφ_prog hφ_lp hφ_bdd k m ht
    rw [show k + 1 + m = k + m + 1 by omega]
    refine hrec.trans ?_
    have hfac_nn : 0 ≤ 9 * tildeT T * max (lam (t : ℝ)) 0 :=
      mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) (le_max_right _ _)
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    let diffSq (s : ℝ≥0) : ℝ := ∫ ω,
      ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m) s ω -
        picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k s ω‖ ^ 2 ∂P
    have hlhs_int_tm : Integrable (fun s : ℝ≥0 ↦ κ (diffSq s))
        (TauCeti.Probability.timeMeasure t) := by
      have hdiff_prod : MemLp (fun p : ℝ≥0 × Ω ↦
          picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m) p.1 p.2 -
            picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k p.1 p.2) 2
          ((TauCeti.Probability.timeMeasure t).prod P) :=
        ((memLp_prod_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd (k + m)).sub
          (memLp_prod_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k)).mono_measure
          (timeMeasure_prod_mono P ht)
      exact integrable_osgood_comp_of_integrable hH.h2.osgood_κ hH.h2.concave_κ
        hdiff_prod.norm.integrable_sq.integral_prod_left
        (fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hlhs_ii :
        IntervalIntegrable (fun r : ℝ ↦ κ (diffSq (Real.toNNReal r))) volume 0 (t : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t), IntegrableOn,
        ← map_coe_timeMeasure t,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
      exact hlhs_int_tm.congr (.of_forall fun s ↦ by simp [Function.comp, Real.toNNReal_coe])
    have hrhs_int_Icc : IntegrableOn (fun r ↦ κ (dominatingPsi T C₁ lam κ k r))
        (Set.Icc (0 : ℝ) (T : ℝ)) :=
      hH.h2.osgood_κ.integrableOn_comp_Icc
        (aestronglyMeasurable_dominatingPsi hH.h2.osgood_κ hH.h2.integrableOn_max_lam_zero k)
        (.of_forall (dominatingPsi_nonneg T C₁ lam hH.h2.osgood_κ k))
        ⟨max (4 * C₁) 0, .of_forall (dominatingPsi_le T C₁ lam hH.h2.osgood_κ k)⟩
    refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hlhs_ii
      (intervalIntegrable_of_integrableOn_Icc hrhs_int_Icc ht_mem) fun r hr ↦ ?_
    have hr_le_T : Real.toNNReal r ≤ T := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hr.2.trans (NNReal.coe_le_coe.mpr ht)
    have hr_eq : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr.1
    have hdom_r : diffSq (Real.toNNReal r) ≤ dominatingPsi T C₁ lam κ k r := by
      simpa [hr_eq] using ih m hr_le_T
    exact hH.h2.osgood_κ.2.1 (integral_nonneg fun _ ↦ sq_nonneg _)
      (dominatingPsi_nonneg T C₁ lam hH.h2.osgood_κ k r) hdom_r

/-- **Repaired Lemma 3.4 (Pointwise convergence $\psi_k(t) \downarrow 0$ globally on $[0, T]$)**
(`main.tex` lines 411–465):
under Assumption $H_2$, `dominatingPsi T C₁ lam κ k t → 0` as `k → ∞` for every `t : ℝ`. -/
theorem tendsto_dominatingPsi_zero {n : ℕ} {coef : SVIECoefficients n}
    {ν : Measure (JumpSpace n)} {T : ℝ≥0} {lam κ : ℝ → ℝ}
    (hH2 : AssumptionsH2 coef ν T lam κ) (C₁ : ℝ) :
    ∀ t : ℝ, Tendsto (fun k ↦ dominatingPsi T C₁ lam κ k t) atTop (𝓝 0) := by
  have hκ := hH2.osgood_κ
  have hlam_int := hH2.integrableOn_max_lam_zero
  have hanti := dominatingPsi_antitone (T := T) (C₁ := C₁) hκ hlam_int
  let ψInf : ℝ → ℝ := fun t ↦ ⨅ k : ℕ, dominatingPsi T C₁ lam κ k t
  have hbdd_below (t : ℝ) : BddBelow (Set.range fun k ↦ dominatingPsi T C₁ lam κ k t) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact dominatingPsi_nonneg T C₁ lam hκ k t⟩
  have htendsto_inf (t : ℝ) :
      Tendsto (fun k ↦ dominatingPsi T C₁ lam κ k t) atTop (𝓝 (ψInf t)) :=
    tendsto_atTop_ciInf (hanti t) (hbdd_below t)
  have hψInf_nn (t : ℝ) : 0 ≤ ψInf t :=
    le_ciInf fun k ↦ dominatingPsi_nonneg T C₁ lam hκ k t
  have hψInf_bdd (t : ℝ) : ψInf t ≤ max (4 * C₁) 0 :=
    (ciInf_le (hbdd_below t) 0).trans (dominatingPsi_le T C₁ lam hκ 0 t)
  have hψInf_meas : AEStronglyMeasurable ψInf (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ aestronglyMeasurable_dominatingPsi hκ hlam_int k)
      (.of_forall htendsto_inf)
  have hψInf_le_int : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      ψInf t ≤ (9 * tildeT T * max (lam t) 0) * ∫ s in (0 : ℝ)..t, κ (ψInf s) := by
    intro t ht
    have hκ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ κ r := by
      rw [← hκ.2.2.1]; exact hκ.2.1 self_mem_Ici hr hr
    let μt := volume.restrict (Set.Ioc (0 : ℝ) t)
    have hsub_t : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hF_meas (k : ℕ) : AEStronglyMeasurable
        (fun s ↦ κ (dominatingPsi T C₁ lam κ k s)) μt :=
      (hκ.integrableOn_comp_Icc (aestronglyMeasurable_dominatingPsi hκ hlam_int k)
        (.of_forall (dominatingPsi_nonneg T C₁ lam hκ k))
        ⟨max (4 * C₁) 0, .of_forall (dominatingPsi_le T C₁ lam hκ k)⟩).aestronglyMeasurable.mono_set
        hsub_t
    have hbound_int : Integrable (fun _ : ℝ ↦ κ (max (4 * C₁) 0)) μt :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hF_bound (k : ℕ) : ∀ᵐ s ∂μt, ‖κ (dominatingPsi T C₁ lam κ k s)‖ ≤ κ (max (4 * C₁) 0) :=
      .of_forall fun s ↦ by
        have hs0 := dominatingPsi_nonneg T C₁ lam hκ k s
        rw [Real.norm_eq_abs, abs_of_nonneg (hκ_nn _ hs0)]
        exact hκ.2.1 hs0 (le_max_right _ _) (dominatingPsi_le T C₁ lam hκ k s)
    have hF_lim : ∀ᵐ s ∂μt,
        Tendsto (fun k ↦ κ (dominatingPsi T C₁ lam κ k s)) atTop (𝓝 (κ (ψInf s))) :=
      .of_forall fun s ↦
        (hκ.1.continuousWithinAt (hψInf_nn s)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htendsto_inf s)
            (Eventually.of_forall fun k ↦ dominatingPsi_nonneg T C₁ lam hκ k s))
    have hint_tendsto : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, κ (ψInf s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence _ hF_meas hbound_int hF_bound hF_lim
    have hrhs_tendsto : Tendsto
        (fun k ↦ (9 * tildeT T * max (lam t) 0) *
          ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s)) atTop
        (𝓝 ((9 * tildeT T * max (lam t) 0) * ∫ s in (0 : ℝ)..t, κ (ψInf s))) :=
      hint_tendsto.const_mul _
    have hstep_le (k : ℕ) : dominatingPsi T C₁ lam κ (k + 1) t ≤
        (9 * tildeT T * max (lam t) 0) *
          ∫ s in (0 : ℝ)..t, κ (dominatingPsi T C₁ lam κ k s) := by
      dsimp only [dominatingPsi]
      simp only [ht, ↓reduceIte]
      exact min_le_right _ _
    exact le_of_tendsto_of_tendsto
      ((tendsto_add_atTop_iff_nat 1).mpr (htendsto_inf t)) hrhs_tendsto
      (Eventually.of_forall hstep_le)
  have hzero_Icc : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ψInf t = 0 :=
    bihari_osgood_outer_weight hκ hH2.concave_κ hψInf_meas
      (fun t _ ↦ hψInf_nn t) (fun t _ ↦ hψInf_bdd t)
      (hlam_int.const_mul (9 * tildeT T))
      (fun t _ ↦ mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) (le_max_right _ _))
      hψInf_le_int
  intro t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)
  · rw [← hzero_Icc t ht]
    exact htendsto_inf t
  · have hconst0 : (fun k ↦ dominatingPsi T C₁ lam κ k t) = fun _ ↦ 0 := by
      ext (_ | k) <;> simp [dominatingPsi, ht]
    rw [hconst0]
    exact tendsto_const_nhds

/-- **`L¹((0, T])` convergence of `dominatingPsi`**:
`∫ s, dominatingPsi T C₁ lam κ k (s : ℝ) ∂(timeMeasure T) → 0` as `k → ∞`. -/
theorem tendsto_integral_dominatingPsi_zero {n : ℕ} {coef : SVIECoefficients n}
    {ν : Measure (JumpSpace n)} {T : ℝ≥0} {lam κ : ℝ → ℝ}
    (hH2 : AssumptionsH2 coef ν T lam κ) (C₁ : ℝ) :
    Tendsto (fun k ↦ ∫ s : ℝ≥0, dominatingPsi T C₁ lam κ k (s : ℝ)
      ∂TauCeti.Probability.timeMeasure T) atTop (𝓝 0) := by
  have hκ := hH2.osgood_κ
  have hlam_int := hH2.integrableOn_max_lam_zero
  simp_rw [integral_timeMeasure_eq_intervalIntegral T,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  let μT := volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
  have hmeas (k : ℕ) : AEStronglyMeasurable (dominatingPsi T C₁ lam κ k) μT :=
    (aestronglyMeasurable_dominatingPsi hκ hlam_int k).mono_set Set.Ioc_subset_Icc_self
  have hbound_int : Integrable (fun _ : ℝ ↦ max (4 * C₁) 0) μT :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hbound (k : ℕ) : ∀ᵐ s ∂μT, ‖dominatingPsi T C₁ lam κ k s‖ ≤ max (4 * C₁) 0 :=
    .of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (dominatingPsi_nonneg T C₁ lam hκ k s)]
      exact dominatingPsi_le T C₁ lam hκ k s
  have hlim : ∀ᵐ s ∂μT, Tendsto (fun k ↦ dominatingPsi T C₁ lam κ k s) atTop (𝓝 0) :=
    .of_forall (tendsto_dominatingPsi_zero hH2 C₁)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence _ hmeas hbound_int hbound hlim

end DominatingSequence

end

end

end arxiv_2009_06449

end Papers
