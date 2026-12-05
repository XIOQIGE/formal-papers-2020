module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Landro, Ignazio Gallo, Riccardo La
   Grassa, "Mixing ADAM and SGD: a Combined Optimization Method", arXiv:2011.08042 (v1),
   https://arxiv.org/abs/2011.08042. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08042.Algorithms
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence Theorems for the MAS Optimizer

Formalizes the two main convergence results of *Mixing ADAM and SGD: a Combined Optimization
Method* (`arXiv:2011.08042v1`, Section 4.3, lines 482–547) together with their vector-space
generalizations on normed spaces (such as `EuclideanSpace ℝ (Fin n)`), coupled/schedule-independent
variants, trajectory corollaries, and a concrete joint non-vacuity witness:

1. **Theorem 4.1 (MAS Cauchy necessary convergence condition)**:
   If the SGD update series `∑_{k=0}^p η · v_{n_k}` and ADAM update series `∑_{k=0}^p η_a · d_k`
   converge as `p → ∞`, then the MAS update terms
   `(λ_s · η + λ_a · η_a) · (λ_s · v_{n_p} + λ_a · d_p)` converge to `0` as `p → ∞`.
   We prove both the constant-learning-rate derivation via
   `lim_{p → ∞} v_{n_p} = lim_{p → ∞} d_p = 0` (Eq. (22)) and a schedule-independent generalization
   for arbitrary time-varying step sizes `η_k` with `η_{a,k} = η_k / (1 - β₁)` (`β₁ ≠ 1`).
2. **Theorem 4.2 (MAS convergence)**:
   If `∑_{k=0}^p η · v_{n_k} → η · m₁` and `∑_{k=0}^p η_a · d_k → η_a · m₂` as `p → ∞`, then
   the MAS partial sums `∑_{k=0}^p (λ_s · η + λ_a · η_a) · (λ_s · v_{n_k} + λ_a · d_k)` converge
   to `λ_s² · η · m₁ + λ_a² · η_a · m₂ + λ_s · λ_a · η_a · m₁ + λ_s · λ_a · η · m₂` (both for
   independent `η ≠ 0, η_a ≠ 0` and unconditionally for all `η ∈ ℝ` or time-varying `η_k` when
   `η_a = η / (1 - β₁)` with `β₁ ≠ 1`), and the `masRollout` iterates converge accordingly.

## Main declarations

- `Papers.arxiv_2011_08042.cauchy_term_tendsto_zero`,
  `Papers.arxiv_2011_08042.cauchy_term_vec_tendsto_zero`: Cauchy `n`-th term test for convergent
  partial sums.
- `Papers.arxiv_2011_08042.direction_tendsto_zero_of_scaled`: unscaled direction convergence
  `v_p → 0` (Eq. (22)).
- `Papers.arxiv_2011_08042.mas_cauchy_necessary_condition`,
  `Papers.arxiv_2011_08042.mas_cauchy_necessary_condition_schedule`,
  `Papers.arxiv_2011_08042.mas_cauchy_necessary_condition_vec`,
  `Papers.arxiv_2011_08042.masRollout_cauchy_necessary_condition`: Theorem 4.1.
- `Papers.arxiv_2011_08042.masPartialSum_eq`, `Papers.arxiv_2011_08042.masPartialSum_vec_eq`:
  exact finite partial-sum decomposition (Eq. (24)).
- `Papers.arxiv_2011_08042.mas_convergence_tendsto`,
  `Papers.arxiv_2011_08042.mas_convergence_schedule`,
  `Papers.arxiv_2011_08042.mas_convergence_coupled_lr`,
  `Papers.arxiv_2011_08042.mas_convergence_hasSum`,
  `Papers.arxiv_2011_08042.mas_convergence_vec_tendsto`,
  `Papers.arxiv_2011_08042.masRollout_weights_tendsto`,
  `Papers.arxiv_2011_08042.exists_masRollout_convergence_witness`: Theorem 4.2, parameter
  convergence, and joint hypothesis non-vacuity witness.

## Source correspondence

- Theorem 4.1, Eqs. (21)–(23): `mas_cauchy_necessary_condition`,
  `direction_tendsto_zero_of_scaled`, `mas_cauchy_necessary_condition_vec`,
  `masRollout_cauchy_necessary_condition`.
- Theorem 4.2, Eqs. (24)–(25) (lines 519–547): `masPartialSum_eq`, `mas_convergence_tendsto`,
  `mas_convergence_hasSum`, `mas_convergence_vec_tendsto`, `masRollout_weights_tendsto`.

## Implementation notes

- In Theorem 4.1 (lines 499–505), deducing `lim_{p → ∞} v_{n_p} = 0` from
  `lim_{p → ∞} η · v_{n_p} = 0` holds for constant `η ≠ 0`, whereas for time-varying diminishing
  schedules `η_k` with `∑ η_k = ∞`, `v_{n_p}` need not vanish;
  `mas_cauchy_necessary_condition_schedule` establishes Theorem 4.1 directly for arbitrary
  schedules `η_k` with `η_{a,k} = η_k / (1 - β₁)`.
- In Theorem 4.2 (lines 521–522), non-vanishing `η ≠ 0` and `η_a ≠ 0` (automatic when `η > 0`,
  `β₁ ≠ 1`, and `η_a = η / (1 - β₁)`) is required so `∑ η · v_{n_k} → η · m₁` uniquely
  determines `m₁`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_08042

open Filter Topology

/-! ### Cauchy Necessary Condition (Theorem 4.1) -/

/-- Cauchy `n`-th term test in a normed additive commutative group: if the partial sums
`∑_{k=0}^p a_k` converge as `p → ∞`, then `a_p → 0` as `p → ∞`. -/
theorem cauchy_term_vec_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {a : ℕ → E} {L : E}
    (hsum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), a k) atTop (nhds L)) :
    Tendsto a atTop (nhds 0) := by
  have hshift : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1 + 1), a k) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum
  have hdiff :
      Tendsto (fun p ↦ (∑ k ∈ Finset.range (p + 1 + 1), a k) - ∑ k ∈ Finset.range (p + 1), a k)
        atTop (nhds (L - L)) :=
    hshift.sub hsum
  rw [sub_self] at hdiff
  have heq :
      (fun p ↦ (∑ k ∈ Finset.range (p + 1 + 1), a k) - ∑ k ∈ Finset.range (p + 1), a k) =
        fun p ↦ a (p + 1) := by
    ext p
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [heq] at hdiff
  exact (tendsto_add_atTop_iff_nat 1).mp hdiff

/-- Cauchy `n`-th term test on `ℝ`: if `∑_{k=0}^p a_k` converges as `p → ∞`, then `a_p → 0`. -/
theorem cauchy_term_tendsto_zero {a : ℕ → ℝ} {L : ℝ}
    (hsum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), a k) atTop (nhds L)) :
    Tendsto a atTop (nhds 0) :=
  cauchy_term_vec_tendsto_zero hsum

/-- Unscaled direction convergence (Eq. (22)): for any nonzero constant step size
`η ≠ 0`, `η • v_p → 0` implies `v_p → 0` in any normed `ℝ`-vector space `E`. -/
theorem direction_vec_tendsto_zero_of_scaled {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℝ} (hη : η ≠ 0) {v : ℕ → E}
    (hv : Tendsto (fun p ↦ η • v p) atTop (nhds 0)) :
    Tendsto v atTop (nhds 0) := by
  have h := hv.const_smul η⁻¹
  rw [smul_zero] at h
  have heq : (fun p ↦ η⁻¹ • (η • v p)) = v := by
    ext p
    rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
  rwa [heq] at h

/-- Scalar unscaled direction convergence (Eq. (22)): for `η ≠ 0`, `η * v_p → 0`
implies `v_p → 0`. -/
theorem direction_tendsto_zero_of_scaled {η : ℝ} (hη : η ≠ 0) {v : ℕ → ℝ}
    (hv : Tendsto (fun p ↦ η * v p) atTop (nhds 0)) :
    Tendsto v atTop (nhds 0) :=
  direction_vec_tendsto_zero_of_scaled (E := ℝ) hη hv

/-- MAS Cauchy necessary convergence condition (Theorem 4.1): if `η ≠ 0` and
`η_a ≠ 0` are nonzero constant learning rates and both the SGD update series `∑_{k=0}^p η · v_k`
and the ADAM update series `∑_{k=0}^p η_a · d_k` converge as `p → ∞`, then both unscaled
directions satisfy `v_p → 0` and `d_p → 0` (Eq. (22)) and the MAS step terms
`(λ_s · η + λ_a · η_a) · (λ_s · v_p + λ_a · d_p)` converge to `0` as `p → ∞`. -/
theorem mas_cauchy_necessary_condition {v d : ℕ → ℝ} {η η_a lamS lamA L_s L_a : ℝ}
    (hη : η ≠ 0) (hη_a : η_a ≠ 0)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η * v k) atTop (nhds L_s))
    (hadam : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η_a * d k) atTop (nhds L_a)) :
    Tendsto v atTop (nhds 0) ∧ Tendsto d atTop (nhds 0) ∧
      Tendsto (fun p ↦ (lamS * η + lamA * η_a) * (lamS * v p + lamA * d p)) atTop (nhds 0) := by
  have hv0 : Tendsto v atTop (nhds 0) :=
    direction_tendsto_zero_of_scaled hη (cauchy_term_tendsto_zero hsgd)
  have hd0 : Tendsto d atTop (nhds 0) :=
    direction_tendsto_zero_of_scaled hη_a (cauchy_term_tendsto_zero hadam)
  refine ⟨hv0, hd0, ?_⟩
  have hcomb : Tendsto (fun p ↦ lamS * v p + lamA * d p) atTop (nhds (lamS * 0 + lamA * 0)) :=
    (hv0.const_mul lamS).add (hd0.const_mul lamA)
  simp only [mul_zero, add_zero] at hcomb
  have hmas := hcomb.const_mul (lamS * η + lamA * η_a)
  rwa [mul_zero] at hmas

/-- Schedule-independent MAS Cauchy necessary condition (Theorem 4.1): for any
time-varying learning rate schedule `η : ℕ → ℝ` and `η_a k = η k / (1 - β₁)` with `β₁ ≠ 1`, if
`∑_{k=0}^p η_k · v_k` and `∑_{k=0}^p η_{a,k} · d_k` converge as `p → ∞`, then
`(lamS · η_p + lamA · η_{a,p}) · (lamS · v_p + lamA · d_p) → 0` as `p → ∞`, even when `v_p` and
`d_p` do not individually vanish. -/
theorem mas_cauchy_necessary_condition_schedule {v d η : ℕ → ℝ} {β₁ lamS lamA L_s L_a : ℝ}
    (hβ₁ : β₁ ≠ 1)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η k * v k) atTop (nhds L_s))
    (hadam :
      Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), (η k / (1 - β₁)) * d k) atTop (nhds L_a)) :
    Tendsto
      (fun p ↦ (lamS * η p + lamA * (η p / (1 - β₁))) * (lamS * v p + lamA * d p))
      atTop (nhds 0) := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ₁)
  have hhv : Tendsto (fun p ↦ η p * v p) atTop (nhds 0) := cauchy_term_tendsto_zero hsgd
  have hhd : Tendsto (fun p ↦ (η p / (1 - β₁)) * d p) atTop (nhds 0) :=
    cauchy_term_tendsto_zero hadam
  have hlin :
      Tendsto
        (fun p ↦
          (lamS + lamA / (1 - β₁)) *
            (lamS * (η p * v p) + lamA * (1 - β₁) * ((η p / (1 - β₁)) * d p)))
        atTop
        (nhds ((lamS + lamA / (1 - β₁)) * (lamS * 0 + lamA * (1 - β₁) * 0))) :=
    ((hhv.const_mul lamS).add (hhd.const_mul (lamA * (1 - β₁)))).const_mul
      (lamS + lamA / (1 - β₁))
  simp only [mul_zero, add_zero] at hlin
  have heq :
      (fun p ↦
        (lamS + lamA / (1 - β₁)) *
          (lamS * (η p * v p) + lamA * (1 - β₁) * ((η p / (1 - β₁)) * d p))) =
      (fun p ↦ (lamS * η p + lamA * (η p / (1 - β₁))) * (lamS * v p + lamA * d p)) := by
    ext p
    field_simp [h1]
  rwa [heq] at hlin

/-- Vector-space MAS Cauchy necessary condition (Theorem 4.1): in any normed
`ℝ`-vector space `E` (such as `EuclideanSpace ℝ (Fin n)`), convergence of the SGD and ADAM series
under nonzero step sizes `η, η_a ≠ 0` implies
`(lamS · η + lamA · η_a) • (lamS • v_p + lamA • d_p) → 0`. -/
theorem mas_cauchy_necessary_condition_vec {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {v d : ℕ → E} {η η_a lamS lamA : ℝ} {L_s L_a : E}
    (hη : η ≠ 0) (hη_a : η_a ≠ 0)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η • v k) atTop (nhds L_s))
    (hadam : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η_a • d k) atTop (nhds L_a)) :
    Tendsto v atTop (nhds 0) ∧ Tendsto d atTop (nhds 0) ∧
      Tendsto (fun p ↦ (lamS * η + lamA * η_a) • (lamS • v p + lamA • d p)) atTop (nhds 0) := by
  have hv0 : Tendsto v atTop (nhds 0) :=
    direction_vec_tendsto_zero_of_scaled hη (cauchy_term_vec_tendsto_zero hsgd)
  have hd0 : Tendsto d atTop (nhds 0) :=
    direction_vec_tendsto_zero_of_scaled hη_a (cauchy_term_vec_tendsto_zero hadam)
  refine ⟨hv0, hd0, ?_⟩
  have hcomb : Tendsto (fun p ↦ lamS • v p + lamA • d p) atTop (nhds (lamS • (0 : E) + lamA • 0)) :=
    (hv0.const_smul lamS).add (hd0.const_smul lamA)
  simp only [smul_zero, add_zero] at hcomb
  have hmas := hcomb.const_smul (lamS * η + lamA * η_a)
  rwa [smul_zero] at hmas

/-- Trajectory Cauchy necessary condition (Theorem 4.1): along any `masRollout`
trajectory with admissible hyperparameters, if the cumulative SGD and ADAM step sums converge in
coordinate `i`, then `masStepIncrement` converges to `0` in coordinate `i` as `p → ∞`. -/
theorem masRollout_cauchy_necessary_condition {ι : Type*} (cfg : MasHyperparameters)
    (hcfg : cfg.IsAdmissible) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (w₀ : ι → ℝ) (i : ι)
    {L_s L_a : ℝ}
    (hsgd :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            cfg.lr *
              sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights (grad s.step s.weights) i)
        atTop (nhds L_s))
    (hadam :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            paperAdamLearningRate cfg.toAdam *
              paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) i)
        atTop (nhds L_a)) :
    Tendsto
      (fun p ↦
        let s := masRollout cfg grad p (MasIterate.init w₀)
        masStepIncrement cfg s (grad s.step s.weights) i)
      atTop (nhds 0) := by
  have hη : cfg.lr ≠ 0 := ne_of_gt hcfg.1.1
  have h1 : 1 - cfg.beta1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcfg.2.2.2.2.1)
  have hη_a : paperAdamLearningRate cfg.toAdam ≠ 0 := by
    rw [paperAdamLearningRate_def]
    exact div_ne_zero hη h1
  exact (mas_cauchy_necessary_condition hη hη_a hsgd hadam).2.2

/-! ### MAS Series Convergence (`Theorem 4.2`, lines 519–547) -/

/-- Exact finite partial-sum decomposition for MAS:
`∑_{k=0}^p (lamS η + lamA η_a)(lamS v_k + lamA d_k) = lamS² η ∑ v_k + lamA² η_a ∑ d_k +
lamS lamA η_a ∑ v_k + lamS lamA η ∑ d_k`. -/
theorem masPartialSum_eq (v d : ℕ → ℝ) (η η_a lamS lamA : ℝ) (p : ℕ) :
    (∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k)) =
      lamS ^ 2 * η * (∑ k ∈ Finset.range (p + 1), v k) +
        lamA ^ 2 * η_a * (∑ k ∈ Finset.range (p + 1), d k) +
        lamS * lamA * η_a * (∑ k ∈ Finset.range (p + 1), v k) +
        lamS * lamA * η * (∑ k ∈ Finset.range (p + 1), d k) := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Vector-space finite partial-sum decomposition for MAS in any `ℝ`-module `E`. -/
theorem masPartialSum_vec_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v d : ℕ → E) (η η_a lamS lamA : ℝ) (p : ℕ) :
    (∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) • (lamS • v k + lamA • d k)) =
      (lamS ^ 2 * η) • (∑ k ∈ Finset.range (p + 1), v k) +
        (lamA ^ 2 * η_a) • (∑ k ∈ Finset.range (p + 1), d k) +
        (lamS * lamA * η_a) • (∑ k ∈ Finset.range (p + 1), v k) +
        (lamS * lamA * η) • (∑ k ∈ Finset.range (p + 1), d k) := by
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  module

/-- MAS series convergence (partial-sum limit form on `ℝ`): if `η ≠ 0`, `η_a ≠ 0`,
`∑_{k=0}^p η · v_{n_k} → η · m₁`, and `∑_{k=0}^p η_a · d_k → η_a · m₂` as `p → ∞`, then the MAS
series `∑_{k=0}^p (lamS · η + lamA · η_a) · (lamS · v_{n_k} + lamA · d_k)` converges as `p → ∞`
to `lamS² · η · m₁ + lamA² · η_a · m₂ + lamS · lamA · η_a · m₁ + lamS · lamA · η · m₂`. -/
theorem mas_convergence_tendsto {v d : ℕ → ℝ} {η η_a lamS lamA m₁ m₂ : ℝ}
    (hη : η ≠ 0) (hη_a : η_a ≠ 0)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η * v k) atTop (nhds (η * m₁)))
    (hadam : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η_a * d k) atTop (nhds (η_a * m₂))) :
    Tendsto
      (fun p ↦ ∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k))
      atTop
      (nhds
        (lamS ^ 2 * η * m₁ + lamA ^ 2 * η_a * m₂ +
          lamS * lamA * η_a * m₁ + lamS * lamA * η * m₂)) := by
  have hv_sum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), v k) atTop (nhds m₁) := by
    have h := hsgd.const_mul η⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul] at h
    have heq : (fun p ↦ η⁻¹ * ∑ k ∈ Finset.range (p + 1), η * v k) =
        fun p ↦ ∑ k ∈ Finset.range (p + 1), v k := by
      ext p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul]
    rwa [heq] at h
  have hd_sum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), d k) atTop (nhds m₂) := by
    have h := hadam.const_mul η_a⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hη_a, one_mul] at h
    have heq : (fun p ↦ η_a⁻¹ * ∑ k ∈ Finset.range (p + 1), η_a * d k) =
        fun p ↦ ∑ k ∈ Finset.range (p + 1), d k := by
      ext p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hη_a, one_mul]
    rwa [heq] at h
  have hcomb :
      Tendsto
        (fun p ↦
          lamS ^ 2 * η * (∑ k ∈ Finset.range (p + 1), v k) +
            lamA ^ 2 * η_a * (∑ k ∈ Finset.range (p + 1), d k) +
            lamS * lamA * η_a * (∑ k ∈ Finset.range (p + 1), v k) +
            lamS * lamA * η * (∑ k ∈ Finset.range (p + 1), d k))
        atTop
        (nhds
          (lamS ^ 2 * η * m₁ + lamA ^ 2 * η_a * m₂ +
            lamS * lamA * η_a * m₁ + lamS * lamA * η * m₂)) :=
    (((hv_sum.const_mul (lamS ^ 2 * η)).add (hd_sum.const_mul (lamA ^ 2 * η_a))).add
      (hv_sum.const_mul (lamS * lamA * η_a))).add (hd_sum.const_mul (lamS * lamA * η))
  have heq :
      (fun p ↦
        lamS ^ 2 * η * (∑ k ∈ Finset.range (p + 1), v k) +
          lamA ^ 2 * η_a * (∑ k ∈ Finset.range (p + 1), d k) +
          lamS * lamA * η_a * (∑ k ∈ Finset.range (p + 1), v k) +
          lamS * lamA * η * (∑ k ∈ Finset.range (p + 1), d k)) =
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k)) := by
    ext p
    exact (masPartialSum_eq v d η η_a lamS lamA p).symm
  rwa [heq] at hcomb

/-- MAS series convergence (`HasSum` infinite-series form on `ℝ`): if `η ≠ 0`, `η_a ≠ 0`,
`HasSum (fun k ↦ η * v k) (η * m₁)`, and `HasSum (fun k ↦ η_a * d k) (η_a * m₂)`, then
`HasSum (fun k ↦ (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k))
(lamS² η m₁ + lamA² η_a m₂ + lamS lamA η_a m₁ + lamS lamA η m₂)`. -/
theorem mas_convergence_hasSum {v d : ℕ → ℝ} {η η_a lamS lamA m₁ m₂ : ℝ}
    (hη : η ≠ 0) (hη_a : η_a ≠ 0)
    (hsgd : HasSum (fun k ↦ η * v k) (η * m₁))
    (hadam : HasSum (fun k ↦ η_a * d k) (η_a * m₂)) :
    HasSum (fun k ↦ (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k))
      (lamS ^ 2 * η * m₁ + lamA ^ 2 * η_a * m₂ +
        lamS * lamA * η_a * m₁ + lamS * lamA * η * m₂) := by
  have hv : HasSum v m₁ := by
    have h := hsgd.mul_left η⁻¹
    have heq : (fun k ↦ η⁻¹ * (η * v k)) = v := by
      ext k
      rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul]
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hη, one_mul] at h
    exact h
  have hd : HasSum d m₂ := by
    have h := hadam.mul_left η_a⁻¹
    have heq : (fun k ↦ η_a⁻¹ * (η_a * d k)) = d := by
      ext k
      rw [← mul_assoc, inv_mul_cancel₀ hη_a, one_mul]
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hη_a, one_mul] at h
    exact h
  have hcomb :=
    (((hv.mul_left (lamS ^ 2 * η)).add (hd.mul_left (lamA ^ 2 * η_a))).add
      (hv.mul_left (lamS * lamA * η_a))).add (hd.mul_left (lamS * lamA * η))
  have heq :
      (fun k ↦
        lamS ^ 2 * η * v k + lamA ^ 2 * η_a * d k +
          lamS * lamA * η_a * v k + lamS * lamA * η * d k) =
      (fun k ↦ (lamS * η + lamA * η_a) * (lamS * v k + lamA * d k)) := by
    ext k
    ring
  rwa [heq] at hcomb

/-- Vector-space MAS series convergence: in any normed `ℝ`-vector space `E` (including
`EuclideanSpace ℝ (Fin n)`), if `∑_{k=0}^p η • v_k → η • m₁` and `∑_{k=0}^p η_a • d_k → η_a • m₂`
with `η, η_a ≠ 0`, then `∑_{k=0}^p (lamS η + lamA η_a) • (lamS • v_k + lamA • d_k)` converges to
`(lamS² η) • m₁ + (lamA² η_a) • m₂ + (lamS lamA η_a) • m₁ + (lamS lamA η) • m₂`. -/
theorem mas_convergence_vec_tendsto {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {v d : ℕ → E} {η η_a lamS lamA : ℝ} {m₁ m₂ : E}
    (hη : η ≠ 0) (hη_a : η_a ≠ 0)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η • v k) atTop (nhds (η • m₁)))
    (hadam : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η_a • d k) atTop (nhds (η_a • m₂))) :
    Tendsto
      (fun p ↦ ∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) • (lamS • v k + lamA • d k))
      atTop
      (nhds
        ((lamS ^ 2 * η) • m₁ + (lamA ^ 2 * η_a) • m₂ +
          (lamS * lamA * η_a) • m₁ + (lamS * lamA * η) • m₂)) := by
  have hv_sum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), v k) atTop (nhds m₁) := by
    have h := hsgd.const_smul η⁻¹
    rw [smul_smul, inv_mul_cancel₀ hη, one_smul] at h
    have heq : (fun p ↦ η⁻¹ • ∑ k ∈ Finset.range (p + 1), η • v k) =
        fun p ↦ ∑ k ∈ Finset.range (p + 1), v k := by
      ext p
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
    rwa [heq] at h
  have hd_sum : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), d k) atTop (nhds m₂) := by
    have h := hadam.const_smul η_a⁻¹
    rw [smul_smul, inv_mul_cancel₀ hη_a, one_smul] at h
    have heq : (fun p ↦ η_a⁻¹ • ∑ k ∈ Finset.range (p + 1), η_a • d k) =
        fun p ↦ ∑ k ∈ Finset.range (p + 1), d k := by
      ext p
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, inv_mul_cancel₀ hη_a, one_smul]
    rwa [heq] at h
  have hcomb :
      Tendsto
        (fun p ↦
          (lamS ^ 2 * η) • (∑ k ∈ Finset.range (p + 1), v k) +
            (lamA ^ 2 * η_a) • (∑ k ∈ Finset.range (p + 1), d k) +
            (lamS * lamA * η_a) • (∑ k ∈ Finset.range (p + 1), v k) +
            (lamS * lamA * η) • (∑ k ∈ Finset.range (p + 1), d k))
        atTop
        (nhds
          ((lamS ^ 2 * η) • m₁ + (lamA ^ 2 * η_a) • m₂ +
            (lamS * lamA * η_a) • m₁ + (lamS * lamA * η) • m₂)) :=
    (((hv_sum.const_smul (lamS ^ 2 * η)).add (hd_sum.const_smul (lamA ^ 2 * η_a))).add
      (hv_sum.const_smul (lamS * lamA * η_a))).add (hd_sum.const_smul (lamS * lamA * η))
  have heq :
      (fun p ↦
        (lamS ^ 2 * η) • (∑ k ∈ Finset.range (p + 1), v k) +
          (lamA ^ 2 * η_a) • (∑ k ∈ Finset.range (p + 1), d k) +
          (lamS * lamA * η_a) • (∑ k ∈ Finset.range (p + 1), v k) +
          (lamS * lamA * η) • (∑ k ∈ Finset.range (p + 1), d k)) =
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1), (lamS * η + lamA * η_a) • (lamS • v k + lamA • d k)) := by
    ext p
    exact (masPartialSum_vec_eq v d η η_a lamS lamA p).symm
  rwa [heq] at hcomb

/-- Parameter-trajectory convergence for MAS: along a `masRollout` trajectory with admissible
hyperparameters, if the cumulative SGD and ADAM step sums converge in coordinate `i` to `η * m₁`
and `η_a * m₂`, then the MAS parameter sequence `w_p(i)` converges to
`w₀(i) - (lamS² η m₁ + lamA² η_a m₂ + lamS lamA η_a m₁ + lamS lamA η m₂)`. -/
theorem masRollout_weights_tendsto {ι : Type*} (cfg : MasHyperparameters)
    (hcfg : cfg.IsAdmissible) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (w₀ : ι → ℝ) (i : ι)
    {m₁ m₂ : ℝ}
    (hsgd :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            cfg.lr *
              sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights (grad s.step s.weights) i)
        atTop (nhds (cfg.lr * m₁)))
    (hadam :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            paperAdamLearningRate cfg.toAdam *
              paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) i)
        atTop (nhds (paperAdamLearningRate cfg.toAdam * m₂))) :
    Tendsto (fun p ↦ (masRollout cfg grad p (MasIterate.init w₀)).weights i) atTop
      (nhds
        (w₀ i -
          (cfg.sgdWeight ^ 2 * cfg.lr * m₁ +
            cfg.adamWeight ^ 2 * paperAdamLearningRate cfg.toAdam * m₂ +
            cfg.sgdWeight * cfg.adamWeight * paperAdamLearningRate cfg.toAdam * m₁ +
            cfg.sgdWeight * cfg.adamWeight * cfg.lr * m₂))) := by
  have hη : cfg.lr ≠ 0 := ne_of_gt hcfg.1.1
  have h1 : 1 - cfg.beta1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcfg.2.2.2.2.1)
  have hη_a : paperAdamLearningRate cfg.toAdam ≠ 0 := by
    rw [paperAdamLearningRate_def]
    exact div_ne_zero hη h1
  have hsum :=
    mas_convergence_tendsto (lamS := cfg.sgdWeight) (lamA := cfg.adamWeight) hη hη_a hsgd hadam
  have hshift :
      Tendsto
        (fun p ↦
          w₀ i -
            ∑ k ∈ Finset.range (p + 1),
              let s := masRollout cfg grad k (MasIterate.init w₀)
              masStepIncrement cfg s (grad s.step s.weights) i)
        atTop
        (nhds
          (w₀ i -
            (cfg.sgdWeight ^ 2 * cfg.lr * m₁ +
              cfg.adamWeight ^ 2 * paperAdamLearningRate cfg.toAdam * m₂ +
              cfg.sgdWeight * cfg.adamWeight * paperAdamLearningRate cfg.toAdam * m₁ +
              cfg.sgdWeight * cfg.adamWeight * cfg.lr * m₂))) := by
    have heq :
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            (cfg.sgdWeight * cfg.lr + cfg.adamWeight * paperAdamLearningRate cfg.toAdam) *
              (cfg.sgdWeight *
                  (let s := masRollout cfg grad k (MasIterate.init w₀)
                   sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights
                     (grad s.step s.weights) i) +
                cfg.adamWeight *
                  (let s := masRollout cfg grad k (MasIterate.init w₀)
                   paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) i))) =
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            masStepIncrement cfg s (grad s.step s.weights) i) := rfl
    rw [heq] at hsum
    exact tendsto_const_nhds.sub hsum
  have hweights :
      (fun p ↦ (masRollout cfg grad (p + 1) (MasIterate.init w₀)).weights i) =
      (fun p ↦
        w₀ i -
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            masStepIncrement cfg s (grad s.step s.weights) i) := by
    ext p
    have h := masRollout_weights_sub_init cfg grad w₀ (p + 1) i
    linarith
  rw [← hweights] at hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Schedule-independent MAS series convergence (`Theorem 4.2`): for any time-varying learning
rate schedule `η : ℕ → ℝ` and `η_a k = η k / (1 - β₁)` with `β₁ ≠ 1`, if `∑_{k=0}^p η_k · v_k → L_s`
and `∑_{k=0}^p η_{a,k} · d_k → L_a` as `p → ∞`, then the MAS partial sums converge to
`(lamS² + lamS · lamA / (1 - β₁)) · L_s + (lamA² + lamS · lamA · (1 - β₁)) · L_a`. -/
theorem mas_convergence_schedule {v d η : ℕ → ℝ} {β₁ lamS lamA L_s L_a : ℝ}
    (hβ₁ : β₁ ≠ 1)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η k * v k) atTop (nhds L_s))
    (hadam :
      Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), (η k / (1 - β₁)) * d k) atTop (nhds L_a)) :
    Tendsto
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1),
          (lamS * η k + lamA * (η k / (1 - β₁))) * (lamS * v k + lamA * d k))
      atTop
      (nhds
        ((lamS ^ 2 + lamS * lamA / (1 - β₁)) * L_s +
          (lamA ^ 2 + lamS * lamA * (1 - β₁)) * L_a)) := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ₁)
  have hcomb :=
    (hsgd.const_mul (lamS ^ 2 + lamS * lamA / (1 - β₁))).add
      (hadam.const_mul (lamA ^ 2 + lamS * lamA * (1 - β₁)))
  have heq :
      (fun p ↦
        (lamS ^ 2 + lamS * lamA / (1 - β₁)) * (∑ k ∈ Finset.range (p + 1), η k * v k) +
          (lamA ^ 2 + lamS * lamA * (1 - β₁)) *
            (∑ k ∈ Finset.range (p + 1), (η k / (1 - β₁)) * d k)) =
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1),
          (lamS * η k + lamA * (η k / (1 - β₁))) * (lamS * v k + lamA * d k)) := by
    ext p
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [h1]
    ring
  rwa [heq] at hcomb

/-- Coupled-learning-rate MAS series convergence (`Theorem 4.2` under Eq. (17)): when
`η_a = η / (1 - β₁)` with `β₁ ≠ 1`, Theorem 4.2 holds unconditionally for every `η : ℝ` (without
requiring `η ≠ 0`). -/
theorem mas_convergence_coupled_lr {v d : ℕ → ℝ} {η β₁ lamS lamA m₁ m₂ : ℝ}
    (hβ₁ : β₁ ≠ 1)
    (hsgd : Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), η * v k) atTop (nhds (η * m₁)))
    (hadam :
      Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), (η / (1 - β₁)) * d k)
        atTop (nhds ((η / (1 - β₁)) * m₂))) :
    Tendsto
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1),
          (lamS * η + lamA * (η / (1 - β₁))) * (lamS * v k + lamA * d k))
      atTop
      (nhds
        (lamS ^ 2 * η * m₁ + lamA ^ 2 * (η / (1 - β₁)) * m₂ +
          lamS * lamA * (η / (1 - β₁)) * m₁ + lamS * lamA * η * m₂)) := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ₁)
  have h := mas_convergence_schedule (η := fun _ ↦ η) (lamS := lamS) (lamA := lamA) hβ₁ hsgd hadam
  have hlim :
      (lamS ^ 2 + lamS * lamA / (1 - β₁)) * (η * m₁) +
        (lamA ^ 2 + lamS * lamA * (1 - β₁)) * ((η / (1 - β₁)) * m₂) =
      lamS ^ 2 * η * m₁ + lamA ^ 2 * (η / (1 - β₁)) * m₂ +
        lamS * lamA * (η / (1 - β₁)) * m₁ + lamS * lamA * η * m₂ := by
    field_simp [h1]
    ring
  rwa [hlim] at h

/-- Concrete joint hypothesis non-vacuity witness for `masRollout_cauchy_necessary_condition` and
`masRollout_weights_tendsto`: exhibits an admissible `MasHyperparameters` with `λ_s = λ_a = 1 / 2`
(`λ_s + λ_a = 1`), initial parameter vector `w₀`, and batch gradient sequence `grad` along which
both cumulative SGD and ADAM step series converge to nonzero limits (`m₁ = 1 ≠ 0`,
`m₂ = 1 / 2 ≠ 0`) and `masRollout` converges to `5 / 4 ≠ w₀ 0`. -/
theorem exists_masRollout_convergence_witness :
    ∃ (cfg : MasHyperparameters) (grad : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (w₀ : Fin 1 → ℝ)
      (m₁ m₂ : ℝ),
      cfg.IsAdmissible ∧
      cfg.sgdWeight + cfg.adamWeight = 1 ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            cfg.lr *
              sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights (grad s.step s.weights) 0)
        atTop (nhds (cfg.lr * m₁)) ∧
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            paperAdamLearningRate cfg.toAdam *
              paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) 0)
        atTop (nhds (paperAdamLearningRate cfg.toAdam * m₂)) ∧
      Tendsto (fun p ↦ (masRollout cfg grad p (MasIterate.init w₀)).weights 0)
        atTop (nhds (5 / 4)) := by
  let cfg : MasHyperparameters :=
    { lr := 1, weightDecay := 0, momentum := 0, dampening := 0, nesterov := false
      beta1 := 0, beta2 := 0, eps := 1, amsgrad := false
      sgdWeight := 1 / 2, adamWeight := 1 / 2 }
  let grad : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun k _ ↦ if k = 0 then (fun _ ↦ 1) else 0
  let w₀ : Fin 1 → ℝ := fun _ ↦ 2
  have hcfg : cfg.IsAdmissible := by
    rw [MasHyperparameters.isAdmissible_iff, SgdHyperparameters.isAdmissible_iff,
      PaperAdamHyperparameters.isAdmissible_iff]
    dsimp [cfg]
    norm_num
  have hsgd_sum :
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1),
          let s := masRollout cfg grad k (MasIterate.init w₀)
          cfg.lr *
            sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights (grad s.step s.weights) 0) =
      fun _ ↦ cfg.lr * 1 := by
    ext p
    induction p with
    | zero =>
      simp [cfg, grad, sgdDirection_def, weightDecayGrad_def]
    | succ p ih =>
      rw [Finset.sum_range_succ, ih]
      simp [cfg, grad, sgdDirection_def, weightDecayGrad_def]
  have hadam_sum :
      (fun p ↦
        ∑ k ∈ Finset.range (p + 1),
          let s := masRollout cfg grad k (MasIterate.init w₀)
          paperAdamLearningRate cfg.toAdam *
            paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) 0) =
      fun _ ↦ paperAdamLearningRate cfg.toAdam * (1 / 2) := by
    ext p
    induction p with
    | zero =>
      simp [cfg, grad, paperAdamLearningRate_def, paperAdamDirection_def,
        paperAdamFirstMomentNext_def, paperAdamMaxSecondMomentNext_def,
        paperAdamSecondMomentNext_def, weightDecayGrad_def]
      norm_num
    | succ p ih =>
      rw [Finset.sum_range_succ, ih]
      simp [cfg, grad, paperAdamLearningRate_def, paperAdamDirection_def,
        paperAdamFirstMomentNext_def, weightDecayGrad_def]
  have hsgd :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            cfg.lr *
              sgdDirection cfg.toSgd s.step s.sgdVelocity s.weights (grad s.step s.weights) 0)
        atTop (nhds (cfg.lr * 1)) := by
    rw [hsgd_sum]
    exact tendsto_const_nhds
  have hadam :
      Tendsto
        (fun p ↦
          ∑ k ∈ Finset.range (p + 1),
            let s := masRollout cfg grad k (MasIterate.init w₀)
            paperAdamLearningRate cfg.toAdam *
              paperAdamDirection cfg.toAdam s.toAdam (grad s.step s.weights) 0)
        atTop (nhds (paperAdamLearningRate cfg.toAdam * (1 / 2))) := by
    rw [hadam_sum]
    exact tendsto_const_nhds
  have hw := masRollout_weights_tendsto cfg hcfg grad w₀ 0 hsgd hadam
  have hval :
      w₀ 0 -
        (cfg.sgdWeight ^ 2 * cfg.lr * 1 +
          cfg.adamWeight ^ 2 * paperAdamLearningRate cfg.toAdam * (1 / 2) +
          cfg.sgdWeight * cfg.adamWeight * paperAdamLearningRate cfg.toAdam * 1 +
          cfg.sgdWeight * cfg.adamWeight * cfg.lr * (1 / 2)) = 5 / 4 := by
    rw [paperAdamLearningRate_def]
    dsimp [cfg, w₀]
    norm_num
  rw [hval] at hw
  exact ⟨cfg, grad, w₀, 1, 1 / 2, hcfg, by dsimp [cfg]; norm_num, one_ne_zero, by norm_num,
    hsgd, hadam, hw⟩

end Papers.arxiv_2011_08042
