module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2012_14175.Continuability
public import Papers.arxiv_2012_14175.HadamardProduct
public import Papers.arxiv_2012_14175.MainTheorem
public import Papers.arxiv_2012_14175.VectorFieldFlow
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Definition 2.2 Discrepancies

This module formalizes counterexamples demonstrating the two literal discrepancies in
Definition 2.2 (`main.tex:1400-1426`) relative to Lemma 2.3 (`main.tex:1428-1496`),
Corollary 3.2 (`main.tex:1576-1623`), and the cutoff vector-field construction of Section 3.2
(`main.tex:1724-1785`) in *Hadamard Product and Resurgence Theory* (`arXiv:2012.14175v1`):

1. **Global Lipschitz vs. local Lipschitz**: for the infinite closed discrete singular set
   `A = {3 ^ k | k ∈ ℕ}`, `B = {1}`, the affine path `γ(t) = 1 / 2 + t / 4`, and the paper's
   own cutoff coefficient field `c = adaptedCoeffField (1 / 8) (A \ {0}) γ`, the vector field
   `X(t, ζ) = c(t, ζ) * γ'(t)` satisfies all hypotheses of Corollary 3.2, yet its time-1 flow
   slice `Ψ 1` maps `3 ^ k ↦ 3 ^ k` and `3 ^ k + 1 / 8 ↦ (3 ^ k + 1 / 8) * (3 / 2)` for every
   `k ≥ 1`, so `Ψ 1` fails global Lipschitz continuity (`corcXPsit_counterexample_witness`,
   `corcXPsit_literal_defdeformidga_false`).
2. **Missing continuity in `t` / joint continuity on `I × ℂ`**: for `A = B = {1}`,
   `f(ξ) = g(ξ) = (1 - ξ)⁻¹`, constant path `γ(t) = 1 / 2`, `ρ = 3 / 4`, and the family
   `Ψ t = id` (`t = 0`), `Ψ t = conj` (`t ≠ 0`), every `Ψ t` is globally `1`-Lipschitz and
   satisfies all literal requirements of Definition 2.2, yet the deformed contour integral at
   `t = 1, ξ = 1 / 2` evaluates to `-2` whereas analytic continuation of `f ⊙ g` along `γ`
   equals `2` (`contfodotg_counterexample_witness`, `contfodotg_literal_defdeformidga_false`,
   `contfodotg_singleValued_literal_defdeformidga_false`).

## Main declarations

* `Papers.«arxiv-2012.14175».corcXPsit_counterexample_witness`: explicit witness showing that
  the flow produced by Section 3.2 satisfies all hypotheses of Corollary 3.2 but is not globally
  Lipschitz at `t = 1`.
* `Papers.«arxiv-2012.14175».corcXPsit_literal_defdeformidga_false`: quantified refutation that
  the hypotheses of Corollary 3.2 yield globally Lipschitz homeomorphisms.
* `Papers.«arxiv-2012.14175».contfodotg_counterexample_witness`: explicit witness satisfying all
  standing hypotheses of Lemma 2.3 and all literal requirements of Definition 2.2 (with global
  `1`-Lipschitzness), where the deformed contour integral at `t = 1, ξ = 1 / 2` evaluates to
  `-2 ≠ 2`.
* `Papers.«arxiv-2012.14175».contfodotg_literal_defdeformidga_false`,
  `Papers.«arxiv-2012.14175».contfodotg_singleValued_literal_defdeformidga_false`: quantified
  refutations of Lemma 2.3 without continuity in `t`.
-/

public section

open Complex Filter MeasureTheory Metric PowerSeries Set Topology unitInterval
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2012_14175

section GlobalVsLocalLipschitz

private lemma isClosed_discrete_pow3Range :
    IsClosed (Set.range (fun k : ℕ ↦ (3 : ℂ) ^ k)) ∧
      DiscreteTopology (Set.range (fun k : ℕ ↦ (3 : ℂ) ^ k)) := by
  rw [isClosed_and_discreteTopology_iff_finite_inter_closedBall]
  intro R _
  let F : Finset ℕ := Finset.range (Nat.ceil R + 1)
  have hsub : Set.range (fun k : ℕ ↦ (3 : ℂ) ^ k) ∩ closedBall (0 : ℂ) R ⊆
      (fun k : ℕ ↦ (3 : ℂ) ^ k) '' (F : Set ℕ) := by
    rintro z ⟨⟨k, rfl⟩, hz⟩
    have hpow : (3 : ℝ) ^ k ≤ R := by
      simpa [Complex.norm_natCast] using mem_closedBall_zero_iff.mp hz
    have hlt : k < Nat.ceil R + 1 := by
      have hk_lt : (k : ℝ) < (3 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_pow_self (n := k) (by norm_num : 1 < 3)
      have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have hk_ceil : (k : ℝ) < ((Nat.ceil R + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp hk_ceil
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
  exact (F.finite_toSet.image _).subset hsub

private lemma pow3_mem_sdiff_ge_one {α : ℂ}
    (hα : α ∈ Set.range (fun k : ℕ ↦ (3 : ℂ) ^ k) \ {0}) : (1 : ℝ) ≤ ‖α‖ := by
  rcases hα.1 with ⟨k, rfl⟩
  simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k))

private lemma affinePath_hasDerivAt (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℂ) + (1 / 4 : ℂ) * (r : ℂ)) (1 / 4 : ℂ) t :=
  (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (1 / 4 : ℂ)).const_add
    (1 / 2 : ℂ)).congr_deriv (by simp)

private lemma phiK_dist_ge {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (1 / 8 : ℝ) ≤
      Metric.infDist ((((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ) * (1 + (τ : ℂ) / 2))
        (Set.range (fun m : ℕ ↦ (3 : ℂ) ^ m) \ {0}) := by
  let A : Set ℂ := Set.range (fun m : ℕ ↦ (3 : ℂ) ^ m)
  have hA' : (A \ {0}).Nonempty := ⟨1, ⟨0, by simp⟩, one_ne_zero⟩
  refine (Metric.le_infDist hA').mpr fun α hα ↦ ?_
  rcases hα.1 with ⟨m, rfl⟩
  let x : ℝ := ((3 : ℝ) ^ k + 1 / 8) * (1 + τ / 2)
  have hx_eq : ((((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ) * (1 + (τ : ℂ) / 2)) = (x : ℂ) := by
    simp only [x]; push_cast; ring
  have hpow_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ k := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk
    simpa using h
  have hx_lo : (3 : ℝ) ^ k + 1 / 8 ≤ x := by
    have h1 : 1 ≤ 1 + τ / 2 := by linarith [hτ.1]
    have hpos : 0 ≤ (3 : ℝ) ^ k + 1 / 8 := by positivity
    simpa [x] using mul_le_mul_of_nonneg_left h1 hpos
  have hx_hi : x ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ k + 3 / 16 := by
    have h1 : 1 + τ / 2 ≤ 3 / 2 := by linarith [hτ.2]
    have hpos : 0 ≤ (3 : ℝ) ^ k + 1 / 8 := by positivity
    calc x ≤ ((3 : ℝ) ^ k + 1 / 8) * (3 / 2) := mul_le_mul_of_nonneg_left h1 hpos
      _ = (3 / 2 : ℝ) * (3 : ℝ) ^ k + 3 / 16 := by ring
  have hdist_eq : dist (x : ℂ) ((3 : ℂ) ^ m) = |x - (3 : ℝ) ^ m| := by
    rw [dist_eq_norm, show ((3 : ℂ) ^ m) = (((3 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hx_eq, hdist_eq]
  rcases le_or_gt m k with hmk | hkm
  · have h3m : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hmk
    exact (by linarith : (1 / 8 : ℝ) ≤ x - (3 : ℝ) ^ m).trans (le_abs_self _)
  · have h3m : 3 * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_of_lt hkm)
      simpa [pow_succ'] using h
    have hdiff : (1 / 8 : ℝ) ≤ (3 : ℝ) ^ m - x := by linarith
    rw [abs_sub_comm]
    exact hdiff.trans (le_abs_self _)

/-- **Explicit witness for the Global-vs-Local Lipschitz discrepancy (Definition 2.2,
Corollary 3.2)**: for `A = {3 ^ k | k ∈ ℕ}`, `B = {1}`, the affine path
`γ(t) = 1 / 2 + t / 4`, and the Section 3.2 field `c = adaptedCoeffField (1 / 8) (A \ {0}) γ`,
every hypothesis of Corollary 3.2 holds, yet the time-1 flow slice `Ψ 1` fails global Lipschitz
continuity. -/
theorem corcXPsit_counterexample_witness :
    let A : Set ℂ := Set.range (fun k : ℕ ↦ (3 : ℂ) ^ k)
    let B : Set ℂ := {(1 : ℂ)}
    let γ : ℝ → ℂ := fun t : ℝ ↦ (1 / 2 : ℂ) + (1 / 4 : ℂ) * (t : ℂ)
    let c : I × ℂ → ℂ := adaptedCoeffField (1 / 8) (A \ {0}) γ
    let Ψ : I → ℂ ≃ₜ ℂ :=
      fun t ↦ localLipFlowHomeomorph (fun p ↦ c p * deriv γ (p.1 : ℝ)) 0 t
    IsClosed A ∧ DiscreteTopology A ∧ (A \ {0}).Nonempty ∧
      (∃ α ∈ A \ {0}, ‖α‖ = 1) ∧ (∀ α ∈ A \ {0}, (1 : ℝ) ≤ ‖α‖) ∧
    IsClosed B ∧ DiscreteTopology B ∧ (B \ {0}).Nonempty ∧
      (∃ β ∈ B \ {0}, ‖β‖ = 1) ∧ (∀ β ∈ B \ {0}, (1 : ℝ) ≤ ‖β‖) ∧
    ContDiff ℝ 1 γ ∧ LipschitzWith 0 (deriv γ) ∧
      (∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) ∧
      0 < ‖γ 0‖ ∧ ‖γ 0‖ < 1 * 1 ∧
    LocallyLipschitz c ∧ (∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ 4 * ‖ζ‖) ∧
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0) ∧
      (∀ β ∈ B \ {0}, ∀ t : I, c (t, γ (t : ℝ) / β) = 1 / β) ∧
    (∀ k : ℕ, Ψ 1 ((3 : ℂ) ^ k) = (3 : ℂ) ^ k) ∧
      (∀ k : ℕ, 1 ≤ k →
        Ψ 1 ((3 : ℂ) ^ k + 1 / 8) = (((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ) * (3 / 2)) ∧
      (∀ k : ℕ, 1 ≤ k →
        dist (Ψ 1 ((3 : ℂ) ^ k + 1 / 8)) (Ψ 1 ((3 : ℂ) ^ k)) =
          (1 / 2 : ℝ) * (3 : ℝ) ^ k + 3 / 16 ∧
        dist ((3 : ℂ) ^ k + 1 / 8) ((3 : ℂ) ^ k) = (1 / 8 : ℝ)) ∧
      ¬ ∃ L₁ : ℝ≥0, LipschitzWith L₁ (Ψ 1) := by
  intro A B γ c Ψ
  obtain ⟨hAc, hAd⟩ := isClosed_discrete_pow3Range
  have hA' : (A \ {0}).Nonempty := ⟨1, ⟨0, by simp⟩, one_ne_zero⟩
  have hA1 : ∃ α ∈ A \ {0}, ‖α‖ = 1 := ⟨1, ⟨⟨0, by simp⟩, one_ne_zero⟩, by simp⟩
  have hA_min : ∀ α ∈ A \ {0}, (1 : ℝ) ≤ ‖α‖ := fun α hα ↦ pow3_mem_sdiff_ge_one hα
  have hBc : IsClosed B := isClosed_singleton
  have hBd : DiscreteTopology B := inferInstance
  have hB' : (B \ {0}).Nonempty := ⟨1, mem_singleton 1, one_ne_zero⟩
  have hB1 : ∃ β ∈ B \ {0}, ‖β‖ = 1 := ⟨1, ⟨mem_singleton 1, one_ne_zero⟩, by simp⟩
  have hB_min : ∀ β ∈ B \ {0}, (1 : ℝ) ≤ ‖β‖ := fun β hβ ↦ by
    rw [mem_singleton_iff.mp hβ.1]; simp
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hγ_deriv : deriv γ = fun _ : ℝ ↦ (1 / 4 : ℂ) :=
    funext fun t ↦ (affinePath_hasDerivAt t).deriv
  have hγ_lip : LipschitzWith 0 (deriv γ) := by
    rw [hγ_deriv]
    exact LipschitzWith.const _
  have hγ_norm : ∀ t : I, (1 / 2 : ℝ) ≤ ‖γ (t : ℝ)‖ ∧ ‖γ (t : ℝ)‖ ≤ 3 / 4 := fun t ↦ by
    have heq : γ (t : ℝ) = ((1 / 2 + (t : ℝ) / 4 : ℝ) : ℂ) := by
      simp only [γ]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.1])]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hγ_avoid : ∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B := by
    intro t ht
    have hnorm := hγ_norm t
    rcases ht with h0 | ⟨α, ⟨k, rfl⟩, β, hβ, heq⟩
    · rw [mem_singleton_iff.mp h0, norm_zero] at hnorm; linarith
    · dsimp only at heq
      rw [mem_singleton_iff.mp hβ, mul_one] at heq
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
      have h3k : ‖(3 : ℂ) ^ k‖ = (3 : ℝ) ^ k := by simp
      linarith [hnorm.2, congrArg norm heq]
  have hγ0_norm : ‖γ 0‖ = 1 / 2 := by simp [γ]
  have hγ_lo : ∀ t : I, (1 / 2 : ℝ) ≤ ‖γ (t : ℝ)‖ := fun t ↦ (hγ_norm t).1
  have hγ_ne : ∀ t : I, γ (t : ℝ) ≠ 0 := fun t ↦ norm_pos_iff.mp (by linarith [hγ_lo t])
  have hc_lip : LocallyLipschitz c :=
    locallyLipschitz_adaptedCoeffField (by norm_num) (A \ {0}) hγ_cd (by norm_num) hγ_lo
  have hc_bd : ∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ 4 * ‖ζ‖ := fun t ζ ↦ by
    have h := norm_adaptedCoeffField_le (1 / 8) (A \ {0}) (by norm_num) hγ_lo t ζ
    have h2 : (1 / (1 / 2 : ℝ)) * ‖ζ‖ ≤ 4 * ‖ζ‖ := by
      have : 0 ≤ ‖ζ‖ := norm_nonneg _
      linarith
    exact h.trans h2
  have hc_fix : ∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0 := fun α hα t ↦
    adaptedCoeffField_fix_A (1 / 8) A γ hα t
  have hdist_B : ∀ t : I, ∀ β ∈ B \ {0},
      (1 / 8 : ℝ) ≤ Metric.infDist (γ (t : ℝ) / β) (A \ {0}) := fun t β hβ ↦ by
    rw [mem_singleton_iff.mp hβ.1, div_one]
    refine (Metric.le_infDist hA').mpr fun α hα ↦ ?_
    have h1 : (1 : ℝ) ≤ ‖α‖ := hA_min α hα
    have h2 : ‖α‖ - ‖γ (t : ℝ)‖ ≤ ‖α - γ (t : ℝ)‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm, dist_comm] at h2
    linarith [(hγ_norm t).2]
  have hc_map : ∀ β ∈ B \ {0}, ∀ t : I, c (t, γ (t : ℝ) / β) = 1 / β := fun β hβ t ↦
    adaptedCoeffField_map_B (by norm_num) hγ_ne hdist_B hβ t
  obtain ⟨hX_lip, ⟨K', _, hX_bd⟩, _, _, _, hΨ_fix, _⟩ :=
    flow_of_localLip_c_adapted hγ_cd hγ_lip hc_lip (by norm_num : (0 : ℝ) < 4) hc_bd hc_fix hc_map
  have hΨ_pow : ∀ k : ℕ, Ψ 1 ((3 : ℂ) ^ k) = (3 : ℂ) ^ k := fun k ↦
    hΨ_fix ((3 : ℂ) ^ k) (Or.inr ⟨⟨k, rfl⟩, pow_ne_zero k (by norm_num)⟩) 1
  have hΨ_off : ∀ k : ℕ, 1 ≤ k →
      Ψ 1 ((3 : ℂ) ^ k + 1 / 8) = (((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ) * (3 / 2) := by
    intro k hk
    let z_k : ℂ := (((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ)
    let φ : ℝ → ℂ := fun t : ℝ ↦ z_k * (1 + (t : ℂ) / 2)
    have hφ0 : φ ((0 : I) : ℝ) = (3 : ℂ) ^ k + 1 / 8 := by simp [φ, z_k]
    have hφ1 : φ ((1 : I) : ℝ) = z_k * (3 / 2) := by dsimp only [φ]; norm_num
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      dsimp only [φ]
      fun_prop
    have hφ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt φ (c (projIcc 0 1 zero_le_one τ, φ τ) *
          deriv γ ((projIcc 0 1 zero_le_one τ : I) : ℝ)) τ := by
      intro τ hτ
      have hproj : ((projIcc 0 1 zero_le_one τ : I) : ℝ) = τ := by
        simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ)]
      have hinf : (1 / 8 : ℝ) ≤ Metric.infDist (φ τ) (A \ {0}) :=
        phiK_dist_ge hk (Ioo_subset_Icc_self hτ)
      have heta : cutoffEta (1 / 8) (A \ {0}) (φ τ) = 1 :=
        cutoffEta_eq_one_of_le_infDist (by norm_num) hinf
      have hγ_tau : γ τ = (1 / 2 : ℂ) * (1 + (τ : ℂ) / 2) := by
        simp only [γ]; ring
      have h1t_ne : (1 + (τ : ℂ) / 2) ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [add_re, one_re, div_ofNat_re, ofReal_re, zero_re] at hre
        linarith [hτ.1]
      have hc_val : c (projIcc 0 1 zero_le_one τ, φ τ) *
          deriv γ ((projIcc 0 1 zero_le_one τ : I) : ℝ) = z_k * (1 / 2) := by
        dsimp only [c]
        rw [adaptedCoeffField_apply, heta, Complex.ofReal_one, one_mul, hproj, hγ_deriv,
          hγ_tau, show φ τ = z_k * (1 + (τ : ℂ) / 2) from rfl,
          mul_div_mul_right z_k (1 / 2 : ℂ) h1t_ne]
        ring
      rw [hc_val]
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + (r : ℂ) / 2) (1 / 2 : ℂ) τ :=
        (((Complex.ofRealCLM.hasDerivAt (x := τ)).div_const 2).const_add
          (1 : ℂ)).congr_deriv (by simp)
      simpa [φ] using hd1.const_mul z_k
    have heq := eq_localLipFlow_of_hasDerivAt hX_lip hφ_cont hφ0 hφ_deriv 1
    have happ : Ψ 1 ((3 : ℂ) ^ k + 1 / 8) =
        localLipFlow (fun p ↦ c p * deriv γ (p.1 : ℝ)) 0 1 ((3 : ℂ) ^ k + 1 / 8) :=
      localLipFlowHomeomorph_apply hX_lip hX_bd 0 1 ((3 : ℂ) ^ k + 1 / 8)
    rw [happ, ← heq, hφ1]
  have hdist_calc : ∀ k : ℕ, 1 ≤ k →
      dist (Ψ 1 ((3 : ℂ) ^ k + 1 / 8)) (Ψ 1 ((3 : ℂ) ^ k)) =
        (1 / 2 : ℝ) * (3 : ℝ) ^ k + 3 / 16 ∧
      dist ((3 : ℂ) ^ k + 1 / 8) ((3 : ℂ) ^ k) = (1 / 8 : ℝ) := fun k hk ↦ by
    rw [hΨ_pow k, hΨ_off k hk]
    constructor
    · have hsub : (((3 : ℝ) ^ k + 1 / 8 : ℝ) : ℂ) * (3 / 2) - (3 : ℂ) ^ k =
          (((1 / 2 : ℝ) * (3 : ℝ) ^ k + 3 / 16 : ℝ) : ℂ) := by push_cast; ring
      rw [dist_eq_norm, hsub, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · rw [dist_eq_norm, add_sub_cancel_left,
        show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
  have hnot_lip : ¬ ∃ L₁ : ℝ≥0, LipschitzWith L₁ (Ψ 1) := by
    rintro ⟨L₁, hL₁⟩
    let k : ℕ := Nat.ceil (L₁ : ℝ) + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hbd := hL₁.dist_le_mul ((3 : ℂ) ^ k + 1 / 8) ((3 : ℂ) ^ k)
    rw [(hdist_calc k hk1).1, (hdist_calc k hk1).2] at hbd
    have hL_lt_k : (L₁ : ℝ) < (k : ℝ) := by
      have hceil : (L₁ : ℝ) ≤ (Nat.ceil (L₁ : ℝ) : ℝ) := Nat.le_ceil _
      dsimp only [k]; push_cast; linarith
    have hk_lt_pow : (k : ℝ) < (3 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_pow_self (n := k) (by norm_num : 1 < 3)
    linarith
  exact ⟨hAc, hAd, hA', hA1, hA_min, hBc, hBd, hB', hB1, hB_min, hγ_cd, hγ_lip, hγ_avoid,
    by rw [hγ0_norm]; norm_num, by rw [hγ0_norm]; norm_num, hc_lip, hc_bd, hc_fix, hc_map,
    hΨ_pow, hΨ_off, hdist_calc, hnot_lip⟩

/-- **Refutation of literal Corollary 3.2 + Definition 2.2**:
the locally Lipschitz hypotheses of Corollary 3.2 do NOT imply that the flow
slices `localLipFlowHomeomorph (fun p ↦ c p * deriv γ p.1) 0 t` are globally Lipschitz. -/
theorem corcXPsit_literal_defdeformidga_false :
    ¬ ∀ (A B : Set ℂ) (a b : ℝ) (γ : ℝ → ℂ) (L_γ : ℝ≥0) (c : I × ℂ → ℂ) (K : ℝ),
      IsClosed A → DiscreteTopology A → (A \ {0}).Nonempty →
      IsClosed B → DiscreteTopology B → (B \ {0}).Nonempty →
      0 < a → (∃ α ∈ A \ {0}, ‖α‖ = a) → (∀ α ∈ A \ {0}, a ≤ ‖α‖) →
      0 < b → (∃ β ∈ B \ {0}, ‖β‖ = b) → (∀ β ∈ B \ {0}, b ≤ ‖β‖) →
      ContDiff ℝ 1 γ → LipschitzWith L_γ (deriv γ) →
      (∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) →
      0 < ‖γ 0‖ → ‖γ 0‖ < a * b →
      LocallyLipschitz c → 0 < K →
      (∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ K * ‖ζ‖) →
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0) →
      (∀ β ∈ B \ {0}, ∀ t : I, c (t, γ (t : ℝ) / β) = 1 / β) →
      ∀ t : I, ∃ L_t : ℝ≥0,
        LipschitzWith L_t (localLipFlowHomeomorph (fun p ↦ c p * deriv γ (p.1 : ℝ)) 0 t) := by
  intro h
  obtain ⟨hAc, hAd, hA', hA1, hA_min, hBc, hBd, hB', hB1, hB_min, hγ_cd, hγ_lip, hγ_avoid,
    hγ0_pos, hγ0_lt, hc_lip, hc_bd, hc_fix, hc_map, _, _, _, hnot_lip⟩ :=
    corcXPsit_counterexample_witness
  exact hnot_lip (h _ _ 1 1 _ 0 _ 4 hAc hAd hA' hBc hBd hB' one_pos hA1 hA_min one_pos hB1
    hB_min hγ_cd hγ_lip hγ_avoid hγ0_pos hγ0_lt hc_lip (by norm_num) hc_bd hc_fix hc_map 1)

end GlobalVsLocalLipschitz

section MissingContinuityInTime

private lemma geomOne_evalAt_eq_inv {z : ℂ} (hz : ‖z‖ < 1) :
    (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)).evalAt z = (1 - z)⁻¹ := by
  let f : PowerSeries ℂ := PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)
  have hrad : f.radius = 1 := by
    simpa [f] using PowerSeries.radius_mk_pow (1 : ℂ)
  have hz_disc : z ∈ openDiscOfConvergence f := by
    rw [mem_openDiscOfConvergence, hrad, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, coe_nnNorm]
    exact hz
  have hsum1 : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have hsum2 : HasSum (fun n : ℕ ↦ z ^ n) (f.evalAt z) := by
    simpa [f] using hasSum_evalAt_of_mem_openDisc hz_disc
  exact hsum2.unique hsum1

private lemma deformedConjIntegral_eq_neg_two :
    let Ψ : I → ℂ ≃ₜ ℂ :=
      fun t ↦ if (t : ℝ) = 0 then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    ((2 * π * Complex.I : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..1,
        let ζ := Ψ 1 ((3 / 4 : ℂ) * Complex.exp (2 * π * Complex.I * s))
        (1 - ζ)⁻¹ * (1 - (1 / 2 : ℂ) / ζ)⁻¹ * ζ⁻¹ *
          deriv (fun u : ℝ ↦ Ψ 1 ((3 / 4 : ℂ) * Complex.exp (2 * π * Complex.I * u))) s) =
      -2 := by
  intro Ψ
  let ζ₀ : ℝ → ℂ := fun u ↦ (3 / 4 : ℂ) * Complex.exp (2 * π * Complex.I * u)
  have hΨ1 : ∀ z : ℂ, Ψ 1 z = starRingEnd ℂ z := fun z ↦ by
    simp [Ψ, one_ne_zero]
  have hΨ1_ζ : ∀ u : ℝ, Ψ 1 (ζ₀ u) = ζ₀ (-u) := fun u ↦ by
    rw [hΨ1]
    dsimp only [ζ₀]
    rw [map_mul, ← Complex.exp_conj]
    congr 1
    · simp [map_ofNat]
    · congr 1
      simp [map_mul, Complex.conj_ofReal, map_ofNat]
  have hζ_per : ∀ s : ℝ, ζ₀ (-s) = ζ₀ (1 - s) := fun s ↦ by
    dsimp only [ζ₀]
    congr 1
    rw [show (2 * π * Complex.I * ((1 - s : ℝ) : ℂ)) =
        2 * π * Complex.I + 2 * π * Complex.I * ((-s : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ Ψ 1 (ζ₀ u)) s = -(ζ₀ (-s) * (2 * π * Complex.I)) := by
    intro s
    have hfun : (fun u : ℝ ↦ Ψ 1 (ζ₀ u)) = fun u : ℝ ↦ ζ₀ (-u) := funext hΨ1_ζ
    rw [hfun]
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * π * Complex.I * ((-u : ℝ) : ℂ))
        (-(2 * π * Complex.I)) s := by
      have hneg := Complex.ofRealCLM.hasDerivAt (x := s) |>.neg
      simpa [Complex.ofRealCLM_apply] using hneg.const_mul (2 * π * Complex.I)
    have hexp := (Complex.hasDerivAt_exp _).comp s hlin
    simpa [ζ₀, mul_assoc] using (hexp.const_mul (3 / 4 : ℂ)).deriv
  have hζ_ne : ∀ u : ℝ, ζ₀ u ≠ 0 := fun u ↦
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let g : ℝ → ℂ := fun u ↦ (1 - ζ₀ u)⁻¹ * (1 - (1 / 2 : ℂ) / ζ₀ u)⁻¹
  have hcongr : EqOn
      (fun s : ℝ ↦
        let ζ := Ψ 1 (ζ₀ s)
        (1 - ζ)⁻¹ * (1 - (1 / 2 : ℂ) / ζ)⁻¹ * ζ⁻¹ * deriv (fun u : ℝ ↦ Ψ 1 (ζ₀ u)) s)
      (fun s : ℝ ↦ -(2 * π * Complex.I) * g (1 - s)) (uIcc (0 : ℝ) 1) := fun s _ ↦ by
    dsimp only [g]
    rw [hΨ1_ζ s, hderiv s, hζ_per s]
    have hne := hζ_ne (1 - s)
    field_simp [hne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left g (1 : ℝ)]
  simp only [sub_self, sub_zero]
  let f₀ : PowerSeries ℂ := PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)
  have hnorm_ζ : ∀ u : ℝ, ‖ζ₀ u‖ = 3 / 4 := fun u ↦ by
    have hexp : ‖Complex.exp (2 * π * Complex.I * u)‖ = 1 := by
      rw [show (2 * π * Complex.I * (u : ℂ)) = ((2 * π * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [ζ₀, hexp]
  have hg_eval : ∀ u : ℝ, g u = f₀.evalAt (ζ₀ u) * f₀.evalAt ((1 / 2 : ℂ) / ζ₀ u) := fun u ↦ by
    have h1 : ‖ζ₀ u‖ < 1 := by rw [hnorm_ζ u]; norm_num
    have h2 : ‖(1 / 2 : ℂ) / ζ₀ u‖ < 1 := by
      rw [norm_div, hnorm_ζ u]
      norm_num
    rw [geomOne_evalAt_eq_inv h1, geomOne_evalAt_eq_inv h2]
  have hrad : f₀.radius = 1 := by simpa [f₀] using PowerSeries.radius_mk_pow (1 : ℂ)
  have hρf : (Real.toNNReal (3 / 4 : ℝ) : ℝ≥0∞) < f₀.radius := by
    rw [hrad, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one,
      Real.coe_toNNReal (3 / 4) (by norm_num)]
    norm_num
  have hξg : (‖(1 / 2 : ℂ)‖₊ : ℝ≥0∞) < (Real.toNNReal (3 / 4 : ℝ) : ℝ≥0∞) * f₀.radius := by
    rw [hrad, mul_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      Real.coe_toNNReal (3 / 4) (by norm_num)]
    norm_num
  have hint_eq : ∫ u in (0 : ℝ)..1, g u = (hadamardMul f₀ f₀).evalAt (1 / 2 : ℂ) := by
    have hev : (fun u : ℝ ↦ g u) = fun u : ℝ ↦
        f₀.evalAt ((3 / 4 : ℝ) * Complex.exp (2 * π * Complex.I * u)) *
          f₀.evalAt ((1 / 2 : ℂ) / ((3 / 4 : ℝ) * Complex.exp (2 * π * Complex.I * u))) := by
      ext u
      simpa [ζ₀] using hg_eval u
    rw [hev, ← hadamardMul_eq_intervalIntegral (by norm_num : (0 : ℝ) < 3 / 4) hρf hξg]
  have hff : hadamardMul f₀ f₀ = f₀ := by
    ext n
    simp [f₀]
  have hhalf : (hadamardMul f₀ f₀).evalAt (1 / 2 : ℂ) = 2 := by
    rw [hff, geomOne_evalAt_eq_inv (by norm_num)]
    norm_num
  rw [hint_eq, hhalf]
  field_simp [hpi]

private lemma const_half_continuation_eval {h : I → ℂ → ℂ}
    (hh : TauCeti.IsAnalyticContinuationAlong h (fun _ : I ↦ (1 / 2 : ℂ)) univ)
    (hh0 : h 0 =ᶠ[𝓝 (1 / 2 : ℂ)]
      ((hadamardMul (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ))
        (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ))).evalAt : ℂ → ℂ)) :
    h 1 (1 / 2 : ℂ) = 2 := by
  let f₀ : PowerSeries ℂ := PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)
  have hff : hadamardMul f₀ f₀ = f₀ := by
    ext n
    simp [f₀]
  have hrad : f₀.radius = 1 := by simpa [f₀] using PowerSeries.radius_mk_pow (1 : ℂ)
  have hhalf_disc : (1 / 2 : ℂ) ∈ openDiscOfConvergence (hadamardMul f₀ f₀) := by
    rw [hff, mem_openDiscOfConvergence, hrad, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one,
      coe_nnNorm]
    norm_num
  have hana : AnalyticAt ℂ ((hadamardMul f₀ f₀).evalAt : ℂ → ℂ) (1 / 2 : ℂ) :=
    analyticOnNhd_evalAt_openDiscOfConvergence (hadamardMul f₀ f₀) (1 / 2 : ℂ) hhalf_disc
  have hconst : TauCeti.IsAnalyticContinuationAlong
      (fun _ : I ↦ ((hadamardMul f₀ f₀).evalAt : ℂ → ℂ))
      (fun _ : I ↦ (1 / 2 : ℂ)) univ :=
    TauCeti.IsAnalyticContinuationAlong.const continuousOn_const fun _ _ ↦ hana
  have heq := hh.eq_of_eventuallyEq hconst isPreconnected_univ (mem_univ 0) (mem_univ 1) hh0
  rw [heq, hff, geomOne_evalAt_eq_inv (by norm_num)]
  norm_num

/-- **Explicit witness for the missing continuity discrepancy (Definition 2.2, Lemma 2.3)**: for
`A = B = {1}`, `f(ξ) = g(ξ) = (1 - ξ)⁻¹`, constant path `γ(t) = 1 / 2`, `ρ = 3 / 4`, and
`Ψ t = if (t : ℝ) = 0 then id else conj`, every literal requirement of Definition 2.2 (even global
`1`-Lipschitzness) and every standing hypothesis of Lemma 2.3 hold, yet the deformed contour
integral at `t = 1, ξ = 1 / 2` evaluates to `-2` whereas any analytic continuation of `f ⊙ g`
along `γ` takes value `2`. -/
theorem contfodotg_counterexample_witness :
    let A : Set ℂ := {(1 : ℂ)}
    let B : Set ℂ := {(1 : ℂ)}
    let f : PowerSeries ℂ := PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)
    let g : PowerSeries ℂ := PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)
    let γ : I → ℂ := fun _ : I ↦ (1 / 2 : ℂ)
    let ρ : ℝ := 3 / 4
    let Ψ : I → ℂ ≃ₜ ℂ :=
      fun t ↦ if (t : ℝ) = 0 then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    IsClosed A ∧ DiscreteTopology A ∧ (A \ {0}).Nonempty ∧
      (∃ α ∈ A \ {0}, ‖α‖ = 1) ∧ (∀ α ∈ A \ {0}, (1 : ℝ) ≤ ‖α‖) ∧
    IsClosed B ∧ DiscreteTopology B ∧ (B \ {0}).Nonempty ∧
      (∃ β ∈ B \ {0}, ‖β‖ = 1) ∧ (∀ β ∈ B \ {0}, (1 : ℝ) ≤ ‖β‖) ∧
    IsOmContinuable A f ∧ IsOmContinuable B g ∧
      Continuous γ ∧ (∀ t : I, γ t ∉ {(0 : ℂ)} ∪ A * B) ∧
      0 < ‖γ 0‖ ∧ ‖γ 0‖ < 1 * 1 ∧ ‖γ 0‖ / 1 < ρ ∧ ρ < 1 ∧
    (∀ t : I, LipschitzWith 1 (Ψ t)) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α) ∧
      (∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β) ∧
    (((2 * π * Complex.I : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..1,
        let ζ := Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
        (1 - ζ)⁻¹ * (1 - (1 / 2 : ℂ) / ζ)⁻¹ * ζ⁻¹ *
          deriv (fun u : ℝ ↦ Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s) = -2) ∧
    (hadamardMul f g).evalAt (1 / 2 : ℂ) = 2 ∧
    (∀ h : I → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong h γ univ →
      h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt → h 1 (1 / 2 : ℂ) = 2) ∧
    ¬ ∃ h : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong h γ univ ∧
      h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt ∧
      ∀ᶠ ξ in 𝓝 (γ 1), h 1 ξ =
        (2 * π * Complex.I : ℂ)⁻¹ *
          ∫ s in (0 : ℝ)..1,
            let ζ := Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
            (1 - ζ)⁻¹ * (1 - ξ / ζ)⁻¹ * ζ⁻¹ *
              deriv (fun u : ℝ ↦ Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s := by
  intro A B f g γ ρ Ψ
  have hAc : IsClosed A := isClosed_singleton
  have hAd : DiscreteTopology A := inferInstance
  have hA' : (A \ {0}).Nonempty := ⟨1, mem_singleton 1, one_ne_zero⟩
  have hA1 : ∃ α ∈ A \ {0}, ‖α‖ = 1 := ⟨1, ⟨mem_singleton 1, one_ne_zero⟩, by simp⟩
  have hA_min : ∀ α ∈ A \ {0}, (1 : ℝ) ≤ ‖α‖ := fun α hα ↦ by
    rw [mem_singleton_iff.mp hα.1]; simp
  have hf_eq : f = PowerSeries.mk fun n : ℕ ↦ (1 : ℂ)⁻¹ ^ n := by
    ext n; simp [f]
  have hf : IsOmContinuable A f := hf_eq ▸ isOmContinuable_geomSeries one_ne_zero
  have hγc : Continuous γ := continuous_const
  have hγ_avoid : ∀ t : I, γ t ∉ {(0 : ℂ)} ∪ A * B := by
    intro t ht
    rcases ht with h0 | ⟨α, hα, β, hβ, heq⟩
    · norm_num [γ] at h0
    · rw [mem_singleton_iff.mp hα, mem_singleton_iff.mp hβ] at heq
      norm_num [γ] at heq
  have hΨ_lip : ∀ t : I, LipschitzWith 1 (Ψ t) := fun t ↦ by
    by_cases ht : (t : ℝ) = 0
    · rw [show Ψ t = Homeomorph.refl ℂ from ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact LipschitzWith.id
    · rw [show Ψ t = Complex.conjCLE.toHomeomorph from ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      exact Complex.isometry_conj.lipschitzWith
  have hΨ0 : Ψ 0 = Homeomorph.refl ℂ := by simp [Ψ]
  have hΨ_fix : ∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α := fun α hα t ↦ by
    have hα01 : α = 0 ∨ α = 1 := by
      rcases hα with rfl | hα'
      · exact Or.inl rfl
      · exact Or.inr (mem_singleton_iff.mp hα'.1)
    dsimp only [Ψ]
    split_ifs <;> rcases hα01 with rfl | rfl <;> simp
  have hΨ_map : ∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β := fun β hβ t ↦ by
    rw [mem_singleton_iff.mp hβ.1]
    dsimp only [Ψ, γ]
    split_ifs <;> simp [map_ofNat]
  have hint : ((2 * π * Complex.I : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..1,
        let ζ := Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
        (1 - ζ)⁻¹ * (1 - (1 / 2 : ℂ) / ζ)⁻¹ * ζ⁻¹ *
          deriv (fun u : ℝ ↦ Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s) = -2 := by
    simpa [ρ, Ψ] using deformedConjIntegral_eq_neg_two
  have hfg_half : (hadamardMul f g).evalAt (1 / 2 : ℂ) = 2 := by
    have hff : hadamardMul f g = f := by ext n; simp [f, g]
    rw [hff, geomOne_evalAt_eq_inv (by norm_num)]
    norm_num
  have hcont_val : ∀ h : I → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong h γ univ →
      h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt → h 1 (1 / 2 : ℂ) = 2 := fun h hh hh0 ↦
    const_half_continuation_eval hh hh0
  have hnot_ex : ¬ ∃ h : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong h γ univ ∧
      h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt ∧
      ∀ᶠ ξ in 𝓝 (γ 1), h 1 ξ =
        (2 * π * Complex.I : ℂ)⁻¹ *
          ∫ s in (0 : ℝ)..1,
            let ζ := Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
            (1 - ζ)⁻¹ * (1 - ξ / ζ)⁻¹ * ζ⁻¹ *
              deriv (fun u : ℝ ↦ Ψ 1 ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s := by
    rintro ⟨h, hh, hh0, hh1⟩
    have h_at : h 1 (1 / 2 : ℂ) = -2 := (hh1.self_of_nhds).trans hint
    have h_two : h 1 (1 / 2 : ℂ) = 2 := hcont_val h hh hh0
    norm_num [h_at] at h_two
  exact ⟨hAc, hAd, hA', hA1, hA_min, hAc, hAd, hA', hA1, hA_min, hf, hf, hγc, hγ_avoid,
    by simp [γ], by simp [γ]; norm_num, by simp [γ, ρ]; norm_num, by simp [ρ]; norm_num,
    hΨ_lip, hΨ0, hΨ_fix, hΨ_map, hint, hfg_half, hcont_val, hnot_ex⟩

/-- **Refutation of Lemma 2.3 under literal Definition 2.2**:
without continuity in `t` / joint continuity on `I × ℂ`, the deformed-contour continuation
theorem `hadamardMul_deformed_contour_continuation` fails even for globally `1`-Lipschitz
homeomorphisms `Ψ t`. -/
theorem contfodotg_literal_defdeformidga_false :
    ¬ ∀ (A B : Set ℂ) (f g : PowerSeries ℂ) (γ : I → ℂ) (a b ρ : ℝ) (Ψ : I → ℂ ≃ₜ ℂ),
      IsClosed A → DiscreteTopology A → (A \ {0}).Nonempty →
      IsClosed B → DiscreteTopology B → (B \ {0}).Nonempty →
      IsOmContinuable A f → IsOmContinuable B g →
      Continuous γ → (∀ t : I, γ t ∉ {(0 : ℂ)} ∪ A * B) →
      0 < a → 0 < b →
      (∃ α ∈ A \ {0}, ‖α‖ = a) → (∀ α ∈ A \ {0}, a ≤ ‖α‖) →
      (∃ β ∈ B \ {0}, ‖β‖ = b) → (∀ β ∈ B \ {0}, b ≤ ‖β‖) →
      0 < ‖γ 0‖ → ‖γ 0‖ < a * b →
      ‖γ 0‖ / b < ρ → ρ < a →
      (∀ t : I, ∃ L_t : ℝ≥0, LipschitzWith L_t (Ψ t)) →
      Ψ 0 = Homeomorph.refl ℂ →
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α) →
      (∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β) →
      ∃ h : I → ℂ → ℂ,
        TauCeti.IsAnalyticContinuationAlong h γ univ ∧
        h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt ∧
        ∀ t : I, ∃ (F G : I → ℂ → ℂ) (rF rG : ℝ),
          0 < rF ∧ 0 < rG ∧
          (∀ s : I, AnalyticOnNhd ℂ (F s)
            (ball (Ψ t (ρ * Complex.exp (2 * π * Complex.I * s))) rF)) ∧
          (∀ s : I, AnalyticOnNhd ℂ (G s)
            (ball (γ t / Ψ t (ρ * Complex.exp (2 * π * Complex.I * s))) rG)) ∧
          (∀ s : I, ∃ F_path : I → ℂ → ℂ,
            TauCeti.IsAnalyticContinuationAlong F_path
              (fun τ : I ↦ Ψ τ (ρ * Complex.exp (2 * π * Complex.I * s))) univ ∧
            F_path 0 =ᶠ[𝓝 (ρ * Complex.exp (2 * π * Complex.I * s))] f.evalAt ∧
            F s =ᶠ[𝓝 (Ψ t (ρ * Complex.exp (2 * π * Complex.I * s)))] F_path t) ∧
          (∀ s : I, ∃ G_path : I → ℂ → ℂ,
            TauCeti.IsAnalyticContinuationAlong G_path
              (fun τ : I ↦ γ τ / Ψ τ (ρ * Complex.exp (2 * π * Complex.I * s))) univ ∧
            G_path 0 =ᶠ[𝓝 (γ 0 / (ρ * Complex.exp (2 * π * Complex.I * s)))] g.evalAt ∧
            G s =ᶠ[𝓝 (γ t / Ψ t (ρ * Complex.exp (2 * π * Complex.I * s)))] G_path t) ∧
          ∀ᶠ ξ in 𝓝 (γ t), h t ξ =
            (2 * π * Complex.I : ℂ)⁻¹ *
              ∫ s in (0 : ℝ)..1,
                let ζ := Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
                F (projIcc (0 : ℝ) 1 zero_le_one s) ζ *
                  G (projIcc (0 : ℝ) 1 zero_le_one s) (ξ / ζ) * ζ⁻¹ *
                  deriv (fun u : ℝ ↦ Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s := by
  intro h
  obtain ⟨hAc, hAd, hA', hA1, hA_min, hBc, hBd, hB', hB1, hB_min, hf, hg, hγc, hγ_avoid,
    hγ0_pos, hγ0_lt, hρ_lo, hρ_hi, hΨ_lip, hΨ0, hΨ_fix, hΨ_map, _, _, _, _⟩ :=
    contfodotg_counterexample_witness
  obtain ⟨_, _, _, h1⟩ := h _ _ _ _ _ 1 1 (3 / 4) _ hAc hAd hA' hBc hBd hB' hf hg hγc
    hγ_avoid one_pos one_pos hA1 hA_min hB1 hB_min hγ0_pos hγ0_lt hρ_lo hρ_hi
    (fun t ↦ ⟨1, hΨ_lip t⟩) hΨ0 hΨ_fix hΨ_map
  obtain ⟨F, G, rF, rG, _, _, _, _, hF_path, _, _⟩ := h1 1
  let s₀ : I := ⟨1 / 4, by norm_num, by norm_num⟩
  obtain ⟨F_path, hFp, _, _⟩ := hF_path s₀
  have hcont : Continuous (fun τ : I ↦
      (if (τ : ℝ) = 0 then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph)
        (((3 / 4 : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (s₀ : ℝ)))) :=
    continuousOn_univ.mp hFp.continuousOn
  have hexp : Complex.exp (2 * π * Complex.I * ((s₀ : ℝ) : ℂ)) = Complex.I := by
    have harg : (2 * π * Complex.I * ((s₀ : ℝ) : ℂ)) = ((Real.pi : ℂ) / 2) * Complex.I := by
      simp [s₀]; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have htend := Metric.tendsto_nhds.mp (hcont.continuousAt (x := (0 : I))) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp htend
  let τ_val : ℝ := min (1 / 2) (δ / 2)
  have hτ_pos : 0 < τ_val := lt_min (by norm_num) (half_pos hδ_pos)
  have hτ_le : τ_val ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let τ : I := ⟨τ_val, hτ_pos.le, hτ_le⟩
  have hτ_ball : τ ∈ ball (0 : I) δ := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_pos hτ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hdist_lt : dist
      ((if (τ : ℝ) = 0 then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph)
        (((3 / 4 : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (s₀ : ℝ))))
      ((if ((0 : I) : ℝ) = 0 then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph)
        (((3 / 4 : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (s₀ : ℝ)))) < 1 / 2 :=
    hball hτ_ball
  have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
  have hdist_lt' :
      dist (Complex.conjCLE.toHomeomorph (((3 / 4 : ℝ) : ℂ) * Complex.I))
        (Homeomorph.refl ℂ (((3 / 4 : ℝ) : ℂ) * Complex.I)) < 1 / 2 := by
    simpa only [hτ_ne, ↓reduceIte, hexp, Set.Icc.coe_zero] using hdist_lt
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, Complex.conjCLE_apply, Homeomorph.refl_apply,
    id_eq, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, dist_eq_norm,
    neg_sub_left] at hdist_lt'
  have hnorm_eq :
      ‖-((((3 / 4 : ℝ) : ℂ) * Complex.I) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖ = 3 / 2 := by
    rw [norm_neg, show ((3 / 4 : ℝ) : ℂ) * Complex.I + ((3 / 4 : ℝ) : ℂ) * Complex.I =
        ((3 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  linarith

/-- **Single-valued holomorphic branch refutation of Lemma 2.3**: even when
`f` and `g` extend to global single-valued holomorphic functions `F` on `Aᶜ` and `G` on `Bᶜ`
(bypassing path continuation of the integrands), literal Definition 2.2 without
continuity in `t` yields `-2 ≠ 2` for the deformed contour integral. -/
theorem contfodotg_singleValued_literal_defdeformidga_false :
    ¬ ∀ (A B : Set ℂ) (f g : PowerSeries ℂ) (F G : ℂ → ℂ) (γ : I → ℂ) (a b ρ : ℝ)
      (Ψ : I → ℂ ≃ₜ ℂ),
      IsClosed A → DiscreteTopology A → (A \ {0}).Nonempty →
      IsClosed B → DiscreteTopology B → (B \ {0}).Nonempty →
      IsOmContinuable A f → IsOmContinuable B g →
      DifferentiableOn ℂ F Aᶜ → F =ᶠ[𝓝 0] f.evalAt →
      DifferentiableOn ℂ G Bᶜ → G =ᶠ[𝓝 0] g.evalAt →
      Continuous γ → (∀ t : I, γ t ∉ {(0 : ℂ)} ∪ A * B) →
      0 < a → 0 < b →
      (∃ α ∈ A \ {0}, ‖α‖ = a) → (∀ α ∈ A \ {0}, a ≤ ‖α‖) →
      (∃ β ∈ B \ {0}, ‖β‖ = b) → (∀ β ∈ B \ {0}, b ≤ ‖β‖) →
      0 < ‖γ 0‖ → ‖γ 0‖ < a * b →
      ‖γ 0‖ / b < ρ → ρ < a →
      (∀ t : I, ∃ L_t : ℝ≥0, LipschitzWith L_t (Ψ t)) →
      Ψ 0 = Homeomorph.refl ℂ →
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α) →
      (∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β) →
      ∃ h : I → ℂ → ℂ,
        TauCeti.IsAnalyticContinuationAlong h γ univ ∧
        h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt ∧
        ∀ t : I, ∀ᶠ ξ in 𝓝 (γ t), h t ξ =
          (2 * π * Complex.I : ℂ)⁻¹ *
            ∫ s in (0 : ℝ)..1,
              let ζ := Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
              F ζ * G (ξ / ζ) * ζ⁻¹ *
                deriv (fun u : ℝ ↦ Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s := by
  intro h
  obtain ⟨hAc, hAd, hA', hA1, hA_min, hBc, hBd, hB', hB1, hB_min, hf, hg, hγc, hγ_avoid,
    hγ0_pos, hγ0_lt, hρ_lo, hρ_hi, hΨ_lip, hΨ0, hΨ_fix, hΨ_map, _, _, _, hnot_ex⟩ :=
    contfodotg_counterexample_witness
  let invOne : ℂ → ℂ := fun z ↦ (1 - z)⁻¹
  have hdiff : DifferentiableOn ℂ invOne ({(1 : ℂ)}ᶜ) := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hz))
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv
      hne).differentiableWithinAt
  have hev : invOne =ᶠ[𝓝 (0 : ℂ)] (PowerSeries.mk fun _ : ℕ ↦ (1 : ℂ)).evalAt := by
    refine eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) fun z hz ↦ ?_
    exact (geomOne_evalAt_eq_inv (by simpa using mem_ball_zero_iff.mp hz)).symm
  obtain ⟨h_, hh, hh0, hh_eq⟩ := h _ _ _ _ invOne invOne _ 1 1 (3 / 4) _ hAc hAd hA' hBc hBd
    hB' hf hg hdiff hev hdiff hev hγc hγ_avoid one_pos one_pos hA1 hA_min hB1 hB_min hγ0_pos
    hγ0_lt hρ_lo hρ_hi (fun t ↦ ⟨1, hΨ_lip t⟩) hΨ0 hΨ_fix hΨ_map
  exact hnot_ex ⟨h_, hh, hh0, hh_eq 1⟩

end MissingContinuityInTime

end Papers.arxiv_2012_14175
