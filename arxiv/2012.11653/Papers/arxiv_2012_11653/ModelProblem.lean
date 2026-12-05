module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Spectrum
public import Papers.arxiv_2012_11653.OptimalityConditions
public import Papers.arxiv_2012_11653.TrustRegionConvergence

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional

/-!
# Computational Details, Min/Max-Theta Bounds, and Elliptic Robin PDE Model Problem
Sections 4.1–4.2 (`\label{sec:computational_details}`, lines
1269–1342 of `paper_2.tex`, `arXiv:2012.11653v1`), plus an
end-to-end TR-RB witness on `B(0, 1) ⊂ ℝ²` in `W^{1,2}(B(0, 1))`, under standard Lean axioms.
## Main declarations
- **Section 4.1**: `energyInner`, `energyNorm`, `energyInner_cauchy_schwarz`,
  `energyInner_norm_equiv`, `minThetaBound`, `minTheta_energy_coercive`, `minTheta_norm_coercive`,
  `maxThetaBound`, `maxTheta_energy_continuity`, `maxTheta_bilin_energy_bound`,
  `maxTheta_linear_energy_bound`, `norm_paramSeparableBilin_le`, `norm_paramSeparableLinear_le`,
  `norm_coordDeriv_paramSeparableBilin_le`, `norm_coordDeriv_paramSeparableLinear_le`.
- **Section 4.2 & Witness**: `weightedRobinFirstEig_pos_of_pos`,
  `isCoercive_weightedRobinFormL_of_pos`, `robinDiffusionBilin`, `isCoercive_robinDiffusionBilin`,
  `robinSourceLinear`, `modelTheta`, `modelLinearJ`, `modelBilinK`, `modelQuadCost_eq_misfit`,
  `one_le_modelQuadCost`, `one_le_modelReducedCost`, `modelTheta_printed_counterexample`,
  `unitDisk_robinPDE_optimization_witness`.
- **Source correspondence**: `paper_2.tex:1269–1342` (`arXiv:2012.11653v1`). **Source
  discrepancies**:
  `paper_2.tex:1294` multiplies the Tikhonov term of `Θ(μ)` by `σ_d` and omits `+ 1` relative
  to `1289, 1298` (Assumption IV); `modelTheta` matches `1289`
  (`modelTheta_printed_counterexample`). -/

public section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open PaperLib.Analysis.Sobolev
open scoped BigOperators ContDiff Gradient InnerProductSpace Real
namespace Papers.arxiv_2012_11653
/-! ### Section 4.1: Energy Inner Product, Min-Theta Coercivity, and Max-Theta Continuity -/
section ComputationalDetails
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P Ξ : ℕ}
/-- Reference energy pairing `(u, v)_h := a_{μ̌}(u, v)` at `μCheck` (`paper_2.tex:1271`). -/
def energyInner (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) (u v : V) : ℝ := a μCheck u v
/-- Definitional unfolding of `energyInner`. -/
theorem energyInner_def (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) : energyInner a μCheck = fun u v ↦ a μCheck u v := by rfl
/-- Pointwise evaluation of `energyInner`. -/
@[simp, grind =] theorem energyInner_apply (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) (u v : V) :
    energyInner a μCheck u v = a μCheck u v := by rfl
/-- Energy norm `‖v‖_h := √(a_{μ̌}(v, v))` induced by `energyInner` at `μCheck`. -/
noncomputable def energyNorm (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) (v : V) : ℝ := Real.sqrt (a μCheck v v)
/-- Definitional unfolding of `energyNorm`. -/
theorem energyNorm_def (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) :
    energyNorm a μCheck = fun v ↦ Real.sqrt (a μCheck v v) := by rfl
/-- Pointwise evaluation of `energyNorm`. -/
@[simp, grind =] theorem energyNorm_apply (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) (v : V) :
    energyNorm a μCheck v = Real.sqrt (a μCheck v v) := by rfl
/-- Nonnegativity of `energyNorm`. -/
theorem energyNorm_nonneg (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μCheck : EuclideanSpace ℝ (Fin P)) (v : V) : 0 ≤ energyNorm a μCheck v := Real.sqrt_nonneg _
/-- Symmetry of `energyInner` when `a μCheck` is symmetric. -/
theorem energyInner_symm {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hS : ∀ u v : V, a μCheck u v = a μCheck v u) (u v : V) :
    energyInner a μCheck u v = energyInner a μCheck v u := hS u v
/-- Diagonal nonnegativity of `a μCheck` under coercivity. -/
theorem energyInner_self_nonneg {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hC : IsCoercive (a μCheck)) (v : V) :
    0 ≤ a μCheck v v := hC.apply_self_nonneg v
/-- Strict positive-definiteness of `a μCheck` on nonzero vectors under coercivity. -/
theorem energyInner_self_pos {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μCheck)) {v : V} (hv : v ≠ 0) :
    0 < a μCheck v v := by
  rcases hCoerc with ⟨c₀, hc₀, hb⟩; have h := norm_pos_iff.mpr hv
  exact (mul_pos (mul_pos hc₀ h) h).trans_le (hb v)
/-- Square of `energyNorm` recovers `a μCheck v v` under coercivity. -/
theorem energyNorm_sq {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μCheck)) (v : V) :
    energyNorm a μCheck v ^ 2 = a μCheck v v := Real.sq_sqrt (hCoerc.apply_self_nonneg v)
/-- `energyNorm` vanishes if and only if `v = 0` under coercivity of `a μCheck`. -/
theorem energyNorm_eq_zero_iff {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μCheck)) (v : V) :
    energyNorm a μCheck v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by_contra fun hv ↦ (Real.sqrt_pos.mpr (energyInner_self_pos hCoerc hv)).ne' h0,
    fun hv ↦ by simp [hv]⟩
/-- Cauchy–Schwarz inequality for any symmetric PSD bilinear form `B`. -/
theorem abs_bilin_le_sqrt_mul_sqrt {B : V →L[ℝ] V →L[ℝ] ℝ} (hSymm : ∀ u v : V, B u v = B v u)
    (hPsd : ∀ v : V, 0 ≤ B v v) (u v : V) : |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hQ : ∀ t : ℝ, 0 ≤ B u u + 2 * t * B u v + t ^ 2 * B v v := fun t ↦ by
    have h0 := hPsd (u + t • v)
    rwa [show B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hSymm v u]; ring] at h0
  by_cases hvv : B v v = 0
  · have huv0 : B u v = 0 := by_contra fun huv ↦ by
      have hq := hQ (-(B u u + 1) / (2 * B u v)); rw [hvv, mul_zero, add_zero] at hq
      rw [show 2 * (-(B u u + 1) / (2 * B u v)) * B u v = -(B u u + 1) by
        field_simp [mul_ne_zero two_ne_zero huv]] at hq; linarith
    simp [hvv, huv0]
  · have hp : 0 < B v v := lt_of_le_of_ne (hPsd v) (Ne.symm hvv)
    have hq := mul_le_mul_of_nonneg_right (hQ (-B u v / B v v)) hp.le; rw [zero_mul] at hq
    have hs : (B u u + 2 * (-B u v / B v v) * B u v + (-B u v / B v v) ^ 2 * B v v) * B v v =
        B u u * B v v - (B u v) ^ 2 := by field_simp [hp.ne']; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs, mul_pow, Real.sq_sqrt (hPsd u), Real.sq_sqrt (hPsd v)]; linarith
/-- Cauchy–Schwarz inequality for the reference energy pairing `a μCheck`. -/
theorem energyInner_cauchy_schwarz {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hSymm : ∀ u v : V, a μCheck u v = a μCheck v u)
    (hCoerc : IsCoercive (a μCheck)) (u v : V) :
    |a μCheck u v| ≤ Real.sqrt (a μCheck u u) * Real.sqrt (a μCheck v v) :=
  abs_bilin_le_sqrt_mul_sqrt hSymm hCoerc.apply_self_nonneg u v
/-- Norm equivalence between `‖v‖ ^ 2` and `a μCheck v v` for lower constant `c₀`. -/
theorem energyInner_norm_equiv {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} {c₀ : ℝ} (hLow : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a μCheck v v)
    (v : V) : c₀ * ‖v‖ ^ 2 ≤ a μCheck v v ∧ a μCheck v v ≤ ‖a μCheck‖ * ‖v‖ ^ 2 :=
  ⟨hLow v, (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
    ((a μCheck).le_opNorm₂ v v).trans_eq (by ring)⟩
/-- Existential norm equivalence extracted directly from `IsCoercive (a μCheck)`. -/
theorem exists_energyInner_norm_equiv {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μCheck)) : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a μCheck v v ∧ a μCheck v v ≤ ‖a μCheck‖ * ‖v‖ ^ 2 := by
  rcases hCoerc with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun v ↦ energyInner_norm_equiv (fun w ↦ by simpa [sq, mul_assoc] using hb w) v⟩
/-- Min-theta coercivity lower bound (`\cite[Proposition 2.35]{HAA2017}`, `paper_2.tex:1272`). -/
noncomputable def minThetaBound [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ θ i μ / θ i μCheck
/-- Definitional unfolding of `minThetaBound`. -/
theorem minThetaBound_def [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) : minThetaBound θ μCheck μ =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ θ i μ / θ i μCheck := by rfl
/-- Componentwise upper bound `minThetaBound θ μCheck μ ≤ θ i μ / θ i μCheck`. -/
theorem minThetaBound_le [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) (i : Fin Ξ) :
    minThetaBound θ μCheck μ ≤ θ i μ / θ i μCheck := Finset.inf'_le _ (Finset.mem_univ i)
/-- Greatest-lower-bound characterization of `minThetaBound`. -/
theorem le_minThetaBound_iff [Nonempty (Fin Ξ)] {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {μCheck μ : EuclideanSpace ℝ (Fin P)} {c : ℝ} :
    c ≤ minThetaBound θ μCheck μ ↔ ∀ i : Fin Ξ, c ≤ θ i μ / θ i μCheck := by
  simpa only [minThetaBound_def, Finset.mem_univ, forall_true_left] using
    (Finset.le_inf'_iff Finset.univ_nonempty (f := fun i ↦ θ i μ / θ i μCheck))
/-- Strict positivity of `minThetaBound` when all `θ i μCheck > 0` and `θ i μ > 0`. -/
theorem minThetaBound_pos [Nonempty (Fin Ξ)] {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {μCheck μ : EuclideanSpace ℝ (Fin P)} (hCheck : ∀ i : Fin Ξ, 0 < θ i μCheck)
    (hμ : ∀ i : Fin Ξ, 0 < θ i μ) : 0 < minThetaBound θ μCheck μ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ div_pos (hμ i) (hCheck i)
/-- Min-theta energy-norm coercivity lower bound (`paper_2.tex:1272`). -/
theorem minTheta_energy_coercive [Nonempty (Fin Ξ)]
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compA : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck μ : EuclideanSpace ℝ (Fin P)} (hSep : IsParamSeparableBilin a θ compA)
    (hPsd : ∀ (i : Fin Ξ) (v : V), 0 ≤ compA i v v) (hCheck : ∀ i : Fin Ξ, 0 < θ i μCheck)
    (v : V) : minThetaBound θ μCheck μ * a μCheck v v ≤ a μ v v := by
  have hEval : ∀ ν, a ν v v = ∑ i : Fin Ξ, θ i ν * compA i v v := fun ν ↦ by
    rw [isParamSeparableBilin_iff.mp hSep ν]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hEval μCheck, hEval μ, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (hCheck i)).mp (minThetaBound_le θ μCheck μ i)) (hPsd i v))
/-- Min-theta `V`-norm coercivity theorem with constant `minThetaBound θ μCheck μ * c_ref`. -/
theorem minTheta_norm_coercive [Nonempty (Fin Ξ)]
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compA : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck μ : EuclideanSpace ℝ (Fin P)} {c_ref : ℝ}
    (hSep : IsParamSeparableBilin a θ compA) (hPsd : ∀ (i : Fin Ξ) (v : V), 0 ≤ compA i v v)
    (hCheck : ∀ i : Fin Ξ, 0 < θ i μCheck) (hμ : ∀ i : Fin Ξ, 0 < θ i μ) (hc_ref : 0 < c_ref)
    (hRefCoerc : ∀ v : V, c_ref * ‖v‖ ^ 2 ≤ a μCheck v v) :
    0 < minThetaBound θ μCheck μ * c_ref ∧
      (∀ v : V, (minThetaBound θ μCheck μ * c_ref) * ‖v‖ * ‖v‖ ≤ a μ v v) ∧ IsCoercive (a μ) := by
  have hP := minThetaBound_pos hCheck hμ
  have hB : ∀ v : V, (minThetaBound θ μCheck μ * c_ref) * ‖v‖ * ‖v‖ ≤ a μ v v := fun v ↦
    (by ring : _ = minThetaBound θ μCheck μ * (c_ref * ‖v‖ ^ 2)).trans_le <|
      (mul_le_mul_of_nonneg_left (hRefCoerc v) hP.le).trans
        (minTheta_energy_coercive hSep hPsd hCheck v)
  exact ⟨mul_pos hP hc_ref, hB, ⟨_, mul_pos hP hc_ref, hB⟩⟩
/-- Max-theta continuity upper bound (`\cite{HAA2017}`, `paper_2.tex:1272–1273`). -/
noncomputable def maxThetaBound [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |θ i μ| / θ i μCheck
/-- Definitional unfolding of `maxThetaBound`. -/
theorem maxThetaBound_def [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) : maxThetaBound θ μCheck μ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |θ i μ| / θ i μCheck := by rfl
/-- Componentwise lower bound `|θ i μ| / θ i μCheck ≤ maxThetaBound θ μCheck μ`. -/
theorem le_maxThetaBound [Nonempty (Fin Ξ)] (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (μCheck μ : EuclideanSpace ℝ (Fin P)) (i : Fin Ξ) :
    |θ i μ| / θ i μCheck ≤ maxThetaBound θ μCheck μ :=
  Finset.le_sup' (fun j ↦ |θ j μ| / θ j μCheck) (Finset.mem_univ i)
/-- Nonnegativity of `maxThetaBound` when `θ i μCheck > 0` for all `i`. -/
theorem maxThetaBound_nonneg [Nonempty (Fin Ξ)] {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {μCheck : EuclideanSpace ℝ (Fin P)} (hCheck : ∀ i : Fin Ξ, 0 < θ i μCheck)
    (μ : EuclideanSpace ℝ (Fin P)) : 0 ≤ maxThetaBound θ μCheck μ := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin Ξ)›
  exact (div_nonneg (abs_nonneg _) (hCheck i₀).le).trans (le_maxThetaBound θ μCheck μ i₀)
private lemma sum_sqrt_mul_sqrt_le (f g : Fin Ξ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin Ξ, Real.sqrt (f i) * Real.sqrt (g i)) ≤
      Real.sqrt (∑ i : Fin Ξ, f i) * Real.sqrt (∑ i : Fin Ξ, g i) := by
  let x : EuclideanSpace ℝ (Fin Ξ) := WithLp.toLp 2 fun i ↦ Real.sqrt (f i)
  let y : EuclideanSpace ℝ (Fin Ξ) := WithLp.toLp 2 fun i ↦ Real.sqrt (g i)
  have hI : ⟪x, y⟫_ℝ = ∑ i : Fin Ξ, Real.sqrt (f i) * Real.sqrt (g i) :=
    (PiLp.inner_apply x y).trans <| Finset.sum_congr rfl fun _ _ ↦ by
      simp only [x, y, RCLike.inner_apply, conj_trivial]; ring
  have hN : ∀ z : Fin Ξ → ℝ, (∀ i, 0 ≤ z i) →
      ‖(WithLp.toLp 2 fun i ↦ Real.sqrt (z i) : EuclideanSpace ℝ (Fin Ξ))‖ =
        Real.sqrt (∑ i : Fin Ξ, z i) := fun z hz ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hz i))
  have hcs := real_inner_le_norm x y; rwa [hI, hN f hf, hN g hg] at hcs
/-- Max-theta energy-norm continuity upper bound (`\cite{HAA2017}`, `paper_2.tex:1272`). -/
theorem maxTheta_energy_continuity [Nonempty (Fin Ξ)]
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compA : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    {μCheck μ : EuclideanSpace ℝ (Fin P)} (hSep : IsParamSeparableBilin a θ compA)
    (hSymm : ∀ (i : Fin Ξ) (u v : V), compA i u v = compA i v u)
    (hPsd : ∀ (i : Fin Ξ) (v : V), 0 ≤ compA i v v) (hCheck : ∀ i : Fin Ξ, 0 < θ i μCheck)
    (u v : V) :
    |a μ u v| ≤ maxThetaBound θ μCheck μ * Real.sqrt (a μCheck u u) * Real.sqrt (a μCheck v v) := by
  have hEval : ∀ (ν : EuclideanSpace ℝ (Fin P)) (w₁ w₂ : V),
      a ν w₁ w₂ = ∑ i : Fin Ξ, θ i ν * compA i w₁ w₂ := fun ν w₁ w₂ ↦ by
    rw [isParamSeparableBilin_iff.mp hSep ν]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hStep1 : |a μ u v| ≤ ∑ i : Fin Ξ, |θ i μ| * |compA i u v| := by
    rw [hEval μ u v]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul])
  have hStep2 : (∑ i : Fin Ξ, |θ i μ| * |compA i u v|) ≤ maxThetaBound θ μCheck μ * ∑ i : Fin Ξ,
      Real.sqrt (θ i μCheck * compA i u u) * Real.sqrt (θ i μCheck * compA i v v) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; have hci := hCheck i
    have hSqrtEq : Real.sqrt (θ i μCheck * compA i u u) * Real.sqrt (θ i μCheck * compA i v v) =
        θ i μCheck * (Real.sqrt (compA i u u) * Real.sqrt (compA i v v)) := by
      rw [Real.sqrt_mul hci.le, Real.sqrt_mul hci.le, mul_mul_mul_comm, ← sq, Real.sq_sqrt hci.le]
    exact (mul_le_mul ((div_le_iff₀ hci).mp (le_maxThetaBound θ μCheck μ i))
      (abs_bilin_le_sqrt_mul_sqrt (hSymm i) (hPsd i) u v) (abs_nonneg _)
      (mul_nonneg (maxThetaBound_nonneg hCheck μ) hci.le)).trans_eq (by rw [hSqrtEq]; ring)
  have hStep3 := sum_sqrt_mul_sqrt_le (fun i ↦ θ i μCheck * compA i u u)
    (fun i ↦ θ i μCheck * compA i v v) (fun i ↦ mul_nonneg (hCheck i).le (hPsd i u))
    (fun i ↦ mul_nonneg (hCheck i).le (hPsd i v))
  rw [← hEval μCheck u u, ← hEval μCheck v v] at hStep3
  exact (hStep1.trans hStep2).trans <|
    (mul_le_mul_of_nonneg_left hStep3 (maxThetaBound_nonneg hCheck μ)).trans_eq (by ring)
/-- Max-theta energy-norm continuity bound for any parameter-separable bilinear form `b`. -/
theorem maxTheta_bilin_energy_bound {a b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compB : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    {M : Fin Ξ → ℝ} {μCheck μ : EuclideanSpace ℝ (Fin P)} (hSep : IsParamSeparableBilin b θ compB)
    (hComp : ∀ (i : Fin Ξ) (u v : V),
      |compB i u v| ≤ M i * Real.sqrt (a μCheck u u) * Real.sqrt (a μCheck v v)) (u v : V) :
    |b μ u v| ≤
      (∑ i : Fin Ξ, |θ i μ| * M i) * Real.sqrt (a μCheck u u) * Real.sqrt (a μCheck v v) := by
  have hEval : b μ u v = ∑ i : Fin Ξ, θ i μ * compB i u v := by
    rw [isParamSeparableBilin_iff.mp hSep μ]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hEval, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hComp i u v) (abs_nonneg _)).trans_eq (by ring)
/-- Max-theta energy-norm continuity bound for any parameter-separable linear functional `f`. -/
theorem maxTheta_linear_energy_bound {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compF : Fin Ξ → StrongDual ℝ V}
    {M : Fin Ξ → ℝ} {μCheck μ : EuclideanSpace ℝ (Fin P)} (hSep : IsParamSeparableLinear f θ compF)
    (hComp : ∀ (i : Fin Ξ) (v : V), |compF i v| ≤ M i * Real.sqrt (a μCheck v v)) (v : V) :
    |f μ v| ≤ (∑ i : Fin Ξ, |θ i μ| * M i) * Real.sqrt (a μCheck v v) := by
  have hEval : f μ v = ∑ i : Fin Ξ, θ i μ * compF i v := by
    rw [isParamSeparableLinear_iff.mp hSep μ]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hEval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hComp i v) (abs_nonneg _)).trans_eq (by ring)
/-- Operator-norm max-theta continuity bound (`γ_{a_μ}`, `γ_{k_μ}`, `paper_2.tex:1272`). -/
theorem norm_paramSeparableBilin_le {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compB : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    (hSep : IsParamSeparableBilin b θ compB) (μ : EuclideanSpace ℝ (Fin P)) :
    ‖b μ‖ ≤ ∑ i : Fin Ξ, |θ i μ| * ‖compB i‖ := by
  rw [isParamSeparableBilin_iff.mp hSep μ]
  exact (norm_sum_le (s := Finset.univ) (f := fun i ↦ θ i μ • compB i)).trans
    (Finset.sum_le_sum fun i _ ↦ (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq
      (by rw [Real.norm_eq_abs]))
/-- Dual-norm max-theta continuity bound (`γ_{j_μ}`, `γ_{l_μ}`, `paper_2.tex:1272–1273`). -/
theorem norm_paramSeparableLinear_le {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ} {compF : Fin Ξ → StrongDual ℝ V}
    (hSep : IsParamSeparableLinear f θ compF) (μ : EuclideanSpace ℝ (Fin P)) :
    ‖f μ‖ ≤ ∑ i : Fin Ξ, |θ i μ| * ‖compF i‖ := by
  rw [isParamSeparableLinear_iff.mp hSep μ]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
/-- Fréchet derivative representation of a parameter-separable bilinear form `b`. -/
theorem hasFDerivAt_of_isParamSeparableBilin {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compB : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableBilin b θ compB) (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) :
    HasFDerivAt b (∑ i : Fin Ξ, (dθ i).smulRight (compB i)) μ := by
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hdθ i).smul_const (compB i)).congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ ?_)
  rw [Finset.sum_apply]; exact isParamSeparableBilin_iff.mp hSep ν
/-- Directional derivative max-theta bound for parameter-separable bilinear forms. -/
theorem norm_fderiv_paramSeparableBilin_le {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {db : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compB : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableBilin b θ compB) (hb : HasFDerivAt b db μ)
    (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) (ν : EuclideanSpace ℝ (Fin P)) :
    ‖db ν‖ ≤ ∑ i : Fin Ξ, |dθ i ν| * ‖compB i‖ := by
  rw [hb.unique (hasFDerivAt_of_isParamSeparableBilin hSep hdθ)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact (norm_sum_le (s := Finset.univ) (f := fun i ↦ dθ i ν • compB i)).trans
    (Finset.sum_le_sum fun i _ ↦ (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq
      (by rw [Real.norm_eq_abs]))
/-- Coordinate partial-derivative max-theta bound (`γ_{∂_{μ_p} a_μ}`, `γ_{∂_{μ_p} k_μ}`). -/
theorem norm_coordDeriv_paramSeparableBilin_le {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {db : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compB : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableBilin b θ compB) (hb : HasFDerivAt b db μ)
    (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) (p : Fin P) :
    ‖db (EuclideanSpace.single p 1)‖ ≤
      ∑ i : Fin Ξ, |dθ i (EuclideanSpace.single p 1)| * ‖compB i‖ :=
  norm_fderiv_paramSeparableBilin_le hSep hb hdθ (EuclideanSpace.single p 1)
/-- Fréchet derivative representation of a parameter-separable linear functional `f`. -/
theorem hasFDerivAt_of_isParamSeparableLinear {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compF : Fin Ξ → StrongDual ℝ V} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableLinear f θ compF) (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) :
    HasFDerivAt f (∑ i : Fin Ξ, (dθ i).smulRight (compF i)) μ := by
  refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hdθ i).smul_const (compF i)).congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ ?_)
  rw [Finset.sum_apply]; exact isParamSeparableLinear_iff.mp hSep ν
/-- Directional derivative max-theta bound for parameter-separable linear functionals. -/
theorem norm_fderiv_paramSeparableLinear_le {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {df : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compF : Fin Ξ → StrongDual ℝ V} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableLinear f θ compF) (hf : HasFDerivAt f df μ)
    (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) (ν : EuclideanSpace ℝ (Fin P)) :
    ‖df ν‖ ≤ ∑ i : Fin Ξ, |dθ i ν| * ‖compF i‖ := by
  rw [hf.unique (hasFDerivAt_of_isParamSeparableLinear hSep hdθ)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
/-- Coordinate partial-derivative max-theta bound (`γ_{∂_{μ_p} j_μ}`, `γ_{∂_{μ_p} l_μ}`). -/
theorem norm_coordDeriv_paramSeparableLinear_le {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {df : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {dθ : Fin Ξ → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {compF : Fin Ξ → StrongDual ℝ V} {μ : EuclideanSpace ℝ (Fin P)}
    (hSep : IsParamSeparableLinear f θ compF) (hf : HasFDerivAt f df μ)
    (hdθ : ∀ i : Fin Ξ, HasFDerivAt (θ i) (dθ i) μ) (p : Fin P) :
    ‖df (EuclideanSpace.single p 1)‖ ≤
      ∑ i : Fin Ξ, |dθ i (EuclideanSpace.single p 1)| * ‖compF i‖ :=
  norm_fderiv_paramSeparableLinear_le hSep hf hdθ (EuclideanSpace.single p 1)

end ComputationalDetails

theorem _root_.MeasureTheory.IsBoundedLipschitzDomain.isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    Bornology.IsBounded Ω :=
  isBounded_of_isBoundedLipschitzDomain hΩ

/-! ### Section 4.2: Elliptic Robin Diffusion PDE and Misfit + Tikhonov Cost Functional -/

section ModelProblem
variable {m P : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
/-- Strict positivity of `λ_{1,α}(Ω; w)` on connected bounded Lipschitz `Ω ⊂ ℝ^m` (`α > 0`). -/
theorem weightedRobinFirstEig_pos_of_pos
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) {α : ℝ} (hα : 0 < α) :
    0 < weightedRobinFirstEig hΩ w hw α := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_weightedRobinFirstEig_eigenfunction hΩ w hw hconn.nonempty α
  have huu := hu_eq u; rw [weightedRobinFormL_apply] at huu
  have hM := weightedMassFormL_self_pos Ω hΩ.isBounded w hw hu_ne
  have hG := weightedGradFormL_self_nonneg Ω hΩ.isBounded w hw u
  have hB := mul_nonneg hα.le (weightedBoundaryFormL_self_nonneg hΩ w hw u)
  by_contra hNP; have hR := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hNP) hM.le
  exact hu_ne (eq_zero_of_gradient_eq_zero_of_weightedBoundaryFormL_eq_zero hΩ hconn w hw
    ((weightedGradFormL_self_eq_zero_iff Ω hΩ.isBounded w hw u).mp (by linarith))
    ((mul_eq_zero.mp (by linarith : α * weightedBoundaryFormL hΩ w hw u u = 0)).resolve_left
      hα.ne'))
/-- Coercivity of `weightedRobinFormL hΩ w hw α` on `W^{1,2}(Ω)` (`α > 0`). -/
theorem isCoercive_weightedRobinFormL_of_pos
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) {α : ℝ} (hα : 0 < α) :
    IsCoercive (weightedRobinFormL hΩ w hw α) := by
  have hE := weightedRobinFirstEig_pos_of_pos hΩ hconn w hw hα
  obtain ⟨M, hMp, cM, hcMp, hCM⟩ := exists_pos_isCoercive_weightedRobinFormL_add_smul_mass hΩ w hw α
  let lam := weightedRobinFirstEig hΩ w hw α; have hD : 0 < 1 + M * lam⁻¹ := by positivity
  refine ⟨cM / (1 + M * lam⁻¹), div_pos hcMp hD, fun u ↦ ?_⟩
  have hML : M * weightedMassFormL Ω hΩ.isBounded w hw u u ≤
      (M * lam⁻¹) * weightedRobinFormL hΩ w hw α u u := by
    simpa only [mul_assoc, inv_mul_cancel_left₀ hE.ne'] using mul_le_mul_of_nonneg_left
      (weightedRobinFirstEig_mul_le hΩ w hw hconn.nonempty α u)
      (mul_nonneg hMp.le (inv_nonneg.mpr hE.le))
  have hS := hCM u; rw [bilinAddSmul_apply] at hS
  exact (by ring : _ = (cM * ‖u‖ * ‖u‖) / (1 + M * lam⁻¹)).trans_le <|
    (div_le_div_of_nonneg_right (by linarith) hD.le).trans_eq (mul_div_cancel_left₀ _ hD.ne')
private lemma clm_add_apply₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : (A + B) v w = A v w + B v w := by rfl
private lemma clm_smul_apply₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : (c • A) v w = c * A v w := by rfl
private lemma bilinComp_apply₂ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ) (T : E →L[ℝ] F) (v w : E) :
    (B.bilinearComp T T) v w = B (T v) (T w) := by rfl
private lemma exists_norm_bound_on_closure {S : Set (EuclideanSpace ℝ (Fin m))}
    (hb : Bornology.IsBounded S) {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : ContinuousOn w (closure S)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure S, ‖w x‖ ≤ C := by
  by_cases hne : (closure S).Nonempty
  · obtain ⟨x₁, _, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne hw.norm
    exact ⟨‖w x₁‖, norm_nonneg _, fun _ hx ↦ hmax hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun _ hx ↦ by simp [hne] at hx⟩
/-- Essential boundedness `w ∈ L^∞(Ω)` for `w` continuous on `closure Ω` (`Ω` bounded). -/
theorem memLp_top_volume_of_continuousOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp w ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_on_closure hb hw
  exact memLp_top_of_bound ((hw.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ hC _ (subset_closure hx))
/-- Essential boundedness `w ∈ L^∞(∂S)` for `w` continuous on `closure S` (`S` bounded). -/
theorem memLp_top_surface_of_continuousOn {S : Set (EuclideanSpace ℝ (Fin m))}
    (hb : Bornology.IsBounded S) {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : ContinuousOn w (closure S)) : MemLp w ⊤ (euclideanSurfaceMeasure S) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_on_closure hb hw; rw [euclideanSurfaceMeasure_def]
  exact memLp_top_of_bound ((hw.mono frontier_subset_closure).aestronglyMeasurable
    isClosed_frontier.measurableSet) C ((ae_restrict_mem isClosed_frontier.measurableSet).mono
    fun _ hx ↦ hC _ (frontier_subset_closure hx))

section RobinDiffusionPDE
variable (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (κ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin m) → ℝ)
  (hκ : ∀ μ, ContinuousOn (κ μ) (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
  (c_rob : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin m) → ℝ)
  (hc : ∀ μ, ContinuousOn (fun x ↦ (c_rob μ x)⁻¹) (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
/-- Parameterized elliptic Robin diffusion weak bilinear form (`\eqref{eq:prot_state}`,
`paper_2.tex:1307`). -/
noncomputable def robinDiffusionBilin (μ : EuclideanSpace ℝ (Fin P)) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  bilinAddSmul ((weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin m))
      (memLp_top_volume_of_continuousOn hΩ.isBounded (hκ μ))).bilinearComp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))) ((weightedLpInnerFormL (J := ℝ)
      (memLp_top_surface_of_continuousOn hΩ.isBounded (hc μ))).bilinearComp
    (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ)) 1
/-- Definitional unfolding of `robinDiffusionBilin`. -/
theorem robinDiffusionBilin_def (μ : EuclideanSpace ℝ (Fin P)) :
    robinDiffusionBilin hΩ κ hκ c_rob hc μ = bilinAddSmul ((weightedLpInnerFormL
        (J := EuclideanSpace ℝ (Fin m))
        (memLp_top_volume_of_continuousOn hΩ.isBounded (hκ μ))).bilinearComp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))) ((weightedLpInnerFormL (J := ℝ)
        (memLp_top_surface_of_continuousOn hΩ.isBounded (hc μ))).bilinearComp
      (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ)) 1 := by rfl
/-- Integral evaluation of `robinDiffusionBilin`, matching `paper_2.tex:1307`. -/
@[simp, grind =] theorem robinDiffusionBilin_apply (μ : EuclideanSpace ℝ (Fin P))
    (v w : W1p volume Ω 2) : robinDiffusionBilin hΩ κ hκ c_rob hc μ v w =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        κ μ x * ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ) +
      ∫ x, (c_rob μ x)⁻¹ * euclideanFrontierTraceL hΩ v x * euclideanFrontierTraceL hΩ w x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  have h1 : ((weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin m))
        (memLp_top_volume_of_continuousOn hΩ.isBounded (hκ μ))).bilinearComp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))) v w =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), κ μ x * ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ :=
    (bilinComp_apply₂ _ _ v w).trans <| (congrArg₂ (weightedLpInnerFormL _ · ·)
      (W1p.gradientL_apply v) (W1p.gradientL_apply w)).trans <| weightedLpInnerFormL_apply _ _ _
  have h2 : ((weightedLpInnerFormL (J := ℝ)
        (memLp_top_surface_of_continuousOn hΩ.isBounded (hc μ))).bilinearComp
      (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ)) v w =
      ∫ x, (c_rob μ x)⁻¹ * euclideanFrontierTraceL hΩ v x * euclideanFrontierTraceL hΩ w x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    (bilinComp_apply₂ _ _ v w).trans <| (weightedLpInnerFormL_apply _ _ _).trans <|
      integral_congr_ae <| Eventually.of_forall fun _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring
  exact (DFunLike.congr_fun (DFunLike.congr_fun
      (robinDiffusionBilin_def hΩ κ hκ c_rob hc μ) v) w).trans <|
    (bilinAddSmul_apply _ _ 1 v w).trans <| congrArg₂ (· + ·) h1 ((one_mul _).trans h2)
/-- Symmetry of `robinDiffusionBilin`. -/
theorem robinDiffusionBilin_symm (μ : EuclideanSpace ℝ (Fin P)) (v w : W1p volume Ω 2) :
    robinDiffusionBilin hΩ κ hκ c_rob hc μ v w = robinDiffusionBilin hΩ κ hκ c_rob hc μ w v := by
  rw [robinDiffusionBilin_apply, robinDiffusionBilin_apply]; congr 1 <;>
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
      dsimp only; first | rw [real_inner_comm] | ring
/-- Identification of `robinDiffusionBilin` with `weightedGradFormL` + `weightedBoundaryFormL`. -/
theorem robinDiffusionBilin_eq_weightedGrad_add_boundary {μ : EuclideanSpace ℝ (Fin P)}
    (hκ_pos : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) (κ μ))
    (hc_pos : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m)))
      (fun x ↦ (c_rob μ x)⁻¹)) : robinDiffusionBilin hΩ κ hκ c_rob hc μ =
      bilinAddSmul (weightedGradFormL Ω hΩ.isBounded (κ μ) hκ_pos)
        (weightedBoundaryFormL hΩ (fun x ↦ (c_rob μ x)⁻¹) hc_pos) 1 :=
  (robinDiffusionBilin_def hΩ κ hκ c_rob hc μ).trans
    (congrArg₂ (fun A B ↦ bilinAddSmul A B 1)
      (weightedGradFormL_def Ω hΩ.isBounded (κ μ) hκ_pos).symm
      (weightedBoundaryFormL_def hΩ (fun x ↦ (c_rob μ x)⁻¹) hc_pos).symm)
private lemma const_mul_integral_le_of_ae_bounds {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w f : X → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hwm : AEStronglyMeasurable w ν)
    (hbd : ∀ᵐ x ∂ν, c₀ ≤ w x ∧ w x ≤ c₁) (hf_int : Integrable f ν) (hf_nn : ∀ x, 0 ≤ f x) :
    c₀ * (∫ x, (1 : ℝ) * f x ∂ν) ≤ ∫ x, w x * f x ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_ae
    ((hf_int.congr (Eventually.of_forall fun x ↦ (one_mul (f x)).symm)).const_mul c₀)
    (hf_int.bdd_mul hwm (hbd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hc₀.trans_le hx.1)]; exact hx.2))
    (hbd.mono fun x hx ↦ by
      dsimp only; rw [one_mul]; exact mul_le_mul_of_nonneg_right hx.1 (hf_nn x))
private lemma robin_lower_bound_algebra {κ₀ γ₀ c₁ n R G₁ B₁ G B : ℝ}
    (hκ₀ : 0 < κ₀) (hCoerc : c₁ * n * n ≤ R) (hR : R = G₁ + (γ₀ / κ₀) * B₁)
    (hG : κ₀ * G₁ ≤ G) (hB : γ₀ * B₁ ≤ B) : (κ₀ * c₁) * n * n ≤ G + B := by
  have h1 := mul_le_mul_of_nonneg_left hCoerc hκ₀.le
  rw [hR, mul_add, show κ₀ * (γ₀ / κ₀ * B₁) = γ₀ * B₁ by field_simp [hκ₀.ne']] at h1; linarith
/-- Elliptic Robin coercivity of `robinDiffusionBilin` on `W^{1,2}(Ω)`. -/
theorem isCoercive_robinDiffusionBilin (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {μ : EuclideanSpace ℝ (Fin P)}
    (hκ_pos : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) (κ μ))
    (hc_pos : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m)))
      (fun x ↦ (c_rob μ x)⁻¹)) : IsCoercive (robinDiffusionBilin hΩ κ hκ c_rob hc μ) := by
  obtain ⟨κ₀, _, hκ₀, _, hκ_bd⟩ := hκ_pos.exists_bounds hΩ.isBounded
  obtain ⟨γ₀, γ₁, hγ₀, _, hγ_bd⟩ := hc_pos.exists_bounds hΩ.isBounded
  have hw₁ := isContinuousPositiveWeight_const (Ω : Set (EuclideanSpace ℝ (Fin m))) one_pos
  obtain ⟨c₁, hc₁, hRC⟩ := isCoercive_weightedRobinFormL_of_pos hΩ hconn _ hw₁ (div_pos hγ₀ hκ₀)
  refine ⟨κ₀ * c₁, mul_pos hκ₀ hc₁, fun u ↦ ?_⟩
  have hGradLe : κ₀ * weightedGradFormL Ω hΩ.isBounded (fun _ ↦ (1 : ℝ)) hw₁ u u ≤
      weightedGradFormL Ω hΩ.isBounded (κ μ) hκ_pos u u :=
    (congrArg (κ₀ * ·) (weightedGradFormL_apply Ω hΩ.isBounded _ hw₁ u u)).trans_le <|
      (const_mul_integral_le_of_ae_bounds hκ₀
        (hκ_pos.memLp_top_volume hΩ.isBounded).aestronglyMeasurable
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ hκ_bd _ (subset_closure hx))
        (L2.integrable_inner (W1p.gradient u) (W1p.gradient u))
        (fun _ ↦ real_inner_self_nonneg)).trans_eq
        (weightedGradFormL_apply Ω hΩ.isBounded (κ μ) hκ_pos u u).symm
  have haeSurf : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
      γ₀ ≤ (c_rob μ x)⁻¹ ∧ (c_rob μ x)⁻¹ ≤ γ₁ := by
    rw [euclideanSurfaceMeasure_def]
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
      hγ_bd x (frontier_subset_closure hx)
  have hBdryInt : Integrable
      (fun x ↦ euclideanFrontierTraceL hΩ u x * euclideanFrontierTraceL hΩ u x)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    (L2.integrable_inner (euclideanFrontierTraceL hΩ u) (euclideanFrontierTraceL hΩ u)).congr <|
      Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]
  have hBdryLe : γ₀ * weightedBoundaryFormL hΩ (fun _ ↦ (1 : ℝ)) hw₁ u u ≤
      weightedBoundaryFormL hΩ (fun x ↦ (c_rob μ x)⁻¹) hc_pos u u :=
    (congrArg (γ₀ * ·) <| (weightedBoundaryFormL_apply hΩ _ hw₁ u u).trans
      (integral_congr_ae <| Eventually.of_forall fun _ ↦ mul_assoc _ _ _)).trans_le <|
      (const_mul_integral_le_of_ae_bounds hγ₀
        (hc_pos.memLp_top_surface hΩ.isBounded).aestronglyMeasurable haeSurf hBdryInt
        (fun _ ↦ mul_self_nonneg _)).trans_eq
        ((weightedBoundaryFormL_apply hΩ _ hc_pos u u).trans
          (integral_congr_ae <| Eventually.of_forall fun _ ↦ mul_assoc _ _ _)).symm
  have hSplit : robinDiffusionBilin hΩ κ hκ c_rob hc μ u u =
      weightedGradFormL Ω hΩ.isBounded (κ μ) hκ_pos u u +
        weightedBoundaryFormL hΩ (fun x ↦ (c_rob μ x)⁻¹) hc_pos u u :=
    (DFunLike.congr_fun (DFunLike.congr_fun
        (robinDiffusionBilin_eq_weightedGrad_add_boundary hΩ κ hκ c_rob hc hκ_pos hc_pos) u)
      u).trans ((bilinAddSmul_apply _ _ 1 u u).trans (congrArg (_ + ·) (one_mul _)))
  exact (robin_lower_bound_algebra hκ₀ (hRC u)
    (weightedRobinFormL_apply hΩ _ hw₁ (γ₀ / κ₀) u u) hGradLe hBdryLe).trans_eq hSplit.symm
/-- Parameterized Robin source linear functional (`\eqref{eq:prot_state}`, `paper_2.tex:1308`). -/
noncomputable def robinSourceLinear (f_src : EuclideanSpace ℝ (Fin P) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ : EuclideanSpace ℝ (Fin P)) : StrongDual ℝ (W1p volume Ω 2) :=
  (innerSL ℝ (f_src μ)).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
    (weightedLpInnerFormL (J := ℝ) (memLp_top_surface_of_continuousOn hΩ.isBounded (hc μ))
      u_out).comp (euclideanFrontierTraceL hΩ)
/-- Definitional unfolding of `robinSourceLinear`. -/
theorem robinSourceLinear_def (f_src : EuclideanSpace ℝ (Fin P) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ : EuclideanSpace ℝ (Fin P)) : robinSourceLinear hΩ c_rob hc f_src u_out μ =
      (innerSL ℝ (f_src μ)).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
        (weightedLpInnerFormL (J := ℝ) (memLp_top_surface_of_continuousOn hΩ.isBounded (hc μ))
          u_out).comp (euclideanFrontierTraceL hΩ) := by rfl
/-- Integral evaluation of `robinSourceLinear`, matching `paper_2.tex:1308`. -/
@[simp, grind =] theorem robinSourceLinear_apply (f_src : EuclideanSpace ℝ (Fin P) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ : EuclideanSpace ℝ (Fin P)) (v : W1p volume Ω 2) :
    robinSourceLinear hΩ c_rob hc f_src u_out μ v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), f_src μ x * W1p.value v x) +
      ∫ x, (c_rob μ x)⁻¹ * u_out x * euclideanFrontierTraceL hΩ v x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [robinSourceLinear_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply, L2.inner_def,
    weightedLpInnerFormL_apply]
  congr 1 <;> exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring

end RobinDiffusionPDE
section MisfitObjective
variable (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D) (σ_d : ℝ) (σ : Fin P → ℝ)
  (u_d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
  (μ_d : EuclideanSpace ℝ (Fin P))
/-- Scalar term `Θ(μ)` for the Section 4.2 model cost functional (`paper_2.tex:1289`). -/
noncomputable def modelTheta (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin P, σ i * (μ i - μ_d i) ^ 2) +
    (σ_d / 2) * (∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), (u_d x) ^ 2) + 1
/-- Definitional unfolding of `modelTheta`. -/
theorem modelTheta_def : modelTheta D σ_d σ u_d μ_d = fun μ ↦
    (1 / 2 : ℝ) * (∑ i : Fin P, σ i * (μ i - μ_d i) ^ 2) +
      (σ_d / 2) * (∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), (u_d x) ^ 2) + 1 := by rfl
/-- Pointwise evaluation of `modelTheta`. -/
@[simp, grind =] theorem modelTheta_apply (μ : EuclideanSpace ℝ (Fin P)) :
    modelTheta D σ_d σ u_d μ_d μ = (1 / 2 : ℝ) * (∑ i : Fin P, σ i * (μ i - μ_d i) ^ 2) +
      (σ_d / 2) * (∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), (u_d x) ^ 2) + 1 := by rfl
private lemma indicator_weightedLpInner_eq_setIntegral
    (U V : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    weightedLpInnerFormL (J := ℝ)
        (MemLp.indicator hD.nullMeasurableSet (memLp_top_const (1 : ℝ))) U V =
      ∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), U x * V x := by
  rw [weightedLpInnerFormL_apply]
  have hCon : (∫ x, D.indicator (fun _ ↦ (1 : ℝ)) x * ⟪U x, V x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) =
      ∫ x, D.indicator (fun x ↦ U x * V x) x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    integral_congr_ae <| Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx, one_mul, RCLike.inner_apply, conj_trivial]; ring
      · simp [Set.indicator_of_notMem hx]
  rw [hCon, integral_indicator hD, Measure.restrict_restrict hD]
/-- Linear state functional `j_μ(u) = -σ_d ∫_{D ∩ Ω} u^d u dx` (`paper_2.tex:1295`). -/
noncomputable def modelLinearJ : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (W1p volume Ω 2) :=
  fun _ ↦ (-σ_d) • ((weightedLpInnerFormL (J := ℝ)
    (MemLp.indicator hD.nullMeasurableSet (memLp_top_const (1 : ℝ))) u_d).comp
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
/-- Definitional unfolding of `modelLinearJ`. -/
theorem modelLinearJ_def :
    modelLinearJ (P := P) D hD σ_d u_d = fun _ ↦ (-σ_d) • ((weightedLpInnerFormL (J := ℝ)
      (MemLp.indicator hD.nullMeasurableSet (memLp_top_const (1 : ℝ))) u_d).comp
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) := by rfl
/-- Integral evaluation of `modelLinearJ`, matching `paper_2.tex:1295`. -/
@[simp, grind =] theorem modelLinearJ_apply (μ : EuclideanSpace ℝ (Fin P)) (v : W1p volume Ω 2) :
    modelLinearJ D hD σ_d u_d μ v =
      -σ_d * ∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), u_d x * W1p.value v x := by
  rw [modelLinearJ_def, smul_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
    smul_eq_mul, indicator_weightedLpInner_eq_setIntegral D hD]
/-- Bilinear state form `k_μ(v, w) = (σ_d / 2) ∫_{D ∩ Ω} v w dx` (`paper_2.tex:1295`). -/
noncomputable def modelBilinK :
    EuclideanSpace ℝ (Fin P) → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  fun _ ↦ (σ_d / 2) • ((weightedLpInnerFormL (J := ℝ)
    (MemLp.indicator hD.nullMeasurableSet (memLp_top_const (1 : ℝ)))).bilinearComp
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
/-- Definitional unfolding of `modelBilinK`. -/
theorem modelBilinK_def :
    modelBilinK (Ω := Ω) (P := P) D hD σ_d = fun _ ↦ (σ_d / 2) • ((weightedLpInnerFormL (J := ℝ)
      (MemLp.indicator hD.nullMeasurableSet (memLp_top_const (1 : ℝ)))).bilinearComp
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) := by rfl
/-- Integral evaluation of `modelBilinK`, matching `paper_2.tex:1295`. -/
@[simp, grind =] theorem modelBilinK_apply (μ : EuclideanSpace ℝ (Fin P)) (v w : W1p volume Ω 2) :
    modelBilinK D hD σ_d μ v w = (σ_d / 2) *
      ∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), W1p.value v x * W1p.value w x := by
  rw [modelBilinK_def, clm_smul_apply₂, bilinComp_apply₂, W1p.valueL_apply, W1p.valueL_apply,
    indicator_weightedLpInner_eq_setIntegral D hD]
/-- Symmetry of `modelBilinK`. -/
theorem modelBilinK_symm (μ : EuclideanSpace ℝ (Fin P)) (v w : W1p volume Ω 2) :
    modelBilinK D hD σ_d μ v w = modelBilinK D hD σ_d μ w v := by
  rw [modelBilinK_apply, modelBilinK_apply]; exact congrArg ((σ_d / 2) * ·)
    (integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; ring)
private lemma integrable_mul_on_inter
    (U V : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    Integrable (fun x ↦ U x * V x) (volume.restrict (D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))))) :=
  ((L2.integrable_inner U V).congr <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring).mono_measure
    (Measure.restrict_mono Set.inter_subset_right le_rfl)
private lemma integral_sq_sub_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ}
    (hff : Integrable (fun x ↦ f x * f x) ν) (hgf : Integrable (fun x ↦ g x * f x) ν)
    (hgg : Integrable (fun x ↦ g x * g x) ν) : (∫ x, (f x - g x) ^ 2 ∂ν) =
      (∫ x, f x * f x ∂ν) - 2 * (∫ x, g x * f x ∂ν) + ∫ x, g x * g x ∂ν := by
  have hSub : Integrable (fun x ↦ f x * f x - 2 * (g x * f x)) ν := hff.sub (hgf.const_mul 2)
  have h1 : (∫ x, (f x - g x) ^ 2 ∂ν) = ∫ x, (f x * f x - 2 * (g x * f x)) + g x * g x ∂ν :=
    integral_congr_ae <| Eventually.of_forall fun x ↦ by dsimp only; ring
  linarith [integral_add hSub hgg, integral_sub hff (hgf.const_mul 2),
    integral_const_mul (2 : ℝ) (fun x ↦ g x * f x) (μ := ν)]
/-- Exact misfit + Tikhonov + 1 representation (`paper_2.tex:1289`). -/
theorem modelQuadCost_eq_misfit (v : W1p volume Ω 2) (μ : EuclideanSpace ℝ (Fin P)) :
    quadCost (modelTheta D σ_d σ u_d μ_d) (modelLinearJ D hD σ_d u_d) (modelBilinK D hD σ_d) v μ =
      (σ_d / 2) * (∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), (W1p.value v x - u_d x) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin P, σ i * (μ i - μ_d i) ^ 2) + 1 := by
  have hdd : (∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), u_d x * u_d x) =
      ∫ x in D ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), (u_d x) ^ 2 :=
    integral_congr_ae <| Eventually.of_forall fun _ ↦ (sq _).symm
  have hSq := integral_sq_sub_eq (integrable_mul_on_inter D (W1p.value v) (W1p.value v))
    (integrable_mul_on_inter D u_d (W1p.value v)) (integrable_mul_on_inter D u_d u_d)
  linarith [quadCost_apply (modelTheta D σ_d σ u_d μ_d) (modelLinearJ D hD σ_d u_d)
      (modelBilinK D hD σ_d) v μ, modelTheta_apply D σ_d σ u_d μ_d μ,
    congrArg ((σ_d / 2) * ·) hdd, modelLinearJ_apply D hD σ_d u_d μ v,
    modelBilinK_apply D hD σ_d μ v v, congrArg ((σ_d / 2) * ·) hSq]

end MisfitObjective
/-- Specialization of `modelQuadCost_eq_misfit` when `D ⊆ Ω`. -/
theorem modelQuadCost_eq_misfit_of_subset {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hDΩ : D ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (σ_d : ℝ)
    (σ : Fin P → ℝ) (u_d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ_d : EuclideanSpace ℝ (Fin P)) (v : W1p volume Ω 2) (μ : EuclideanSpace ℝ (Fin P)) :
    quadCost (modelTheta D σ_d σ u_d μ_d) (modelLinearJ D hD σ_d u_d) (modelBilinK D hD σ_d) v μ =
      (σ_d / 2) * (∫ x in D, (W1p.value v x - u_d x) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin P, σ i * (μ i - μ_d i) ^ 2) + 1 := by
  rw [modelQuadCost_eq_misfit, Set.inter_eq_self_of_subset_left hDΩ]
/-- Positive semidefiniteness of `modelBilinK` when `0 ≤ σ_d`. -/
theorem modelBilinK_self_nonneg (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D)
    {σ_d : ℝ} (hσ_d : 0 ≤ σ_d) (μ : EuclideanSpace ℝ (Fin P)) (v : W1p volume Ω 2) :
    0 ≤ modelBilinK D hD σ_d μ v v := by
  rw [modelBilinK_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_self_nonneg (W1p.value v x))
/-- Uniform lower bound `1 ≤ quadCost ... v μ`, discharging Assumption IV (`paper_2.tex:1298`). -/
theorem one_le_modelQuadCost (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D)
    {σ_d : ℝ} (hσ_d : 0 ≤ σ_d) {σ : Fin P → ℝ} (hσ : ∀ i : Fin P, 0 ≤ σ i)
    (u_d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ_d : EuclideanSpace ℝ (Fin P)) (v : W1p volume Ω 2) (μ : EuclideanSpace ℝ (Fin P)) :
    1 ≤ quadCost (modelTheta D σ_d σ u_d μ_d) (modelLinearJ D hD σ_d u_d)
        (modelBilinK D hD σ_d) v μ := by
  rw [modelQuadCost_eq_misfit]
  exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity) (integral_nonneg
    fun _ ↦ sq_nonneg _)) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i) (sq_nonneg _)))) le_rfl
/-- Uniform lower bound `1 ≤ reducedCost ... μ` for Assumption IV. -/
theorem one_le_modelReducedCost (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D)
    {σ_d : ℝ} (hσ_d : 0 ≤ σ_d) {σ : Fin P → ℝ} (hσ : ∀ i : Fin P, 0 ≤ σ i)
    (u_d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (μ_d : EuclideanSpace ℝ (Fin P))
    (a : EuclideanSpace ℝ (Fin P) → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (W1p volume Ω 2)) (μ : EuclideanSpace ℝ (Fin P)) :
    1 ≤ reducedCost (modelTheta D σ_d σ u_d μ_d) (modelLinearJ D hD σ_d u_d)
        (modelBilinK D hD σ_d) a l μ := by
  rw [reducedCost_apply, ← quadCost_apply]; exact one_le_modelQuadCost D hD hσ_d hσ u_d μ_d _ μ
/-- Discrepancy counterexample (`paper_2.tex:1289, 1294, 1298`): printed `Θ(μ)` (`1294`)
multiplies Tikhonov by `σ_d` and omits `+ 1`, violating `0 < J` (`1298`) and `1289`. -/
theorem modelTheta_printed_counterexample :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let D : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    let hD : MeasurableSet D := Ω.isOpen.measurableSet
    let Θp : EuclideanSpace ℝ (Fin 1) → ℝ := fun μ ↦
      (2 / 2 : ℝ) * (∑ i : Fin 1, (1 : ℝ) * (μ i - 0) ^ 2) +
        (2 / 2 : ℝ) * ∫ x in D, ((0 : Lp ℝ 2 (volume.restrict D)) x) ^ 2
    let j := modelLinearJ (P := 1) D hD 2 0; let k := modelBilinK (Ω := Ω) (P := 1) D hD 2
    quadCost Θp j k 0 0 ≤ 0 ∧ quadCost Θp j k 0 (WithLp.toLp 2 ![(1 : ℝ)]) ≠
      (2 / 2 : ℝ) * (∫ x in D, (W1p.value (0 : W1p volume Ω 2) x -
          (0 : Lp ℝ 2 (volume.restrict D)) x) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin 1, (1 : ℝ) *
          ((WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) i - 0) ^ 2) + 1 := by
  intro Ω D hD Θp j k
  have hz : ∫ x in D, ((0 : Lp ℝ 2 (volume.restrict D)) x) ^ 2 = 0 := by
    have h0 : ∫ x in D, ((0 : Lp ℝ 2 (volume.restrict D)) x) ^ 2 = ∫ _ in D, (0 : ℝ) :=
      integral_congr_ae <| (Lp.coeFn_zero ℝ 2 (volume.restrict D)).mono fun _ h ↦ by
        dsimp only; rw [h, Pi.zero_apply]; norm_num
    rw [h0, integral_zero]
  have hv : W1p.value (0 : W1p volume Ω 2) = 0 :=
    (W1p.valueL_apply (mu := volume) (Omega := Ω) (p := 2) 0).symm.trans
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_zero
  have hj0 : ∀ μ, j μ 0 = 0 := fun μ ↦ (j μ).map_zero
  have hk0 : ∀ μ, k μ 0 0 = 0 := fun μ ↦ (k μ 0).map_zero
  simp only [quadCost_apply, Θp, hj0, hk0, hv, hz, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    integral_zero, mul_zero, add_zero, zero_add, sub_zero, Fin.sum_univ_one,
    PiLp.zero_apply, Matrix.cons_val_zero]
  constructor <;> norm_num

end ModelProblem
/-! ### Concrete End-to-End 2D Unit-Disk Robin PDE Optimization Witness -/

section UnitDiskRobinPDEWitness
private lemma hasFDerivAt_quadModel {P : ℕ} (a₀ M : ℝ) (c g₀ z : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun w ↦ a₀ + ⟪g₀, w - c⟫_ℝ + M * ‖w - c‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) (g₀ + (2 * M) • (z - c))) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hId : ∀ h : EuclideanSpace ℝ (Fin P),
      (a₀ + ⟪g₀, (z + h) - c⟫_ℝ + M * ‖(z + h) - c‖ ^ 2) - (a₀ + ⟪g₀, z - c⟫_ℝ + M * ‖z - c‖ ^ 2) -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) (g₀ + (2 * M) • (z - c))) h =
        M * ‖h‖ ^ 2 := fun h ↦ by
    rw [show (z + h) - c = (z - c) + h by abel, norm_add_sq_real, inner_add_right,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]; ring
  simp_rw [hId]; rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hM1 : 0 < |M| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) (div_pos hε hM1)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  have h1 : |M| * ‖h‖ ≤ ε := ((mul_le_mul_of_nonneg_right (by linarith : |M| ≤ |M| + 1)
    (norm_nonneg h)).trans (mul_le_mul_of_nonneg_left hh.le hM1.le)).trans_eq (mul_div_cancel₀ _
      hM1.ne')
  exact (mul_assoc |M| ‖h‖ ‖h‖).symm.trans_le (mul_le_mul_of_nonneg_right h1 (norm_nonneg h))
private lemma hasFDerivAt_constTikhonovTheta {P : ℕ} (C₀ : ℝ) (μ_d μ : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin P) ↦
        (1 / 2 : ℝ) * (∑ i : Fin P, (1 : ℝ) * (ν i - μ_d i) ^ 2) + C₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) (μ - μ_d)) μ := by
  have hEq : (fun ν : EuclideanSpace ℝ (Fin P) ↦ (1 / 2 : ℝ) * (∑ i : Fin P,
      (1 : ℝ) * (ν i - μ_d i) ^ 2) + C₀) = fun w ↦ C₀ + ⟪(0 : EuclideanSpace ℝ (Fin P)),
      w - μ_d⟫_ℝ + (1 / 2 : ℝ) * ‖w - μ_d‖ ^ 2 := by
    ext ν; rw [inner_zero_left, add_zero, EuclideanSpace.real_norm_sq_eq]
    rw [show (∑ i : Fin P, (1 : ℝ) * (ν i - μ_d i) ^ 2) = ∑ i : Fin P, (ν - μ_d) i ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.sub_apply, one_mul]]; ring
  rw [hEq]; refine (hasFDerivAt_quadModel C₀ (1 / 2) μ_d 0 μ).congr_fderiv ?_; congr 1
  rw [zero_add, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
private lemma norm_le_div_of_coercive_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hCoerc : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ B v v) {w : V} (hw : B w w ≤ M * ‖w‖) : ‖w‖ ≤ M / c := by
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact div_nonneg hM hc.le
  · exact (le_div_iff₀ hc).mpr (by
      linarith [le_of_mul_le_mul_right ((hCoerc w).trans hw)
        (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))])
private lemma abs_clm₂_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {Ce Cf : ℝ} (hCe : 0 ≤ Ce)
    (u : E) (v : F) (hu : ‖u‖ ≤ Ce) (hv : ‖v‖ ≤ Cf) : |B u v| ≤ ‖B‖ * Ce * Cf :=
  (by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ u v : |B u v| ≤ (‖B‖ * ‖u‖) * ‖v‖).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg B)) hv (norm_nonneg v)
      (mul_nonneg (norm_nonneg B) hCe))
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma coord_abs_le_norm_fin2 (g : E2) (i : Fin 2) : |g i| ≤ ‖g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg g)
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
private lemma norm_smulRight_sum_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (compA : Fin 2 → V →L[ℝ] V →L[ℝ] ℝ) (ν : E2) :
    let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) := inferInstance
    let projL (i : Fin 2) : StrongDual ℝ E2 :=
      InnerProductSpace.toDual ℝ E2 (EuclideanSpace.single i (1 : ℝ))
    ‖(∑ i : Fin 2, (projL i).smulRight (compA i)) ν‖ ≤ (‖compA 0‖ + ‖compA 1‖) * ‖ν‖ := by
  intro _ _ _ projL
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  refine (norm_sum_le (s := Finset.univ) (f := fun i ↦ projL i ν • compA i)).trans ?_
  rw [Fin.sum_univ_two]
  have hb : ∀ i : Fin 2, ‖projL i ν • compA i‖ ≤ ‖compA i‖ * ‖ν‖ := fun i ↦
    (ContinuousLinearMap.opNorm_smul_le _ _).trans <| by
      rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
      exact (mul_le_mul_of_nonneg_right (coord_abs_le_norm_fin2 ν i) (norm_nonneg _)).trans_eq
        (mul_comm _ _)
  exact (add_le_add (hb 0) (hb 1)).trans_eq (by ring)
private lemma exists_uniform_reducedHessian_lip {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {μa μb μ_d : E2} {Θ : E2 → ℝ}
    {j : E2 → StrongDual ℝ V} {k a : E2 → V →L[ℝ] V →L[ℝ] ℝ} {l : E2 → StrongDual ℝ V}
    {da : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)} {dl : E2 →L[ℝ] StrongDual ℝ V} {c_ref C_l C_da : ℝ}
    (hc_ref : 0 < c_ref) (hC_l : 0 ≤ C_l) (hC_da : 0 ≤ C_da)
    (hda_bd : ∀ ν : E2, ‖da ν‖ ≤ C_da * ‖ν‖) (hk_symm : ∀ μ (v w : V), k μ v w = k μ w v)
    (hj_eq : ∀ μ : E2, j μ = j 0) (hk_eq : ∀ μ : E2, k μ = k 0)
    (hj_diff : ∀ μ : E2, HasFDerivAt j (0 : E2 →L[ℝ] StrongDual ℝ V) μ)
    (hk_diff : ∀ μ : E2, HasFDerivAt k (0 : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) μ)
    (hΘ : ∀ μ, HasFDerivAt Θ (InnerProductSpace.toDual ℝ E2 (μ - μ_d)) μ)
    (ha : ∀ μ, HasFDerivAt a da μ) (hl : ∀ μ, HasFDerivAt l dl μ)
    (hl_bd : ∀ μ ∈ trBox μa μb, ‖l μ‖ ≤ C_l)
    (hCoerc : ∀ μ ∈ trBox μa μb, (∀ v : V, c_ref * ‖v‖ * ‖v‖ ≤ a μ v v) ∧ IsCoercive (a μ)) :
    let gradJh : E2 → E2 := fun μ ↦ reducedGradVec (primalSol a l μ) (dualSol a j k l μ)
      (InnerProductSpace.toDual ℝ E2 (μ - μ_d)) 0 dl 0 da
    ∃ L_H : ℝ, 0 < L_H ∧ (∀ μ ∈ trBox μa μb, HasGradientAt (reducedCost Θ j k a l) (gradJh μ) μ) ∧
      ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb, ‖gradJh x - gradJh y‖ ≤ L_H * ‖x - y‖ := by
  intro gradJh; let d2Θ := (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap
  have hdΘ : ∀ μ, HasFDerivAt (fun ν ↦ InnerProductSpace.toDual ℝ E2 (ν - μ_d)) d2Θ μ := fun μ ↦
    (d2Θ.hasFDerivAt.comp μ ((hasFDerivAt_id μ).sub_const μ_d)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  let Cu := C_l / c_ref; have hCu : 0 ≤ Cu := div_nonneg hC_l hc_ref.le
  let Cp := (‖j 0‖ + 2 * ‖k 0‖ * Cu) / c_ref; have hCp : 0 ≤ Cp := by positivity
  let Cdu := (‖dl‖ + C_da * Cu) / c_ref; have hCdu : 0 ≤ Cdu := by positivity
  let Cdp := (C_da * Cp + 2 * ‖k 0‖ * Cdu) / c_ref; have hCdp : 0 ≤ Cdp := by positivity
  let Cc := ‖dl‖ * Cdp + C_da * Cu * Cdp + C_da * Cdu * Cp + 1
  refine ⟨2 * Cc, by dsimp [Cc]; positivity, fun μ hμ ↦ hasGradientAt_reducedCost
    (hCoerc μ hμ).2 (hk_symm μ) (hΘ μ) (hj_diff μ) (hk_diff μ) (ha μ) (hl μ), ?_⟩
  have hFD : ∀ μ ∈ trBox μa μb, ∃ H : E2 →L[ℝ] E2, HasFDerivAt gradJh H μ ∧ ‖H‖ ≤ 2 * Cc := by
    intro μ hμ; obtain ⟨hLow, hCμ⟩ := hCoerc μ hμ
    let u := primalSol a l μ; let p := dualSol a j k l μ
    let du := primalSens a l da dl μ; let dp := dualSens a j k l da 0 0 dl μ
    have hu : ‖u‖ ≤ Cu := norm_le_div_of_coercive_self hc_ref hC_l hLow (by
      rw [primalSol_state_eq l hCμ u]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (((l μ).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hl_bd μ hμ) (norm_nonneg u)))))
    have hp : ‖p‖ ≤ Cp := norm_le_div_of_coercive_self hc_ref (by positivity) hLow (by
      rw [dualSol_adjoint_eq j k l hCμ p, hj_eq μ, hk_eq μ]
      linarith [(le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((j 0).le_opNorm p)),
        (le_abs_self _).trans (abs_clm₂_le (k 0) (norm_nonneg p) p u le_rfl hu)])
    have hdu : ∀ ν, ‖du ν‖ ≤ Cdu * ‖ν‖ := fun ν ↦ by
      simpa only [Cdu, div_mul_eq_mul_div] using norm_le_div_of_coercive_self hc_ref (by positivity)
        hLow (by
          rw [primalSens_eq l da dl hCμ ν (du ν)]
          linarith [(le_abs_self _).trans (abs_clm₂_le dl (norm_nonneg ν) ν (du ν) le_rfl le_rfl),
            (abs_le.mp (abs_clm₂_le (da ν) hCu u (du ν) hu le_rfl)).1,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hda_bd ν) hCu)
              (norm_nonneg (du ν))])
    have hdp : ∀ ν, ‖dp ν‖ ≤ Cdp * ‖ν‖ := fun ν ↦ by
      simpa only [Cdp, div_mul_eq_mul_div] using norm_le_div_of_coercive_self hc_ref (by positivity)
        hLow (by
          rw [dualSens_eq j k l da 0 0 dl hCμ ν (dp ν), hk_eq μ]
          simp only [zero_apply, mul_zero, zero_add, zero_sub]
          linarith [(abs_le.mp (abs_clm₂_le (da ν) (norm_nonneg (dp ν)) (dp ν) p le_rfl hp)).1,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hda_bd ν)
              (norm_nonneg (dp ν))) hCp,
            (le_abs_self _).trans (abs_clm₂_le (k 0) (norm_nonneg (dp ν)) (dp ν) (du ν) le_rfl
              (hdu ν))])
    let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let H := reducedHessianCLM u p du dp 0 dl 0 da d2Θ 0 0 0 0
    refine ⟨H, hasFDerivAt_reducedGradVec hCμ hk_symm (hj_diff μ) (hk_diff μ) (ha μ) (hl μ)
      (hdΘ μ) (hasFDerivAt_const _ μ) (hasFDerivAt_const _ μ) (hasFDerivAt_const _ μ)
      (hasFDerivAt_const _ μ),
      ContinuousLinearMap.opNorm_le_bound H (by dsimp [Cc]; positivity) fun ν ↦ ?_⟩
    have hC : ∀ i : Fin 2, |(H ν) i| ≤ Cc * ‖ν‖ := fun i ↦ by
      let ei : E2 := EuclideanSpace.single i (1 : ℝ)
      have hei : ‖ei‖ = 1 := by simp [ei]
      have hEv : (H ν) i = dl ei (dp ν) - da ei u (dp ν) - da ei (du ν) p + ⟪ν, ei⟫_ℝ := by
        have h0 := reducedHessianCLM_apply u p du dp (0 : E2 →L[ℝ] StrongDual ℝ V) dl 0 da d2Θ
          0 0 0 0 ν i
        dsimp only at h0; simp only [zero_apply, mul_zero, add_zero, zero_add, sub_zero] at h0
        exact h0.trans (congrArg _ InnerProductSpace.toDual_apply_apply)
      have hda_ei : ‖da ei‖ ≤ C_da := by simpa [hei] using hda_bd ei
      have t1 : |dl ei (dp ν)| ≤ ‖dl‖ * Cdp * ‖ν‖ := by
        simpa only [one_mul, mul_assoc] using abs_clm₂_le dl zero_le_one ei (dp ν) hei.le (hdp ν)
      have t2 : |da ei u (dp ν)| ≤ C_da * Cu * Cdp * ‖ν‖ :=
        (abs_clm₂_le (da ei) hCu u (dp ν) hu (hdp ν)).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hda_ei hCu)
            (mul_nonneg hCdp (norm_nonneg ν))).trans_eq (by ring))
      have t3 : |da ei (du ν) p| ≤ C_da * Cdu * Cp * ‖ν‖ :=
        (abs_clm₂_le (da ei) (mul_nonneg hCdu (norm_nonneg ν)) (du ν) p (hdu ν) hp).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hda_ei
            (mul_nonneg hCdu (norm_nonneg ν))) hCp).trans_eq (by ring))
      have t4 : |⟪ν, ei⟫_ℝ| ≤ ‖ν‖ := by simpa [hei] using abs_real_inner_le_norm ν ei
      rw [hEv]; have hTri := (abs_add_le (dl ei (dp ν) - da ei u (dp ν) - da ei (du ν) p)
        ⟪ν, ei⟫_ℝ).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      dsimp [Cc]; linarith
    refine le_of_sq_le_sq ?_ (by dsimp [Cc]; positivity)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq : ∀ i : Fin 2, ((H ν) i) ^ 2 ≤ (Cc * ‖ν‖) ^ 2 := fun i ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i) 2
    nlinarith [hsq 0, hsq 1, sq_nonneg (Cc * ‖ν‖)]
  choose H hHd hHn using fun μ (hμ : μ ∈ trBox μa μb) ↦ hFD μ hμ
  intro x hx y hy; classical
  simpa only [norm_sub_rev] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun z ↦ if hz : z ∈ trBox μa μb then H z hz else 0)
    (fun z hz ↦ by rw [dite_eq_left hz]; exact (hHd z hz).hasFDerivWithinAt)
    (fun z hz ↦ by rw [dite_eq_left hz]; exact hHn z hz) (convex_trBox μa μb) hy hx
private lemma abs_div_sub_div_le_of_one_le (fx fy : ℝ) {gx gy : ℝ}
    (hgx : 1 ≤ gx) (hgy : 1 ≤ gy) (hfy : 0 ≤ fy) :
    |fx / gx - fy / gy| ≤ |fx - fy| + fy * |gx - gy| := by
  have hgx0 : 0 < gx := zero_lt_one.trans_le hgx; have hgy0 : 0 < gy := zero_lt_one.trans_le hgy
  rw [div_sub_div _ _ hgx0.ne' hgy0.ne', abs_div, abs_of_pos (mul_pos hgx0 hgy0),
    div_le_iff₀ (mul_pos hgx0 hgy0)]
  have h1 : |fx * gy - gx * fy| = |(fx - fy) * gy + fy * (gy - gx)| := by congr 1; ring
  have h2 : |(fx - fy) * gy + fy * (gy - gx)| ≤ |fx - fy| * gy + fy * |gx - gy| :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_pos hgy0, abs_mul, abs_of_nonneg hfy, abs_sub_comm gy gx]
  linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hgy0.le hgx) (abs_nonneg (fx - fy)),
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hgx hgy)
      (mul_nonneg hfy (abs_nonneg (gx - gy)))]
private lemma trrb_run_of_smooth_lower_bounded {Jh : E2 → ℝ} {gradJh : E2 → E2} {L_H : ℝ}
    {μa μb : E2} (hμa : μa = WithLp.toLp 2 ![(1 : ℝ), 1])
    (hμb : μb = WithLp.toLp 2 ![(2 : ℝ), 2]) (hLH : 0 < L_H) (hLow : ∀ x, 1 ≤ Jh x)
    (hDiff : ∀ x ∈ trBox μa μb, HasGradientAt Jh (gradJh x) x)
    (hLip : ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb, ‖gradJh x - gradJh y‖ ≤ L_H * ‖x - y‖)
    (hGap : Jh (WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]) < Jh (WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4])) :
    ∃ (Jred ΔJ : ℕ → E2 → ℝ) (gradJr : ℕ → E2 → E2) (μ : ℕ → E2) (δ : ℕ → ℝ),
      focResidual μa μb gradJh (μ 0) ≠ 0 ∧ IsTRRBRun Jh gradJh μa μb
        (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2) Jred ΔJ gradJr μ δ ∧
      (∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x) ∧ (∀ k, (1 / 2 : ℝ) < δ k) ∧
      UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb) ∧
      ∃ μCrit ∈ trBox μa μb, MapClusterPt μCrit atTop μ ∧ focResidual μa μb gradJh μCrit = 0 ∧
        ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradJh μCrit, ν - μCrit⟫_ℝ := by
  subst hμa hμb
  let μa : E2 := WithLp.toLp 2 ![(1 : ℝ), 1]; let μb : E2 := WithLp.toLp 2 ![(2 : ℝ), 2]
  have hBox : ∀ i : Fin 2, μa i ≤ μb i := fun i ↦ by fin_cases i <;> norm_num [μa, μb]
  have hμa_mem : μa ∈ trBox μa μb := mem_trBox_iff.mpr fun i ↦ ⟨le_rfl, hBox i⟩
  let μ_d : E2 := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
  let μ₁ : E2 := WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4]
  have hSub : trBox μ_d μ₁ ⊆ trBox μa μb := fun z hz ↦ mem_trBox_iff.mpr fun i ↦ by
    have hzi := mem_trBox_iff.mp hz i
    fin_cases i <;> (norm_num [μ_d, μ₁, μa, μb] at hzi ⊢; constructor <;> linarith)
  obtain ⟨μ₀, hμ₀s, hGNe⟩ : ∃ μ₀ ∈ trBox μ_d μ₁, gradJh μ₀ ≠ 0 := by
    by_contra hAll; push Not at hAll
    have hLe0 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Jh)
      (f' := fun _ ↦ (0 : StrongDual ℝ E2)) (C := 0) (s := trBox μ_d μ₁) (fun z hz ↦ by
        have hg := hasGradientAt_iff_hasFDerivAt.mp (hDiff z (hSub hz))
        rw [hAll z hz, map_zero] at hg; exact hg.hasFDerivWithinAt) (fun _ _ ↦ by simp)
      (convex_trBox μ_d μ₁)
      (mem_trBox_iff.mpr <| Fin.forall_fin_two.mpr (by norm_num [μ_d, μ₁]) : μ_d ∈ trBox μ_d μ₁)
      (mem_trBox_iff.mpr <| Fin.forall_fin_two.mpr (by norm_num [μ_d, μ₁]) : μ₁ ∈ trBox μ_d μ₁)
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hLe0; dsimp [μ_d, μ₁] at hLe0; linarith
  have hμ₀ := hSub hμ₀s
  have hNoncrit : focResidual μa μb gradJh μ₀ ≠ 0 := fun hZero ↦ by
    rw [focResidual_apply] at hZero
    let r : ℝ := (1 / 4 : ℝ) / (‖gradJh μ₀‖ + 1); have hr : 0 < r := by positivity
    have hν : μ₀ - r • gradJh μ₀ ∈ trBox μa μb := mem_trBox_iff.mpr <| Fin.forall_fin_two.mpr <| by
      have hs : ∀ i : Fin 2, |r * gradJh μ₀ i| ≤ 1 / 4 := fun i ↦ by
        rw [abs_mul, abs_of_pos hr]; have := coord_abs_le_norm_fin2 (gradJh μ₀) i
        exact (mul_le_mul_of_nonneg_left (by linarith) hr.le).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      have h0 := mem_trBox_iff.mp hμ₀s 0; have h1 := mem_trBox_iff.mp hμ₀s 1
      have hs0 := abs_le.mp (hs 0); have hs1 := abs_le.mp (hs 1)
      simp only [μ_d, μ₁, μa, μb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hs0 hs1 ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hT := (norm_sub_boxProj_eq_zero_iff hBox hμ₀ (gradJh μ₀)).mp hZero _ hν
    rw [show (μ₀ - r • gradJh μ₀) - μ₀ = (-r) • gradJh μ₀ by rw [neg_smul]; abel,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hT
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hGNe)]
  have hDiam : ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb, ‖x - y‖ ≤ 2 := fun x hx y hy ↦ by
    refine le_of_sq_le_sq ?_ (by norm_num); rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := mem_trBox_iff.mp hx 0; have h1 := mem_trBox_iff.mp hy 0
    have h2 := mem_trBox_iff.mp hx 1; have h3 := mem_trBox_iff.mp hy 1
    simp only [μa, μb, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h0 h1 h2 h3 ⊢; nlinarith
  have hTay : ∀ c ∈ trBox μa μb, ∀ z ∈ trBox μa μb,
      |Jh z - Jh c - ⟪gradJh c, z - c⟫_ℝ| ≤ L_H * ‖z - c‖ ^ 2 := fun c hc z hz ↦ by
    let toD := InnerProductSpace.toDual ℝ E2
    have hE := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (s := trBox μa μb ∩ Metric.closedBall c ‖z - c‖) (f := Jh) (f' := fun w ↦ toD (gradJh w))
      (φ := toD (gradJh c)) (C := L_H * ‖z - c‖)
      (fun w hw ↦ (hasGradientAt_iff_hasFDerivAt.mp (hDiff w hw.1)).hasFDerivWithinAt)
      (fun w hw ↦ by
        rw [← map_sub, toD.norm_map]
        exact (hLip w hw.1 c hc).trans (mul_le_mul_of_nonneg_left
          (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.2) hLH.le))
      ((convex_trBox μa μb).inter (convex_closedBall c ‖z - c‖))
      ⟨hc, Metric.mem_closedBall_self (norm_nonneg _)⟩
      ⟨hz, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
    rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hE
    simpa [sq, mul_assoc] using hE
  let M := L_H + 1; have hM_pos : 0 < M := by positivity
  let mJ (c z : E2) := Jh c + ⟪gradJh c, z - c⟫_ℝ + M * ‖z - c‖ ^ 2
  let mE (c z : E2) := (2 * L_H + 1) * ‖z - c‖ ^ 2
  let mG (c z : E2) := gradJh c + (2 * M) • (z - c)
  have hMaj : ∀ c ∈ trBox μa μb, ∀ z ∈ trBox μa μb, Jh z ≤ mJ c z := fun c hc z hz ↦ by
    have := abs_le.mp (hTay c hc z hz); dsimp [mJ, M]; nlinarith [sq_nonneg ‖z - c‖]
  have hGe1 : ∀ c ∈ trBox μa μb, ∀ z ∈ trBox μa μb, 1 ≤ mJ c z := fun c hc z hz ↦
    (hLow z).trans (hMaj c hc z hz)
  have hErrBd : ∀ c ∈ trBox μa μb, ∀ z ∈ trBox μa μb, |Jh z - mJ c z| ≤ mE c z := fun c hc z hz ↦ by
    have hT := abs_le.mp (hTay c hc z hz); rw [abs_le]; dsimp [mJ, mE, M]
    constructor <;> nlinarith [sq_nonneg ‖z - c‖]
  have hMD : ∀ c z, HasGradientAt (mJ c) (mG c z) z := fun c z ↦
    hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadModel (Jh c) M c (gradJh c) z)
  have hML : ∀ c x y, ‖mG c x - mG c y‖ ≤ (2 * M) * ‖x - y‖ := fun c x y ↦ by
    rw [show mG c x - mG c y = (2 * M) • (x - y) by dsimp [mG]; rw [add_sub_add_left_eq_sub,
      ← smul_sub, sub_sub_sub_cancel_right], norm_smul, Real.norm_of_nonneg (by positivity)]
  let Cg := ‖gradJh μa‖ + 2 * L_H + 1; have hCg : 0 < Cg := by positivity
  have hGB : ∀ c ∈ trBox μa μb, ‖gradJh c‖ ≤ Cg := fun c hc ↦ by
    have h1 : ‖gradJh c‖ ≤ ‖gradJh μa‖ + ‖gradJh c - gradJh μa‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gradJh μa) (gradJh c - gradJh μa)
    have h2 : ‖gradJh c - gradJh μa‖ ≤ 2 * L_H := (hLip c hc μa hμa_mem).trans
      ((mul_le_mul_of_nonneg_left (hDiam c hc μa hμa_mem) hLH.le).trans_eq (by ring))
    dsimp [Cg]; linarith
  let Lq := 4 * (2 * L_H + 1) + 4 * (2 * L_H + 1) * (Cg + 4 * M) + 1
  have hLq : 0 < Lq := by positivity
  have hRL : ∀ c ∈ trBox μa μb, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      |trErrorRatio (mE c) (mJ c) x - trErrorRatio (mE c) (mJ c) y| ≤ Lq * ‖x - y‖ :=
    fun c hc x hx y hy ↦ by
      have hSqD : |‖x - c‖ ^ 2 - ‖y - c‖ ^ 2| ≤ 4 * ‖x - y‖ := by
        rw [show ‖x - c‖ ^ 2 - ‖y - c‖ ^ 2 = (‖x - c‖ - ‖y - c‖) * (‖x - c‖ + ‖y - c‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (mul_le_mul (by simpa only [sub_sub_sub_cancel_right] using
          abs_norm_sub_norm_le (x - c) (y - c)) (by linarith [hDiam x hx c hc, hDiam y hy c hc])
          (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)
      have hfD : |mE c x - mE c y| ≤ 4 * (2 * L_H + 1) * ‖x - y‖ := by
        rw [show mE c x - mE c y = (2 * L_H + 1) * (‖x - c‖ ^ 2 - ‖y - c‖ ^ 2) by dsimp [mE]; ring,
          abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left hSqD (by positivity)).trans_eq (by ring)
      have hfy : mE c y ≤ 4 * (2 * L_H + 1) := by
        have : ‖y - c‖ ^ 2 ≤ 4 := by nlinarith [hDiam y hy c hc, norm_nonneg (y - c)]
        dsimp [mE]; nlinarith
      have hgD : |mJ c x - mJ c y| ≤ (Cg + 4 * M) * ‖x - y‖ := by
        have h1 : mJ c x - mJ c y = ⟪gradJh c, x - y⟫_ℝ + M * (‖x - c‖ ^ 2 - ‖y - c‖ ^ 2) := by
          dsimp only [mJ]
          have hIn : ⟪gradJh c, x - c⟫_ℝ - ⟪gradJh c, y - c⟫_ℝ = ⟪gradJh c, x - y⟫_ℝ := by
            rw [← inner_sub_right, sub_sub_sub_cancel_right]
          linarith
        have hIn : |⟪gradJh c, x - y⟫_ℝ| ≤ Cg * ‖x - y‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hGB c hc) (norm_nonneg _))
        have hMsq : |M * (‖x - c‖ ^ 2 - ‖y - c‖ ^ 2)| ≤ (4 * M) * ‖x - y‖ := by
          rw [abs_mul, abs_of_pos hM_pos]
          exact (mul_le_mul_of_nonneg_left hSqD hM_pos.le).trans_eq (by ring)
        rw [h1]; exact (abs_add_le _ _).trans (by linarith)
      have hQ := abs_div_sub_div_le_of_one_le (mE c x) (mE c y) (hGe1 c hc x hx) (hGe1 c hc y hy)
        (by positivity)
      have hP := mul_le_mul hfy hgD (abs_nonneg _) (by positivity)
      rw [trErrorRatio_apply, trErrorRatio_apply]; dsimp [Lq]; nlinarith [norm_nonneg (x - y)]
  have hEx : ∀ c ∈ trBox μa μb, ∃ j : ℕ,
      SatisfiesArmijoAndTR (mJ c) (mE c) μa μb c (1 / 4) (1 / 2) 1 (-mG c c) j := fun c hc ↦
    ⟨_, agc_linesearch_sufficient hBox (Jred := fun _ ↦ mJ c) (ΔJ := fun _ ↦ mE c)
      (gradJr := fun _ ↦ mG c) (μ := fun _ ↦ c) (δ := fun _ ↦ (1 : ℝ)) (CL := 2 * M) (C := Cg)
      (η := 1 / (8 * Lq)) (τMac := 1 / 2) (β₃ := 1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by positivity) hCg (by positivity)
      (fun _ ↦ hc) (fun _ z ↦ hMD c z) (fun _ x _ y _ ↦ hML c x y)
      (fun _ ↦ by simpa [mG] using hGB c hc) (fun _ ↦ by simp [trErrorRatio_apply, mE])
      (fun _ ↦ by norm_num) (fun _ x hx y hy hxy ↦ (hRL c hc x hx y hy).trans_lt
        ((mul_le_mul_of_nonneg_left hxy hLq.le).trans_lt <| by
          rw [show Lq * (1 / (8 * Lq)) = 1 / 8 by field_simp [hLq.ne']]; norm_num))
      0 _ (Nat.le_ceil _)⟩
  let seq : ℕ → {x : E2 // x ∈ trBox μa μb} := Nat.rec ⟨μ₀, hμ₀⟩ fun _ ih ↦
    ⟨agcPoint (hEx ih.1 ih.2), by rw [agcPoint_def, trialStepPoint_def]; exact boxProj_mem hBox _⟩
  let μ := fun k ↦ (seq k).1; let δ := fun (_ : ℕ) ↦ (1 : ℝ)
  let Jred := fun k ↦ mJ (μ k); let ΔJ := fun k ↦ mE (μ k); let gradJr := fun k ↦ mG (μ k)
  have hExM : ∀ c, IsExactModelAt Jh gradJh (mJ c) (mE c) (mG c) c := fun c ↦
    isExactModelAt_iff.mpr ⟨by simp [mE], by simp [mJ], by simp [mG]⟩
  have hRun : IsTRRBRun Jh gradJh μa μb (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2)
      Jred ΔJ gradJr μ δ := ⟨hμ₀, hExM μ₀, fun k ↦ ⟨(seq (k + 1)).2, by dsimp [ΔJ, mE]; positivity,
    hErrBd (μ k) (seq k).2 (μ (k + 1)) (seq (k + 1)).2, hEx (μ k) (seq k).2,
    Or.inr (Or.inr ⟨hMaj (μ k) (seq k).2 (μ (k + 1)) (seq (k + 1)).2, Or.inr rfl, hExM _⟩)⟩⟩
  have hJp : ∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x :=
    fun k x hx ↦ zero_lt_one.trans_le (hGe1 (μ k) (seq k).2 x hx)
  have hδ : ∀ k, (1 / 2 : ℝ) < δ k := fun _ ↦ by norm_num [δ]
  have hUn : UniformEquicontinuousOn (fun k x ↦ trErrorRatio (ΔJ k) (Jred k) x) (trBox μa μb) :=
    uniformEquicontinuousOn_iff_metric.mpr fun ε hε ↦ ⟨ε / Lq, div_pos hε hLq, fun k x hx y hy hxy ↦
      (hRL (μ k) (seq k).2 x hx y hy).trans_lt
        ((mul_lt_mul_of_pos_left hxy hLq).trans_eq (mul_div_cancel₀ ε hLq.ne'))⟩
  have hCG : ContinuousOn gradJh (trBox μa μb) := Metric.continuousOn_iff.mpr fun x hx ε hε ↦
    ⟨ε / L_H, div_pos hε hLH, fun y hy hd ↦ (hLip y hy x hx).trans_lt <|
      (mul_lt_mul_of_pos_left (dist_eq_norm y x ▸ hd) hLH).trans_eq (mul_div_cancel₀ ε hLH.ne')⟩
  have hc1 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc2 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨μC, hCM, hCl, hCZ⟩ := exists_clusterPt_critical_of_trrbRun hBox (CL := 2 * M)
    (τMac := 1 / 2) hc1 hc2 (by norm_num) hc1 (by norm_num [δ]) (by norm_num) (by norm_num)
    (by positivity) hRun hCG hJp hδ (fun k z ↦ hMD (μ k) z) (fun k x _ y _ ↦ hML (μ k) x y) hUn
  exact ⟨Jred, ΔJ, gradJr, μ, δ, hNoncrit, hRun, hJp, hδ, hUn, μC, hCM, hCl, hCZ,
    (variational_ineq_of_mapClusterPt hBox (CL := 2 * M) (τMac := 1 / 2) hc1 hc2 (by norm_num) hc1
      (by norm_num [δ]) (by norm_num) (by norm_num) (by positivity) hRun hCG hJp hδ
      (fun k z ↦ hMD (μ k) z) (fun k x _ y _ ↦ hML (μ k) x y) hUn hCl).2⟩
private lemma sum_fin_two_bilin_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 2 → ℝ) (A₀ A₁ : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    (∑ i : Fin 2, c i • (![A₀, A₁] i)) v w = c 0 * A₀ v w + c 1 * A₁ v w := by
  rw [Fin.sum_univ_two, clm_add_apply₂, clm_smul_apply₂, clm_smul_apply₂]; simp
private lemma sum_fin_two_linear_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 2 → ℝ) (L₀ L₁ : StrongDual ℝ E) (v : E) :
    (∑ i : Fin 2, c i • (![L₀, L₁] i)) v = c 0 * L₀ v + c 1 * L₁ v := by
  rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; simp
private lemma const_weight_integral_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} (c : ℝ)
    (w f : X → ℝ) (hw : ∀ x, w x = c) : c * (∫ x, (1 : ℝ) * f x ∂ν) = ∫ x, w x * f x ∂ν := by
  rw [← integral_const_mul]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by dsimp only; rw [hw x, one_mul]
private lemma const_weight_prod_integral_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} (c : ℝ)
    (w f₁ f₂ : X → ℝ) (hw : ∀ x, w x = c) :
    c * (∫ x, (1 : ℝ) * f₁ x * f₂ x ∂ν) = ∫ x, w x * f₁ x * f₂ x ∂ν := by
  rw [← integral_const_mul]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by dsimp only; rw [hw x]; ring
private lemma trBox_one_two_props {μa μb : E2}
    (hμa : μa = WithLp.toLp 2 ![(1 : ℝ), 1]) (hμb : μb = WithLp.toLp 2 ![(2 : ℝ), 2]) :
    (∀ i : Fin 2, μa i ≤ μb i) ∧ (∀ i : Fin 2, μa i = 1) ∧ (∀ i : Fin 2, 0 < μa i) ∧
    ∀ μ ∈ trBox μa μb, (∀ i : Fin 2, 0 < μ i) ∧ (∀ i : Fin 2, 1 ≤ μ i / μa i) ∧ |μ 1| ≤ 2 := by
  subst hμa hμb
  have ha1 : ∀ i : Fin 2, (WithLp.toLp 2 ![(1 : ℝ), 1] : E2) i = 1 :=
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ha1,
    fun i ↦ by rw [ha1 i]; exact one_pos, fun μ hμ ↦ ?_⟩
  have h0 := mem_trBox_iff.mp hμ 0; have h1 := mem_trBox_iff.mp hμ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩, Fin.forall_fin_two.mpr
    ⟨by rw [ha1 0, div_one]; exact h0.1, by rw [ha1 1, div_one]; exact h1.1⟩,
    abs_le.mpr ⟨by linarith, h1.2⟩⟩
private lemma innerSL_comp_valueL_apply {Ω : Opens E2}
    (f₀ : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (v : W1p volume Ω 2) :
    ((innerSL ℝ f₀).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) v =
      ∫ x in (Ω : Set E2), f₀ x * W1p.value v x := by
  rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply, L2.inner_def]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma weightedLpInner_comp_traceL_apply {Ω : Opens E2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set E2)) {w : E2 → ℝ}
    (hw : MemLp w ⊤ (euclideanSurfaceMeasure (Ω : Set E2)))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set E2))) (v : W1p volume Ω 2) :
    ((weightedLpInnerFormL (J := ℝ) hw u_out).comp (euclideanFrontierTraceL hΩ)) v =
      ∫ x, w x * u_out x * euclideanFrontierTraceL hΩ v x
        ∂euclideanSurfaceMeasure (Ω : Set E2) := by
  rw [ContinuousLinearMap.comp_apply, weightedLpInnerFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma sepA_const_helper {Ω : Opens E2} (hΩ : IsBoundedLipschitzDomain (Ω : Set E2))
    {κ c_rob : E2 → E2 → ℝ} (hκ_eq : ∀ μ x, κ μ x = μ 0) (hc_eq : ∀ μ x, (c_rob μ x)⁻¹ = μ 1)
    (a : E2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) (ha_apply : ∀ μ v w, a μ v w =
      (∫ x in (Ω : Set E2), κ μ x * ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ) +
      ∫ x, (c_rob μ x)⁻¹ * euclideanFrontierTraceL hΩ v x * euclideanFrontierTraceL hΩ w x
        ∂euclideanSurfaceMeasure (Ω : Set E2))
    (hw₁ : IsContinuousPositiveWeight (Ω : Set E2) (fun _ ↦ (1 : ℝ))) :
    let A₀ := weightedGradFormL Ω hΩ.isBounded (fun _ ↦ (1 : ℝ)) hw₁
    let A₁ := weightedBoundaryFormL hΩ (fun _ ↦ (1 : ℝ)) hw₁
    IsParamSeparableBilin a (fun i μ ↦ μ i) ![A₀, A₁] := by
  intro A₀ A₁; rw [isParamSeparableBilin_iff]; intro μ; ext v w
  have hG := (congrArg (μ 0 * ·) (weightedGradFormL_apply Ω hΩ.isBounded _ hw₁ v w)).trans
    (const_weight_integral_eq (μ 0) (κ μ) _ (hκ_eq μ))
  have hB := (congrArg (μ 1 * ·) (weightedBoundaryFormL_apply hΩ _ hw₁ v w)).trans
    (const_weight_prod_integral_eq (μ 1) (fun x ↦ (c_rob μ x)⁻¹) _ _ (hc_eq μ))
  exact (ha_apply μ v w).trans ((congrArg₂ (· + ·) hG.symm hB.symm).trans
    (sum_fin_two_bilin_pair (fun i ↦ μ i) A₀ A₁ v w).symm)
private lemma sepL_const_helper {Ω : Opens E2} (hΩ : IsBoundedLipschitzDomain (Ω : Set E2))
    {c_rob : E2 → E2 → ℝ} (hc_eq : ∀ μ x, (c_rob μ x)⁻¹ = μ 1)
    (f₀ : Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set E2)))
    (l : E2 → StrongDual ℝ (W1p volume Ω 2))
    (hl_apply : ∀ μ v, l μ v = (∫ x in (Ω : Set E2), f₀ x * W1p.value v x) +
      ∫ x, (c_rob μ x)⁻¹ * u_out x * euclideanFrontierTraceL hΩ v x
        ∂euclideanSurfaceMeasure (Ω : Set E2))
    (hOneSurf : MemLp (fun _ : E2 ↦ (1 : ℝ)) ⊤ (euclideanSurfaceMeasure (Ω : Set E2))) :
    let L₀ : StrongDual ℝ (W1p volume Ω 2) :=
      (innerSL ℝ f₀).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    let L₁ : StrongDual ℝ (W1p volume Ω 2) :=
      (weightedLpInnerFormL (J := ℝ) hOneSurf u_out).comp (euclideanFrontierTraceL hΩ)
    IsParamSeparableLinear l ![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1] ![L₀, L₁] := by
  intro L₀ L₁; rw [isParamSeparableLinear_iff]; intro μ; ext v
  have hC0 : (1 : ℝ) * L₀ v = ∫ x in (Ω : Set E2), f₀ x * W1p.value v x :=
    (one_mul (L₀ v)).trans (innerSL_comp_valueL_apply f₀ v)
  have hC1 : μ 1 * L₁ v = ∫ x, (c_rob μ x)⁻¹ * u_out x * euclideanFrontierTraceL hΩ v x
      ∂euclideanSurfaceMeasure (Ω : Set E2) := (congrArg (μ 1 * ·)
    (weightedLpInner_comp_traceL_apply hΩ hOneSurf u_out v)).trans
    (const_weight_prod_integral_eq (μ 1) (fun x ↦ (c_rob μ x)⁻¹) _ _ (hc_eq μ))
  exact (hl_apply μ v).trans ((congrArg₂ (· + ·) hC0.symm hC1.symm).trans
    (sum_fin_two_linear_pair (fun i ↦ (![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1] : Fin 2 → E2 → ℝ) i μ)
      L₀ L₁ v).symm)
private lemma norm_sum_two_linear_le_gen {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {l : E2 → StrongDual ℝ V} {L₀ L₁ : StrongDual ℝ V}
    (hSep : IsParamSeparableLinear l ![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1] ![L₀, L₁]) (μ : E2)
    (h0 : |(1 : ℝ)| ≤ 1) (h1 : |μ 1| ≤ 2) : ‖l μ‖ ≤ ‖L₀‖ + 2 * ‖L₁‖ := by
  have hL : l μ = (1 : ℝ) • L₀ + μ 1 • L₁ := by
    have h := isParamSeparableLinear_iff.mp hSep μ; rw [Fin.sum_univ_two] at h; exact h
  rw [hL]; have hna := norm_add_le ((1 : ℝ) • L₀) (μ 1 • L₁)
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at hna
  linarith [mul_le_mul_of_nonneg_right h0 (norm_nonneg L₀),
    mul_le_mul_of_nonneg_right h1 (norm_nonneg L₁)]
private lemma robin_const_operators_props {Ω : Opens E2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set E2)) {μa μb : E2}
    (hμa : μa = WithLp.toLp 2 ![(1 : ℝ), 1]) (hμb : μb = WithLp.toLp 2 ![(2 : ℝ), 2])
    {κ c_rob : E2 → E2 → ℝ} (hκ_eq : ∀ μ x, κ μ x = μ 0) (hc_eq : ∀ μ x, (c_rob μ x)⁻¹ = μ 1)
    (hκ : ∀ μ, ContinuousOn (κ μ) (closure (Ω : Set E2)))
    (hc : ∀ μ, ContinuousOn (fun x ↦ (c_rob μ x)⁻¹) (closure (Ω : Set E2)))
    (f₀ : Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set E2)))
    (a : E2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) (ha_apply : ∀ μ v w, a μ v w =
      (∫ x in (Ω : Set E2), κ μ x * ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ) +
      ∫ x, (c_rob μ x)⁻¹ * euclideanFrontierTraceL hΩ v x * euclideanFrontierTraceL hΩ w x
        ∂euclideanSurfaceMeasure (Ω : Set E2))
    (ha_coerc : ∀ μ, IsContinuousPositiveWeight (Ω : Set E2) (κ μ) →
      IsContinuousPositiveWeight (Ω : Set E2) (fun x ↦ (c_rob μ x)⁻¹) → IsCoercive (a μ))
    (l : E2 → StrongDual ℝ (W1p volume Ω 2)) (hl_apply : ∀ μ v, l μ v =
      (∫ x in (Ω : Set E2), f₀ x * W1p.value v x) +
      ∫ x, (c_rob μ x)⁻¹ * u_out x * euclideanFrontierTraceL hΩ v x
        ∂euclideanSurfaceMeasure (Ω : Set E2)) :
    (∀ i : Fin 2, μa i ≤ μb i) ∧ ∃ (θa : Fin 2 → E2 → ℝ)
      (compA : Fin 2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) (θl : Fin 2 → E2 → ℝ)
      (compL : Fin 2 → StrongDual ℝ (W1p volume Ω 2)) (c_ref C_l : ℝ),
      IsParamSeparableBilin a θa compA ∧ IsParamSeparableLinear l θl compL ∧
      (∀ (i : Fin 2) (v : W1p volume Ω 2), 0 ≤ compA i v v) ∧ 0 < c_ref ∧ 0 ≤ C_l ∧
      (∀ v : W1p volume Ω 2, c_ref * ‖v‖ ^ 2 ≤ a μa v v) ∧ (∀ μ ∈ trBox μa μb, ‖l μ‖ ≤ C_l) ∧
      (θa = fun i μ ↦ μ i) ∧ (θl = ![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1]) := by
  have hTB := trBox_one_two_props hμa hμb
  have hw₁ := isContinuousPositiveWeight_const (Ω : Set E2) one_pos
  let A₀ := weightedGradFormL Ω hΩ.isBounded (fun _ ↦ (1 : ℝ)) hw₁
  let A₁ := weightedBoundaryFormL hΩ (fun _ ↦ (1 : ℝ)) hw₁
  let compA := ![A₀, A₁]; have hSepA := sepA_const_helper hΩ hκ_eq hc_eq a ha_apply hw₁
  have h1S : MemLp (fun _ : E2 ↦ (1 : ℝ)) ⊤ (euclideanSurfaceMeasure (Ω : Set E2)) :=
    memLp_top_const 1
  let L₀ := (innerSL ℝ f₀).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
  let L₁ := (weightedLpInnerFormL (J := ℝ) h1S u_out).comp (euclideanFrontierTraceL hΩ)
  let compL := ![L₀, L₁]; have hSepL := sepL_const_helper hΩ hc_eq f₀ u_out l hl_apply h1S
  have hCoercA : IsCoercive (a μa) := ha_coerc μa
    (isContinuousPositiveWeight_iff.mpr ⟨hκ μa, fun x _ ↦ by rw [hκ_eq, hTB.2.1]; exact one_pos⟩)
    (isContinuousPositiveWeight_iff.mpr ⟨hc μa, fun x _ ↦ by rw [hc_eq, hTB.2.1]; exact one_pos⟩)
  obtain ⟨c_ref, hc_ref, hSpec⟩ := hCoercA
  have hPsdA : ∀ (i : Fin 2) (v : W1p volume Ω 2), 0 ≤ compA i v v := fun i v ↦ by
    fin_cases i
    · exact weightedGradFormL_self_nonneg Ω hΩ.isBounded (fun _ ↦ (1 : ℝ)) hw₁ v
    · exact weightedBoundaryFormL_self_nonneg hΩ (fun _ ↦ (1 : ℝ)) hw₁ v
  refine ⟨hTB.1, fun i μ ↦ μ i, compA, ![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1], compL, c_ref,
    ‖L₀‖ + 2 * ‖L₁‖, hSepA, hSepL, hPsdA, hc_ref, by positivity,
    fun v ↦ by rw [sq, ← mul_assoc]; exact hSpec v,
    fun μ hμ ↦ norm_sum_two_linear_le_gen hSepL μ (by norm_num) (hTB.2.2.2 μ hμ).2.2, rfl, rfl⟩
private lemma separable_pair_diff_and_coerc {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μa μb : E2} (hμa : μa = WithLp.toLp 2 ![(1 : ℝ), 1])
    (hμb : μb = WithLp.toLp 2 ![(2 : ℝ), 2]) {a : E2 → V →L[ℝ] V →L[ℝ] ℝ}
    {l : E2 → StrongDual ℝ V} {θa : Fin 2 → E2 → ℝ} {compA : Fin 2 → V →L[ℝ] V →L[ℝ] ℝ}
    {θl : Fin 2 → E2 → ℝ} {compL : Fin 2 → StrongDual ℝ V} {c_ref : ℝ}
    (hθa : θa = fun i μ ↦ μ i) (hθl : θl = ![fun _ ↦ (1 : ℝ), fun μ ↦ μ 1])
    (hSepA : IsParamSeparableBilin a θa compA) (hSepL : IsParamSeparableLinear l θl compL)
    (hPsdA : ∀ (i : Fin 2) (v : V), 0 ≤ compA i v v)
    (hc_ref : 0 < c_ref) (hRefBd : ∀ v : V, c_ref * ‖v‖ ^ 2 ≤ a μa v v) :
    let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    ∃ (da : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (dl : E2 →L[ℝ] StrongDual ℝ V) (C_da : ℝ),
      0 ≤ C_da ∧ (∀ ν : E2, ‖da ν‖ ≤ C_da * ‖ν‖) ∧
      (∀ μ ∈ trBox μa μb, (∀ v, c_ref * ‖v‖ * ‖v‖ ≤ a μ v v) ∧ IsCoercive (a μ)) ∧
      (∀ μ, HasFDerivAt a da μ) ∧ (∀ μ, HasFDerivAt l dl μ) := by
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  obtain ⟨_, _, hμaPos, hBoxProps⟩ := trBox_one_two_props hμa hμb
  let projL (i : Fin 2) := InnerProductSpace.toDual ℝ E2 (EuclideanSpace.single i (1 : ℝ))
  have hdθa : ∀ (μ : E2) (i : Fin 2), HasFDerivAt (θa i) (projL i) μ := fun μ i ↦
    (projL i).hasFDerivAt.congr_of_eventuallyEq <| Eventually.of_forall fun ν ↦ by
      rw [hθa]; change ν i = projL i ν
      simp [projL, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  let da : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) := ∑ i : Fin 2, (projL i).smulRight (compA i)
  let dθl : Fin 2 → StrongDual ℝ E2 := ![0, projL 1]
  have hdθl : ∀ (μ : E2) (i : Fin 2), HasFDerivAt (θl i) (dθl i) μ := fun μ i ↦ by
    rw [hθl]; fin_cases i
    · simpa [dθl] using hasFDerivAt_const (1 : ℝ) μ
    · simpa [dθl, hθa] using hdθa μ 1
  let dl : E2 →L[ℝ] StrongDual ℝ V := ∑ i : Fin 2, (dθl i).smulRight (compL i)
  refine ⟨da, dl, ‖compA 0‖ + ‖compA 1‖, by positivity, fun ν ↦ norm_smulRight_sum_le compA ν,
    fun μ hμ ↦ ?_, fun μ ↦ hasFDerivAt_of_isParamSeparableBilin hSepA (hdθa μ),
    fun μ ↦ hasFDerivAt_of_isParamSeparableLinear hSepL (hdθl μ)⟩
  obtain ⟨hμPos, hRatioGe1, _⟩ := hBoxProps μ hμ
  have hMT := minTheta_norm_coercive hSepA hPsdA (fun i ↦ by rw [hθa]; exact hμaPos i)
    (fun i ↦ by rw [hθa]; exact hμPos i) hc_ref hRefBd
  exact ⟨fun v ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    hc_ref.le (le_minThetaBound_iff.mpr fun i ↦ by rw [hθa]; exact hRatioGe1 i)) (norm_nonneg v))
    (norm_nonneg v)).trans (hMT.2.1 v), hMT.2.2⟩
private lemma model_cost_ops_props {Ω : Opens E2} {D : Set E2} (hD : MeasurableSet D)
    (a : E2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ)
    (l : E2 → StrongDual ℝ (W1p volume Ω 2)) {μ_d : E2}
    (hμ_d : μ_d = WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2])
    (u_d : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hu_d : u_d = W1p.value (primalSol a l μ_d))
    (Θ : E2 → ℝ) (hΘ_def : Θ = modelTheta D 1 (fun _ ↦ 1) u_d μ_d)
    (j : E2 → StrongDual ℝ (W1p volume Ω 2)) (hj_def : j = modelLinearJ (P := 2) D hD 1 u_d)
    (k : E2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ)
    (hk_def : k = modelBilinK (Ω := Ω) (P := 2) D hD 1) :
    let _ : NormedAddCommGroup (W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    (∀ μ, HasFDerivAt Θ (InnerProductSpace.toDual ℝ E2 (μ - μ_d)) μ) ∧ (∀ μ, j μ = j 0) ∧
    (∀ μ, k μ = k 0) ∧ (∀ μ, HasFDerivAt j (0 : E2 →L[ℝ] StrongDual ℝ (W1p volume Ω 2)) μ) ∧
    (∀ μ, HasFDerivAt k (0 : E2 →L[ℝ] (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ)) μ) ∧
    (∀ μ v w, k μ v w = k μ w v) ∧ (∀ μ, 1 ≤ reducedCost Θ j k a l μ) ∧
    reducedCost Θ j k a l (WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]) <
      reducedCost Θ j k a l (WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4]) := by
  intro _ _ _ _; let μ_d₀ : E2 := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
  let μ₁ : E2 := WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4]
  have hΘ_eq : ∀ ν, Θ ν = (1 / 2 : ℝ) * (∑ i : Fin 2, (1 : ℝ) * (ν i - μ_d i) ^ 2) +
      ((1 : ℝ) / 2 * (∫ x in D ∩ (Ω : Set E2), (u_d x) ^ 2) + 1) := fun ν ↦ by
    rw [hΘ_def, modelTheta_apply, add_assoc]
  have hj_c : ∀ μ, j μ = j 0 := fun μ ↦ by rw [hj_def, modelLinearJ_def]
  have hk_c : ∀ μ, k μ = k 0 := fun μ ↦ by rw [hk_def, modelBilinK_def]
  refine ⟨fun μ ↦ (hasFDerivAt_constTikhonovTheta _ μ_d μ).congr_of_eventuallyEq
      (Eventually.of_forall hΘ_eq), hj_c, hk_c,
    fun μ ↦ (hasFDerivAt_const (j 0) μ).congr_of_eventuallyEq (Eventually.of_forall hj_c),
    fun μ ↦ (hasFDerivAt_const (k 0) μ).congr_of_eventuallyEq (Eventually.of_forall hk_c),
    fun μ v w ↦ by rw [hk_def]; exact modelBilinK_symm D hD 1 μ v w, fun μ ↦ ?_, ?_⟩
  · rw [hΘ_def, hj_def, hk_def]
    exact one_le_modelReducedCost D hD zero_le_one (fun _ ↦ zero_le_one) u_d μ_d a l μ
  · have hMis : ∀ ν, reducedCost Θ j k a l ν = (1 / 2 : ℝ) * (∫ x in D ∩ (Ω : Set E2),
        (W1p.value (primalSol a l ν) x - u_d x) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin 2, (1 : ℝ) * (ν i - μ_d i) ^ 2) + 1 := fun ν ↦ by
      rw [reducedCost_apply, ← quadCost_apply, hΘ_def, hj_def, hk_def, modelQuadCost_eq_misfit]
    have hJh_d : reducedCost Θ j k a l μ_d₀ = 1 := by
      have hμ_eq : μ_d₀ = μ_d := hμ_d.symm; rw [hMis, hμ_eq, hu_d]; simp
    have hSumEq : (∑ i : Fin 2, (1 : ℝ) * (μ₁ i - μ_d i) ^ 2) = 1 / 8 := by
      rw [hμ_d, Fin.sum_univ_two]; norm_num [μ₁]
    have hIntNn : 0 ≤ ∫ x in D ∩ (Ω : Set E2), (W1p.value (primalSol a l μ₁) x - u_d x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hMis μ₁]
private lemma abstract_trrb_assembly {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {μa μb μ_d : E2} {Θ : E2 → ℝ} {j : E2 → StrongDual ℝ V}
    {k a : E2 → V →L[ℝ] V →L[ℝ] ℝ} {l : E2 → StrongDual ℝ V}
    {da : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)} {dl : E2 →L[ℝ] StrongDual ℝ V} {c_ref C_l C_da : ℝ}
    (hμa : μa = WithLp.toLp 2 ![(1 : ℝ), 1]) (hμb : μb = WithLp.toLp 2 ![(2 : ℝ), 2])
    (hBox : ∀ i : Fin 2, μa i ≤ μb i) (hc_ref : 0 < c_ref) (hC_l : 0 ≤ C_l) (hC_da : 0 ≤ C_da)
    (hda_bd : ∀ ν : E2, ‖da ν‖ ≤ C_da * ‖ν‖) (hk_symm : ∀ μ (v w : V), k μ v w = k μ w v)
    (hj_eq : ∀ μ : E2, j μ = j 0) (hk_eq : ∀ μ : E2, k μ = k 0)
    (hj_diff : ∀ μ : E2, HasFDerivAt j (0 : E2 →L[ℝ] StrongDual ℝ V) μ)
    (hk_diff : ∀ μ : E2, HasFDerivAt k (0 : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) μ)
    (hΘDiff : ∀ μ, HasFDerivAt Θ (InnerProductSpace.toDual ℝ E2 (μ - μ_d)) μ)
    (haDiff : ∀ μ, HasFDerivAt a da μ) (hlDiff : ∀ μ, HasFDerivAt l dl μ)
    (hlBd : ∀ μ ∈ trBox μa μb, ‖l μ‖ ≤ C_l)
    (hUC : ∀ μ ∈ trBox μa μb, (∀ v : V, c_ref * ‖v‖ * ‖v‖ ≤ a μ v v) ∧ IsCoercive (a μ))
    (hLow : ∀ μ, 1 ≤ reducedCost Θ j k a l μ)
    (hGap : reducedCost Θ j k a l (WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]) <
      reducedCost Θ j k a l (WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4])) :
    (∀ μ ∈ trBox μa μb, IsCoercive (a μ)) ∧
    (∃ (uBar : V) (μBar : E2), μBar ∈ trBox μa μb ∧ (∀ v, a μBar uBar v = l μBar v) ∧
      ∀ u μ, μ ∈ trBox μa μb → (∀ v, a μ u v = l μ v) →
        quadCost Θ j k uBar μBar ≤ quadCost Θ j k u μ) ∧
    (∀ μ, 1 ≤ reducedCost Θ j k a l μ) ∧
    ∃ (da₀ : E2 →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (dl₀ : E2 →L[ℝ] StrongDual ℝ V) (gradJh : E2 → E2),
      (∀ μ ∈ trBox μa μb, HasFDerivAt (primalSol a l) (primalSens a l da₀ dl₀ μ) μ ∧
        HasFDerivAt (dualSol a j k l) (dualSens a j k l da₀ 0 0 dl₀ μ) μ ∧
        HasGradientAt (reducedCost Θ j k a l) (gradJh μ) μ) ∧
      ∃ (Jred ΔJ : ℕ → E2 → ℝ) (gradJr : ℕ → E2 → E2) (μ : ℕ → E2) (δ : ℕ → ℝ),
        focResidual μa μb gradJh (μ 0) ≠ 0 ∧
        IsTRRBRun (reducedCost Θ j k a l) gradJh μa μb
          (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2) Jred ΔJ gradJr μ δ ∧
        (∀ n, ∀ x ∈ trBox μa μb, 0 < Jred n x) ∧ (∀ n, (1 / 2 : ℝ) < δ n) ∧
        UniformEquicontinuousOn (fun n x ↦ trErrorRatio (ΔJ n) (Jred n) x) (trBox μa μb) ∧
        ∃ μCrit ∈ trBox μa μb, MapClusterPt μCrit atTop μ ∧
          focResidual μa μb gradJh μCrit = 0 ∧
          ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradJh μCrit, ν - μCrit⟫_ℝ := by
  subst hμa hμb
  let gradJh (μ : E2) := reducedGradVec (primalSol a l μ) (dualSol a j k l μ)
    (InnerProductSpace.toDual ℝ E2 (μ - μ_d)) 0 dl 0 da
  obtain ⟨L_H, hLH, hGD, hGL⟩ := exists_uniform_reducedHessian_lip hc_ref hC_l hC_da hda_bd hk_symm
    hj_eq hk_eq hj_diff hk_diff hΘDiff haDiff hlDiff hlBd hUC
  exact ⟨fun μ hμ ↦ (hUC μ hμ).2, exists_globalMin_stateConstrained hBox
      (fun μ _ ↦ (hΘDiff μ).continuousAt.continuousWithinAt) (fun μ _ ↦
        (hj_diff μ).continuousAt.continuousWithinAt) (fun μ _ ↦
        (hk_diff μ).continuousAt.continuousWithinAt) (fun μ _ ↦
        (haDiff μ).continuousAt.continuousWithinAt) (fun μ _ ↦
        (hlDiff μ).continuousAt.continuousWithinAt) (fun μ hμ ↦ (hUC μ hμ).2),
    hLow, da, dl, gradJh, fun μ hμ ↦ ⟨hasFDerivAt_primalSol (hUC μ hμ).2 (haDiff μ) (hlDiff μ),
      hasFDerivAt_dualSol (hUC μ hμ).2 (haDiff μ) (hj_diff μ) (hk_diff μ) (hlDiff μ), hGD μ hμ⟩,
    trrb_run_of_smooth_lower_bounded rfl rfl hLH hLow hGD hGL hGap⟩
/-- End-to-end PDE-constrained optimization witness on `Ω = B(0, 1) ⊂ ℝ²` (`W^{1,2}(Ω)`,
`μ ∈ [1, 2]²`, Robin diffusion `κ_μ = μ_0`, `c_μ⁻¹ = μ_1`, `u_out = 5`, misfit + Tikhonov + 1):
coercivity, minimizer, sensitivities, `1 ≤ Ĵ(μ)`, and `IsTRRBRun` convergence (Theorem 3.8). -/
theorem unitDisk_robinPDE_optimization_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let _ : NormedAddCommGroup (W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ) := inferInstance
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedLipschitzDomain_ball_fin_two
    let μa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let μb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
    let κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun μ _ ↦ μ 0
    let c_rob : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun μ _ ↦ (μ 1)⁻¹
    let hκ : ∀ μ, ContinuousOn (κ μ) (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      fun _ ↦ continuousOn_const
    let hc : ∀ μ, ContinuousOn (fun x ↦ (c_rob μ x)⁻¹)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := fun μ ↦
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ ((μ 1)⁻¹)⁻¹).continuousOn
    let f₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      W1p.value (constOneW1p Ω hΩ.isBounded)
    let u_out : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (5 : ℝ) • euclideanFrontierTraceL hΩ (constOneW1p Ω hΩ.isBounded)
    let a := robinDiffusionBilin hΩ κ hκ c_rob hc
    let l := robinSourceLinear hΩ c_rob hc (fun _ ↦ f₀) u_out
    let μ_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
    let u_d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      W1p.value (primalSol a l μ_d)
    let D : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    let hD : MeasurableSet D := Ω.isOpen.measurableSet
    let Θ := modelTheta D 1 (fun _ ↦ 1) u_d μ_d
    let j := modelLinearJ (P := 2) D hD 1 u_d
    let k := modelBilinK (Ω := Ω) (P := 2) D hD 1
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬FiniteDimensional ℝ (W1p volume Ω 2) ∧ constOneW1p Ω hΩ.isBounded ≠ 0 ∧ u_out ≠ 0 ∧
      (∀ i, μa i ≤ μb i) ∧ (∃ (θa : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (compA : Fin 2 → W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ),
        IsParamSeparableBilin a θa compA) ∧ (∃ (θl : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (compL : Fin 2 → StrongDual ℝ (W1p volume Ω 2)), IsParamSeparableLinear l θl compL) ∧
      (∀ μ ∈ trBox μa μb, IsCoercive (a μ)) ∧
      (∃ (uBar : W1p volume Ω 2) (μBar : EuclideanSpace ℝ (Fin 2)), μBar ∈ trBox μa μb ∧
        (∀ v, a μBar uBar v = l μBar v) ∧ ∀ u μ, μ ∈ trBox μa μb → (∀ v, a μ u v = l μ v) →
          quadCost Θ j k uBar μBar ≤ quadCost Θ j k u μ) ∧ (∀ μ, 1 ≤ reducedCost Θ j k a l μ) ∧
      ∃ (da : EuclideanSpace ℝ (Fin 2) →L[ℝ] (W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ))
        (dl : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (W1p volume Ω 2))
        (gradJh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (∀ μ ∈ trBox μa μb, HasFDerivAt (primalSol a l) (primalSens a l da dl μ) μ ∧
          HasFDerivAt (dualSol a j k l) (dualSens a j k l da 0 0 dl μ) μ ∧
          HasGradientAt (reducedCost Θ j k a l) (gradJh μ) μ) ∧
        ∃ (Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
          (gradJr : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (μ : ℕ → EuclideanSpace ℝ (Fin 2)) (δ : ℕ → ℝ), focResidual μa μb gradJh (μ 0) ≠ 0 ∧
          IsTRRBRun (reducedCost Θ j k a l) gradJh μa μb
            (1 / 4) (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) (1 / 2) Jred ΔJ gradJr μ δ ∧
          (∀ n, ∀ x ∈ trBox μa μb, 0 < Jred n x) ∧ (∀ n, (1 / 2 : ℝ) < δ n) ∧
          UniformEquicontinuousOn (fun n x ↦ trErrorRatio (ΔJ n) (Jred n) x) (trBox μa μb) ∧
          ∃ μCrit ∈ trBox μa μb, MapClusterPt μCrit atTop μ ∧
            focResidual μa μb gradJh μCrit = 0 ∧
            ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradJh μCrit, ν - μCrit⟫_ℝ := by
  intro Ω _ _ _ _ hΩ μa μb κ c_rob hκ hc f₀ u_out a l μ_d u_d D hD Θ j k
  have hconn : IsConnected (Ω : Set E2) :=
    ⟨⟨0, Metric.mem_ball_self one_pos⟩, (convex_ball (0 : E2) 1).isPreconnected⟩
  have hrc := robin_const_operators_props hΩ rfl rfl (fun _ _ ↦ rfl) (fun μ _ ↦ inv_inv (μ 1))
    hκ hc f₀ u_out a (robinDiffusionBilin_apply hΩ κ hκ c_rob hc)
    (fun _ hκp hcp ↦ isCoercive_robinDiffusionBilin hΩ κ hκ c_rob hc hconn hκp hcp) l
    (robinSourceLinear_apply hΩ c_rob hc (fun _ ↦ f₀) u_out)
  rcases hrc with ⟨hBox, θa, compA, θl, compL, c_ref, C_l, hSepA, hSepL, hPsdA, hc_ref, hCl,
    hRefBd, hlBd, hθa, hθl⟩
  have hsp := separable_pair_diff_and_coerc rfl rfl hθa hθl hSepA hSepL hPsdA hc_ref hRefBd
  rcases hsp with ⟨da, dl, C_da, hCda, hda_bd, hUnifCoerc, haDiff, hlDiff⟩
  have hmc := model_cost_ops_props hD a l rfl u_d rfl Θ rfl j rfl k rfl
  rcases hmc with ⟨hΘDiff, hjEq, hkEq, hjDiff, hkDiff, hkSymm, hLow, hGap⟩
  have habs := abstract_trrb_assembly rfl rfl hBox hc_ref hCl hCda hda_bd hkSymm hjEq hkEq hjDiff
    hkDiff hΘDiff haDiff hlDiff hlBd hUnifCoerc hLow hGap
  rcases habs with ⟨hCoercAll, hMin, hLowOut, da₀, dl₀, gradJh, hSens, hRunAll⟩
  exact ⟨hconn, TauCeti.W1p.not_finiteDimensional (mu := volume) (p := 2) hconn.nonempty,
    constOneW1p_ne_zero hΩ.isBounded hconn.nonempty,
    smul_ne_zero (by norm_num) (euclideanFrontierTraceL_constOneW1p_ne_zero hΩ hconn.nonempty),
    hBox, ⟨θa, compA, hSepA⟩, ⟨θl, compL, hSepL⟩, hCoercAll, hMin, hLowOut,
    da₀, dl₀, gradJh, hSens, hRunAll⟩
end UnitDiskRobinPDEWitness
end Papers.arxiv_2012_11653
