module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "On Lagrange
   multiplier theorems for non-smooth optimization for a large class of variational models in
   Banach spaces", arXiv:2007.02772v3, https://arxiv.org/abs/2007.02772. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_02772.GeneralizedSubgradient
public import Papers.arxiv_2007_02772.EqualityConstraints
public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Nonsmooth Lagrange Multiplier Theorem for Equality and Inequality Constraints

This module formalizes under standard Lean axioms the nonsmooth Lagrange multiplier theory for
optimization problems subject to both equality and convex-cone inequality constraints in Banach
spaces from Fabio Silva Botelho, *On Lagrange multiplier theorems for non-smooth optimization for
a large class of variational models in Banach spaces* (`arXiv:2007.02772v3`):

1. **Convex-cone order properties**: for any real normed space `Z₂` and any `C : ConvexCone ℝ Z₂`
   (without extra pointedness or properness hypotheses), `-C + interior (-C) ⊆ interior (-C)`,
   positive scalar invariance of `-C` and `interior (-C)`, and strict negativity `zStar z < 0` for
   `z ∈ interior (-C)` and nonzero `zStar : StrongDual ℝ Z₂` nonnegative on `C`.
2. **Linearized cone directional stationarity**: under Fréchet differentiability of `G₁, G₂`,
   local Lipschitz continuity of `F`, surjectivity and radial Lipschitz continuity of `G₁'(u₀)`,
   and Slater's linearized interior condition `G₁'(u₀) φ₀ = 0 ∧ G₂'(u₀) φ₀ ∈ interior (-C)`,
   every direction `φ` solving `G₁'(u₀) φ = 0` and `G₂'(u₀) φ = v - λ G₂(u₀)` (`v ∈ -C`,
   `0 ≤ λ`) satisfies `0 ≤ seqClarkeDirDeriv F u₀ φ`.
3. **Geometric Hahn–Banach separation and Lagrange multiplier rules**: convexity, nonempty
   interior, and origin-boundary separation of the epigraphical-constraint set in
   `ℝ × Z₁ × Z₂`, yielding normal-form multipliers `z₁Star : StrongDual ℝ Z₁` and
   `z₂Star : StrongDual ℝ Z₂` with dual-cone positivity `∀ z ∈ C, 0 ≤ z₂Star z`, complementary
   slackness `z₂Star (G₂ u₀) = 0`, and generalized stationarity in both Clarke subdifferential
   and sequential generalized subgradient forms.
4. **Slater-sharpness counterexample and infinite-dimensional Banach witness**: failure of normal
   Lagrange multipliers when Slater's condition is omitted on `ℝ × ℝ`, together with a joint
   infinite-dimensional witness on `(ℓ²(ℕ, ℝ), ℓ²(ℕ, ℝ), ℓ^∞(ℕ, ℝ))` featuring a nonsmooth
   objective and nonlinear equality constraint.

## Main declarations

- `Papers.arxiv_2007_02772.neg_cone_add_interior_mem_interior`,
  `Papers.arxiv_2007_02772.apply_neg_of_mem_interior_neg_cone`,
  `Papers.arxiv_2007_02772.smul_mem_neg_cone_of_pos`,
  `Papers.arxiv_2007_02772.smul_mem_interior_neg_cone_of_pos`.
- `Papers.arxiv_2007_02772.seqClarkeDirDeriv_nonneg_of_linearized_cone`,
  `Papers.arxiv_2007_02772.exists_lagrangeMultiplier_eq_ineq_constraints`,
  `Papers.arxiv_2007_02772.zero_mem_clarkeSubdiff_add_adjoints_of_eq_ineq_constraints`,
  `Papers.arxiv_2007_02772.exists_seqSubgradient_lagrangeMultiplier_eq_constraints`,
  `Papers.arxiv_2007_02772.exists_seqSubgradient_lagrangeMultiplier_eq_ineq_constraints`.
- `Papers.arxiv_2007_02772.not_exists_lagrangeMultiplier_without_slater`.
- `Papers.arxiv_2007_02772.LInfSeq`, `Papers.arxiv_2007_02772.not_finiteDimensional_lInfSeq`,
  `Papers.arxiv_2007_02772.lInfNonnegCone`, `Papers.arxiv_2007_02772.l2ToLInfNegCoordZero`,
  `Papers.arxiv_2007_02772.exists_lagrangeMultiplier_l2_linfty_witness`.

## Source correspondence

Anchored to `main.tex`, Section 3 (lines 267–395):

- Theorem 3.1 (`main.tex:270–291`): `smul_mem_neg_cone_of_pos`, `smul_mem_interior_neg_cone_of_pos`,
  `neg_cone_add_interior_mem_interior`, `apply_neg_of_mem_interior_neg_cone`,
  `exists_lagrangeMultiplier_eq_ineq_constraints`,
  `zero_mem_clarkeSubdiff_add_adjoints_of_eq_ineq_constraints`,
  `exists_seqSubgradient_lagrangeMultiplier_eq_constraints`, and
  `exists_seqSubgradient_lagrangeMultiplier_eq_ineq_constraints`.
- `main.tex:293–355` (linearized cone directional stationarity via Lyusternik curves and Slater
  perturbation): `seqClarkeDirDeriv_nonneg_of_linearized_cone`.
- `main.tex:357–393` (geometric Hahn–Banach separation on `ℝ × Z₁ × Z₂` and positivity of the
  leading multiplier `β`): proved via `epigraphConstraintSet` inside
  `exists_lagrangeMultiplier_eq_ineq_constraints`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set
open scoped Topology NNReal Pointwise ENNReal

namespace Papers.arxiv_2007_02772

/-! ### Part 1: Convex-Cone Order Properties -/

section ConvexConeOrder

variable {Z₂ : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- Positive scalar invariance of `-(C : Set Z₂)` for any convex cone `C : ConvexCone ℝ Z₂`. -/
theorem smul_mem_neg_cone_of_pos (C : ConvexCone ℝ Z₂) {a : ℝ} (ha : 0 < a) {z : Z₂}
    (hz : z ∈ -(C : Set Z₂)) : a • z ∈ -(C : Set Z₂) := by
  rw [Set.mem_neg] at hz ⊢
  rw [← smul_neg]
  exact C.smul_mem ha hz

/-- Positive scalar invariance of `interior (-(C : Set Z₂))` for any `C : ConvexCone ℝ Z₂`. -/
theorem smul_mem_interior_neg_cone_of_pos (C : ConvexCone ℝ Z₂) {a : ℝ} (ha : 0 < a) {z : Z₂}
    (hz : z ∈ interior (-(C : Set Z₂))) : a • z ∈ interior (-(C : Set Z₂)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨a * r, mul_pos ha hr, fun w hw ↦ ?_⟩)
  have hw_div : a⁻¹ • w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have h1 : a⁻¹ • w - z = a⁻¹ • (w - a • z) := by
      rw [smul_sub, inv_smul_smul₀ ha.ne']
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (inv_mul_lt_iff₀ ha).mpr hw
  have hmem := smul_mem_neg_cone_of_pos C ha (hball hw_div)
  rwa [smul_inv_smul₀ ha.ne'] at hmem

/-- Addition compatibility for the cone order induced by `-(C : Set Z₂)`: adding an element of
`-(C : Set Z₂)` to an element of `interior (-(C : Set Z₂))` remains in
`interior (-(C : Set Z₂))`. -/
theorem neg_cone_add_interior_mem_interior (C : ConvexCone ℝ Z₂) {z₁ z₂ : Z₂}
    (hz₁ : z₁ ∈ -(C : Set Z₂)) (hz₂ : z₂ ∈ interior (-(C : Set Z₂))) :
    z₁ + z₂ ∈ interior (-(C : Set Z₂)) := by
  let U : Set Z₂ := (fun w ↦ z₁ + w) '' interior (-(C : Set Z₂))
  have hU_open : IsOpen U :=
    (Homeomorph.addLeft z₁).isOpenMap _ isOpen_interior
  have hU_sub : U ⊆ -(C : Set Z₂) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwC : -w ∈ C := Set.mem_neg.mp (interior_subset hw)
    rw [Set.mem_neg, neg_add]
    exact C.add_mem (Set.mem_neg.mp hz₁) hwC
  exact interior_maximal hU_sub hU_open ⟨z₂, hz₂, rfl⟩

/-- Strict dual pairing property on `interior (-(C : Set Z₂))`: if `z ∈ interior (-(C : Set Z₂))`,
`zStar : StrongDual ℝ Z₂` is nonnegative on `C`, and `zStar ≠ 0`, then `zStar z < 0`. -/
theorem apply_neg_of_mem_interior_neg_cone (C : ConvexCone ℝ Z₂) {z : Z₂}
    (hz : z ∈ interior (-(C : Set Z₂))) {zStar : StrongDual ℝ Z₂}
    (hpos : ∀ w ∈ C, 0 ≤ zStar w) (hne : zStar ≠ 0) :
    zStar z < 0 := by
  have hex : ∃ u : Z₂, 0 < zStar u := by
    by_contra! hle
    apply hne
    ext v
    have h1 := hle v
    have h2 := hle (-v)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  obtain ⟨u, hu⟩ := hex
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let δ : ℝ := r / (2 * (‖u‖ + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hmem_ball : z + δ • u ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    calc
      δ * ‖u‖ ≤ δ * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = r / 2 := by dsimp [δ]; field_simp
      _ < r := half_lt_self hr
  have hnegC : -(z + δ • u) ∈ C := Set.mem_neg.mp (hball hmem_ball)
  have hnonneg : 0 ≤ zStar (-(z + δ • u)) := hpos _ hnegC
  rw [map_neg, map_add, map_smul, smul_eq_mul] at hnonneg
  nlinarith [mul_pos hδ hu]

end ConvexConeOrder

/-! ### Part 2: Linearized Cone Directional Stationarity -/

section LinearizedConeStationarity

private lemma tendsto_inv_smul_fderiv_remainder_nhdsGT
    {U Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {G₂ : U → Z₂} {u₀ φa : U} {ψ₀ : ℝ → U} {K₁ : ℝ}
    (hDiff₂ : Differentiable ℝ G₂) (hK₁ : 0 < K₁)
    (hψ_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖ψ₀ t‖ ≤ K₁) :
    Tendsto (fun t : ℝ ↦
      t⁻¹ • (G₂ (u₀ + (t • φa + t ^ 2 • ψ₀ t)) - G₂ u₀ - t • fderiv ℝ G₂ u₀ φa))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let δ : ℝ → U := fun t ↦ t • φa + t ^ 2 • ψ₀ t
  have htψ_zero : Tendsto (fun t : ℝ ↦ t • ψ₀ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun t : ℝ ↦ t * K₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t * K₁) := continuous_id.mul continuous_const
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlin
    filter_upwards [hψ_ev, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
    have ht_pos : 0 < t := ht0
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left ht ht_pos.le
  have hδ_zero : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • φa) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t • φa) := continuous_id.smul continuous_const
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ t • (t • ψ₀ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.smul htψ_zero
    have hδ_eq : δ = fun t ↦ t • φa + t • (t • ψ₀ t) := by
      ext t; dsimp [δ]; rw [sq, mul_smul]
    rw [hδ_eq]
    simpa using h1.add h2
  have hnorm_δ_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖δ t‖ ≤ t * (‖φa‖ + K₁) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hψ_ev] with t ⟨ht0, ht1⟩ htψ
    have htsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht0.le ht1.le
    calc
      ‖δ t‖ ≤ ‖t • φa‖ + ‖t ^ 2 • ψ₀ t‖ := norm_add_le _ _
      _ = t * ‖φa‖ + t ^ 2 * ‖ψ₀ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (sq_nonneg t)]
      _ ≤ t * ‖φa‖ + t * K₁ := add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left htψ (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_right htsq hK₁.le))
      _ = t * (‖φa‖ + K₁) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let c : ℝ := η / (2 * (‖φa‖ + K₁ + 1))
  have hc_pos : 0 < c := div_pos hη (by positivity)
  have hfderiv_o := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hDiff₂ u₀).hasFDerivAt) hc_pos
  have hev_o : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t)‖ ≤ c * ‖δ t‖ :=
    hδ_zero.eventually hfderiv_o
  have hev_tψ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖fderiv ℝ G₂ u₀ (t • ψ₀ t)‖ < η / 2 := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖fderiv ℝ G₂ u₀ (t • ψ₀ t)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((fderiv ℝ G₂ u₀).continuous.tendsto 0).comp htψ_zero |>.norm
    exact hlim.eventually (Iio_mem_nhds (half_pos hη))
  filter_upwards [hev_o, hnorm_δ_le, hev_tψ,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hto htδ httψ ht0
  have ht_pos : 0 < t := ht0
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hr₁_split :
      t⁻¹ • (G₂ (u₀ + δ t) - G₂ u₀ - t • fderiv ℝ G₂ u₀ φa) =
        t⁻¹ • (G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t)) +
          fderiv ℝ G₂ u₀ (t • ψ₀ t) := by
    have hfδ : fderiv ℝ G₂ u₀ (δ t) =
        t • fderiv ℝ G₂ u₀ φa + t • fderiv ℝ G₂ u₀ (t • ψ₀ t) := by
      change fderiv ℝ G₂ u₀ (t • φa + t ^ 2 • ψ₀ t) = _
      rw [map_add, map_smul, show t ^ 2 = t * t from sq t, mul_smul, map_smul]
    have hsub : G₂ (u₀ + δ t) - G₂ u₀ - t • fderiv ℝ G₂ u₀ φa =
        (G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t)) +
          t • fderiv ℝ G₂ u₀ (t • ψ₀ t) := by
      rw [hfδ]; abel
    rw [hsub, smul_add, inv_smul_smul₀ ht_pos.ne']
  have hrem1 : ‖t⁻¹ • (G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t))‖ ≤ η / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc
      t⁻¹ * ‖G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t)‖
        ≤ t⁻¹ * (c * (t * (‖φa‖ + K₁))) :=
          mul_le_mul_of_nonneg_left
            (hto.trans (mul_le_mul_of_nonneg_left htδ hc_pos.le))
            (inv_nonneg.mpr ht_pos.le)
      _ = c * (‖φa‖ + K₁) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (t⁻¹) c, mul_assoc c (t⁻¹) t,
            inv_mul_cancel₀ ht_pos.ne', mul_one]
      _ ≤ c * (‖φa‖ + K₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = η / 2 := by dsimp [c]; field_simp
  have htri : ‖t⁻¹ • (G₂ (u₀ + δ t) - G₂ u₀ - t • fderiv ℝ G₂ u₀ φa)‖ ≤
      ‖t⁻¹ • (G₂ (u₀ + δ t) - G₂ u₀ - fderiv ℝ G₂ u₀ (δ t))‖ +
        ‖fderiv ℝ G₂ u₀ (t • ψ₀ t)‖ := by
    rw [hr₁_split]
    exact norm_add_le _ _
  linarith

/-- First-order directional stationarity on the linearized equality-and-cone tangent set: at a
local minimizer `u₀` of `F` on `{u | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)}` satisfying Slater's
linearized interior qualification, every direction `φ : U` solving `fderiv ℝ G₁ u₀ φ = 0` and
`fderiv ℝ G₂ u₀ φ = v - lam • G₂ u₀` (`v ∈ -C`, `0 ≤ lam`) has
`0 ≤ seqClarkeDirDeriv F u₀ φ`. -/
theorem seqClarkeDirDeriv_nonneg_of_linearized_cone
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂)
    {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂)))
    {φ : U} {v : Z₂} {lam : ℝ}
    (hv : v ∈ -(C : Set Z₂)) (hlam : 0 ≤ lam)
    (hφ₁ : fderiv ℝ G₁ u₀ φ = 0)
    (hφ₂ : fderiv ℝ G₂ u₀ φ = v - lam • G₂ u₀) :
    0 ≤ seqClarkeDirDeriv F u₀ φ := by
  obtain ⟨φ₀, hφ₀₁, hφ₀₂⟩ := hSlater
  obtain ⟨rM, hrM, hballM⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hMin)
  have hnonneg_combo : ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
      0 ≤ seqClarkeDirDeriv F u₀ (a • φ₀ + (1 - a) • φ) := fun a ⟨ha0, ha1⟩ ↦ by
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
    let φa : U := a • φ₀ + (1 - a) • φ
    have hφa₁ : fderiv ℝ G₁ u₀ φa = 0 := by
      simp [φa, map_add, map_smul, hφ₀₁, hφ₁]
    obtain ⟨ε₀, hε₀, K₁, hK₁, ψ₀, hψ₀⟩ :=
      exists_lyusternik_quad_curve hFeas₁ hDiff₁ hSurj₁ hLipDeriv₁ hφa₁
    let lam₀ : ℝ := (1 - a) * lam
    have hlam₀ : 0 ≤ lam₀ := mul_nonneg h1a_pos.le hlam
    let v₀ : Z₂ := a • fderiv ℝ G₂ u₀ φ₀ + (1 - a) • v
    have hv₀_int : v₀ ∈ interior (-(C : Set Z₂)) := by
      have ha_int := smul_mem_interior_neg_cone_of_pos C ha0 hφ₀₂
      have h1a_neg := smul_mem_neg_cone_of_pos C h1a_pos hv
      simpa [v₀, add_comm] using neg_cone_add_interior_mem_interior C h1a_neg ha_int
    have hφa₂ : fderiv ℝ G₂ u₀ φa = v₀ - lam₀ • G₂ u₀ := by
      simp only [φa, v₀, lam₀, map_add, map_smul, hφ₂, smul_sub, mul_smul]
      abel
    let δ : ℝ → U := fun t ↦ t • φa + t ^ 2 • ψ₀ t
    have hψ_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖ψ₀ t‖ ≤ K₁ := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with t ⟨ht0, htε⟩
      exact (hψ₀ t (by rwa [abs_of_pos ht0])).1
    have hδ_zero : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlin : Tendsto (fun t : ℝ ↦ t * (‖φa‖ + K₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ t * (‖φa‖ + K₁)) := continuous_id.mul continuous_const
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlin
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hψ_ev] with t ⟨ht0, ht1⟩ htψ
      have htsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht0.le ht1.le
      calc
        ‖δ t‖ ≤ ‖t • φa‖ + ‖t ^ 2 • ψ₀ t‖ := norm_add_le _ _
        _ = t * ‖φa‖ + t ^ 2 * ‖ψ₀ t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (sq_nonneg t)]
        _ ≤ t * ‖φa‖ + t * K₁ := add_le_add le_rfl
          ((mul_le_mul_of_nonneg_left htψ (sq_nonneg t)).trans
            (mul_le_mul_of_nonneg_right htsq hK₁.le))
        _ = t * (‖φa‖ + K₁) := by ring
    let r₁ : ℝ → Z₂ := fun t ↦ G₂ (u₀ + δ t) - G₂ u₀ - t • fderiv ℝ G₂ u₀ φa
    have hr₁_div : Tendsto (fun t : ℝ ↦ t⁻¹ • r₁ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_smul_fderiv_remainder_nhdsGT hDiff₂ hK₁ hψ_ev
    have hv₀_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        v₀ + t⁻¹ • r₁ t ∈ interior (-(C : Set Z₂)) := by
      have hlim : Tendsto (fun t : ℝ ↦ v₀ + t⁻¹ • r₁ t) (𝓝[>] (0 : ℝ)) (𝓝 v₀) := by
        simpa using tendsto_const_nhds.add hr₁_div
      exact hlim.eventually (isOpen_interior.mem_nhds hv₀_int)
    have hlam₀_one_pos : 0 < lam₀ + 1 := by linarith
    have h1tlam_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < 1 - t * lam₀ := by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hlam₀_one_pos)] with t ⟨ht0, ht_inv⟩
      have ht_prod : t * (lam₀ + 1) < 1 :=
        (mul_lt_mul_of_pos_right ht_inv hlam₀_one_pos).trans_eq
          (inv_mul_cancel₀ hlam₀_one_pos.ne')
      nlinarith [ht0.le]
    have hcurve_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u₀ + δ t ∈ Metric.ball u₀ rM := by
      have hlim : Tendsto (fun t : ℝ ↦ u₀ + δ t) (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
        simpa using tendsto_const_nhds.add hδ_zero
      exact hlim.eventually (Metric.ball_mem_nhds u₀ hrM)
    have hF_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        F u₀ ≤ F (u₀ + t • φa + t ^ 2 • ψ₀ t) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀, hv₀_ev, h1tlam_ev, hcurve_ball] with
        t ⟨ht0, htε⟩ hv₀t h1t hball_t
      have htε_abs : |t| < ε₀ := by rwa [abs_of_pos ht0]
      have hG₁_zero : G₁ (u₀ + δ t) = 0 := by
        dsimp [δ]; rw [← add_assoc]; exact (hψ₀ t htε_abs).2
      have hG₂_mem : G₂ (u₀ + δ t) ∈ -(C : Set Z₂) := by
        have hdecomp : G₂ (u₀ + δ t) =
            (1 - t * lam₀) • G₂ u₀ + t • (v₀ + t⁻¹ • r₁ t) := by
          dsimp [r₁]
          rw [hφa₂, smul_add, smul_inv_smul₀ ht0.ne', sub_smul, one_smul, mul_smul, smul_sub]
          abel
        rw [hdecomp]
        exact interior_subset (neg_cone_add_interior_mem_interior C
          (smul_mem_neg_cone_of_pos C h1t hFeas₂)
          (smul_mem_interior_neg_cone_of_pos C ht0 hv₀t))
      have hshift : u₀ + t • φa + t ^ 2 • ψ₀ t = u₀ + δ t := by dsimp [δ]; abel
      rw [hshift]
      exact hballM (Metric.mem_ball.mp hball_t) ⟨hG₁_zero, hG₂_mem⟩
    exact nonneg_seqClarkeDirDeriv_of_quadratic_perturbation hLip ⟨K₁, hψ_ev⟩ hF_ev
  have hpath : Tendsto (fun a : ℝ ↦ a • φ₀ + (1 - a) • φ) (𝓝[>] (0 : ℝ)) (𝓝 φ) := by
    have hc : Continuous (fun a : ℝ ↦ a • φ₀ + (1 - a) • φ) :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h0 : Tendsto (fun a : ℝ ↦ a • φ₀ + (1 - a) • φ) (𝓝 (0 : ℝ)) (𝓝 φ) := by
      simpa using hc.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_val : Tendsto (fun a : ℝ ↦ seqClarkeDirDeriv F u₀ (a • φ₀ + (1 - a) • φ))
      (𝓝[>] (0 : ℝ)) (𝓝 (seqClarkeDirDeriv F u₀ φ)) :=
    ((continuous_seqClarkeDirDeriv hLip).tendsto φ).comp hpath
  exact ge_of_tendsto hlim_val
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun a ha ↦ hnonneg_combo a ha)

end LinearizedConeStationarity

/-! ### Part 3: Geometric Hahn–Banach Separation and Theorem 3.1 -/

section InequalityLagrangeMultipliers

/-- Epigraphical-constraint set `A ⊆ ℝ × Z₁ × Z₂` used in the geometric Hahn–Banach separation
proof of the nonsmooth equality-and-inequality Lagrange multiplier theorem. -/
private def epigraphConstraintSet
    {U Z₁ Z₂ : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂) (F : U → ℝ) (G₁ : U → Z₁) (G₂ : U → Z₂) (u₀ : U) :
    Set (ℝ × Z₁ × Z₂) :=
  {p : ℝ × Z₁ × Z₂ | ∃ (φ : U) (r : ℝ) (v : Z₂) (lam : ℝ),
    0 ≤ r ∧ v ∈ -(C : Set Z₂) ∧ 0 ≤ lam ∧
      p = (seqClarkeDirDeriv F u₀ φ + r, fderiv ℝ G₁ u₀ φ,
        fderiv ℝ G₂ u₀ φ - v + lam • G₂ u₀)}

private lemma convex_epigraphConstraintSet
    {U Z₁ Z₂ : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂) {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀) :
    Convex ℝ (epigraphConstraintSet C F G₁ G₂ u₀) := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hp₁
  rcases hp₁ with ⟨φ₁, r₁, v₁, lam₁, hr₁, hv₁, hlam₁, rfl⟩
  rcases hp₂ with ⟨φ₂, r₂, v₂, lam₂, hr₂, hv₂, hlam₂, rfl⟩
  let φ : U := a • φ₁ + b • φ₂
  have hconv : seqClarkeDirDeriv F u₀ φ ≤
      a * seqClarkeDirDeriv F u₀ φ₁ + b * seqClarkeDirDeriv F u₀ φ₂ :=
    (convexOn_seqClarkeDirDeriv hLip).2 trivial trivial ha hb hab
  let r : ℝ := (a * seqClarkeDirDeriv F u₀ φ₁ + b * seqClarkeDirDeriv F u₀ φ₂ -
      seqClarkeDirDeriv F u₀ φ) + (a * r₁ + b * r₂)
  have hr : 0 ≤ r := add_nonneg (sub_nonneg.mpr hconv)
    (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂))
  let v : Z₂ := a • v₁ + b • v₂
  have hv : v ∈ -(C : Set Z₂) := by
    rw [Set.mem_neg] at hv₁ hv₂ ⊢
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact C.add_mem (C.smul_mem ha_pos hv₁) (C.smul_mem hb_pos hv₂)
  let lam : ℝ := a * lam₁ + b * lam₂
  have hlam : 0 ≤ lam := add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)
  refine ⟨φ, r, v, lam, hr, hv, hlam, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [r]
    change a * (seqClarkeDirDeriv F u₀ φ₁ + r₁) + b * (seqClarkeDirDeriv F u₀ φ₂ + r₂) =
      seqClarkeDirDeriv F u₀ φ + ((a * seqClarkeDirDeriv F u₀ φ₁ +
        b * seqClarkeDirDeriv F u₀ φ₂ - seqClarkeDirDeriv F u₀ φ) + (a * r₁ + b * r₂))
    ring
  · dsimp [φ]
    simp [map_add, map_smul]
  · dsimp [φ, v, lam]
    change a • (fderiv ℝ G₂ u₀ φ₁ - v₁ + lam₁ • G₂ u₀) +
        b • (fderiv ℝ G₂ u₀ φ₂ - v₂ + lam₂ • G₂ u₀) =
      fderiv ℝ G₂ u₀ (a • φ₁ + b • φ₂) - (a • v₁ + b • v₂) +
        (a * lam₁ + b * lam₂) • G₂ u₀
    simp only [map_add, map_smul, smul_add, smul_sub, add_smul, mul_smul]
    abel

private lemma nonempty_interior_epigraphConstraintSet
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂) {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    (interior (epigraphConstraintSet C F G₁ G₂ u₀)).Nonempty := by
  obtain ⟨φ₀, -, hφ₀₂⟩ := hSlater
  obtain ⟨KF, hKF⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hLip
  obtain ⟨L, hL, hpre⟩ := (fderiv ℝ G₁ u₀).exists_preimage_norm_le hSurj₁
  let w₀ : Z₂ := -fderiv ℝ G₂ u₀ φ₀
  obtain ⟨δC, hδC, hballC⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hφ₀₂)
  have hw₀_ball : Metric.ball w₀ δC ⊆ (C : Set Z₂) := fun z hz ↦ by
    have hneg_mem : -z ∈ Metric.ball (fderiv ℝ G₂ u₀ φ₀) δC := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : -z - fderiv ℝ G₂ u₀ φ₀ = -(z - w₀) := by dsimp [w₀]; abel
      rw [heq, norm_neg]
      exact hz
    have hnn : -(-z) ∈ C := Set.mem_neg.mp (hballC hneg_mem)
    rw [neg_neg] at hnn
    exact hnn
  let M₁ : ℝ := (KF + 1) * L + 1
  let M₂ : ℝ := (‖fderiv ℝ G₂ u₀‖ + 1) * L + 1
  have hM₁_pos : 0 < M₁ := by
    have hKF0 := hKF.nonneg
    positivity
  have hM₂_pos : 0 < M₂ := by positivity
  let ρ : ℝ := min 1 (min (1 / M₁) (min (δC / 2) (δC / (2 * M₂))))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min (div_pos zero_lt_one hM₁_pos)
    (lt_min (half_pos hδC) (div_pos hδC (by positivity))))
  refine ⟨((2 : ℝ), (0 : Z₁), w₀), mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨ρ, hρ, fun p hp ↦ ?_⟩)⟩
  rcases p with ⟨s, z₁, z₂⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  rcases hp with ⟨hs_dist_raw, hz_pair⟩
  rw [Prod.dist_eq, max_lt_iff] at hz_pair
  rcases hz_pair with ⟨hz₁_raw, hz₂_raw⟩
  have hs_dist : |s - 2| < ρ := by simpa [Real.dist_eq] using hs_dist_raw
  have hz₁_norm : ‖z₁‖ < ρ := by simpa [dist_zero_right] using hz₁_raw
  have hz₂_dist : ‖z₂ - w₀‖ < ρ := by simpa [dist_eq_norm] using hz₂_raw
  obtain ⟨φ, hφ_eq, hφ_norm⟩ := hpre z₁
  have hs_gt_one : 1 < s := by
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have h1 := (abs_lt.mp hs_dist).1
    linarith
  have hdir_le : seqClarkeDirDeriv F u₀ φ ≤ 1 := by
    have hρ_M₁ : ρ ≤ 1 / M₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hKF0 := hKF.nonneg
    calc
      seqClarkeDirDeriv F u₀ φ ≤ |seqClarkeDirDeriv F u₀ φ| := le_abs_self _
      _ ≤ KF * ‖φ‖ := abs_seqClarkeDirDeriv_le hKF φ
      _ ≤ KF * (L * ‖z₁‖) := mul_le_mul_of_nonneg_left hφ_norm hKF0
      _ ≤ M₁ * ‖z₁‖ := by
        dsimp [M₁]
        nlinarith [norm_nonneg z₁, hL.le]
      _ ≤ M₁ * (1 / M₁) :=
        mul_le_mul_of_nonneg_left (hz₁_norm.le.trans hρ_M₁) hM₁_pos.le
      _ = 1 := mul_one_div_cancel hM₁_pos.ne'
  let r : ℝ := s - seqClarkeDirDeriv F u₀ φ
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let v : Z₂ := fderiv ℝ G₂ u₀ φ - z₂
  have hv_mem : v ∈ -(C : Set Z₂) := by
    rw [Set.mem_neg, neg_sub]
    apply hw₀_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : z₂ - fderiv ℝ G₂ u₀ φ - w₀ = (z₂ - w₀) - fderiv ℝ G₂ u₀ φ := by abel
    rw [hsplit]
    have hρ_δ2 : ρ ≤ δC / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hρ_M₂ : ρ ≤ δC / (2 * M₂) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hG₂φ : ‖fderiv ℝ G₂ u₀ φ‖ ≤ δC / 2 := by
      calc
        ‖fderiv ℝ G₂ u₀ φ‖ ≤ ‖fderiv ℝ G₂ u₀‖ * ‖φ‖ := (fderiv ℝ G₂ u₀).le_opNorm φ
        _ ≤ ‖fderiv ℝ G₂ u₀‖ * (L * ‖z₁‖) :=
          mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
        _ ≤ M₂ * ‖z₁‖ := by
          dsimp [M₂]
          nlinarith [norm_nonneg z₁, hL.le, norm_nonneg (fderiv ℝ G₂ u₀)]
        _ ≤ M₂ * (δC / (2 * M₂)) :=
          mul_le_mul_of_nonneg_left (hz₁_norm.le.trans hρ_M₂) hM₂_pos.le
        _ = δC / 2 := by field_simp
    calc
      ‖(z₂ - w₀) - fderiv ℝ G₂ u₀ φ‖ ≤ ‖z₂ - w₀‖ + ‖fderiv ℝ G₂ u₀ φ‖ := norm_sub_le _ _
      _ < δC / 2 + δC / 2 := by linarith [hz₂_dist.trans_le hρ_δ2]
      _ = δC := add_halves δC
  refine ⟨φ, r, v, 0, hr, hv_mem, le_rfl, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [r]; ring
  · exact hφ_eq.symm
  · dsimp [v]; simp

private lemma zero_notMem_interior_epigraphConstraintSet
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂) {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    ((0 : ℝ), (0 : Z₁), (0 : Z₂)) ∉ interior (epigraphConstraintSet C F G₁ G₂ u₀) :=
  fun h0 ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let η : ℝ := ρ / 2
    have hη : 0 < η := half_pos hρ
    have hmem : (-η, (0 : Z₁), (0 : Z₂)) ∈ Metric.ball (0, 0, 0) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη]
        exact half_lt_self hρ
      · simpa using hρ
    rcases hball hmem with ⟨φ, r, v, lam, hr, hv, hlam, heq⟩
    have hs_eq : -η = seqClarkeDirDeriv F u₀ φ + r := congrArg Prod.fst heq
    have hz₁_eq : fderiv ℝ G₁ u₀ φ = 0 := (congrArg (Prod.fst ∘ Prod.snd) heq).symm
    have hz₂_eq : (0 : Z₂) = fderiv ℝ G₂ u₀ φ - v + lam • G₂ u₀ :=
      congrArg (Prod.snd ∘ Prod.snd) heq
    have hφ₂_eq : fderiv ℝ G₂ u₀ φ = v - lam • G₂ u₀ := by
      calc
        fderiv ℝ G₂ u₀ φ = (fderiv ℝ G₂ u₀ φ - v + lam • G₂ u₀) + v - lam • G₂ u₀ := by abel
        _ = v - lam • G₂ u₀ := by rw [← hz₂_eq, zero_add]
    have hnonneg := seqClarkeDirDeriv_nonneg_of_linearized_cone C hFeas₁ hFeas₂ hMin
      hDiff₁ hDiff₂ hLip hSurj₁ hLipDeriv₁ hSlater hv hlam hz₁_eq hφ₂_eq
    linarith

private lemma exists_separated_linear_functional_epigraphConstraintSet
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂) {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    ∃ (β : ℝ) (ζ₁ : StrongDual ℝ Z₁) (ζ₂ : StrongDual ℝ Z₂),
      (β ≠ 0 ∨ ζ₁ ≠ 0 ∨ ζ₂ ≠ 0) ∧
      (∀ (φ : U) (r : ℝ) (v : Z₂) (lam : ℝ),
        0 ≤ r → v ∈ -(C : Set Z₂) → 0 ≤ lam →
          0 ≤ β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
            ζ₂ (fderiv ℝ G₂ u₀ φ - v + lam • G₂ u₀)) ∧
      (∀ (φ : U) (r lam : ℝ), 0 ≤ r → 0 ≤ lam →
        0 ≤ β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
          ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀)) := by
  let A : Set (ℝ × Z₁ × Z₂) := epigraphConstraintSet C F G₁ G₂ u₀
  obtain ⟨Λ₀, hΛ₀_ne, hΛ₀_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_epigraphConstraintSet C hLip)
    (zero_notMem_interior_epigraphConstraintSet C hFeas₁ hFeas₂ hMin hDiff₁ hDiff₂ hLip
      hSurj₁ hLipDeriv₁ hSlater)
    (nonempty_interior_epigraphConstraintSet C hLip hSurj₁ hSlater)
  let Λ : StrongDual ℝ (ℝ × Z₁ × Z₂) := -Λ₀
  have hΛ_ne : Λ ≠ 0 := neg_ne_zero.mpr hΛ₀_ne
  have hΛ_nonneg : ∀ p ∈ A, 0 ≤ Λ p := fun p hp ↦ by
    have h1 := hΛ₀_le p hp
    have h0 : Λ₀ ((0 : ℝ), (0 : Z₁), (0 : Z₂)) = 0 := map_zero Λ₀
    rw [h0] at h1
    change 0 ≤ -Λ₀ p
    linarith
  let inZ₁ : Z₁ →L[ℝ] ℝ × Z₁ × Z₂ :=
    (0 : Z₁ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Z₁).prod (0 : Z₁ →L[ℝ] Z₂))
  let inZ₂ : Z₂ →L[ℝ] ℝ × Z₁ × Z₂ :=
    (0 : Z₂ →L[ℝ] ℝ).prod ((0 : Z₂ →L[ℝ] Z₁).prod (ContinuousLinearMap.id ℝ Z₂))
  let β : ℝ := Λ (1, 0, 0)
  let ζ₁ : StrongDual ℝ Z₁ := Λ.comp inZ₁
  let ζ₂ : StrongDual ℝ Z₂ := Λ.comp inZ₂
  have hΛ_decomp : ∀ (s : ℝ) (z₁ : Z₁) (z₂ : Z₂),
      Λ (s, z₁, z₂) = β * s + ζ₁ z₁ + ζ₂ z₂ := fun s z₁ z₂ ↦ by
    have hp : (s, z₁, z₂) = s • (1, (0 : Z₁), (0 : Z₂)) + inZ₁ z₁ + inZ₂ z₂ :=
      Prod.ext (by simp [inZ₁, inZ₂]) (Prod.ext (by simp [inZ₁, inZ₂]) (by simp [inZ₁, inZ₂]))
    rw [hp, map_add, map_add, map_smul, smul_eq_mul, mul_comm s]
    rfl
  have hnot_all_zero : β ≠ 0 ∨ ζ₁ ≠ 0 ∨ ζ₂ ≠ 0 := by
    by_contra! hall
    apply hΛ_ne
    refine DFunLike.ext _ _ fun ⟨s, z₁, z₂⟩ ↦ ?_
    rw [hΛ_decomp, hall.1, hall.2.1, hall.2.2]
    simp
  have hmain_ineq : ∀ (φ : U) (r : ℝ) (v : Z₂) (lam : ℝ),
      0 ≤ r → v ∈ -(C : Set Z₂) → 0 ≤ lam →
        0 ≤ β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
          ζ₂ (fderiv ℝ G₂ u₀ φ - v + lam • G₂ u₀) := fun φ r v lam hr hv hlam ↦ by
    rw [← hΛ_decomp]
    exact hΛ_nonneg _ ⟨φ, r, v, lam, hr, hv, hlam, rfl⟩
  obtain ⟨φ₀, -, hφ₀₂⟩ := hSlater
  let w₀ : Z₂ := -fderiv ℝ G₂ u₀ φ₀
  have hw₀C : w₀ ∈ C := Set.mem_neg.mp (interior_subset hφ₀₂)
  refine ⟨β, ζ₁, ζ₂, hnot_all_zero, hmain_ineq, fun φ r lam hr hlam ↦ ?_⟩
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
        ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀) + ε * ζ₂ w₀ := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    have hε_pos : 0 < ε := hε
    have hv_mem : -(ε • w₀) ∈ -(C : Set Z₂) := by
      rw [Set.mem_neg, neg_neg]; exact C.smul_mem hε_pos hw₀C
    have h := hmain_ineq φ r (-(ε • w₀)) lam hr hv_mem hlam
    have hlin : ζ₂ (fderiv ℝ G₂ u₀ φ - -(ε • w₀) + lam • G₂ u₀) =
        ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀) + ε * ζ₂ w₀ := by
      rw [sub_neg_eq_add, add_right_comm, map_add, map_smul, smul_eq_mul]
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦
      β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
        ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀) + ε * ζ₂ w₀) (𝓝[>] (0 : ℝ))
      (𝓝 (β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
        ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀))) := by
    have hc : Continuous (fun ε : ℝ ↦
        β * (seqClarkeDirDeriv F u₀ φ + r) + ζ₁ (fderiv ℝ G₁ u₀ φ) +
          ζ₂ (fderiv ℝ G₂ u₀ φ + lam • G₂ u₀) + ε * ζ₂ w₀) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim hev

/-- **Lagrange Multiplier Theorem for Nonsmooth Optimization with Equality and Inequality
Constraints**: let `U` and `Z₁` be real Banach spaces, `Z₂` be a real normed space, and
`C : ConvexCone ℝ Z₂`. Assume `u₀ : U` satisfies `G₁ u₀ = 0`, `G₂ u₀ ∈ -(C : Set Z₂)`, and is a
local minimizer of `F : U → ℝ` on `{u | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)}`, where `G₁, G₂` are
Fréchet differentiable, `F` is locally Lipschitz at `u₀`, `fderiv ℝ G₁ u₀` is surjective and
radially Lipschitz around `u₀`, and Slater's linearized interior condition holds. Then there exist
`uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀`, `z₁Star : StrongDual ℝ Z₁`, and
`z₂Star : StrongDual ℝ Z₂` satisfying dual-cone nonnegativity `∀ z ∈ C, 0 ≤ z₂Star z`,
complementary slackness `z₂Star (G₂ u₀) = 0`, and generalized stationarity
`uStar + adjointCLM (fderiv ℝ G₁ u₀) z₁Star + adjointCLM (fderiv ℝ G₂ u₀) z₂Star = 0`. -/
theorem exists_lagrangeMultiplier_eq_ineq_constraints
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂)
    {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    ∃ uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀,
      ∃ z₁Star : StrongDual ℝ Z₁, ∃ z₂Star : StrongDual ℝ Z₂,
        (∀ z ∈ C, 0 ≤ z₂Star z) ∧
        z₂Star (G₂ u₀) = 0 ∧
        uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star +
          VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star = 0 ∧
        ∀ φ : U,
          uStar φ + z₁Star (fderiv ℝ G₁ u₀ φ) + z₂Star (fderiv ℝ G₂ u₀ φ) = 0 := by
  obtain ⟨β, ζ₁, ζ₂, hnot_all_zero, hmain_ineq, hmain_zero_v⟩ :=
    exists_separated_linear_functional_epigraphConstraintSet C hFeas₁ hFeas₂ hMin
      hDiff₁ hDiff₂ hLip hSurj₁ hLipDeriv₁ hSlater
  obtain ⟨φ₀, hφ₀₁, hφ₀₂⟩ := hSlater
  have hζ₂_pos : ∀ z ∈ C, 0 ≤ ζ₂ z := fun z hz ↦ by
    by_contra! hneg
    have hv_mem : -((-ζ₂ z)⁻¹ • z) ∈ -(C : Set Z₂) := by
      rw [Set.mem_neg, neg_neg]
      exact C.smul_mem (inv_pos.mpr (neg_pos.mpr hneg)) hz
    have hineq := hmain_ineq 0 0 (-((-ζ₂ z)⁻¹ • z)) 0 le_rfl hv_mem le_rfl
    rw [seqClarkeDirDeriv_zero, add_zero, mul_zero, map_zero, map_zero, zero_add, zero_add,
      map_zero, zero_sub, neg_neg, zero_smul, add_zero, map_smul, smul_eq_mul] at hineq
    have hval : (-ζ₂ z)⁻¹ * ζ₂ z = -1 := by
      have hne : ζ₂ z ≠ 0 := hneg.ne
      field_simp
    linarith
  have hβ_nonneg : 0 ≤ β := by
    have h1 := hmain_zero_v 0 1 0 zero_le_one le_rfl
    simpa using h1
  have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
    have hζ₂_zero : ζ₂ = 0 := by
      by_contra hζ₂_ne
      have hneg_φ₀ : ζ₂ (fderiv ℝ G₂ u₀ φ₀) < 0 :=
        apply_neg_of_mem_interior_neg_cone C hφ₀₂ hζ₂_pos hζ₂_ne
      let c : ℝ := (-ζ₂ (fderiv ℝ G₂ u₀ φ₀))⁻¹
      have h := hmain_zero_v (c • φ₀) 0 0 le_rfl le_rfl
      rw [hβ0, zero_mul, zero_add, map_smul, hφ₀₁, smul_zero, map_zero, zero_add, zero_smul,
        add_zero, map_smul, map_smul, smul_eq_mul] at h
      have hcval : c * ζ₂ (fderiv ℝ G₂ u₀ φ₀) = -1 := by
        dsimp [c]
        have hne : ζ₂ (fderiv ℝ G₂ u₀ φ₀) ≠ 0 := hneg_φ₀.ne
        field_simp
      linarith
    have hζ₁_zero : ζ₁ = 0 := by
      ext z₁
      obtain ⟨φ, hφ⟩ := hSurj₁ (-z₁)
      have h1 := hmain_zero_v φ 0 0 le_rfl le_rfl
      rw [hβ0, zero_mul, zero_add, hζ₂_zero, zero_apply, add_zero, hφ, map_neg] at h1
      obtain ⟨φ', hφ'⟩ := hSurj₁ z₁
      have h2 := hmain_zero_v φ' 0 0 le_rfl le_rfl
      rw [hβ0, zero_mul, zero_add, hζ₂_zero, zero_apply, add_zero, hφ'] at h2
      simp only [zero_apply]
      linarith
    rcases hnot_all_zero with h | h | h
    · exact h hβ0
    · exact h hζ₁_zero
    · exact h hζ₂_zero
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg hβ_ne.symm
  let z₁Star : StrongDual ℝ Z₁ := β⁻¹ • ζ₁
  let z₂Star : StrongDual ℝ Z₂ := β⁻¹ • ζ₂
  have hz₂_pos : ∀ z ∈ C, 0 ≤ z₂Star z := fun z hz ↦
    mul_nonneg (inv_nonneg.mpr hβ_pos.le) (hζ₂_pos z hz)
  have hz₂_compl : z₂Star (G₂ u₀) = 0 := by
    have hle : z₂Star (G₂ u₀) ≤ 0 := by
      have hneg_mem : -G₂ u₀ ∈ C := Set.mem_neg.mp hFeas₂
      have h := hz₂_pos (-G₂ u₀) hneg_mem
      rw [map_neg] at h
      linarith
    have hge : 0 ≤ z₂Star (G₂ u₀) := by
      by_contra! hlt
      have hζlt : ζ₂ (G₂ u₀) < 0 := by
        dsimp [z₂Star] at hlt
        rw [smul_apply, smul_eq_mul] at hlt
        nlinarith [inv_pos.mpr hβ_pos]
      let lam : ℝ := (-ζ₂ (G₂ u₀))⁻¹
      have hlam_pos : 0 < lam := inv_pos.mpr (neg_pos.mpr hζlt)
      have h := hmain_zero_v 0 0 lam le_rfl hlam_pos.le
      rw [seqClarkeDirDeriv_zero, add_zero, mul_zero, map_zero, map_zero, zero_add, zero_add,
        map_zero, zero_add, map_smul, smul_eq_mul] at h
      have hval : lam * ζ₂ (G₂ u₀) = -1 := by
        dsimp [lam]
        have hne : ζ₂ (G₂ u₀) ≠ 0 := hζlt.ne
        field_simp
      linarith
    exact le_antisymm hle hge
  let uStar : StrongDual ℝ U :=
    -(VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star +
      VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star)
  have huStar_mem : uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀ := by
    rw [mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv hLip]
    intro φ
    have h0 := hmain_zero_v φ 0 0 le_rfl le_rfl
    rw [add_zero, zero_smul, add_zero] at h0
    have hscaled := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hβ_pos.le)
    rw [mul_zero, mul_add, mul_add, inv_mul_cancel_left₀ hβ_pos.ne'] at hscaled
    have happly : uStar φ = -(z₁Star (fderiv ℝ G₁ u₀ φ) + z₂Star (fderiv ℝ G₂ u₀ φ)) := by
      simp [uStar]
    have h1 : z₁Star (fderiv ℝ G₁ u₀ φ) = β⁻¹ * ζ₁ (fderiv ℝ G₁ u₀ φ) := rfl
    have h2 : z₂Star (fderiv ℝ G₂ u₀ φ) = β⁻¹ * ζ₂ (fderiv ℝ G₂ u₀ φ) := rfl
    linarith
  have hsum : uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star +
      VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star = 0 := by
    dsimp [uStar]
    abel
  refine ⟨uStar, huStar_mem, z₁Star, z₂Star, hz₂_pos, hz₂_compl, hsum, fun φ ↦ ?_⟩
  have hφ := DFunLike.congr_fun hsum φ
  simpa [add_apply, VariationalAnalysis.adjointCLM_apply_apply] using hφ

/-- Pointwise-sum inclusion form of `exists_lagrangeMultiplier_eq_ineq_constraints`. -/
theorem zero_mem_clarkeSubdiff_add_adjoints_of_eq_ineq_constraints
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂)
    {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    ∃ z₁Star : StrongDual ℝ Z₁, ∃ z₂Star : StrongDual ℝ Z₂,
      (0 : StrongDual ℝ U) ∈ VariationalAnalysis.clarkeSubdiff F u₀ +
        {VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star} +
        {VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star} ∧
      (∀ z ∈ C, 0 ≤ z₂Star z) ∧
      z₂Star (G₂ u₀) = 0 := by
  obtain ⟨uStar, huStar, z₁Star, z₂Star, hz₂_pos, hz₂_compl, hsum, -⟩ :=
    exists_lagrangeMultiplier_eq_ineq_constraints C hFeas₁ hFeas₂ hMin hDiff₁ hDiff₂ hLip
      hSurj₁ hLipDeriv₁ hSlater
  refine ⟨z₁Star, z₂Star, ?_, hz₂_pos, hz₂_compl⟩
  exact Set.mem_add.mpr
    ⟨uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star,
      Set.mem_add.mpr ⟨uStar, huStar, _, rfl, rfl⟩, _, rfl, hsum⟩

/-- Sequential generalized subgradient form of `exists_lagrangeMultiplier_eq_constraints`: the
multiplier equation holds with `uStar` directly characterized by
`∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u₀ φ`. -/
theorem exists_seqSubgradient_lagrangeMultiplier_eq_constraints
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : U → ℝ} {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hMin : IsLocalMinOn F {u : U | G u = 0} u₀)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖) :
    ∃ uStar : StrongDual ℝ U,
      (∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u₀ φ) ∧
      ∃ z₀Star : StrongDual ℝ Z,
        uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G u₀) z₀Star = 0 ∧
        ∀ φ : U, uStar φ + z₀Star (fderiv ℝ G u₀ φ) = 0 := by
  obtain ⟨uStar, huStar, z₀Star, hsum, happly⟩ :=
    exists_lagrangeMultiplier_eq_constraints hFeas hMin hLip hDiff hSurj hLipDeriv
  exact ⟨uStar, (mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv hLip).mp huStar,
    z₀Star, hsum, happly⟩

/-- Sequential generalized subgradient form of `exists_lagrangeMultiplier_eq_ineq_constraints`:
the equality-and-inequality multiplier rule holds with `uStar` directly characterized by
`∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u₀ φ`. -/
theorem exists_seqSubgradient_lagrangeMultiplier_eq_ineq_constraints
    {U Z₁ Z₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (C : ConvexCone ℝ Z₂)
    {F : U → ℝ} {G₁ : U → Z₁} {G₂ : U → Z₂} {u₀ : U}
    (hFeas₁ : G₁ u₀ = 0)
    (hFeas₂ : G₂ u₀ ∈ -(C : Set Z₂))
    (hMin : IsLocalMinOn F {u : U | G₁ u = 0 ∧ G₂ u ∈ -(C : Set Z₂)} u₀)
    (hDiff₁ : Differentiable ℝ G₁)
    (hDiff₂ : Differentiable ℝ G₂)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hSurj₁ : Function.Surjective (fderiv ℝ G₁ u₀))
    (hLipDeriv₁ : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖)
    (hSlater : ∃ φ₀ : U, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
      fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set Z₂))) :
    ∃ uStar : StrongDual ℝ U,
      (∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u₀ φ) ∧
      ∃ z₁Star : StrongDual ℝ Z₁, ∃ z₂Star : StrongDual ℝ Z₂,
        (∀ z ∈ C, 0 ≤ z₂Star z) ∧
        z₂Star (G₂ u₀) = 0 ∧
        uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star +
          VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star = 0 ∧
        ∀ φ : U,
          uStar φ + z₁Star (fderiv ℝ G₁ u₀ φ) + z₂Star (fderiv ℝ G₂ u₀ φ) = 0 := by
  obtain ⟨uStar, huStar, z₁Star, z₂Star, hz₂_pos, hz₂_compl, hsum, happly⟩ :=
    exists_lagrangeMultiplier_eq_ineq_constraints C hFeas₁ hFeas₂ hMin hDiff₁ hDiff₂ hLip
      hSurj₁ hLipDeriv₁ hSlater
  exact ⟨uStar, (mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv hLip).mp huStar,
    z₁Star, z₂Star, hz₂_pos, hz₂_compl, hsum, happly⟩

end InequalityLagrangeMultipliers

/-! ### Part 4: Slater Sharpness Counterexample and Infinite-Dimensional Banach Witness -/

section SlaterSharpnessAndWitness

/-- **Sharpness of Slater's linearized interior condition**: on `U = ℝ × ℝ`, `Z₁ = ℝ`, `Z₂ = ℝ`,
with `C = ConvexCone.positive ℝ ℝ`, `F p = p.1`, `G₁ p = p.2`, `G₂ p = p.1 ^ 2`, and `u₀ = (0, 0)`,
every hypothesis of `exists_lagrangeMultiplier_eq_ineq_constraints` holds except Slater's
condition, and no normal-form multipliers `(z₁Star, z₂Star)` exist. -/
theorem not_exists_lagrangeMultiplier_without_slater :
    let C : ConvexCone ℝ ℝ := ConvexCone.positive ℝ ℝ
    let F : ℝ × ℝ → ℝ := Prod.fst
    let G₁ : ℝ × ℝ → ℝ := Prod.snd
    let G₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
    let u₀ : ℝ × ℝ := (0, 0)
    G₁ u₀ = 0 ∧
      G₂ u₀ ∈ -(C : Set ℝ) ∧
      IsLocalMinOn F {u : ℝ × ℝ | G₁ u = 0 ∧ G₂ u ∈ -(C : Set ℝ)} u₀ ∧
      Differentiable ℝ G₁ ∧
      Differentiable ℝ G₂ ∧
      VariationalAnalysis.IsLocallyLipschitzAt F u₀ ∧
      Function.Surjective (fderiv ℝ G₁ u₀) ∧
      (∃ α > 0, ∃ K > 0, ∀ φ : ℝ × ℝ, ‖φ‖ < α →
        ‖fderiv ℝ G₁ (u₀ + φ) - fderiv ℝ G₁ u₀‖ ≤ K * ‖φ‖) ∧
      ¬ (∃ φ₀ : ℝ × ℝ, fderiv ℝ G₁ u₀ φ₀ = 0 ∧
          fderiv ℝ G₂ u₀ φ₀ ∈ interior (-(C : Set ℝ))) ∧
      ¬ (∃ uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀,
          ∃ z₁Star : StrongDual ℝ ℝ, ∃ z₂Star : StrongDual ℝ ℝ,
            uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G₁ u₀) z₁Star +
              VariationalAnalysis.adjointCLM (fderiv ℝ G₂ u₀) z₂Star = 0) := by
  dsimp only
  let fstCLM : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfderiv_G₁ : ∀ p : ℝ × ℝ, fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) p = sndCLM :=
    fun p ↦ sndCLM.hasFDerivAt.fderiv
  have hfderiv_G₂_zero : fderiv ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0, 0) = 0 := by
    refine HasFDerivAt.fderiv ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with h hh
    have hh_lt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hh1 : |h.1| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le h
    change ‖((0 : ℝ) + h.1) ^ 2 - (0 : ℝ) ^ 2 - 0‖ ≤ c * ‖h‖
    rw [zero_add, sub_zero, show (0 : ℝ) ^ 2 = 0 by ring, sub_zero, Real.norm_eq_abs, abs_sq]
    calc
      h.1 ^ 2 = |h.1| ^ 2 := (sq_abs _).symm
      _ ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh1 2
      _ = ‖h‖ * ‖h‖ := sq ‖h‖
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)
  refine ⟨rfl, ?_, ?_, sndCLM.differentiable, differentiable_fst.pow 2, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun p hp ↦ ?_)
    have hp1_nonpos : p.1 ^ 2 ≤ 0 := by
      have hm : -(p.1 ^ 2) ∈ ConvexCone.positive ℝ ℝ := Set.mem_neg.mp hp.2
      rw [ConvexCone.mem_positive] at hm
      linarith
    have hp1_zero : p.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hp1_nonpos (sq_nonneg p.1))
    simp [hp1_zero]
  · rw [VariationalAnalysis.isLocallyLipschitzAt_iff]
    refine ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr ⟨zero_le_one, Set.univ,
      Filter.univ_mem, fun y _ z _ ↦ ?_⟩⟩
    simpa [one_mul, Real.norm_eq_abs] using norm_fst_le (y - z)
  · rw [hfderiv_G₁]
    exact fun r ↦ ⟨(0, r), rfl⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun φ _ ↦ ?_⟩
    rw [hfderiv_G₁, hfderiv_G₁, sub_self, norm_zero]
    positivity
  · rintro ⟨φ₀, -, hφ₀₂⟩
    rw [hfderiv_G₂_zero, zero_apply] at hφ₀₂
    have hneg_Ici : -(ConvexCone.positive ℝ ℝ : Set ℝ) = Iic (0 : ℝ) := by
      ext x
      simp [ConvexCone.coe_positive]
    rw [hneg_Ici, interior_Iic, Set.mem_Iio] at hφ₀₂
    exact lt_irrefl 0 hφ₀₂
  · rintro ⟨uStar, huStar, z₁Star, z₂Star, hsum⟩
    have hclarke : VariationalAnalysis.clarkeSubdiff (Prod.fst : ℝ × ℝ → ℝ) (0, 0) = {fstCLM} :=
      fstCLM.hasStrictFDerivAt.clarkeSubdiff_eq_singleton
    rw [hclarke, Set.mem_singleton_iff] at huStar
    rw [huStar, hfderiv_G₁, hfderiv_G₂_zero, VariationalAnalysis.adjointCLM_zero,
      zero_apply, add_zero] at hsum
    have hval := DFunLike.congr_fun hsum (1, 0)
    simp [fstCLM, sndCLM, add_apply] at hval

/-- The real Banach sequence space `ℓ^∞(ℕ, ℝ)` of bounded real sequences, used as the infinite-
dimensional inequality-constraint target space. -/
abbrev LInfSeq : Type := lp (fun _ : ℕ ↦ ℝ) ⊤

/-- `LInfSeq = ℓ^∞(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lInfSeq : ¬ FiniteDimensional ℝ LInfSeq := fun hfd ↦ by
  let _ : FiniteDimensional ℝ LInfSeq := hfd
  have : Finite ℕ := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := ⊤)).finite
  exact _root_.not_finite ℕ

/-- The coordinatewise nonnegative cone `{z : LInfSeq | ∀ n : ℕ, 0 ≤ z n}` in `ℓ^∞(ℕ, ℝ)`. -/
def lInfNonnegCone : ConvexCone ℝ LInfSeq where
  carrier := {z : LInfSeq | ∀ n : ℕ, 0 ≤ z n}
  smul_mem' _ hc _ hz n := mul_nonneg hc.le (hz n)
  add_mem' _ hx _ hy n := add_nonneg (hx n) (hy n)

/-- Definitional unfolding of `lInfNonnegCone`. -/
theorem lInfNonnegCone_def :
    (lInfNonnegCone : Set LInfSeq) = {z : LInfSeq | ∀ n : ℕ, 0 ≤ z n} := rfl

/-- Coordinatewise characterization of membership in `lInfNonnegCone`. -/
@[simp, grind =]
theorem mem_lInfNonnegCone_iff {z : LInfSeq} :
    z ∈ lInfNonnegCone ↔ ∀ n : ℕ, 0 ≤ z n := Iff.rfl

/-- Continuous linear inequality-constraint operator `L2Seq →L[ℝ] LInfSeq` sending `u` to the
constant sequence `n ↦ -u 0`. -/
def l2ToLInfNegCoordZero : L2Seq →L[ℝ] LInfSeq :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun _ ↦ -u 0, ⟨|u 0|, by rintro _ ⟨_, rfl⟩; simp⟩⟩
      map_add' := fun u v ↦ by ext n; change -(u 0 + v 0) = -u 0 + -v 0; ring
      map_smul' := fun c u ↦ by ext n; change -(c * u 0) = c * -u 0; ring }
    1
    (fun u ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg u) fun _ ↦ ?_
      change |-u 0| ≤ ‖u‖
      rw [abs_neg]
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 0)

/-- Definitional unfolding of `l2ToLInfNegCoordZero`. -/
theorem l2ToLInfNegCoordZero_def :
    l2ToLInfNegCoordZero =
      LinearMap.mkContinuous
        { toFun := fun u ↦ ⟨fun _ ↦ -u 0, ⟨|u 0|, by rintro _ ⟨_, rfl⟩; simp⟩⟩
          map_add' := fun u v ↦ by ext n; change -(u 0 + v 0) = -u 0 + -v 0; ring
          map_smul' := fun c u ↦ by ext n; change -(c * u 0) = c * -u 0; ring }
        1
        (fun u ↦ by
          rw [one_mul]
          refine lp.norm_le_of_forall_le (norm_nonneg u) fun _ ↦ ?_
          change |-u 0| ≤ ‖u‖
          rw [abs_neg]
          simpa [Real.norm_eq_abs] using
            lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 0) := rfl

/-- Coordinate evaluation of `l2ToLInfNegCoordZero`: `(l2ToLInfNegCoordZero u) n = -u 0`. -/
@[simp, grind =]
theorem l2ToLInfNegCoordZero_apply (u : L2Seq) (n : ℕ) :
    l2ToLInfNegCoordZero u n = -u 0 := rfl

/-- **Joint Three-Space Infinite-Dimensional Banach Witness**: on the infinite-dimensional real
Banach spaces `(L2Seq, L2Seq, LInfSeq) = (ℓ²(ℕ, ℝ), ℓ²(ℕ, ℝ), ℓ^∞(ℕ, ℝ))`, the nonsmooth locally
Lipschitz functional `l2NonsmoothObj`, the nonlinear equality constraint `l2QuadShiftMap`, and the
cone inequality constraint `l2ToLInfNegCoordZero u ∈ -lInfNonnegCone` jointly satisfy every
hypothesis of `exists_lagrangeMultiplier_eq_ineq_constraints` at `u₀ = 0` (with Slater witness
`φ₀ = lp.single 2 0 1`), yielding generalized stationarity, dual-cone positivity, and
complementary slackness. -/
theorem exists_lagrangeMultiplier_l2_linfty_witness :
    ¬ FiniteDimensional ℝ L2Seq ∧
      ¬ FiniteDimensional ℝ LInfSeq ∧
      ¬ DifferentiableAt ℝ l2NonsmoothObj 0 ∧
      l2QuadShiftMap ((2 : ℝ) • lp.single 2 0 (1 : ℝ)) ≠
        (2 : ℝ) • l2QuadShiftMap (lp.single 2 0 (1 : ℝ)) ∧
      (∃ u : L2Seq, u ≠ 0 ∧ l2QuadShiftMap u = 0 ∧
        l2ToLInfNegCoordZero u ∈ -(lInfNonnegCone : Set LInfSeq)) ∧
      (∃ φ₀ : L2Seq, fderiv ℝ l2QuadShiftMap 0 φ₀ = 0 ∧
        fderiv ℝ l2ToLInfNegCoordZero 0 φ₀ ∈ interior (-(lInfNonnegCone : Set LInfSeq))) ∧
      ∃ uStar ∈ VariationalAnalysis.clarkeSubdiff l2NonsmoothObj 0,
        ∃ z₁Star : StrongDual ℝ L2Seq, ∃ z₂Star : StrongDual ℝ LInfSeq,
          (∀ z ∈ lInfNonnegCone, 0 ≤ z₂Star z) ∧
          z₂Star (l2ToLInfNegCoordZero 0) = 0 ∧
          uStar + VariationalAnalysis.adjointCLM (fderiv ℝ l2QuadShiftMap 0) z₁Star +
            VariationalAnalysis.adjointCLM (fderiv ℝ l2ToLInfNegCoordZero 0) z₂Star = 0 ∧
          ∀ φ : L2Seq,
            uStar φ + z₁Star (fderiv ℝ l2QuadShiftMap 0 φ) +
              z₂Star (fderiv ℝ l2ToLInfNegCoordZero 0 φ) = 0 := by
  have hSlater : ∃ φ₀ : L2Seq, fderiv ℝ l2QuadShiftMap 0 φ₀ = 0 ∧
      fderiv ℝ l2ToLInfNegCoordZero 0 φ₀ ∈ interior (-(lInfNonnegCone : Set LInfSeq)) := by
    let φ₀ : L2Seq := lp.single 2 0 (1 : ℝ)
    refine ⟨φ₀, ?_, ?_⟩
    · simp [φ₀]
    · rw [l2ToLInfNegCoordZero.fderiv]
      refine mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun w hw ↦ ?_⟩)
      rw [Set.mem_neg, SetLike.mem_coe, mem_lInfNonnegCone_iff]
      intro n
      have hcoord : |w n - (-1 : ℝ)| ≤ ‖w - l2ToLInfNegCoordZero φ₀‖ := by
        have h0 : φ₀ 0 = 1 := lp.single_apply_self 2 0 1
        have happ : (w - l2ToLInfNegCoordZero φ₀) n = w n - (-1 : ℝ) := by
          simp [h0]
        rw [← happ]
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero
          (w - l2ToLInfNegCoordZero φ₀) n
      have hlt : |w n - (-1 : ℝ)| < 1 / 2 :=
        hcoord.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      have hup := (abs_lt.mp hlt).2
      change 0 ≤ (-w) n
      rw [lp.coeFn_neg, Pi.neg_apply]
      linarith
  have hFeas₂ : l2ToLInfNegCoordZero 0 ∈ -(lInfNonnegCone : Set LInfSeq) := by
    rw [map_zero, Set.mem_neg, neg_zero, SetLike.mem_coe, mem_lInfNonnegCone_iff]
    intro n
    simp
  have hMin : IsLocalMinOn l2NonsmoothObj
      {u : L2Seq | l2QuadShiftMap u = 0 ∧
        l2ToLInfNegCoordZero u ∈ -(lInfNonnegCone : Set LInfSeq)} 0 :=
    Filter.Eventually.of_forall fun u ↦ by
      change l2NonsmoothObj 0 ≤ l2NonsmoothObj u
      rw [l2NonsmoothObj_zero]
      exact l2NonsmoothObj_nonneg u
  refine ⟨not_finiteDimensional_l2Seq, not_finiteDimensional_lInfSeq,
    not_differentiableAt_l2NonsmoothObj_zero, ?_, ?_, hSlater,
    exists_lagrangeMultiplier_eq_ineq_constraints lInfNonnegCone
      l2QuadShiftMap_zero hFeas₂ hMin differentiable_l2QuadShiftMap
      l2ToLInfNegCoordZero.differentiable isLocallyLipschitzAt_l2NonsmoothObj_zero
      surjective_fderiv_l2QuadShiftMap_zero exists_lipschitz_fderiv_l2QuadShiftMap_zero hSlater⟩
  · intro hlin
    have h0 := congrArg (fun w : L2Seq ↦ w 0) hlin
    simp [l2QuadShiftMap_apply_zero, lp.single_apply] at h0
    norm_num at h0
  · refine ⟨lp.single 2 0 (1 : ℝ) - lp.single 2 1 ((1 : ℝ) ^ 2), ?_, l2QuadShiftMap_parabola 1,
      ?_⟩
    · intro h0
      have hc := congrArg (fun w : L2Seq ↦ w 0) h0
      simp [lp.single_apply] at hc
    · rw [Set.mem_neg, SetLike.mem_coe, mem_lInfNonnegCone_iff]
      intro n
      rw [lp.coeFn_neg, Pi.neg_apply, l2ToLInfNegCoordZero_apply]
      simp [lp.single_apply]

end SlaterSharpnessAndWitness

end Papers.arxiv_2007_02772
