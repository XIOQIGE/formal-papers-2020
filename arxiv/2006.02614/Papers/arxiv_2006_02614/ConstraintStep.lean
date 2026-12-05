module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.EulerLagrangeSymmetry
public import Mathlib.LinearAlgebra.Matrix.Rank

import Papers.arxiv_2006_02614.LegendreBracketCalculus

/-!
# Constraint Matrix Splitting and Single-Step Stabilization

Formalization of the single-step stabilization and matrix-splitting machinery of Section III.G
(`\label{&StabC}`) of `arXiv:2006.02614v1`: stabilization derivatives along SOELVFs, closure of the
vertical-null invariant function algebra `F̄`, the constraint matrix `Γ_{nm}`, constant-rank
pivot splitting for multiplier resolution and secondary constraint generation (`ConstraintStage`,
`HasConstantRankStepOn`), and single-step smoothness, SOELVF, and stabilization preservation, under
standard Lean axioms.

## Main declarations

- **Stabilization derivative and `F̄` closure**: `lieDerivFun_eq_of_vertNullEquivOn`,
  `lieDerivFun_soelvf_apply`, `isVertNullInvariantFunOn_add`, `isVertNullInvariantFunOn_mul`,
  `isVertNullInvariantFunOn_div`, `isVertNullNormalizerOn_add`, `isOmegaLBarKerSectionOn_add`,
  `isVertNullInvariantFunOn_lieDeriv`, `soelvfConstraintMatrix`,
  `isVertNullInvariantFunOn_gammaMatrix`.
- **Pivot block splitting and single-step invariance**: `exists_pivot_equiv_of_rank`,
  `matrix_mulVec_eq_iff_block_split`, `matrix_rightKer_basis`, `ConstraintStage`,
  `stepResolvedMultipliers`, `stepNextDrift`, `stepNextBasis`, `stepNextConstraints`,
  `HasConstantRankStepOn`, `exists_open_nhds_constantRankStep`,
  `stepResolvedMultipliers_smooth_and_inv`, `stepNextConstraints_smooth_and_inv`,
  `stepNextBasis_smooth_and_omegaLBarKer`, `stepNextDrift_smooth_and_soelvf`,
  `stepNext_stabilizes_prev_constraints`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1` (Section III.G, `\label{&StabC}`, lines 1612–1775):
- Eq. (`\label{first-order}`): `lieDerivFun_soelvf_apply`, `soelvfConstraintMatrix`.
- Eq. (`\label{2nd}`): `matrix_mulVec_eq_iff_block_split`, `stepResolvedMultipliers`,
  `stepNextDrift`, `stepNextBasis`, `stepNextConstraints`.
- Vertical-null invariance and single-step preservation: `isVertNullInvariantFunOn_lieDeriv`,
  `isVertNullInvariantFunOn_gammaMatrix`, `stepResolvedMultipliers_smooth_and_inv`,
  `stepNextConstraints_smooth_and_inv`, `stepNextBasis_smooth_and_omegaLBarKer`,
  `stepNextDrift_smooth_and_soelvf`, `stepNext_stabilizes_prev_constraints`.

## Formalization notes

- In line 1721, the paper writes `\overline{\mathbf{X}}_E^{[1]}` for
  `\overline{\mathbf{X}}_{EL}^{[1]}`; in lines 1725–1726, it prints `\mathbf{G}\gamma^{[2]}_n =
  \mathfrak{L}_{[\mathbf{G}, \overline{\mathbf{X}}_{EL}]} \mathbf{d}\gamma^{[2]}_n = 0` with an
  extraneous exterior derivative `\mathbf{d}` and `\gamma^{[2]}_n` / `\overline{\mathbf{X}}_{EL}`
  in place of `\gamma^{[1]}_n` / `\overline{\mathbf{X}}_L^{[1]}`.
  `isVertNullInvariantFunOn_lieDeriv` proves `G(X γ) = [G, X] γ + X(G γ) = 0`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff Matrix

/-! ### 1. Stabilization derivative, `F̄` closure lemmas, and constraint matrix `Γ` -/

section StabilizationAndClosure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_const_zero (u : E × E) : fderiv ℝ (0 : E × E → E × E) u = 0 :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : E × E) u).fderiv

/-- `γ ∈ F̄` has identical derivatives along vector fields equivalent mod `vertNullSubspace L`. -/
theorem lieDerivFun_eq_of_vertNullEquivOn {L : E × E → ℝ} {U : Set (E × E)}
    {P₁ P₂ : E × E → E × E} {γ : E × E → ℝ} (hγ : IsVertNullInvariantFunOn L U γ)
    (heqv : VertNullEquivOn L U P₁ P₂) {u : E × E} (hu : u ∈ U) :
    fderiv ℝ γ u (P₁ u) = fderiv ℝ γ u (P₂ u) :=
  sub_eq_zero.mp (map_sub (fderiv ℝ γ u) (P₁ u) (P₂ u) ▸
    (isVertNullInvariantFunOn_iff.mp hγ).2.2 u hu _ (vertNullEquivOn_iff.mp heqv u hu))

/-- Stabilization derivative (`\label{first-order}`): for `γ ∈ F̄` and
`X_EL = Xbar_L + ∑ m, u_coeff m • P m + G₀` with `G₀ ∈ G`,
`dγ(X_EL) = dγ(Xbar_L) + ∑ m, u_coeff m * dγ(P m)` on `U`. -/
theorem lieDerivFun_soelvf_apply {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)} {γ : E × E → ℝ}
    {X_EL Xbar_L G₀ : E × E → E × E} {P : Fin N₀ → E × E → E × E} {u_coeff : Fin N₀ → E × E → ℝ}
    (hγ : IsVertNullInvariantFunOn L U γ) (hG₀ : IsVertNullSectionOn L U G₀)
    (hX : X_EL = Xbar_L + (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀)
    {u : E × E} (hu : u ∈ U) : fderiv ℝ γ u (X_EL u) =
      fderiv ℝ γ u (Xbar_L u) + ∑ m : Fin N₀, u_coeff m u * fderiv ℝ γ u (P m u) := by
  have hG0 :=
    (isVertNullInvariantFunOn_iff.mp hγ).2.2 u hu (G₀ u) (isVertNullSectionOn_iff.mp hG₀ u hu)
  rw [hX, Pi.add_apply, Pi.add_apply, map_add, map_add, hG0, add_zero, map_sum]
  simp [map_smul, smul_eq_mul]

/-- Equivalence-modulo-`G` form of `lieDerivFun_soelvf_apply`. -/
theorem lieDerivFun_soelvf_apply_of_vertNullEquivOn {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)}
    {γ : E × E → ℝ} {X_EL Xbar_L : E × E → E × E} {P : Fin N₀ → E × E → E × E}
    {u_coeff : Fin N₀ → E × E → ℝ} (hγ : IsVertNullInvariantFunOn L U γ)
    (hX : VertNullEquivOn L U X_EL (Xbar_L + fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x))
    {u : E × E} (hu : u ∈ U) : fderiv ℝ γ u (X_EL u) =
      fderiv ℝ γ u (Xbar_L u) + ∑ m : Fin N₀, u_coeff m u * fderiv ℝ γ u (P m u) := by
  rw [lieDerivFun_eq_of_vertNullEquivOn hγ hX hu, Pi.add_apply, map_add, map_sum]
  simp [map_smul, smul_eq_mul]

/-- Restriction of `IsVertNullInvariantFunOn` to an open subset `V ⊆ U`. -/
theorem isVertNullInvariantFunOn_mono {L : E × E → ℝ} {U V : Set (E × E)} (hV : IsOpen V)
    (hVU : V ⊆ U) {f : E × E → ℝ} (hf : IsVertNullInvariantFunOn L U f) :
    IsVertNullInvariantFunOn L V f := by
  rcases isVertNullInvariantFunOn_iff.mp hf with ⟨_, hf_diff, hf_null⟩
  exact isVertNullInvariantFunOn_iff.mpr
    ⟨hV, hf_diff.mono hVU, fun u hu ↦ hf_null u (hVU hu)⟩

/-- Constant functions belong to `F̄` on an open set `U`. -/
theorem isVertNullInvariantFunOn_const (L : E × E → ℝ) (U : Set (E × E)) (hU : IsOpen U)
    (c : ℝ) : IsVertNullInvariantFunOn L U (fun _ ↦ c) :=
  isVertNullInvariantFunOn_iff.mpr ⟨hU, differentiableOn_const c, fun u _ _ _ ↦ by
    rw [(hasFDerivAt_const (𝕜 := ℝ) c u).fderiv, zero_apply]⟩

/-- Closedness of `F̄` under negation. -/
theorem isVertNullInvariantFunOn_neg {L : E × E → ℝ} {U : Set (E × E)} {f : E × E → ℝ}
    (hf : IsVertNullInvariantFunOn L U f) : IsVertNullInvariantFunOn L U (-f) := by
  rcases isVertNullInvariantFunOn_iff.mp hf with ⟨hU, hf_diff, hf_null⟩
  exact isVertNullInvariantFunOn_iff.mpr ⟨hU, hf_diff.neg, fun u hu G hG ↦ by
    rw [fderiv_neg, neg_apply, hf_null u hu G hG, neg_zero]⟩

/-- Closedness of `F̄` under scalar multiplication. -/
theorem isVertNullInvariantFunOn_smul {L : E × E → ℝ} {U : Set (E × E)} (c : ℝ) {f : E × E → ℝ}
    (hf : IsVertNullInvariantFunOn L U f) : IsVertNullInvariantFunOn L U (c • f) := by
  rcases isVertNullInvariantFunOn_iff.mp hf with ⟨hU, hf_diff, hf_null⟩
  exact isVertNullInvariantFunOn_iff.mpr ⟨hU, hf_diff.const_smul c, fun u hu G hG ↦ by
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, hf_null u hu G hG, smul_zero]⟩

/-- Closedness of `F̄` under addition of differentiable functions on open `U`. -/
theorem isVertNullInvariantFunOn_add {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f g : E × E → ℝ} (hf_diff : DifferentiableOn ℝ f U) (hg_diff : DifferentiableOn ℝ g U)
    (hf : IsVertNullInvariantFunOn L U f) (hg : IsVertNullInvariantFunOn L U g) :
    IsVertNullInvariantFunOn L U (f + g) :=
  isVertNullInvariantFunOn_iff.mpr ⟨hU, hf_diff.add hg_diff, fun u hu G hG ↦ by
    change fderiv ℝ (fun x ↦ f x + g x) u G = 0
    rw [fderiv_fun_add (hf_diff.differentiableAt (hU.mem_nhds hu))
      (hg_diff.differentiableAt (hU.mem_nhds hu)), add_apply,
      (isVertNullInvariantFunOn_iff.mp hf).2.2 u hu G hG,
      (isVertNullInvariantFunOn_iff.mp hg).2.2 u hu G hG, add_zero]⟩

/-- Closedness of `F̄` under subtraction of differentiable functions on open `U`. -/
theorem isVertNullInvariantFunOn_sub {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f g : E × E → ℝ} (hf_diff : DifferentiableOn ℝ f U) (hg_diff : DifferentiableOn ℝ g U)
    (hf : IsVertNullInvariantFunOn L U f) (hg : IsVertNullInvariantFunOn L U g) :
    IsVertNullInvariantFunOn L U (f - g) :=
  sub_eq_add_neg f g ▸
    isVertNullInvariantFunOn_add hU hf_diff hg_diff.neg hf (isVertNullInvariantFunOn_neg hg)

/-- Closedness of `F̄` under pointwise multiplication on open `U`. -/
theorem isVertNullInvariantFunOn_mul {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f g : E × E → ℝ} (hf_diff : DifferentiableOn ℝ f U) (hg_diff : DifferentiableOn ℝ g U)
    (hf : IsVertNullInvariantFunOn L U f) (hg : IsVertNullInvariantFunOn L U g) :
    IsVertNullInvariantFunOn L U (f * g) :=
  isVertNullInvariantFunOn_iff.mpr ⟨hU, hf_diff.mul hg_diff, fun u hu G hG ↦ by
    change fderiv ℝ (fun x ↦ f x * g x) u G = 0
    rw [fderiv_fun_mul (hf_diff.differentiableAt (hU.mem_nhds hu))
      (hg_diff.differentiableAt (hU.mem_nhds hu)), add_apply, smul_apply, smul_apply,
      (isVertNullInvariantFunOn_iff.mp hf).2.2 u hu G hG,
      (isVertNullInvariantFunOn_iff.mp hg).2.2 u hu G hG, smul_zero, smul_zero, add_zero]⟩

private theorem differentiableOn_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : Finset ι) {U : Set (E × E)} {f : ι → E × E → F}
    (hf : ∀ i ∈ s, DifferentiableOn ℝ (f i) U) : DifferentiableOn ℝ (fun x ↦ ∑ i ∈ s, f i x) U :=
  (show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun _ ↦ by simp) ▸
    DifferentiableOn.sum hf

/-- Closedness of `F̄` under finite sums on open `U`. -/
theorem isVertNullInvariantFunOn_sum {ι : Type*} (s : Finset ι) {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {f : ι → E × E → ℝ} (hf_diff : ∀ i ∈ s, DifferentiableOn ℝ (f i) U)
    (hf : ∀ i ∈ s, IsVertNullInvariantFunOn L U (f i)) :
    IsVertNullInvariantFunOn L U (fun x ↦ ∑ i ∈ s, f i x) :=
  isVertNullInvariantFunOn_iff.mpr ⟨hU, differentiableOn_finset_sum s hf_diff, fun u hu G hG ↦ by
    rw [fderiv_fun_sum fun i hi ↦ (hf_diff i hi).differentiableAt (hU.mem_nhds hu), sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦
      (isVertNullInvariantFunOn_iff.mp (hf i hi)).2.2 u hu G hG⟩

/-- Closedness of `F̄` under finite products on open `U`. -/
theorem isVertNullInvariantFunOn_prod {ι : Type*} (s : Finset ι) {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {f : ι → E × E → ℝ} (hf_diff : ∀ i ∈ s, DifferentiableOn ℝ (f i) U)
    (hf : ∀ i ∈ s, IsVertNullInvariantFunOn L U (f i)) :
    IsVertNullInvariantFunOn L U (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  rw [show (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, f i from funext fun _ ↦ by simp]
  exact (Finset.prod_induction f (fun g ↦ DifferentiableOn ℝ g U ∧ IsVertNullInvariantFunOn L U g)
    (fun _ _ h₁ h₂ ↦ ⟨h₁.1.mul h₂.1, isVertNullInvariantFunOn_mul hU h₁.1 h₂.1 h₁.2 h₂.2⟩)
    ⟨differentiableOn_const 1, isVertNullInvariantFunOn_const L U hU 1⟩
    fun i hi ↦ ⟨hf_diff i hi, hf i hi⟩).2

/-- Closedness of `F̄` under pointwise inversion of nonvanishing functions. -/
theorem isVertNullInvariantFunOn_inv {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f : E × E → ℝ} (hf_diff : DifferentiableOn ℝ f U) (hne : ∀ u ∈ U, f u ≠ 0)
    (hf : IsVertNullInvariantFunOn L U f) : IsVertNullInvariantFunOn L U (fun x ↦ (f x)⁻¹) :=
  isVertNullInvariantFunOn_iff.mpr ⟨hU, hf_diff.inv hne, fun u hu G hG ↦ by
    have hnhds := hU.mem_nhds hu
    have hev : (fun x ↦ f x * f⁻¹ x) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
      by filter_upwards [hnhds] with x hx using mul_inv_cancel₀ (hne x hx)
    have hmul0 : fderiv ℝ (fun x ↦ f x * f⁻¹ x) u G = 0 := by
      rw [hev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u).fderiv, zero_apply]
    rw [fderiv_fun_mul (hf_diff.differentiableAt hnhds) ((hf_diff.inv hne).differentiableAt hnhds),
      add_apply, smul_apply, smul_apply, (isVertNullInvariantFunOn_iff.mp hf).2.2 u hu G hG,
      smul_zero, add_zero, smul_eq_mul] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left (hne u hu)⟩

/-- Closedness of `F̄` under pointwise division by nonvanishing functions. -/
theorem isVertNullInvariantFunOn_div {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f g : E × E → ℝ} (hf_diff : DifferentiableOn ℝ f U) (hg_diff : DifferentiableOn ℝ g U)
    (hne : ∀ u ∈ U, g u ≠ 0) (hf : IsVertNullInvariantFunOn L U f)
    (hg : IsVertNullInvariantFunOn L U g) : IsVertNullInvariantFunOn L U (fun x ↦ f x / g x) := by
  simp_rw [div_eq_mul_inv]
  exact isVertNullInvariantFunOn_mul hU hf_diff (hg_diff.inv hne) hf
    (isVertNullInvariantFunOn_inv hU hg_diff hne hg)

/-- Restriction of `IsVertNullNormalizerOn` to an open subset `V ⊆ U` in finite dimensions. -/
theorem isVertNullNormalizerOn_mono [FiniteDimensional ℝ E] {L : E × E → ℝ} {U V : Set (E × E)}
    (hV : IsOpen V) (hVU : V ⊆ U) {X : E × E → E × E} (hX : IsVertNullNormalizerOn L U X) :
    IsVertNullNormalizerOn L V X :=
  hX.mono_open hV hVU

/-- Restriction of `IsOmegaLBarKerSectionOn` to an open subset `V ⊆ U` in finite dimensions. -/
theorem isOmegaLBarKerSectionOn_mono [FiniteDimensional ℝ E] {L : E × E → ℝ} {U V : Set (E × E)}
    (hV : IsOpen V) (hVU : V ⊆ U) {P : E × E → E × E} (hP : IsOmegaLBarKerSectionOn L U P) :
    IsOmegaLBarKerSectionOn L V P :=
  hP.mono_open hV hVU

/-- Closedness of `IsVertNullNormalizerOn` under addition of differentiable vector fields. -/
theorem isVertNullNormalizerOn_add {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {X Y : E × E → E × E} (hX_diff : DifferentiableOn ℝ X U) (hY_diff : DifferentiableOn ℝ Y U)
    (hX : IsVertNullNormalizerOn L U X) (hY : IsVertNullNormalizerOn L U Y) :
    IsVertNullNormalizerOn L U (X + Y) :=
  isVertNullNormalizerOn_iff.mpr ⟨hU, hX_diff.add hY_diff, fun G hG_diff hG u hu ↦ by
    rw [VectorField.lieBracket_add_left (hX_diff.differentiableAt (hU.mem_nhds hu))
      (hY_diff.differentiableAt (hU.mem_nhds hu))]
    exact Submodule.add_mem _ ((isVertNullNormalizerOn_iff.mp hX).2.2 G hG_diff hG u hu)
      ((isVertNullNormalizerOn_iff.mp hY).2.2 G hG_diff hG u hu)⟩

/-- Closedness of `IsVertNullNormalizerOn` under multiplication by `f ∈ F̄`. -/
theorem isVertNullNormalizerOn_smul {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f : E × E → ℝ} {X : E × E → E × E} (hf_diff : DifferentiableOn ℝ f U)
    (hf : IsVertNullInvariantFunOn L U f) (hX_diff : DifferentiableOn ℝ X U)
    (hX : IsVertNullNormalizerOn L U X) : IsVertNullNormalizerOn L U (fun x ↦ f x • X x) :=
  isVertNullNormalizerOn_iff.mpr ⟨hU, hf_diff.smul hX_diff, fun G hG_diff hG u hu ↦ by
    rw [VectorField.lieBracket_smul_left (hf_diff.differentiableAt (hU.mem_nhds hu))
      (hX_diff.differentiableAt (hU.mem_nhds hu)),
      (isVertNullInvariantFunOn_iff.mp hf).2.2 u hu (G u) (isVertNullSectionOn_iff.mp hG u hu),
      neg_zero, zero_smul, zero_add]
    exact Submodule.smul_mem _ (f u) ((isVertNullNormalizerOn_iff.mp hX).2.2 G hG_diff hG u hu)⟩

/-- Closedness of `IsVertNullNormalizerOn` under finite sums of differentiable vector fields. -/
theorem isVertNullNormalizerOn_sum {ι : Type*} (s : Finset ι) {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {X : ι → E × E → E × E} (hX_diff : ∀ i ∈ s, DifferentiableOn ℝ (X i) U)
    (hX : ∀ i ∈ s, IsVertNullNormalizerOn L U (X i)) :
    IsVertNullNormalizerOn L U (fun x ↦ ∑ i ∈ s, X i x) := by
  classical
  rw [show (fun x ↦ ∑ i ∈ s, X i x) = ∑ i ∈ s, X i from funext fun _ ↦ by simp]
  exact (Finset.sum_induction X (fun Y ↦ DifferentiableOn ℝ Y U ∧ IsVertNullNormalizerOn L U Y)
    (fun _ _ h₁ h₂ ↦ ⟨h₁.1.add h₂.1, isVertNullNormalizerOn_add hU h₁.1 h₂.1 h₁.2 h₂.2⟩)
    ⟨differentiableOn_const 0, isVertNullNormalizerOn_iff.mpr ⟨hU, differentiableOn_const 0,
      fun G _ _ u _ ↦ by
        rw [VectorField.lieBracket, fderiv_const_zero, zero_apply, Pi.zero_apply, map_zero,
          sub_self]
        exact Submodule.zero_mem _⟩⟩ fun i hi ↦ ⟨hX_diff i hi, hX i hi⟩).2

/-- Closedness of `IsOmegaLBarKerSectionOn` under addition of differentiable sections. -/
theorem isOmegaLBarKerSectionOn_add {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {P₁ P₂ : E × E → E × E} (hP₁_diff : DifferentiableOn ℝ P₁ U)
    (hP₂_diff : DifferentiableOn ℝ P₂ U) (hP₁ : IsOmegaLBarKerSectionOn L U P₁)
    (hP₂ : IsOmegaLBarKerSectionOn L U P₂) : IsOmegaLBarKerSectionOn L U (P₁ + P₂) := by
  rcases isOmegaLBarKerSectionOn_iff.mp hP₁ with ⟨_, _, h1k, h1v⟩
  rcases isOmegaLBarKerSectionOn_iff.mp hP₂ with ⟨_, _, h2k, h2v⟩
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU, hP₁_diff.add hP₂_diff, fun u hu ↦ Submodule.add_mem _ (h1k u hu) (h2k u hu),
      fun G hG_diff hG u hu ↦ ?_⟩
  rw [VectorField.lieBracket_add_right (hP₁_diff.differentiableAt (hU.mem_nhds hu))
    (hP₂_diff.differentiableAt (hU.mem_nhds hu))]
  exact Submodule.add_mem _ (h1v G hG_diff hG u hu) (h2v G hG_diff hG u hu)

/-- Closedness of `IsOmegaLBarKerSectionOn` under `F̄`-scalar multiplication. -/
theorem isOmegaLBarKerSectionOn_smul {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f : E × E → ℝ} {P : E × E → E × E} (hf_diff : DifferentiableOn ℝ f U)
    (hf : IsVertNullInvariantFunOn L U f) (hP_diff : DifferentiableOn ℝ P U)
    (hP : IsOmegaLBarKerSectionOn L U P) : IsOmegaLBarKerSectionOn L U (fun x ↦ f x • P x) := by
  rcases isOmegaLBarKerSectionOn_iff.mp hP with ⟨_, _, hPk, hPv⟩
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU, hf_diff.smul hP_diff, fun u hu ↦ Submodule.smul_mem _ (f u) (hPk u hu),
      fun G hG_diff hG u hu ↦ ?_⟩
  rw [VectorField.lieBracket_smul_right (hf_diff.differentiableAt (hU.mem_nhds hu))
    (hP_diff.differentiableAt (hU.mem_nhds hu)),
    (isVertNullInvariantFunOn_iff.mp hf).2.2 u hu (G u) (isVertNullSectionOn_iff.mp hG u hu),
    zero_smul, zero_add]
  exact Submodule.smul_mem _ (f u) (hPv G hG_diff hG u hu)

/-- Closedness of `IsOmegaLBarKerSectionOn` under finite sums of differentiable sections. -/
theorem isOmegaLBarKerSectionOn_sum {ι : Type*} (s : Finset ι) {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {P : ι → E × E → E × E} (hP_diff : ∀ i ∈ s, DifferentiableOn ℝ (P i) U)
    (hP : ∀ i ∈ s, IsOmegaLBarKerSectionOn L U (P i)) :
    IsOmegaLBarKerSectionOn L U (fun x ↦ ∑ i ∈ s, P i x) := by
  classical
  rw [show (fun x ↦ ∑ i ∈ s, P i x) = ∑ i ∈ s, P i from funext fun _ ↦ by simp]
  exact (Finset.sum_induction P (fun Q ↦ DifferentiableOn ℝ Q U ∧ IsOmegaLBarKerSectionOn L U Q)
    (fun _ _ h₁ h₂ ↦ ⟨h₁.1.add h₂.1, isOmegaLBarKerSectionOn_add hU h₁.1 h₂.1 h₁.2 h₂.2⟩)
    ⟨differentiableOn_const 0, isOmegaLBarKerSectionOn_iff.mpr ⟨hU, differentiableOn_const 0,
      fun _ _ ↦ Submodule.zero_mem _, fun G _ _ u _ ↦ by
        rw [VectorField.lieBracket, fderiv_const_zero, zero_apply, Pi.zero_apply, map_zero,
          sub_self]
        exact Submodule.zero_mem _⟩⟩ fun i hi ↦ ⟨hP_diff i hi, hP i hi⟩).2

/-- Vertical-null invariance of `X_EL(γ)` (fixing the printed typo
`G γ_n^{[2]} = L_{[G, X̄_EL]} dγ_n^{[2]}`): for `C^2` `γ ∈ F̄` and differentiable `X_EL ∈ T̄P_L`,
`u ↦ dγ_u(X_EL u)` belongs to `F̄`. -/
theorem isVertNullInvariantFunOn_lieDeriv [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {X_EL : E × E → E × E} (hX_diff : DifferentiableOn ℝ X_EL U)
    (hnorm : IsVertNullNormalizerOn L U X_EL) {γ : E × E → ℝ} (hγ_smooth : ContDiffOn ℝ 2 γ U)
    (hγ_inv : IsVertNullInvariantFunOn L U γ) :
    IsVertNullInvariantFunOn L U (fun u ↦ fderiv ℝ γ u (X_EL u)) :=
  isVertNullInvariantFunOn_iff.mpr
    ⟨hU, ((hγ_smooth.fderiv_of_isOpen hU (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      (by simp)).clm_apply hX_diff, fun u hu v hv ↦ by
      obtain ⟨G, hG_diff, hG_sec, hGu⟩ :=
        exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hv
      have hnhds := hU.mem_nhds hu
      have hev : (fun x ↦ fderiv ℝ γ x (G x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hnhds] with x hx using
          (isVertNullInvariantFunOn_iff.mp hγ_inv).2.2 x hx (G x)
            (isVertNullSectionOn_iff.mp hG_sec x hx)
      have hX_Gγ : fderiv ℝ (fun x ↦ fderiv ℝ γ x (G x)) u (X_EL u) = 0 := by
        rw [hev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv, zero_apply]
      have hcomm := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := G) (W := X_EL)
        (hγ_smooth.contDiffAt hnhds) (by simp)
        (hG_diff.differentiableAt hnhds) (hX_diff.differentiableAt hnhds)
      have hbr : fderiv ℝ γ u (VectorField.lieBracket ℝ G X_EL u) = 0 :=
        (isVertNullInvariantFunOn_iff.mp hγ_inv).2.2 u hu _ (by
          rw [VectorField.lieBracket_swap]
          exact Submodule.neg_mem _
            ((isVertNullNormalizerOn_iff.mp hnorm).2.2 G hG_diff hG_sec u hu))
      rw [← hGu]; linarith⟩

/-- Constraint matrix `Γ_{nm}(u) := ⟨dγ_n(u) | P_m(u)⟩`. -/
noncomputable def soelvfConstraintMatrix {k N : ℕ} (γ : Fin k → E × E → ℝ)
    (P : Fin N → E × E → E × E) (u : E × E) : Matrix (Fin k) (Fin N) ℝ :=
  fun i j ↦ fderiv ℝ (γ i) u (P j u)

theorem soelvfConstraintMatrix_def {k N : ℕ} (γ : Fin k → E × E → ℝ) (P : Fin N → E × E → E × E)
    (u : E × E) : soelvfConstraintMatrix γ P u = fun i j ↦ fderiv ℝ (γ i) u (P j u) := by rfl

@[simp, grind =]
theorem soelvfConstraintMatrix_apply {k N : ℕ} (γ : Fin k → E × E → ℝ)
    (P : Fin N → E × E → E × E) (u : E × E) (i : Fin k) (j : Fin N) :
    soelvfConstraintMatrix γ P u i j = fderiv ℝ (γ i) u (P j u) := by rfl

/-- Vertical-null invariance of `Γ_{nm}` entries and `-dγ_n(Xbar_L)`. -/
theorem isVertNullInvariantFunOn_gammaMatrix [FiniteDimensional ℝ E] {k N : ℕ} {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {γ : Fin k → E × E → ℝ} {P : Fin N → E × E → E × E} {Xbar_L : E × E → E × E}
    (hγ_smooth : ∀ i, ContDiffOn ℝ 2 (γ i) U) (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (γ i))
    (hP_diff : ∀ j, DifferentiableOn ℝ (P j) U) (hP : ∀ j, IsOmegaLBarKerSectionOn L U (P j))
    (hX_diff : DifferentiableOn ℝ Xbar_L U) (hnorm : IsVertNullNormalizerOn L U Xbar_L) :
    (∀ i j, IsVertNullInvariantFunOn L U (fun u ↦ soelvfConstraintMatrix γ P u i j)) ∧
      ∀ i, IsVertNullInvariantFunOn L U (fun u ↦ -fderiv ℝ (γ i) u (Xbar_L u)) :=
  ⟨fun i j ↦ by
    simpa only [soelvfConstraintMatrix_apply] using
      isVertNullInvariantFunOn_lieDeriv hU hL hrank (hP_diff j)
        (isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn hU hL (hP_diff j) (hP j))
        (hγ_smooth i) (hγ_inv i),
   fun i ↦ isVertNullInvariantFunOn_neg
    (isVertNullInvariantFunOn_lieDeriv hU hL hrank hX_diff hnorm (hγ_smooth i) (hγ_inv i))⟩

end StabilizationAndClosure

/-! ### 2. Constant-rank matrix splitting, multiplier determination, and secondary constraints -/

section MatrixSplittingAndStep
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem card_compl_range_eq {k r : ℕ} {f : Fin r → Fin k} (hf : Function.Injective f) :
    Fintype.card (↥(Set.range f)ᶜ) = k - r := by
  classical
  change Fintype.card {x : Fin k // ¬ x ∈ Set.range f} = k - r
  rw [Fintype.card_subtype_compl (fun x : Fin k ↦ x ∈ Set.range f), Fintype.card_fin,
    (Fintype.card_congr (Equiv.ofInjective f hf).symm).trans (Fintype.card_fin r)]

/-- Any `k × N` real matrix `M` of rank `r` admits row/column splittings with invertible `r × r`
pivot submatrix (`det ≠ 0`). -/
theorem exists_pivot_equiv_of_rank {k N : ℕ} (M : Matrix (Fin k) (Fin N) ℝ) :
    ∃ (rowSplit : Fin M.rank ⊕ Fin (k - M.rank) ≃ Fin k)
      (colSplit : Fin M.rank ⊕ Fin (N - M.rank) ≃ Fin N),
      (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0 := by
  classical
  let r : ℕ := M.rank
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' (K := ℝ) M.row
  have : Finite κ := Finite.of_injective a ha_inj; let : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Fintype.card κ = r := by
    rw [← finrank_span_eq_card ha_li, ha_span, ← M.rank_eq_finrank_span_row]
  let eκ := (Fintype.equivFinOfCardEq hcard_κ).symm; let rIdx : Fin r → Fin k := a ∘ eκ
  have hrIdx_inj : Function.Injective rIdx := ha_inj.comp eκ.injective
  have hM_rows_rank : (M.submatrix rIdx id).rank = r := by
    rw [show M.submatrix rIdx id = fun x ↦ M.row (a (eκ x)) from rfl]
    exact (ha_li.comp eκ eκ.injective).rank_matrix.trans (Fintype.card_fin r)
  obtain ⟨μ, b, hb_inj, hb_span, hb_li⟩ :=
    exists_linearIndependent' (K := ℝ) (M.submatrix rIdx id).col
  have : Finite μ := Finite.of_injective b hb_inj; let : Fintype μ := Fintype.ofFinite μ
  have hcard_μ : Fintype.card μ = r := by
    rw [← finrank_span_eq_card hb_li, hb_span, ← (M.submatrix rIdx id).rank_eq_finrank_span_cols,
      hM_rows_rank]
  let eμ := (Fintype.equivFinOfCardEq hcard_μ).symm; let cIdx : Fin r → Fin N := b ∘ eμ
  have hcIdx_inj : Function.Injective cIdx := hb_inj.comp eμ.injective
  exact ⟨((Equiv.ofInjective rIdx hrIdx_inj).sumCongr
      (Fintype.equivFinOfCardEq (card_compl_range_eq hrIdx_inj)).symm).trans
      (Equiv.Set.sumCompl (Set.range rIdx)),
    ((Equiv.ofInjective cIdx hcIdx_inj).sumCongr
      (Fintype.equivFinOfCardEq (card_compl_range_eq hcIdx_inj)).symm).trans
      (Equiv.Set.sumCompl (Set.range cIdx)),
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_surjective_iff_isUnit.mp
      (hb_li.comp eμ eμ.injective).vecMul_surjective)).ne_zero⟩

private theorem exists_pivot_equiv_of_rank_eq {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ}
    (hr : M.rank = r) : ∃ (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k)
      (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N),
      (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0 :=
  hr ▸ exists_pivot_equiv_of_rank M

private theorem pivot_rows_span_eq {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ} (hrank : M.rank = r)
    (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k) (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hdet : (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0) :
    Submodule.span ℝ (Set.range fun q : Fin r ↦ M.row (rowSplit (Sum.inl q))) =
      Submodule.span ℝ (Set.range M.row) := by
  let A := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
  have hrows_li : LinearIndependent ℝ (fun q : Fin r ↦ M.row (rowSplit (Sum.inl q))) := by
    rw [Fintype.linearIndependent_iff]; intro g hg q
    have hvec : g ᵥ* A = 0 := funext fun j ↦ by
      simpa [A, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun hg (colSplit (Sum.inl j))
    have hfin := congr_arg (· ᵥ* A⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A (Ne.isUnit hdet), Matrix.vecMul_one,
      Matrix.zero_vecMul] at hfin
    exact congr_fun hfin q
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨_, rfl⟩))
    (by rw [← M.rank_eq_finrank_span_row, hrank, finrank_span_eq_card hrows_li, Fintype.card_fin])

/-- Left-kernel row annihilation under constant rank `r`. -/
theorem matrix_leftKer_row_eq_zero {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ} (hrank : M.rank = r)
    (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k) (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hdet : (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0)
    (i : Fin (k - r)) (j : Fin N) :
    let A := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
    let C := M.submatrix (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)
    M (rowSplit (Sum.inr i)) j -
      ∑ q : Fin r, (C * A⁻¹) i q * M (rowSplit (Sum.inl q)) j = 0 := by
  intro A C
  have hmem : M.row (rowSplit (Sum.inr i)) ∈
      Submodule.span ℝ (Set.range fun q : Fin r ↦ M.row (rowSplit (Sum.inl q))) := by
    rw [pivot_rows_span_eq hrank rowSplit colSplit hdet]; exact Submodule.subset_span ⟨_, rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem with ⟨w, hw⟩
  have hw_col : w ᵥ* A = fun p ↦ C i p := funext fun p ↦ by
    simpa [A, C, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congr_fun hw (colSplit (Sum.inl p))
  have hw_eq (q : Fin r) : w q = (C * A⁻¹) i q := by
    have h1 := congr_arg (· ᵥ* A⁻¹) hw_col
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A (Ne.isUnit hdet), Matrix.vecMul_one] at h1
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congr_fun h1 q
  have hj := congr_fun hw j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw_eq] at hj
  change M.row (rowSplit (Sum.inr i)) j -
    ∑ q : Fin r, (C * A⁻¹) i q * M.row (rowSplit (Sum.inl q)) j = 0
  rw [← hj, sub_self]

/-- Exact block-splitting characterization of `M *ᵥ z = rhs` under constant rank `r`. -/
theorem matrix_mulVec_eq_iff_block_split {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ}
    (hrank : M.rank = r) (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k)
    (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hdet : (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0)
    (rhs : Fin k → ℝ) (z : Fin N → ℝ) :
    let A := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
    let B := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr)
    let C := M.submatrix (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)
    M *ᵥ z = rhs ↔
      (∀ i : Fin (k - r),
        rhs (rowSplit (Sum.inr i)) - ∑ q : Fin r, (C * A⁻¹) i q * rhs (rowSplit (Sum.inl q)) =
          0) ∧
      ∀ p : Fin r, z (colSplit (Sum.inl p)) =
        (A⁻¹ *ᵥ (fun q ↦ rhs (rowSplit (Sum.inl q)))) p -
          ∑ m : Fin (N - r), (A⁻¹ * B) p m * z (colSplit (Sum.inr m)) := by
  intro A B C
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (Ne.isUnit hdet)
  have hmul_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (Ne.isUnit hdet)
  have hpivot_iff :
      (∀ q : Fin r, (M *ᵥ z) (rowSplit (Sum.inl q)) = rhs (rowSplit (Sum.inl q))) ↔
        ∀ p : Fin r, z (colSplit (Sum.inl p)) =
          (A⁻¹ *ᵥ (fun q ↦ rhs (rowSplit (Sum.inl q)))) p -
            ∑ m : Fin (N - r), (A⁻¹ * B) p m * z (colSplit (Sum.inr m)) := by
    have hsplit_row (q : Fin r) : (M *ᵥ z) (rowSplit (Sum.inl q)) =
        (A *ᵥ (fun p ↦ z (colSplit (Sum.inl p)))) q +
          (B *ᵥ (fun m ↦ z (colSplit (Sum.inr m)))) q := by
      rw [Matrix.mulVec, dotProduct, ← colSplit.sum_comp, Fintype.sum_sum_type]; rfl
    rw [show (∀ q : Fin r, (M *ᵥ z) (rowSplit (Sum.inl q)) = rhs (rowSplit (Sum.inl q))) ↔
        A *ᵥ (fun p ↦ z (colSplit (Sum.inl p))) =
          (fun q ↦ rhs (rowSplit (Sum.inl q))) - B *ᵥ (fun m ↦ z (colSplit (Sum.inr m))) from by
      simp_rw [hsplit_row, funext_iff, Pi.sub_apply, eq_sub_iff_add_eq]]
    refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congr_arg (A⁻¹ *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, hmul_A, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec] at h1
      simpa [Matrix.mulVec, dotProduct] using congr_fun h1 p
    · have hvec : (fun p ↦ z (colSplit (Sum.inl p))) = A⁻¹ *ᵥ
          ((fun q ↦ rhs (rowSplit (Sum.inl q))) - B *ᵥ (fun m ↦ z (colSplit (Sum.inr m)))) :=
        funext fun p ↦ by
          rw [h p, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct]
      rw [hvec, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have hnonpiv (i : Fin (k - r)) : (M *ᵥ z) (rowSplit (Sum.inr i)) =
      ∑ q : Fin r, (C * A⁻¹) i q * (M *ᵥ z) (rowSplit (Sum.inl q)) := by
    have hrow (j : Fin N) :=
      sub_eq_zero.mp (matrix_leftKer_row_eq_zero hrank rowSplit colSplit hdet i j)
    rw [Matrix.mulVec, dotProduct]; simp_rw [hrow, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, hpivot_iff.mp fun q ↦ congr_fun h (rowSplit (Sum.inl q))⟩,
    fun ⟨hcomp, hp⟩ ↦ ?_⟩
  · have hq (q : Fin r) : rhs (rowSplit (Sum.inl q)) = (M *ᵥ z) (rowSplit (Sum.inl q)) :=
      (congr_fun h (rowSplit (Sum.inl q))).symm
    simp_rw [hq, ← hnonpiv i, congr_fun h (rowSplit (Sum.inr i)), sub_self]
  · have hpiv := hpivot_iff.mpr hp
    ext n; rcases hn : rowSplit.symm n with q | i
    · rw [rowSplit.symm_apply_eq.mp hn]; exact hpiv q
    · rw [rowSplit.symm_apply_eq.mp hn, hnonpiv i]; simp_rw [hpiv]
      exact (eq_of_sub_eq_zero (hcomp i)).symm

/-- Right-kernel basis vectors `kVec m : Fin N → ℝ` lie in `ker M` (`M *ᵥ kVec m = 0`). -/
theorem matrix_rightKer_col_mulVec {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ} (hrank : M.rank = r)
    (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k) (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hdet : (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0) (m : Fin (N - r)) :
    let A := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
    let B := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr)
    let kVec : Fin N → ℝ := fun j ↦
      Sum.elim (fun p ↦ -(A⁻¹ * B) p m) (fun m' ↦ if m' = m then 1 else 0) (colSplit.symm j)
    M *ᵥ kVec = 0 := by
  intro A B kVec
  refine (matrix_mulVec_eq_iff_block_split hrank rowSplit colSplit hdet 0 kVec).mpr
    ⟨fun _ ↦ by simp, fun p ↦ ?_⟩
  simp only [kVec, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  rw [show (fun _ : Fin r ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, Pi.zero_apply, zero_sub]
  simp [Finset.sum_ite_eq', A, B]

/-- Linear independence and spanning property of the `N - r` right-kernel basis vectors `kVec`. -/
theorem matrix_rightKer_basis {k N r : ℕ} {M : Matrix (Fin k) (Fin N) ℝ} (hrank : M.rank = r)
    (rowSplit : Fin r ⊕ Fin (k - r) ≃ Fin k) (colSplit : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hdet : (M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0) :
    let A := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
    let B := M.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr)
    let kVec : Fin (N - r) → Fin N → ℝ := fun m j ↦
      Sum.elim (fun p ↦ -(A⁻¹ * B) p m) (fun m' ↦ if m' = m then 1 else 0) (colSplit.symm j)
    LinearIndependent ℝ kVec ∧
      ∀ z : Fin N → ℝ, M *ᵥ z = 0 ↔ ∃ c : Fin (N - r) → ℝ, z = ∑ m, c m • kVec m := by
  intro A B kVec
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · simpa [kVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congr_fun hc (colSplit (Sum.inr m))
  · refine ⟨fun m ↦ z (colSplit (Sum.inr m)), funext fun j ↦ ?_⟩
    have hsplit := (matrix_mulVec_eq_iff_block_split hrank rowSplit colSplit hdet 0 z).mp hz
    rcases hj : colSplit.symm j with p | m'
    · have hp := hsplit.2 p; simp only [Pi.zero_apply] at hp
      rw [show (fun _ : Fin r ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, Pi.zero_apply,
        zero_sub] at hp
      rw [colSplit.symm_apply_eq.mp hj, hp]; dsimp only [kVec, A, B]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Finset.sum_neg_distrib]
    · rw [colSplit.symm_apply_eq.mp hj]; simp [kVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    ext n; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h0 := congr_fun (matrix_rightKer_col_mulVec hrank rowSplit colSplit hdet m) n
    simp only [Pi.zero_apply] at h0
    rw [show (∑ j : Fin N, M n j * (c m * kVec m j)) = c m * (M *ᵥ kVec m) n from by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      h0, mul_zero]

/-- State of the iterative constraint algorithm on `E × E`. -/
structure ConstraintStage (E : Type*) where
  /-- Number of active constraints at the current stage. -/
  activeConstraintCount : ℕ
  /-- Number of remaining symmetry-kernel basis sections at the current stage. -/
  activeBasisCount : ℕ
  /-- Cumulative set of all constraint functions generated up to this stage. -/
  constraints : Set (E × E → ℝ)
  /-- Newly active constraint functions at the current stage. -/
  activeConstraints : Fin activeConstraintCount → E × E → ℝ
  /-- Active symmetry-kernel basis sections at the current stage. -/
  activeBasis : Fin activeBasisCount → E × E → E × E
  /-- Current drift vector field on `E × E`. -/
  drift : E × E → E × E

/-- Pivot multipliers `u_{piv} p` determined at a single rank-`r` step of the algorithm. -/
noncomputable def stepResolvedMultipliers (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (p : Fin r) (u : E × E) : ℝ :=
  let A := (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
    (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl);
  -(A⁻¹ *ᵥ fun q ↦ fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)) p

theorem stepResolvedMultipliers_def (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (p : Fin r) (u : E × E) : stepResolvedMultipliers st r rowSplit colSplit p u =
      -(((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ *ᵥ
        fun q ↦ fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)) p := by
  rfl

/-- Updated drift vector field `X̄_L^{[k+1]} = X̄_L^{[k]} + ∑ p, u_{piv} p • P_{piv} p`. -/
noncomputable def stepNextDrift (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (u : E × E) : E × E :=
  st.drift u + ∑ p : Fin r,
    stepResolvedMultipliers st r rowSplit colSplit p u • st.activeBasis (colSplit (Sum.inl p)) u

theorem stepNextDrift_def (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) (u : E × E) :
    stepNextDrift st r rowSplit colSplit u = st.drift u + ∑ p : Fin r,
      stepResolvedMultipliers st r rowSplit colSplit p u •
        st.activeBasis (colSplit (Sum.inl p)) u := by rfl

/-- Updated symmetry-kernel basis `P^{[k+1]}` spanning `ker Γ^{[k]}`. -/
noncomputable def stepNextBasis (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (m : Fin (st.activeBasisCount - r)) (u : E × E) : E × E :=
  let Γ := soelvfConstraintMatrix st.activeConstraints st.activeBasis u
  st.activeBasis (colSplit (Sum.inr m)) u -
    ∑ p : Fin r, ((Γ.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ *
      (Γ.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr))) p m •
      st.activeBasis (colSplit (Sum.inl p)) u

theorem stepNextBasis_def (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (m : Fin (st.activeBasisCount - r)) (u : E × E) : stepNextBasis st r rowSplit colSplit m u =
      st.activeBasis (colSplit (Sum.inr m)) u -
        ∑ p : Fin r, (((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ *
          ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
            (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr))) p m •
          st.activeBasis (colSplit (Sum.inl p)) u := by rfl

/-- New secondary constraint functions `γ^{[k+1]}_i` (Eq. `\label{2nd}`). -/
noncomputable def stepNextConstraints (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (i : Fin (st.activeConstraintCount - r)) (u : E × E) : ℝ :=
  let Γ := soelvfConstraintMatrix st.activeConstraints st.activeBasis u
  fderiv ℝ (st.activeConstraints (rowSplit (Sum.inr i))) u (st.drift u) -
    ∑ q : Fin r, ((Γ.submatrix (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)) *
      (Γ.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹) i q *
      fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)

theorem stepNextConstraints_def (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount)
    (i : Fin (st.activeConstraintCount - r)) (u : E × E) :
    stepNextConstraints st r rowSplit colSplit i u =
      fderiv ℝ (st.activeConstraints (rowSplit (Sum.inr i))) u (st.drift u) -
        ∑ q : Fin r, (((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
            (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)) *
            ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
              (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹) i q *
          fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u) := by rfl

/-- Single-step transition of `ConstraintStage` under a constant-rank pivot splitting. -/
@[expose] noncomputable def ConstraintStage.step (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    ConstraintStage E where
  activeConstraintCount := st.activeConstraintCount - r
  activeBasisCount := st.activeBasisCount - r
  constraints := st.constraints ∪ Set.range (stepNextConstraints st r rowSplit colSplit)
  activeConstraints := stepNextConstraints st r rowSplit colSplit
  activeBasis := stepNextBasis st r rowSplit colSplit
  drift := stepNextDrift st r rowSplit colSplit

@[simp, grind =]
theorem ConstraintStage.step_activeConstraintCount (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).activeConstraintCount = st.activeConstraintCount - r := by rfl

@[simp, grind =]
theorem ConstraintStage.step_activeBasisCount (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).activeBasisCount = st.activeBasisCount - r := by rfl

@[simp, grind =]
theorem ConstraintStage.step_constraints (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).constraints =
      st.constraints ∪ Set.range (stepNextConstraints st r rowSplit colSplit) := by rfl

@[simp, grind =]
theorem ConstraintStage.step_activeConstraints (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).activeConstraints =
      stepNextConstraints st r rowSplit colSplit := by rfl

@[simp, grind =]
theorem ConstraintStage.step_activeBasis (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).activeBasis = stepNextBasis st r rowSplit colSplit := by rfl

@[simp, grind =]
theorem ConstraintStage.step_drift (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    (st.step r rowSplit colSplit).drift = stepNextDrift st r rowSplit colSplit := by rfl

/-- Constant-rank pivot-splitting condition on an open set `U` for stage `st`. -/
def HasConstantRankStepOn (U : Set (E × E)) (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) : Prop :=
  ∀ u ∈ U, (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).rank = r ∧
    ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
      (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0

theorem hasConstantRankStepOn_def (U : Set (E × E)) (st : ConstraintStage E) (r : ℕ)
    (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
    (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount) :
    HasConstantRankStepOn U st r rowSplit colSplit =
      (∀ u ∈ U, (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).rank = r ∧
        ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0) := by rfl

@[simp, grind =]
theorem hasConstantRankStepOn_iff {U : Set (E × E)} {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount} :
    HasConstantRankStepOn U st r rowSplit colSplit ↔
      ∀ u ∈ U, (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).rank = r ∧
        ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det ≠ 0 := Iff.rfl

private abbrev SmoothInvFun (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ IsVertNullInvariantFunOn L U f

private theorem smoothInvFun_mul {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {f g : E × E → ℝ} (hf : SmoothInvFun L U f) (hg : SmoothInvFun L U g) :
    SmoothInvFun L U (f * g) :=
  ⟨hf.1.mul hg.1, isVertNullInvariantFunOn_mul hU (hf.1.differentiableOn (by simp))
    (hg.1.differentiableOn (by simp)) hf.2 hg.2⟩

private theorem smoothInvFun_sum {ι : Type*} (s : Finset ι) {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {f : ι → E × E → ℝ} (hf : ∀ i ∈ s, SmoothInvFun L U (f i)) :
    SmoothInvFun L U (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨ContDiffOn.sum fun i hi ↦ (hf i hi).1, isVertNullInvariantFunOn_sum s hU
    (fun i hi ↦ (hf i hi).1.differentiableOn (by simp)) (fun i hi ↦ (hf i hi).2)⟩

private theorem smoothInvFun_det {r : ℕ} {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {M : E × E → Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, SmoothInvFun L U (fun u ↦ M u i j)) :
    SmoothInvFun L U (fun u ↦ (M u).det) := by
  classical
  rw [show (fun u ↦ (M u).det) = fun u ↦ ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, M u (σ i) i from funext fun u ↦ by
    rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def]]
  refine smoothInvFun_sum Finset.univ hU fun σ _ ↦ smoothInvFun_mul hU
    ⟨contDiffOn_const, isVertNullInvariantFunOn_const L U hU _⟩ ?_
  rw [show (fun x ↦ ∏ i : Fin r, M x (σ i) i) = ∏ i : Fin r, fun x ↦ M x (σ i) i from
    funext fun _ ↦ by simp]
  exact Finset.prod_induction _ (SmoothInvFun L U) (fun _ _ h₁ h₂ ↦ smoothInvFun_mul hU h₁ h₂)
    ⟨contDiffOn_const, isVertNullInvariantFunOn_const L U hU 1⟩ fun i _ ↦ hM (σ i) i

private theorem smoothInvFun_inv_entry {r : ℕ} {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {M : E × E → Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, SmoothInvFun L U (fun u ↦ M u i j))
    (hdet : ∀ u ∈ U, (M u).det ≠ 0) (p q : Fin r) : SmoothInvFun L U (fun u ↦ (M u)⁻¹ p q) := by
  have hdet_s := smoothInvFun_det hU hM
  rw [show (fun u ↦ (M u)⁻¹ p q) = fun u ↦ ((M u).det)⁻¹ * (M u).adjugate p q from
    funext fun u ↦ by rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]]
  refine smoothInvFun_mul hU ⟨hdet_s.1.inv hdet,
    isVertNullInvariantFunOn_inv hU (hdet_s.1.differentiableOn (by simp)) hdet hdet_s.2⟩ ?_
  simp_rw [Matrix.adjugate_apply]
  refine smoothInvFun_det hU fun i j ↦ ?_
  by_cases hj : i = q
  · subst hj; simp only [Matrix.updateRow_self]
    exact ⟨contDiffOn_const, isVertNullInvariantFunOn_const L U hU _⟩
  · simp only [Matrix.updateRow_ne hj]; exact hM i j

/-- Local existence of an open neighborhood `V ⊆ U` around `u₀ ∈ U` where a constant-rank
constraint matrix `Γ` admits a nonvanishing `r × r` pivot submatrix. -/
theorem exists_open_nhds_constantRankStep {U : Set (E × E)} (hU : IsOpen U)
    {st : ConstraintStage E} {r : ℕ} {u₀ : E × E} (hu₀ : u₀ ∈ U)
    (hγ_smooth : ∀ i, ContDiffOn ℝ 2 (st.activeConstraints i) U)
    (hP_cont : ∀ j, ContinuousOn (st.activeBasis j) U)
    (hrank : ∀ u ∈ U, (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).rank = r) :
    ∃ (V : Set (E × E))
      (rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount)
      (colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount),
      IsOpen V ∧ u₀ ∈ V ∧ V ⊆ U ∧ HasConstantRankStepOn V st r rowSplit colSplit := by
  obtain ⟨rowSplit, colSplit, hdet_u₀⟩ := exists_pivot_equiv_of_rank_eq (hrank u₀ hu₀)
  let detFn : E × E → ℝ := fun u ↦
    ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
      (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)).det
  have hcont_entry (i : Fin st.activeConstraintCount) (j : Fin st.activeBasisCount) :
      ContinuousOn (fun u ↦ soelvfConstraintMatrix st.activeConstraints st.activeBasis u i j) U :=
    (((hγ_smooth i).fderiv_of_isOpen hU (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn).clm_apply
      (hP_cont j)
  have hcont_det : ContinuousOn detFn U := by
    rw [show detFn = ∑ σ : Equiv.Perm (Fin r), fun u ↦ (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin r, soelvfConstraintMatrix st.activeConstraints st.activeBasis u
          (rowSplit (Sum.inl (σ i))) (colSplit (Sum.inl i)) from funext fun u ↦ by
      simp only [detFn, Matrix.det_apply, Finset.sum_apply, Units.smul_def, zsmul_eq_mul,
        Matrix.submatrix_apply, Function.comp_apply]]
    exact Finset.sum_induction _ (ContinuousOn · U) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      continuousOn_const fun σ _ ↦ continuousOn_const.mul
        (continuousOn_finsetProd Finset.univ fun i _ ↦ hcont_entry _ _)
  exact ⟨{u ∈ U | detFn u ≠ 0}, rowSplit, colSplit,
    hcont_det.isOpen_inter_preimage hU isOpen_ne, ⟨hu₀, hdet_u₀⟩,
    fun _ hu ↦ hu.1, fun u hu ↦ ⟨hrank u hu.1, hu.2⟩⟩

private theorem stage_smooth_blocks [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (st.activeBasis j) U)
    (hP : ∀ j, IsOmegaLBarKerSectionOn L U (st.activeBasis j)) :
    (∀ p q : Fin r, SmoothInvFun L U (fun u ↦
      ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
        (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ p q)) ∧
    (∀ (i : Fin (st.activeConstraintCount - r)) (q : Fin r), SmoothInvFun L U (fun u ↦
      (((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)) *
        ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹) i q)) ∧
    (∀ (p : Fin r) (m : Fin (st.activeBasisCount - r)), SmoothInvFun L U (fun u ↦
      (((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ *
        ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
          (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr))) p m)) := by
  have hΓ (i : Fin st.activeConstraintCount) (j : Fin st.activeBasisCount) :
      SmoothInvFun L U
        (fun u ↦ soelvfConstraintMatrix st.activeConstraints st.activeBasis u i j) :=
    ⟨((hγ_smooth i).fderiv_of_isOpen hU (by simp)).clm_apply (hP_smooth j), by
      simpa only [soelvfConstraintMatrix_apply] using
        isVertNullInvariantFunOn_lieDeriv hU hL hrankL ((hP_smooth j).differentiableOn (by simp))
          (isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn hU hL
            ((hP_smooth j).differentiableOn (by simp)) (hP j))
          ((hγ_smooth i).of_le (by simp)) (hγ_inv i)⟩
  have hAinv := smoothInvFun_inv_entry hU (fun _ _ ↦ hΓ _ _) (fun u hu ↦ (hstep u hu).2)
  refine ⟨hAinv, fun i q ↦ ?_, fun p m ↦ ?_⟩
  · simp_rw [Matrix.mul_apply]
    exact smoothInvFun_sum Finset.univ hU fun p _ ↦ smoothInvFun_mul hU (hΓ _ _) (hAinv p q)
  · simp_rw [Matrix.mul_apply]
    exact smoothInvFun_sum Finset.univ hU fun q _ ↦ smoothInvFun_mul hU (hAinv p q) (hΓ _ _)

private theorem stage_drift_smooth [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hX_smooth : ContDiffOn ℝ ∞ st.drift U) (hX_norm : IsVertNullNormalizerOn L U st.drift)
    (i : Fin st.activeConstraintCount) :
    SmoothInvFun L U (fun u ↦ fderiv ℝ (st.activeConstraints i) u (st.drift u)) :=
  ⟨((hγ_smooth i).fderiv_of_isOpen hU (by simp)).clm_apply hX_smooth,
    isVertNullInvariantFunOn_lieDeriv hU hL hrankL (hX_smooth.differentiableOn (by simp)) hX_norm
      ((hγ_smooth i).of_le (by simp)) (hγ_inv i)⟩

/-- Smoothness and `F̄`-invariance of resolved multipliers `stepResolvedMultipliers`. -/
theorem stepResolvedMultipliers_smooth_and_inv [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (st.activeBasis j) U)
    (hP : ∀ j, IsOmegaLBarKerSectionOn L U (st.activeBasis j))
    (hX_smooth : ContDiffOn ℝ ∞ st.drift U) (hX_norm : IsVertNullNormalizerOn L U st.drift)
    (p : Fin r) : ContDiffOn ℝ ∞ (stepResolvedMultipliers st r rowSplit colSplit p) U ∧
      IsVertNullInvariantFunOn L U (stepResolvedMultipliers st r rowSplit colSplit p) := by
  obtain ⟨hAinv, _⟩ := stage_smooth_blocks hU hL hrankL hstep hγ_smooth hγ_inv hP_smooth hP
  have hXγ := stage_drift_smooth hU hL hrankL hγ_smooth hγ_inv hX_smooth hX_norm
  rw [show stepResolvedMultipliers st r rowSplit colSplit p = fun u ↦ ∑ q : Fin r,
      ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
        (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹ p q *
      (-fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)) from
    funext fun u ↦ by
      rw [stepResolvedMultipliers_def, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_neg]]
  exact smoothInvFun_sum Finset.univ hU fun q _ ↦
    smoothInvFun_mul hU (hAinv p q) ⟨(hXγ _).1.neg, isVertNullInvariantFunOn_neg (hXγ _).2⟩

/-- Smoothness and `F̄`-invariance of secondary constraints `stepNextConstraints`. -/
theorem stepNextConstraints_smooth_and_inv [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (st.activeBasis j) U)
    (hP : ∀ j, IsOmegaLBarKerSectionOn L U (st.activeBasis j))
    (hX_smooth : ContDiffOn ℝ ∞ st.drift U) (hX_norm : IsVertNullNormalizerOn L U st.drift)
    (i : Fin (st.activeConstraintCount - r)) :
    ContDiffOn ℝ ∞ (stepNextConstraints st r rowSplit colSplit i) U ∧
      IsVertNullInvariantFunOn L U (stepNextConstraints st r rowSplit colSplit i) := by
  obtain ⟨_, hCA, _⟩ := stage_smooth_blocks hU hL hrankL hstep hγ_smooth hγ_inv hP_smooth hP
  have hXγ := stage_drift_smooth hU hL hrankL hγ_smooth hγ_inv hX_smooth hX_norm
  have hsum := smoothInvFun_sum Finset.univ hU fun q _ ↦
    smoothInvFun_mul hU (hCA i q) (hXγ (rowSplit (Sum.inl q)))
  rw [show stepNextConstraints st r rowSplit colSplit i =
      fun u ↦ fderiv ℝ (st.activeConstraints (rowSplit (Sum.inr i))) u (st.drift u) -
        ∑ q : Fin r, (((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
            (rowSplit ∘ Sum.inr) (colSplit ∘ Sum.inl)) *
          ((soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
            (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl))⁻¹) i q *
          fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u) from
    funext fun u ↦ stepNextConstraints_def st r rowSplit colSplit i u]
  exact ⟨(hXγ _).1.sub hsum.1, isVertNullInvariantFunOn_sub hU
    ((hXγ _).1.differentiableOn (by simp)) (hsum.1.differentiableOn (by simp)) (hXγ _).2 hsum.2⟩

/-- Smoothness, `ker̄ Ω_L` membership, and kernel annihilation for `stepNextBasis`. -/
theorem stepNextBasis_smooth_and_omegaLBarKer [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (st.activeBasis j) U)
    (hP : ∀ j, IsOmegaLBarKerSectionOn L U (st.activeBasis j))
    (m : Fin (st.activeBasisCount - r)) :
    ContDiffOn ℝ ∞ (stepNextBasis st r rowSplit colSplit m) U ∧
      IsOmegaLBarKerSectionOn L U (stepNextBasis st r rowSplit colSplit m) ∧
      ∀ u ∈ U, ∀ n : Fin st.activeConstraintCount,
        fderiv ℝ (st.activeConstraints n) u (stepNextBasis st r rowSplit colSplit m u) = 0 := by
  have hP_diff : ∀ j, DifferentiableOn ℝ (st.activeBasis j) U :=
    fun j ↦ (hP_smooth j).differentiableOn (by simp)
  obtain ⟨_, _, hAB⟩ := stage_smooth_blocks hU hL hrankL hstep hγ_smooth hγ_inv hP_smooth hP
  let A (u) := (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
    (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
  let B (u) := (soelvfConstraintMatrix st.activeConstraints st.activeBasis u).submatrix
    (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr)
  have hterm_diff (p : Fin r) : DifferentiableOn ℝ
      (fun u ↦ (-((A u)⁻¹ * B u) p m) • st.activeBasis (colSplit (Sum.inl p)) u) U :=
    ((hAB p m).1.neg.differentiableOn (by simp)).smul (hP_diff _)
  refine ⟨?_, ?_, fun u hu n ↦ ?_⟩
  · rw [show stepNextBasis st r rowSplit colSplit m =
        fun u ↦ st.activeBasis (colSplit (Sum.inr m)) u -
          ∑ p : Fin r, ((A u)⁻¹ * B u) p m • st.activeBasis (colSplit (Sum.inl p)) u from
      funext fun u ↦ stepNextBasis_def st r rowSplit colSplit m u]
    exact (hP_smooth _).sub (ContDiffOn.sum fun p _ ↦ (hAB p m).1.smul (hP_smooth _))
  · rw [show stepNextBasis st r rowSplit colSplit m =
        st.activeBasis (colSplit (Sum.inr m)) + fun u ↦
          ∑ p : Fin r, (-((A u)⁻¹ * B u) p m) • st.activeBasis (colSplit (Sum.inl p)) u from
      funext fun u ↦ by
        simp only [stepNextBasis_def, Pi.add_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          neg_smul]; rfl]
    exact isOmegaLBarKerSectionOn_add hU (hP_diff _)
      (differentiableOn_finset_sum Finset.univ fun p _ ↦ hterm_diff p) (hP _)
      (isOmegaLBarKerSectionOn_sum Finset.univ hU (fun p _ ↦ hterm_diff p) fun p _ ↦
        isOmegaLBarKerSectionOn_smul hU ((hAB p m).1.neg.differentiableOn (by simp))
          (isVertNullInvariantFunOn_neg (hAB p m).2) (hP_diff _) (hP _))
  · let kVec : Fin st.activeBasisCount → ℝ := fun j ↦
      Sum.elim (fun p ↦ -((A u)⁻¹ * B u) p m) (fun m' ↦ if m' = m then 1 else 0) (colSplit.symm j)
    have h0 : (soelvfConstraintMatrix st.activeConstraints st.activeBasis u *ᵥ kVec) n = 0 := by
      dsimp only [kVec, A, B]
      simpa only [Pi.zero_apply] using
        congr_fun (matrix_rightKer_col_mulVec (hstep u hu).1 rowSplit colSplit (hstep u hu).2 m) n
    have hsum_eq : stepNextBasis st r rowSplit colSplit m u =
        ∑ j : Fin st.activeBasisCount, kVec j • st.activeBasis j u := by
      rw [← colSplit.sum_comp, Fintype.sum_sum_type]
      have h1 :
          (∑ p : Fin r,
            kVec (colSplit (Sum.inl p)) • st.activeBasis (colSplit (Sum.inl p)) u) =
          -∑ p : Fin r, ((A u)⁻¹ * B u) p m • st.activeBasis (colSplit (Sum.inl p)) u := by
        simp only [kVec, Equiv.symm_apply_apply, Sum.elim_inl, neg_smul, Finset.sum_neg_distrib]
      have h2 : (∑ m' : Fin (st.activeBasisCount - r),
          kVec (colSplit (Sum.inr m')) • st.activeBasis (colSplit (Sum.inr m')) u) =
          st.activeBasis (colSplit (Sum.inr m)) u := by
        simp only [kVec, Equiv.symm_apply_apply, Sum.elim_inr]
        rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [hm'])
          (fun hm ↦ absurd (Finset.mem_univ m) hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          one_smul]
      rw [h1, h2, stepNextBasis_def]; abel
    rw [hsum_eq, map_sum]; simp_rw [map_smul, smul_eq_mul, mul_comm (kVec _)]
    simpa only [Matrix.mulVec, dotProduct, soelvfConstraintMatrix_apply] using h0

/-- Smoothness and SOELVF preservation for `stepNextDrift`. -/
theorem stepNextDrift_smooth_and_soelvf [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_smooth : ∀ i, ContDiffOn ℝ ∞ (st.activeConstraints i) U)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (st.activeBasis j) U)
    (hP : ∀ j, IsOmegaLBarKerSectionOn L U (st.activeBasis j))
    (hX_smooth : ContDiffOn ℝ ∞ st.drift U) (hX_sol : IsEnergySolutionOn L U st.drift)
    (hX_norm : IsVertNullNormalizerOn L U st.drift) :
    ContDiffOn ℝ ∞ (stepNextDrift st r rowSplit colSplit) U ∧
      IsEnergySolutionOn L U (stepNextDrift st r rowSplit colSplit) ∧
      IsVertNullNormalizerOn L U (stepNextDrift st r rowSplit colSplit) ∧
      IsOmegaLBarKerSectionOn L U (stepNextDrift st r rowSplit colSplit - st.drift) := by
  have hu := fun p ↦ stepResolvedMultipliers_smooth_and_inv hU hL hrankL hstep hγ_smooth hγ_inv
    hP_smooth hP hX_smooth hX_norm p
  have hP_diff : ∀ j, DifferentiableOn ℝ (st.activeBasis j) U :=
    fun j ↦ (hP_smooth j).differentiableOn (by simp)
  have hterm_diff (p : Fin r) : DifferentiableOn ℝ
      (fun u ↦ stepResolvedMultipliers st r rowSplit colSplit p u •
        st.activeBasis (colSplit (Sum.inl p)) u) U :=
    ((hu p).1.differentiableOn (by simp)).smul (hP_diff _)
  have hsum_diff := differentiableOn_finset_sum Finset.univ fun p _ ↦ hterm_diff p
  have hsum_bar : IsOmegaLBarKerSectionOn L U
      (fun u ↦ ∑ p : Fin r, stepResolvedMultipliers st r rowSplit colSplit p u •
        st.activeBasis (colSplit (Sum.inl p)) u) :=
    isOmegaLBarKerSectionOn_sum Finset.univ hU (fun p _ ↦ hterm_diff p) fun p _ ↦
      isOmegaLBarKerSectionOn_smul hU ((hu p).1.differentiableOn (by simp)) (hu p).2
        (hP_diff _) (hP _)
  have hdrift_eq : stepNextDrift st r rowSplit colSplit =
      st.drift + fun u ↦ ∑ p : Fin r, stepResolvedMultipliers st r rowSplit colSplit p u •
        st.activeBasis (colSplit (Sum.inl p)) u := funext fun u ↦ stepNextDrift_def _ _ _ _ u
  have hdiff_eq : stepNextDrift st r rowSplit colSplit - st.drift =
      fun u ↦ ∑ p : Fin r, stepResolvedMultipliers st r rowSplit colSplit p u •
        st.activeBasis (colSplit (Sum.inl p)) u := funext fun u ↦ by simp [stepNextDrift_def]
  refine ⟨hdrift_eq ▸ hX_smooth.add (ContDiffOn.sum fun p _ ↦ (hu p).1.smul (hP_smooth _)),
    isEnergySolutionOn_iff.mpr fun u hu_mem ↦ by
      rw [hdrift_eq, constraintOneForm_add_omegaLKer
        ((isOmegaLBarKerSectionOn_iff.mp hsum_bar).2.2.1 u
          (mem_firstOrderConstraintSet_iff.mp hu_mem).1),
        isEnergySolutionOn_iff.mp hX_sol u hu_mem],
    hdrift_eq ▸ isVertNullNormalizerOn_add hU (hX_smooth.differentiableOn (by simp)) hsum_diff
      hX_norm (isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn hU hL hsum_diff hsum_bar),
    hdiff_eq ▸ hsum_bar⟩

/-- Stabilization of current active constraints on the secondary zero locus for ANY choice of
remaining multipliers and gauge term `G₀`. -/
theorem stepNext_stabilizes_prev_constraints {L : E × E → ℝ} {U : Set (E × E)}
    {st : ConstraintStage E} {r : ℕ}
    {rowSplit : Fin r ⊕ Fin (st.activeConstraintCount - r) ≃ Fin st.activeConstraintCount}
    {colSplit : Fin r ⊕ Fin (st.activeBasisCount - r) ≃ Fin st.activeBasisCount}
    (hstep : HasConstantRankStepOn U st r rowSplit colSplit)
    (hγ_inv : ∀ i, IsVertNullInvariantFunOn L U (st.activeConstraints i))
    {u_rem : Fin (st.activeBasisCount - r) → E × E → ℝ} {G₀ : E × E → E × E}
    (hG₀ : IsVertNullSectionOn L U G₀) {u : E × E} (hu : u ∈ U)
    (hzero : ∀ i, stepNextConstraints st r rowSplit colSplit i u = 0)
    (n : Fin st.activeConstraintCount) :
    let X_EL := stepNextDrift st r rowSplit colSplit +
      (fun x ↦ ∑ m : Fin (st.activeBasisCount - r),
        u_rem m x • stepNextBasis st r rowSplit colSplit m x) + G₀
    fderiv ℝ (st.activeConstraints n) u (X_EL u) = 0 := by
  intro X_EL
  let Γ := soelvfConstraintMatrix st.activeConstraints st.activeBasis u
  let A := Γ.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inl)
  let B := Γ.submatrix (rowSplit ∘ Sum.inl) (colSplit ∘ Sum.inr)
  let z : Fin st.activeBasisCount → ℝ := fun j ↦
    Sum.elim (fun p ↦ stepResolvedMultipliers st r rowSplit colSplit p u -
      ∑ m : Fin (st.activeBasisCount - r), (A⁻¹ * B) p m * u_rem m u) (fun m ↦ u_rem m u)
      (colSplit.symm j)
  have hX_decomp : stepNextDrift st r rowSplit colSplit u +
      (∑ m : Fin (st.activeBasisCount - r), u_rem m u • stepNextBasis st r rowSplit colSplit m u) =
      st.drift u + ∑ j : Fin st.activeBasisCount, z j • st.activeBasis j u := by
    rw [← colSplit.sum_comp, Fintype.sum_sum_type, stepNextDrift_def]
    simp only [stepNextBasis_def, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    have h1 : ∑ p : Fin r, z (colSplit (Sum.inl p)) • st.activeBasis (colSplit (Sum.inl p)) u =
        (∑ p : Fin r, stepResolvedMultipliers st r rowSplit colSplit p u •
          st.activeBasis (colSplit (Sum.inl p)) u) -
          ∑ p : Fin r, (∑ m : Fin (st.activeBasisCount - r), u_rem m u * (A⁻¹ * B) p m) •
            st.activeBasis (colSplit (Sum.inl p)) u := by
      simp only [z, Equiv.symm_apply_apply, Sum.elim_inl, sub_smul, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦
        congrArg (· • _) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)
    have h2 : ∑ m : Fin (st.activeBasisCount - r),
        z (colSplit (Sum.inr m)) • st.activeBasis (colSplit (Sum.inr m)) u =
        ∑ m : Fin (st.activeBasisCount - r),
          u_rem m u • st.activeBasis (colSplit (Sum.inr m)) u := by simp [z]
    rw [h1, h2, Finset.sum_comm]; simp only [Finset.sum_smul]; abel
  have hmul : Γ *ᵥ z = fun q ↦ -fderiv ℝ (st.activeConstraints q) u (st.drift u) := by
    refine (matrix_mulVec_eq_iff_block_split (hstep u hu).1 rowSplit colSplit (hstep u hu).2
      (fun q ↦ -fderiv ℝ (st.activeConstraints q) u (st.drift u)) z).mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
    · have hi := hzero i; rw [stepNextConstraints_def] at hi
      simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, neg_add_eq_zero]
      exact sub_eq_zero.mp hi
    · simp only [z, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        stepResolvedMultipliers_def]
      rw [show (fun q ↦ -fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)) =
          -(fun q ↦ fderiv ℝ (st.activeConstraints (rowSplit (Sum.inl q))) u (st.drift u)) from rfl,
        Matrix.mulVec_neg, Pi.neg_apply]
  have hG0 := (isVertNullInvariantFunOn_iff.mp (hγ_inv n)).2.2 u hu (G₀ u)
    (isVertNullSectionOn_iff.mp hG₀ u hu)
  change fderiv ℝ (st.activeConstraints n) u ((stepNextDrift st r rowSplit colSplit u +
      ∑ m : Fin (st.activeBasisCount - r),
        u_rem m u • stepNextBasis st r rowSplit colSplit m u) + G₀ u) = 0
  rw [hX_decomp, map_add, hG0, add_zero, map_add, map_sum]; simp_rw [map_smul, smul_eq_mul]
  have hΓz : (Γ *ᵥ z) n = -fderiv ℝ (st.activeConstraints n) u (st.drift u) := congr_fun hmul n
  dsimp only [Γ] at hΓz
  simp only [Matrix.mulVec, dotProduct, soelvfConstraintMatrix_apply] at hΓz
  rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _), hΓz, add_neg_cancel]

end MatrixSplittingAndStep

end Papers.arxiv_2006_02614
