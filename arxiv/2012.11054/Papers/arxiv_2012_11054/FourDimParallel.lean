module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11054.FourDimKahler

import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Classification of $4$-Dimensional Metric Lie Algebras with Parallel Skew Endomorphism

Completes the classification (`[Herrera, Section 3]`, underlying Table 1 of `arXiv:2012.11054`,
Section 3) of all $4$-dimensional real metric Lie algebras `(H, ⟨·,·⟩)` admitting an invertible
parallel skew-symmetric endomorphism `S : H →ₗ[ℝ] H`.

## Main declarations

* `Papers.arxiv_2012_11054.kahler_dim_derived_three_abelian`,
  `Papers.arxiv_2012_11054.kahler_dim_derived_three_heisenberg_aligned`,
  `Papers.arxiv_2012_11054.kahler_dim_derived_three_heisenberg_skew`,
  `Papers.arxiv_2012_11054.isFourDimParallelClass_of_kahler`: classification of $4$-dimensional
  real Kähler metric Lie algebras (single-eigenvalue case `S² = -c² • I`).
* `Papers.arxiv_2012_11054.exists_orthonormal_adapted_basis`: spectral decomposition of `S²` into
  two orthogonal $S$-invariant planes.
* `Papers.arxiv_2012_11054.fourDimParallel_distinct_eigenvalues`: classification in the
  distinct-eigenvalue case (`α₁ ≠ α₂`).
* `Papers.arxiv_2012_11054.IsFourDimParallelClass.isSkewSymmetric_bijective_parallel`: converse
  verification that every member of the eight canonical families carries a skew-symmetric,
  bijective, parallel endomorphism `S`.
* `Papers.arxiv_2012_11054.exists_fourDimParallelBasis`,
  `Papers.arxiv_2012_11054.isFourDimParallelClass_iff`: complete forward and bidirectional
  classification theorems for `[Herrera, Section 3]`.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3 (`\label{tabla1}`, citing `[Herrera, Section 3]`): `isFourDimParallelClass_of_kahler`,
  `fourDimParallel_distinct_eigenvalues`, `exists_fourDimParallelBasis`,
  `isFourDimParallelClass_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 0. Local Algebraic and Frame Helpers -/

section LocalHelpers

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

private theorem exists_sign_pos {x : ℝ} (hx : x ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ σ ^ 2 = 1 ∧ σ ≠ 0 ∧ 0 < σ * x := by
  by_cases h : 0 < x
  · exact ⟨1, by norm_num, by norm_num, one_ne_zero, by linarith⟩
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    exact ⟨-1, by norm_num, by norm_num, by norm_num, by linarith⟩

private theorem ofScaledOrthonormal_basis_eq {S : H →ₗ[ℝ] H} {a₁ a₂ : ℝ}
    (hdim : Module.finrank ℝ H = 4) {v₀ v₁ v₂ v₃ : H} (hv : Orthonormal ℝ ![v₀, v₁, v₂, v₃])
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : S v₀ = a₁ • v₁) (h1 : S v₁ = -a₁ • v₀)
    (h2 : S v₂ = a₂ • v₃) (h3 : S v₃ = -a₂ • v₂) :
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal hdim hv hr₁ hr₂ h0 h1 h2 h3
    bs.basis 0 = r₁ • v₀ ∧ bs.basis 1 = r₁ • v₁ ∧
      bs.basis 2 = r₂ • v₂ ∧ bs.basis 3 = r₂ • v₃ :=
  ⟨FourDimAdaptedBasis.ofScaledOrthonormal_basis_zero hdim hv hr₁ hr₂ h0 h1 h2 h3,
   FourDimAdaptedBasis.ofScaledOrthonormal_basis_one hdim hv hr₁ hr₂ h0 h1 h2 h3,
   FourDimAdaptedBasis.ofScaledOrthonormal_basis_two hdim hv hr₁ hr₂ h0 h1 h2 h3,
   FourDimAdaptedBasis.ofScaledOrthonormal_basis_three hdim hv hr₁ hr₂ h0 h1 h2 h3⟩

private theorem isCaseR2Aff_of_orthonormal (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} {u₁ v₁ u₂ v₂ : H} {q a₁ a₂ : ℝ}
    (hv : Orthonormal ℝ ![u₁, v₁, u₂, v₂]) (hq : 0 < q) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hS0 : S u₁ = a₁ • v₁) (hS1 : S v₁ = -a₁ • u₁)
    (hS2 : S u₂ = a₂ • v₂) (hS3 : S v₂ = -a₂ • u₂)
    (h01 : ⁅u₁, v₁⁆ = 0) (h02 : ⁅u₁, u₂⁆ = 0) (h03 : ⁅u₁, v₂⁆ = 0)
    (h12 : ⁅v₁, u₂⁆ = 0) (h13 : ⁅v₁, v₂⁆ = 0) (h23 : ⁅u₂, v₂⁆ = q • v₂) :
    IsCaseR2Aff H S := by
  have hri : 0 < q⁻¹ := inv_pos.mpr hq
  let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := S) (a₁ := a₁) (a₂ := a₂)
    hdim hv hri hri hS0 hS1 hS2 hS3
  obtain ⟨hb0, hb1, hb2, hb3⟩ := ofScaledOrthonormal_basis_eq hdim hv hri hri hS0 hS1 hS2 hS3
  have hbr {i j : Fin 4} {x y : H} (hi : bs.basis i = q⁻¹ • x) (hj : bs.basis j = q⁻¹ • y)
      (h : ⁅x, y⁆ = 0) : ⁅bs.basis i, bs.basis j⁆ = 0 := by rw [hi, hj, smul_lie, lie_smul, h]; simp
  refine ⟨q⁻¹ ^ 2, a₁, a₂, sq_pos_of_pos hri, ha₁, ha₂, bs,
    hbr hb0 hb1 h01, hbr hb0 hb2 h02, hbr hb0 hb3 h03, hbr hb1 hb2 h12, hbr hb1 hb3 h13, ?_⟩
  rw [hb2, hb3, smul_lie, lie_smul, h23]; simp only [smul_smul]; congr 1; field_simp [hq.ne']

private theorem isCaseAbelian4_of_orthonormal (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} {u₁ v₁ u₂ v₂ : H} {a₁ a₂ : ℝ}
    (hv : Orthonormal ℝ ![u₁, v₁, u₂, v₂]) (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁)
    (hS0 : S u₁ = a₁ • v₁) (hS1 : S v₁ = -a₁ • u₁)
    (hS2 : S u₂ = a₂ • v₂) (hS3 : S v₂ = -a₂ • u₂)
    (h01 : ⁅u₁, v₁⁆ = 0) (h02 : ⁅u₁, u₂⁆ = 0) (h03 : ⁅u₁, v₂⁆ = 0)
    (h12 : ⁅v₁, u₂⁆ = 0) (h13 : ⁅v₁, v₂⁆ = 0) (h23 : ⁅u₂, v₂⁆ = 0) :
    IsCaseAbelian4 H S := by
  let bs₀ := FourDimAdaptedBasis.ofScaledOrthonormal (S := S) (a₁ := a₁) (a₂ := a₂)
    hdim hv one_pos one_pos hS0 hS1 hS2 hS3
  have h1 {x : H} (h : ‖x‖ ^ 2 = (1 : ℝ) ^ 2) : ‖x‖ ^ 2 = 1 := by simpa using h
  let bs : FourDimAdaptedBasis H S 1 1 a₁ a₂ :=
    { basis := bs₀.basis, pairwise_inner_zero := bs₀.pairwise_inner_zero,
      norm_sq_zero := h1 bs₀.norm_sq_zero, norm_sq_one := h1 bs₀.norm_sq_one,
      norm_sq_two := h1 bs₀.norm_sq_two, norm_sq_three := h1 bs₀.norm_sq_three,
      map_zero := bs₀.map_zero, map_one := bs₀.map_one,
      map_two := bs₀.map_two, map_three := bs₀.map_three }
  obtain ⟨hb0, hb1, hb2, hb3⟩ :=
    ofScaledOrthonormal_basis_eq hdim hv one_pos one_pos hS0 hS1 hS2 hS3
  have hbr {i j : Fin 4} {x y : H} (hi : bs₀.basis i = (1 : ℝ) • x)
      (hj : bs₀.basis j = (1 : ℝ) • y) (h : ⁅x, y⁆ = 0) : ⁅bs.basis i, bs.basis j⁆ = 0 := by
    change ⁅bs₀.basis i, bs₀.basis j⁆ = 0; rw [hi, hj, one_smul, one_smul, h]
  exact ⟨a₁, a₂, ha₂, hle, bs, hbr hb0 hb1 h01, hbr hb0 hb2 h02, hbr hb0 hb3 h03,
    hbr hb1 hb2 h12, hbr hb1 hb3 h13, hbr hb2 hb3 h23⟩

variable [FiniteDimensional ℝ H]

private theorem exists_unit_orth_derived_three (hdim : Module.finrank ℝ H = 4)
    (hd3 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 3) :
    ∃ e₁ : H, ‖e₁‖ = 1 ∧
      ∀ x : H, x ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ↔ ⟪x, e₁⟫ = 0 := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  have hDorth1 : Module.finrank ℝ Dᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal D; rw [hd3, hdim] at h1; omega
  obtain ⟨e₁, he₁O, he₁1⟩ := exists_unit_mem_of_finrank_pos Dᗮ (by omega)
  have hDorth_eq : Dᗮ = ℝ ∙ e₁ :=
    eq_span_singleton_of_finrank_one hDorth1 he₁O (fun h ↦ by simp [h] at he₁1)
  refine ⟨e₁, he₁1, fun x ↦ ?_⟩
  change x ∈ D ↔ ⟪x, e₁⟫ = 0
  rw [← D.orthogonal_orthogonal, Submodule.mem_orthogonal, hDorth_eq]
  refine ⟨fun h ↦ by rw [real_inner_comm]; exact h e₁ (Submodule.mem_span_singleton_self e₁),
    fun h w hw ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [real_inner_smul_left, real_inner_comm, h, mul_zero]

private theorem kahler_e1_e2_f2_decomp (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {e₁ e₂ : H} (hv : Orthonormal ℝ ![e₁, J e₁, e₂, J e₂])
    (hmemD_iff : ∀ x : H, x ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ↔ ⟪x, e₁⟫ = 0)
    (h_f1e2 : ⁅J e₁, e₂⁆ = 0) (h_f1f2 : ⁅J e₁, J e₂⁆ = 0) :
    ⁅e₁, e₂⁆ = ⟪⁅e₁, e₂⁆, e₂⟫ • e₂ + ⟪⁅e₁, e₂⁆, J e₂⟫ • J e₂ ∧
    ⁅e₁, J e₂⁆ = -⟪⁅e₁, e₂⁆, J e₂⟫ • e₂ + ⟪⁅e₁, e₂⁆, e₂⟫ • J e₂ := by
  have h_e1f2_eq : ⁅e₁, J e₂⁆ = J ⁅e₁, e₂⁆ := by
    have hN := kahler_nijenhuis hJ_sq hJ_par e₁ e₂
    rw [h_f1f2, h_f1e2, map_zero, zero_sub, sub_zero] at hN
    have h1 : J ⁅e₁, J e₂⁆ = -⁅e₁, e₂⁆ := (sub_eq_zero.mp hN).symm
    have h2 := congrArg J h1; rw [hJ_sq, map_neg] at h2; exact neg_inj.mp h2
  have he1e2_f1 : ⟪⁅e₁, e₂⁆, J e₁⟫ = 0 := by
    have h1 : ⟪⁅e₁, e₂⁆, J e₁⟫ = -⟪J ⁅e₁, e₂⁆, e₁⟫ := by rw [hJ_skew ⁅e₁, e₂⁆ e₁, neg_neg]
    rw [h1, ← h_e1f2_eq, (hmemD_iff _).mp (mem_derived_one _ _), neg_zero]
  have h1 : ⁅e₁, e₂⁆ = ⟪⁅e₁, e₂⁆, e₂⟫ • e₂ + ⟪⁅e₁, e₂⁆, J e₂⟫ • J e₂ := by
    have h := expand_orthonormal_fin4 hdim hv ⁅e₁, e₂⁆
    simp only [(hmemD_iff _).mp (mem_derived_one _ _), he1e2_f1, zero_smul, zero_add] at h
    exact h
  refine ⟨h1, ?_⟩
  conv_lhs => rw [h_e1f2_eq, h1]
  rw [map_add, map_smul, map_smul, hJ_sq e₂, smul_neg, ← neg_smul, add_comm]

end LocalHelpers

/-! ### 1. $4$-Dimensional Kähler Classification for $\dim [\mathfrak{h}, \mathfrak{h}] = 3$ -/

section KahlerHighDerived

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

/-- Subcase `dim [H, H] = 3` with abelian derived ideal: `r'_{4,λ,0}` (Case 3). -/
theorem kahler_dim_derived_three_abelian (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    (hd3 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule = 3)
    (hDab : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ = 0) :
    IsCaseR4Lam H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  obtain ⟨e₁, he₁1, hmemD_iff⟩ := exists_unit_orth_derived_three hdim hd3
  obtain ⟨e₂, hv'⟩ := exists_orthonormal_J_extension hdim hJ_skew hJ_sq he₁1
  let f₁ : H := J e₁; let f₂ : H := J e₂
  have hv : Orthonormal ℝ ![e₁, f₁, e₂, f₂] := hv'
  have horth := (orthonormal_fin4_iff e₁ f₁ e₂ f₂).mp hv
  have hf₁D : f₁ ∈ D := (hmemD_iff f₁).mpr (hJ_skew.inner_self e₁)
  have he₂D : e₂ ∈ D := (hmemD_iff e₂).mpr (by rw [real_inner_comm]; exact horth.2.2.1)
  have hf₂D : f₂ ∈ D := (hmemD_iff f₂).mpr (by rw [real_inner_comm]; exact horth.2.2.2.1)
  have hDexp (w : H) (hw : w ∈ D) : w = ⟪w, f₁⟫ • f₁ + ⟪w, e₂⟫ • e₂ + ⟪w, f₂⟫ • f₂ := by
    have h := expand_orthonormal_fin4 hdim hv w
    rw [(hmemD_iff w).mp hw, zero_smul, zero_add] at h; exact h
  have h_f1e2 : ⁅f₁, e₂⁆ = 0 := hDab f₁ hf₁D e₂ he₂D
  have h_f1f2 : ⁅f₁, f₂⁆ = 0 := hDab f₁ hf₁D f₂ hf₂D
  have h_e2f2 : ⁅e₂, f₂⁆ = 0 := hDab e₂ he₂D f₂ hf₂D
  set a : ℝ := ⟪⁅e₁, e₂⁆, e₂⟫; set b : ℝ := ⟪⁅e₁, e₂⁆, f₂⟫
  obtain ⟨he1e2_exp, he1f2_exp⟩ :=
    kahler_e1_e2_f2_decomp hdim hJ_skew hJ_sq hJ_par hv' hmemD_iff h_f1e2 h_f1f2
  change ⁅e₁, e₂⁆ = a • e₂ + b • f₂ at he1e2_exp
  change ⁅e₁, f₂⁆ = -b • e₂ + a • f₂ at he1f2_exp
  have hf2e2 : ⟪f₂, e₂⟫ = 0 := by rw [real_inner_comm]; exact horth.2.2.2.2.2.2
  have ha0 : a = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ e₂ f₂
    rw [h_e2f2, inner_zero_left, add_zero, ← lie_skew f₂ e₁, inner_neg_left,
      show J f₂ = -e₂ from hJ_sq e₂, show J e₂ = f₂ from rfl, inner_neg_right,
      he1e2_exp, he1f2_exp] at hc0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1.2.2.1,
      horth.1.2.2.2, horth.2.2.2.2.2.2, hf2e2] at hc0
    linarith only [hc0]
  have he1e2 : ⁅e₁, e₂⁆ = b • f₂ := by rw [he1e2_exp, ha0, zero_smul, zero_add]
  have he1f2 : ⁅e₁, f₂⁆ = -b • e₂ := by rw [he1f2_exp, ha0, zero_smul, add_zero]
  have he1f1_f2 : ⟪⁅e₁, f₁⁆, f₂⟫ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₁ e₂
    rw [h_f1e2, inner_zero_left, add_zero, show J f₁ = -e₁ from hJ_sq e₁, inner_neg_right,
      (hmemD_iff _).mp (mem_derived_one _ _), neg_zero, add_zero] at hc0; exact hc0
  have he1f1_e2 : ⟪⁅e₁, f₁⁆, e₂⟫ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₁ f₂
    rw [h_f1f2, inner_zero_left, add_zero, show J f₁ = -e₁ from hJ_sq e₁, inner_neg_right,
      (hmemD_iff _).mp (mem_derived_one _ _), neg_zero, add_zero,
      show J f₂ = -e₂ from hJ_sq e₂, inner_neg_right, neg_eq_zero] at hc0; exact hc0
  set q : ℝ := ⟪⁅e₁, f₁⁆, f₁⟫
  have he1f1 : ⁅e₁, f₁⁆ = q • f₁ := by
    have h := hDexp ⁅e₁, f₁⁆ (mem_derived_one _ _)
    simp only [he1f1_e2, he1f1_f2, zero_smul, add_zero] at h; exact h
  have hD_le (W : Submodule ℝ H) (hm1 : ⁅e₁, f₁⁆ ∈ W) (hm2 : ⁅e₁, e₂⁆ ∈ W)
      (hm3 : ⁅e₁, f₂⁆ ∈ W) : D ≤ W := by
    dsimp only [D]
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    rw [expand_orthonormal_fin4 hdim hv x, expand_orthonormal_fin4 hdim hv y]
    have h10 : ⁅f₁, e₁⁆ = -⁅e₁, f₁⁆ := by rw [← lie_skew f₁ e₁]
    have h20 : ⁅e₂, e₁⁆ = -⁅e₁, e₂⁆ := by rw [← lie_skew e₂ e₁]
    have h30 : ⁅f₂, e₁⁆ = -⁅e₁, f₂⁆ := by rw [← lie_skew f₂ e₁]
    have hsk {u v : H} (h : ⁅u, v⁆ = 0) : ⁅v, u⁆ = 0 := by rw [← lie_skew v u, h, neg_zero]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h_f1e2, h_f1f2, h_e2f2,
      h10, h20, h30, hsk h_f1e2, hsk h_f1f2, hsk h_e2f2, smul_zero, add_zero, zero_add, smul_neg]
    repeat any_goals (first | apply W.add_mem | apply W.neg_mem | apply W.smul_mem)
    all_goals first | exact hm1 | exact hm2 | exact hm3
  have hq0 : q ≠ 0 := fun hq ↦ by
    have hle := hD_le ((ℝ ∙ f₂) ⊔ (ℝ ∙ e₂))
      (by rw [he1f1, hq, zero_smul]; exact Submodule.zero_mem _)
      (by rw [he1e2]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨b, rfl⟩))
      (by rw [he1f2]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨-b, rfl⟩))
    have := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ f₂) (ℝ ∙ e₂)
    have := finrank_span_singleton_le_one f₂; have := finrank_span_singleton_le_one e₂
    have hD3 : Module.finrank ℝ D = 3 := hd3
    have := Submodule.finrank_mono hle; omega
  have hb0 : b ≠ 0 := fun hb ↦ by
    have hle := hD_le (ℝ ∙ f₁)
      (by rw [he1f1]; exact Submodule.mem_span_singleton.mpr ⟨q, rfl⟩)
      (by rw [he1e2, hb, zero_smul]; exact Submodule.zero_mem _)
      (by rw [he1f2, hb, neg_zero, zero_smul]; exact Submodule.zero_mem _)
    have hD3 : Module.finrank ℝ D = 3 := hd3
    have := Submodule.finrank_mono hle; have := finrank_span_singleton_le_one f₁; omega
  obtain ⟨σ₁, hσ₁_abs, _, hσ₁_ne, hσ₁q⟩ := exists_sign_pos hq0
  obtain ⟨σ₂, hσ₂_abs, hσ₂_sq, hσ₂_ne, hσ₂_pos⟩ := exists_sign_pos (mul_ne_zero hσ₁_ne hb0)
  have hσ₁₂b : 0 < σ₁ * σ₂ * b := by linear_combination hσ₂_pos
  have hv_fin := orthonormal_sign_scale hv hσ₁_abs hσ₁_abs (by norm_num : |(1 : ℝ)| = 1) hσ₂_abs
  let r : ℝ := (σ₁ * σ₂ * b)⁻¹
  have hr : 0 < r := inv_pos.mpr hσ₁₂b
  have hS0 : (c • J) (σ₁ • e₁) = c • (σ₁ • f₁) := by
    simp only [map_smul, LinearMap.smul_apply, show J e₁ = f₁ from rfl]; module
  have hS1 : (c • J) (σ₁ • f₁) = -c • (σ₁ • e₁) := by
    simp only [map_smul, LinearMap.smul_apply, show J f₁ = -e₁ from hJ_sq e₁]; module
  have hS2 : (c • J) ((1 : ℝ) • e₂) = (σ₂ * c) • (σ₂ • f₂) := by
    simp only [one_smul, LinearMap.smul_apply, show J e₂ = f₂ from rfl, smul_smul]
    congr 1; linear_combination -c * hσ₂_sq
  have hS3 : (c • J) (σ₂ • f₂) = -(σ₂ * c) • ((1 : ℝ) • e₂) := by
    simp only [one_smul, map_smul, LinearMap.smul_apply, show J f₂ = -e₂ from hJ_sq e₂]; module
  let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := σ₂ * c)
    hdim hv_fin hr hr hS0 hS1 hS2 hS3
  obtain ⟨hb0', hb1', hb2', hb3'⟩ :=
    ofScaledOrthonormal_basis_eq hdim hv_fin hr hr hS0 hS1 hS2 hS3
  refine ⟨r * (σ₁ * q), r ^ 2, c, σ₂ * c, mul_pos hr hσ₁q, sq_pos_of_pos hr, hc,
    mul_ne_zero hσ₂_ne hc.ne', bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0', hb1', smul_lie, lie_smul, smul_lie, lie_smul, he1f1]; simp only [smul_smul]; congr 1
    ring
  · rw [hb0', hb2', hb3', one_smul, smul_lie, lie_smul, smul_lie, he1e2]; simp only [smul_smul]
    congr 1; dsimp only [r]; field_simp [hσ₁₂b.ne']; linear_combination -hσ₂_sq
  · rw [hb0', hb3', hb2', one_smul, smul_lie, lie_smul, smul_lie, lie_smul, he1f2]
    simp only [smul_smul, ← neg_smul]; congr 1; dsimp only [r]; field_simp [hσ₁₂b.ne']
  · rw [hb1', hb2', one_smul, smul_lie, lie_smul, smul_lie, h_f1e2]; simp
  · rw [hb1', hb3', smul_lie, lie_smul, smul_lie, lie_smul, h_f1f2]; simp
  · rw [hb2', hb3', one_smul, smul_lie, lie_smul, lie_smul, h_e2f2]; simp

/-- Subcase `dim [H, H] = 3` with Heisenberg derived ideal whose commutator line is `ℝ ∙ J e₁`
(`e₁ ⊥ [H, H]`): yields `d_{4,1/2}` (Case 5) or `d'_{4,δ/2}` (Case 7). -/
theorem kahler_dim_derived_three_heisenberg_aligned (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    {e₁ : H} (he₁1 : ‖e₁‖ = 1)
    (hmemD_iff : ∀ x : H, x ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ↔ ⟪x, e₁⟫ = 0)
    (hcent : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, J e₁⁆ = 0)
    (hspan_br : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ∃ r : ℝ, ⁅u, v⁆ = r • J e₁)
    (hnonab : ∃ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∃ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ ≠ 0)
    (hideal : ∀ x : H, ∃ κ : ℝ, ⁅x, J e₁⁆ = κ • J e₁) :
    IsCaseD4Half H (c • J) ∨ IsCaseD4Prime H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  obtain ⟨e₂, hv'⟩ := exists_orthonormal_J_extension hdim hJ_skew hJ_sq he₁1
  let f₁ : H := J e₁; let f₂ : H := J e₂
  have hv : Orthonormal ℝ ![e₁, f₁, e₂, f₂] := hv'
  have horth := (orthonormal_fin4_iff e₁ f₁ e₂ f₂).mp hv
  have hf₁D : f₁ ∈ D := (hmemD_iff f₁).mpr (hJ_skew.inner_self e₁)
  have he₂D : e₂ ∈ D := (hmemD_iff e₂).mpr (by rw [real_inner_comm]; exact horth.2.2.1)
  have hf₂D : f₂ ∈ D := (hmemD_iff f₂).mpr (by rw [real_inner_comm]; exact horth.2.2.2.1)
  have hDexp (w : H) (hw : w ∈ D) : w = ⟪w, f₁⟫ • f₁ + ⟪w, e₂⟫ • e₂ + ⟪w, f₂⟫ • f₂ := by
    have h := expand_orthonormal_fin4 hdim hv w
    rw [(hmemD_iff w).mp hw, zero_smul, zero_add] at h; exact h
  have h_f1e2 : ⁅f₁, e₂⁆ = 0 := by rw [← lie_skew f₁ e₂, hcent e₂ he₂D, neg_zero]
  have h_f1f2 : ⁅f₁, f₂⁆ = 0 := by rw [← lie_skew f₁ f₂, hcent f₂ hf₂D, neg_zero]
  obtain ⟨μ, h_e2f2⟩ := hspan_br e₂ he₂D f₂ hf₂D
  obtain ⟨κ, h_e1f1⟩ := hideal e₁
  have hμ0 : μ ≠ 0 := fun hμ ↦ by
    obtain ⟨u, huD, v, hvD, huv⟩ := hnonab
    rw [hDexp u huD, hDexp v hvD] at huv
    have h21 : ⁅e₂, f₁⁆ = 0 := hcent e₂ he₂D
    have h31 : ⁅f₂, f₁⁆ = 0 := hcent f₂ hf₂D
    have h32 : ⁅f₂, e₂⁆ = 0 := by rw [← lie_skew f₂ e₂, h_e2f2, hμ, zero_smul, neg_zero]
    rw [hμ, zero_smul] at h_e2f2
    simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, h_f1e2, h_f1f2, h_e2f2,
      h21, h31, h32] at huv
  set a : ℝ := ⟪⁅e₁, e₂⁆, e₂⟫; set r : ℝ := ⟪⁅e₁, e₂⁆, f₂⟫
  obtain ⟨he1e2_exp, he1f2_exp⟩ :=
    kahler_e1_e2_f2_decomp hdim hJ_skew hJ_sq hJ_par hv' hmemD_iff h_f1e2 h_f1f2
  change ⁅e₁, e₂⁆ = a • e₂ + r • f₂ at he1e2_exp
  change ⁅e₁, f₂⁆ = -r • e₂ + a • f₂ at he1f2_exp
  have hf2e2 : ⟪f₂, e₂⟫ = 0 := by rw [real_inner_comm]; exact horth.2.2.2.2.2.2
  have ha_eq : a = μ / 2 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ e₂ f₂
    rw [h_e2f2, ← lie_skew f₂ e₁, inner_neg_left, show J f₂ = -e₂ from hJ_sq e₂,
      show J e₁ = f₁ from rfl, show J e₂ = f₂ from rfl, inner_neg_right,
      he1e2_exp, he1f2_exp] at hc0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      horth.1.2.1, horth.1.2.2.1, horth.1.2.2.2, horth.2.2.2.2.2.2, hf2e2] at hc0
    linarith only [hc0]
  have hκ_eq : κ = μ := by
    have hJ := leibniz_lie e₁ e₂ f₂
    rw [h_e2f2, lie_smul, h_e1f1, he1e2_exp, he1f2_exp, add_lie, lie_add, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_self, lie_self, smul_zero, smul_zero, add_zero, zero_add,
      h_e2f2] at hJ
    have h1 := congrArg (fun w ↦ ⟪w, f₁⟫) hJ
    simp only [inner_add_left, real_inner_smul_left, show J e₁ = f₁ from rfl,
      real_inner_self_eq_norm_sq, horth.1.2.1] at h1
    have h2 : μ * (κ - 2 * a) = 0 := by linear_combination h1
    have h3 : κ = 2 * a := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hμ0)
    linarith only [h3, ha_eq]
  rw [ha_eq] at he1e2_exp he1f2_exp; rw [hκ_eq] at h_e1f1
  obtain ⟨σ, hσ_abs, hσ_sq, hσ_ne, hσμ⟩ := exists_sign_pos hμ0
  let ρ : ℝ := (σ * μ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hσμ
  by_cases hr0 : r = 0
  · left
    rw [hr0, zero_smul, add_zero] at he1e2_exp
    rw [hr0, neg_zero, zero_smul, zero_add] at he1f2_exp
    have hv_fin := orthonormal_sign_scale hv hσ_abs hσ_abs (by norm_num : |(1 : ℝ)| = 1)
      (by norm_num : |(1 : ℝ)| = 1)
    have hS0 : (c • J) (σ • e₁) = c • (σ • f₁) := by
      simp only [map_smul, LinearMap.smul_apply, show J e₁ = f₁ from rfl]; module
    have hS1 : (c • J) (σ • f₁) = -c • (σ • e₁) := by
      simp only [map_smul, LinearMap.smul_apply, show J f₁ = -e₁ from hJ_sq e₁]; module
    have hS2 : (c • J) ((1 : ℝ) • e₂) = c • ((1 : ℝ) • f₂) := by simp [f₂]
    have hS3 : (c • J) ((1 : ℝ) • f₂) = -c • ((1 : ℝ) • e₂) := by simp [f₂, hJ_sq]
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := c)
      hdim hv_fin hρ hρ hS0 hS1 hS2 hS3
    obtain ⟨hb0, hb1, hb2, hb3⟩ :=
      ofScaledOrthonormal_basis_eq hdim hv_fin hρ hρ hS0 hS1 hS2 hS3
    refine ⟨ρ ^ 2, c, sq_pos_of_pos hρ, hc, bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0, hb1, smul_lie, lie_smul, smul_lie, lie_smul, h_e1f1]; simp only [smul_smul]; congr 1
      dsimp only [ρ]; field_simp [hσμ.ne']
    · rw [hb0, hb2, one_smul, smul_lie, lie_smul, smul_lie, he1e2_exp]; simp only [smul_smul]
      congr 1; dsimp only [ρ]; field_simp [hσμ.ne']
    · rw [hb0, hb3, one_smul, smul_lie, lie_smul, smul_lie, he1f2_exp]; simp only [smul_smul]
      congr 1; dsimp only [ρ]; field_simp [hσμ.ne']
    · rw [hb1, hb2, one_smul, smul_lie, lie_smul, smul_lie, h_f1e2]; simp
    · rw [hb1, hb3, one_smul, smul_lie, lie_smul, smul_lie, h_f1f2]; simp
    · rw [hb2, hb3, one_smul, one_smul, smul_lie, lie_smul, h_e2f2, hb1]; simp only [smul_smul]
      congr 1; dsimp only [ρ]; field_simp [hσμ.ne', hσ_ne]; linear_combination -hσ_sq
  · right
    obtain ⟨τ, hτ_abs, hτ_sq, hτ_ne, hτ_pos⟩ :=
      exists_sign_pos (neg_ne_zero.mpr (mul_ne_zero hσ_ne hr0))
    have hτσr : 0 < -(τ * σ * r) := by linear_combination hτ_pos
    have hτσ_abs : |τ * σ| = 1 := by rw [abs_mul, hτ_abs, hσ_abs, mul_one]
    have hv_fin := orthonormal_sign_scale hv hσ_abs hτσ_abs (by norm_num : |(1 : ℝ)| = 1) hτ_abs
    have hS0 : (c • J) (σ • e₁) = (τ * c) • ((τ * σ) • f₁) := by
      simp only [map_smul, LinearMap.smul_apply, show J e₁ = f₁ from rfl, smul_smul]
      congr 1; linear_combination -(σ * c) * hτ_sq
    have hS1 : (c • J) ((τ * σ) • f₁) = -(τ * c) • (σ • e₁) := by
      simp only [map_smul, LinearMap.smul_apply, show J f₁ = -e₁ from hJ_sq e₁]; module
    have hS2 : (c • J) ((1 : ℝ) • e₂) = (τ * c) • (τ • f₂) := by
      simp only [one_smul, LinearMap.smul_apply, show J e₂ = f₂ from rfl, smul_smul]
      congr 1; linear_combination -c * hτ_sq
    have hS3 : (c • J) (τ • f₂) = -(τ * c) • ((1 : ℝ) • e₂) := by
      simp only [one_smul, map_smul, LinearMap.smul_apply, show J f₂ = -e₂ from hJ_sq e₂]; module
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := τ * c) (a₂ := τ * c)
      hdim hv_fin hρ hρ hS0 hS1 hS2 hS3
    obtain ⟨hb0, hb1, hb2, hb3⟩ :=
      ofScaledOrthonormal_basis_eq hdim hv_fin hρ hρ hS0 hS1 hS2 hS3
    let delta : ℝ := (σ * μ) / (-(τ * σ * r))
    have hdelta : 0 < delta := div_pos hσμ hτσr
    refine ⟨delta, ρ ^ 2, τ * c, hdelta, sq_pos_of_pos hρ, mul_ne_zero hτ_ne hc.ne', bs,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0, hb1, smul_lie, lie_smul, smul_lie, lie_smul, h_e1f1]; simp only [smul_smul]; congr 1
      dsimp only [ρ]; field_simp [hσμ.ne']
    · rw [hb0, hb2, hb3, one_smul, smul_lie, lie_smul, smul_lie, he1e2_exp, smul_add, smul_add,
        smul_add, sub_eq_add_neg]; simp only [smul_smul, ← neg_smul]
      congr 1
      · congr 1; dsimp only [ρ]; field_simp [hσμ.ne']
      · congr 1; dsimp only [ρ, delta]; field_simp [hσμ.ne', hτσr.ne']
        linear_combination -hτ_sq
    · rw [hb0, hb3, hb2, one_smul, smul_lie, lie_smul, smul_lie, lie_smul, he1f2_exp, smul_add,
        smul_add, smul_add, smul_add]; simp only [smul_smul]
      congr 1
      · congr 1; dsimp only [ρ, delta]; field_simp [hσμ.ne', hτσr.ne']
      · congr 1; dsimp only [ρ]; field_simp [hσμ.ne']
    · rw [hb1, hb2, one_smul, smul_lie, lie_smul, smul_lie, h_f1e2]; simp
    · rw [hb1, hb3, smul_lie, lie_smul, smul_lie, lie_smul, h_f1f2]; simp
    · rw [hb2, hb3, hb1, one_smul, smul_lie, lie_smul, lie_smul, h_e2f2]; simp only [smul_smul]
      congr 1; dsimp only [ρ]; field_simp [hσμ.ne', hσ_ne]; linear_combination -hσ_sq

/-- Subcase `dim [H, H] = 3` with Heisenberg derived ideal whose commutator line is not `ℝ ∙ J e₁`
(`e₁ ⊥ [H, H]`): yields `d_{4,2}` (Case 6). -/
theorem kahler_dim_derived_three_heisenberg_skew (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c)
    {e₁ : H} (he₁1 : ‖e₁‖ = 1)
    (hmemD_iff : ∀ x : H, x ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ↔ ⟪x, e₁⟫ = 0)
    {z : H} (hzD : z ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule) (hz1 : ‖z‖ = 1)
    (hcent : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, z⁆ = 0)
    (hspan_br : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ∃ r : ℝ, ⁅u, v⁆ = r • z)
    (hnonab : ∃ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
      ∃ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ ≠ 0)
    (hideal : ∀ x : H, ∃ κ : ℝ, ⁅x, z⁆ = κ • z)
    (hnot : z ∉ ℝ ∙ J e₁) :
    IsCaseD4Two H (c • J) := by
  let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
  let f₁ : H := J e₁
  have hf₁1 : ‖f₁‖ = 1 := by rw [norm_J hJ_skew hJ_sq, he₁1]
  have hf₁D : f₁ ∈ D := (hmemD_iff f₁).mpr (hJ_skew.inner_self e₁)
  set α : ℝ := ⟪z, f₁⟫
  let zp : H := z - α • f₁
  have hzp_ne : zp ≠ 0 := fun h ↦
    hnot (Submodule.mem_span_singleton.mpr ⟨α, (sub_eq_zero.mp h).symm⟩)
  set β : ℝ := ‖zp‖
  have hβpos : 0 < β := norm_pos_iff.mpr hzp_ne
  have hzp_e1 : ⟪zp, e₁⟫ = 0 := by
    simp only [zp, inner_sub_left, real_inner_smul_left, (hmemD_iff z).mp hzD,
      (hmemD_iff f₁).mp hf₁D, mul_zero, sub_self]
  have hzp_f1 : ⟪zp, f₁⟫ = 0 := by
    simp only [zp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hf₁1, one_pow, mul_one]; exact sub_self α
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h1 : ‖z‖ ^ 2 = ‖α • f₁ + zp‖ ^ 2 := by rw [show α • f₁ + zp = z by dsimp only [zp]; abel]
    rw [hz1, one_pow, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm zp f₁, hzp_f1, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hf₁1] at h1
    change 1 = α * (α * 1 ^ 2) + α * 0 + (α * 0 + β ^ 2) at h1; linarith only [h1]
  let f₂ : H := β⁻¹ • zp; let e₂ : H := -J f₂
  have hJe₂ : J e₂ = f₂ := by simp [e₂, hJ_sq]
  have hJf₂ : J f₂ = -e₂ := by rw [← hJe₂, hJ_sq]
  have hf₂1 : ‖f₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβpos.le), inv_mul_cancel₀ hβpos.ne']
  have he₂1 : ‖e₂‖ = 1 := by simp [e₂, norm_J hJ_skew hJ_sq, hf₂1]
  have hf₂_e1 : ⟪f₂, e₁⟫ = 0 := by simp [f₂, real_inner_smul_left, hzp_e1]
  have hf₂_f1 : ⟪f₂, f₁⟫ = 0 := by simp [f₂, real_inner_smul_left, hzp_f1]
  have he₂_e1 : ⟪e₂, e₁⟫ = 0 := by
    rw [show e₂ = -J f₂ from rfl, inner_neg_left, hJ_skew f₂ e₁, neg_neg, hf₂_f1]
  have he₂_f1 : ⟪e₂, f₁⟫ = 0 := by
    rw [show e₂ = -J f₂ from rfl, inner_neg_left, inner_J_J hJ_skew hJ_sq, hf₂_e1, neg_zero]
  have hv : Orthonormal ℝ ![e₁, f₁, e₂, f₂] := (orthonormal_fin4_iff e₁ f₁ e₂ f₂).mpr
    ⟨⟨he₁1, hf₁1, he₂1, hf₂1⟩, by rw [real_inner_comm]; exact hJ_skew.inner_self e₁,
      by rw [real_inner_comm]; exact he₂_e1, by rw [real_inner_comm]; exact hf₂_e1,
      by rw [real_inner_comm]; exact he₂_f1, by rw [real_inner_comm]; exact hf₂_f1,
      by rw [← hJe₂, real_inner_comm]; exact hJ_skew.inner_self e₂⟩
  have he₂D : e₂ ∈ D := (hmemD_iff e₂).mpr he₂_e1
  have hz_eq : z = α • f₁ + β • f₂ := by
    dsimp only [f₂, zp]; rw [smul_smul, mul_inv_cancel₀ hβpos.ne', one_smul]; abel
  have hDexp (w : H) (hw : w ∈ D) : w = ⟪w, f₁⟫ • f₁ + ⟪w, e₂⟫ • e₂ + ⟪w, f₂⟫ • f₂ := by
    have h := expand_orthonormal_fin4 hdim hv w
    rw [(hmemD_iff w).mp hw, zero_smul, zero_add] at h; exact h
  have h_f1f2 : ⁅f₁, f₂⁆ = 0 := by
    have h := hcent f₁ hf₁D; rw [hz_eq, lie_add, lie_smul, lie_smul, lie_self, smul_zero,
      zero_add] at h; exact (smul_eq_zero.mp h).resolve_left hβpos.ne'
  obtain ⟨r₀, hr₀⟩ := hspan_br f₁ hf₁D e₂ he₂D
  set μ : ℝ := β⁻¹ * r₀
  have h_f1e2 : ⁅f₁, e₂⁆ = (β * μ) • z := by
    rw [hr₀, show β * μ = r₀ by dsimp only [μ]; field_simp [hβpos.ne']]
  have h_e2f2 : ⁅e₂, f₂⁆ = (α * μ) • z := by
    have h := hcent e₂ he₂D; rw [hz_eq, lie_add, lie_smul, lie_smul, ← lie_skew e₂ f₁,
      h_f1e2, smul_neg, smul_smul] at h
    have h1 : β • ⁅e₂, f₂⁆ = (β * (α * μ)) • z := by
      have h2 := eq_neg_of_add_eq_zero_right h; rw [neg_neg] at h2; convert h2 using 2; ring
    rw [← smul_smul] at h1; exact smul_right_injective H hβpos.ne' h1
  have hμ0 : μ ≠ 0 := fun hμ ↦ by
    obtain ⟨u, huD, v, hvD, huv⟩ := hnonab
    rw [hDexp u huD, hDexp v hvD] at huv; rw [hμ, mul_zero, zero_smul] at h_f1e2 h_e2f2
    have hsk {x y : H} (h : ⁅x, y⁆ = 0) : ⁅y, x⁆ = 0 := by rw [← lie_skew y x, h, neg_zero]
    simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, h_f1e2, h_f1f2, h_e2f2,
      hsk h_f1e2, hsk h_f1f2, hsk h_e2f2] at huv
  set lam : ℝ := ⟪⁅e₁, f₁⁆, f₁⟫; set c₁ : ℝ := ⟪⁅e₁, f₁⁆, e₂⟫; set c₂ : ℝ := ⟪⁅e₁, f₁⁆, f₂⟫
  set d₁ : ℝ := ⟪⁅e₁, e₂⁆, f₁⟫; set d₂ : ℝ := ⟪⁅e₁, e₂⁆, e₂⟫; set d₃ : ℝ := ⟪⁅e₁, e₂⁆, f₂⟫
  set g₁ : ℝ := ⟪⁅e₁, f₂⁆, f₁⟫; set g₂ : ℝ := ⟪⁅e₁, f₂⁆, e₂⟫; set g₃ : ℝ := ⟪⁅e₁, f₂⁆, f₂⟫
  have he1f1_exp : ⁅e₁, f₁⁆ = lam • f₁ + c₁ • e₂ + c₂ • f₂ := hDexp _ (mem_derived_one _ _)
  have he1e2_exp : ⁅e₁, e₂⁆ = d₁ • f₁ + d₂ • e₂ + d₃ • f₂ := hDexp _ (mem_derived_one _ _)
  have he1f2_exp : ⁅e₁, f₂⁆ = g₁ • f₁ + g₂ • e₂ + g₃ • f₂ := hDexp _ (mem_derived_one _ _)
  have horth := (orthonormal_fin4_iff e₁ f₁ e₂ f₂).mp hv
  have hf2e2 : ⟪f₂, e₂⟫ = 0 := by rw [real_inner_comm]; exact horth.2.2.2.2.2.2
  have hN := kahler_nijenhuis hJ_sq hJ_par e₁ e₂
  rw [show J e₁ = f₁ from rfl, hJe₂, h_f1f2, zero_sub, he1e2_exp, h_f1e2, hz_eq, he1f2_exp] at hN
  simp only [map_add, map_smul, show J f₁ = -e₁ from hJ_sq e₁, hJe₂, hJf₂, smul_neg] at hN
  have hN_e1 := congrArg (fun w ↦ ⟪w, e₁⟫) hN; have hN_f1 := congrArg (fun w ↦ ⟪w, f₁⟫) hN
  have hN_e2 := congrArg (fun w ↦ ⟪w, e₂⟫) hN; have hN_f2 := congrArg (fun w ↦ ⟪w, f₂⟫) hN
  simp only [inner_zero_left, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he₁1, hf₁1, he₂1, hf₂1, horth.2.1, horth.2.2.1, horth.2.2.2.1,
    horth.2.2.2.2.1, horth.2.2.2.2.2.1, horth.2.2.2.2.2.2, he₂_e1, hf₂_e1, he₂_f1, hf₂_f1,
    show ⟪f₁, e₁⟫ = 0 from hJ_skew.inner_self e₁, hf2e2] at hN_e1 hN_f1 hN_e2 hN_f2
  have ⟨hg₁_eq, hd₁_eq, hg₃_eq, hg₂_eq⟩ :
      g₁ = -(α * β * μ) ∧ d₁ = 0 ∧ g₃ = d₂ - β ^ 2 * μ ∧ g₂ = -d₃ :=
    ⟨by linarith only [hN_e1], by linarith only [hN_f1],
     by linarith only [hN_e2], by linarith only [hN_f2]⟩
  have hc₂_eq : c₂ = -(α * β * μ) := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₁ e₂
    rw [he1f1_exp, h_f1e2, hz_eq, show J f₁ = -e₁ from hJ_sq e₁, inner_neg_right,
      (hmemD_iff _).mp (mem_derived_one _ _), neg_zero, add_zero, hJe₂, show J e₁ = f₁ from rfl]
      at hc0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf₁1, hf₂1,
      horth.2.2.2.2.2.1, horth.2.2.2.2.2.2, hf₂_f1] at hc0; linarith only [hc0]
  have hc₁_eq : c₁ = 0 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ f₁ f₂
    rw [he1f1_exp, h_f1f2, inner_zero_left, add_zero, show J f₁ = -e₁ from hJ_sq e₁,
      inner_neg_right, (hmemD_iff _).mp (mem_derived_one _ _), neg_zero, add_zero, hJf₂,
      inner_neg_right] at hc0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₂1,
      horth.2.2.2.2.1, hf2e2] at hc0; linarith only [hc0]
  have hd₂_eq : d₂ = μ / 2 := by
    have hc0 := kahler_closed hJ_skew hJ_par e₁ e₂ f₂
    rw [he1e2_exp, h_e2f2, hz_eq, ← lie_skew f₂ e₁, inner_neg_left, he1f2_exp, hJf₂, hJe₂,
      show J e₁ = f₁ from rfl, inner_neg_right] at hc0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf₁1, he₂1, hf₂1,
      horth.2.2.2.2.1, horth.2.2.2.2.2.1, horth.2.2.2.2.2.2, hf₂_f1, hf2e2] at hc0
    linear_combination (-hc0 - hg₃_eq + μ * hαβ) / 2
  obtain ⟨κ, hκ⟩ := hideal e₁
  have hκ_exp := hκ
  rw [hz_eq, lie_add, lie_smul, lie_smul, he1f1_exp, he1f2_exp] at hκ_exp
  have hκ_f1 := congrArg (fun w ↦ ⟪w, f₁⟫) hκ_exp
  have hκ_e2 := congrArg (fun w ↦ ⟪w, e₂⟫) hκ_exp
  have hκ_f2 := congrArg (fun w ↦ ⟪w, f₂⟫) hκ_exp
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf₁1, he₂1, hf₂1,
    horth.2.2.2.2.1, horth.2.2.2.2.2.1, horth.2.2.2.2.2.2, he₂_f1, hf₂_f1, hf2e2]
    at hκ_f1 hκ_e2 hκ_f2
  have hd₃_eq : d₃ = 0 := by
    have h1 : β * d₃ = 0 := by linear_combination -hκ_e2 + α * hc₁_eq + β * hg₂_eq
    exact (mul_eq_zero.mp h1).resolve_left hβpos.ne'
  have hκ_eq : κ = -(μ / 2) := by
    have h1 : β * (κ + μ / 2) = 0 := by
      linear_combination -hκ_f2 + α * hc₂_eq + β * hg₃_eq + β * hd₂_eq - (β * μ) * hαβ
    linarith only [(mul_eq_zero.mp h1).resolve_left hβpos.ne']
  have hlam_eq : lam = -(1 + α ^ 2) * μ := by
    have h_f2e2 : ⁅f₂, e₂⁆ = -(α * μ) • z := by rw [← lie_skew f₂ e₂, h_e2f2, neg_smul]
    have hJ := leibniz_lie e₁ f₁ e₂
    rw [h_f1e2, lie_smul, hκ, he1f1_exp, he1e2_exp, hd₁_eq, hd₃_eq, hc₁_eq] at hJ
    simp only [zero_smul, add_zero, zero_add, add_lie, smul_lie, lie_smul,
      h_f1e2, h_f2e2, smul_smul, ← add_smul] at hJ
    have h1 := congrArg (fun w ↦ ⟪w, z⟫) hJ
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hz1, one_pow, mul_one] at h1
    have h2 : β * μ * (lam + (1 + α ^ 2) * μ) = 0 := by
      linear_combination -h1 + (β * μ) * hκ_eq + (α * μ) * hc₂_eq - (β * μ) * hd₂_eq
    linarith only [(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hβpos.ne' hμ0)]
  have hα0 : α = 0 := by
    have h1 : μ * α = 0 := by
      linear_combination
        (2 / 3) * (-hκ_f1 + α * hlam_eq + β * hg₁_eq - α * hκ_eq - (α * μ) * hαβ)
    exact (mul_eq_zero.mp h1).resolve_left hμ0
  have hβ1 : β = 1 := by nlinarith only [hαβ, hα0, hβpos]
  have he1f1' : ⁅e₁, f₁⁆ = -μ • f₁ := by rw [he1f1_exp, hlam_eq, hc₁_eq, hc₂_eq, hα0]; simp
  have he1e2' : ⁅e₁, e₂⁆ = (μ / 2) • e₂ := by rw [he1e2_exp, hd₁_eq, hd₂_eq, hd₃_eq]; simp
  have he1f2' : ⁅e₁, f₂⁆ = -(μ / 2) • f₂ := by
    rw [he1f2_exp, hg₁_eq, hg₂_eq, hg₃_eq, hα0, hd₃_eq, hd₂_eq, hβ1]
    simp only [zero_mul, neg_zero, zero_smul, zero_add, one_pow, one_mul]; congr 1; ring
  have hf1e2' : ⁅f₁, e₂⁆ = μ • f₂ := by rw [h_f1e2, hz_eq, hα0, hβ1]; simp
  have he2f2' : ⁅e₂, f₂⁆ = 0 := by rw [h_e2f2, hα0, zero_mul, zero_smul]
  obtain ⟨σ, hσ_abs, _, _, hσμ⟩ := exists_sign_pos hμ0
  let ρ : ℝ := (σ * μ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hσμ
  have hv_rot : Orthonormal ℝ ![σ • f₁, -σ • e₁, e₂, f₂] :=
    (orthonormal_fin4_iff (σ • f₁) (-σ • e₁) e₂ f₂).mpr
      ⟨⟨by rw [norm_smul, Real.norm_eq_abs, hσ_abs, hf₁1, mul_one],
        by rw [norm_smul, Real.norm_eq_abs, abs_neg, hσ_abs, he₁1, mul_one], he₂1, hf₂1⟩,
      by simp [f₁, real_inner_smul_left, real_inner_smul_right, hJ_skew.inner_self e₁],
      by simp [real_inner_smul_left, horth.2.2.2.2.1],
      by simp [real_inner_smul_left, horth.2.2.2.2.2.1],
      by simp [real_inner_smul_left, horth.2.2.1],
      by simp [real_inner_smul_left, horth.2.2.2.1], horth.2.2.2.2.2.2⟩
  have hS0 : (c • J) (σ • f₁) = c • (-σ • e₁) := by
    simp only [map_smul, LinearMap.smul_apply, show J f₁ = -e₁ from hJ_sq e₁]; module
  have hS1 : (c • J) (-σ • e₁) = -c • (σ • f₁) := by
    simp only [map_smul, LinearMap.smul_apply, show J e₁ = f₁ from rfl]; module
  have hS2 : (c • J) e₂ = c • f₂ := by simp [hJe₂]
  have hS3 : (c • J) f₂ = -c • e₂ := by simp [hJf₂]
  let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := c • J) (a₁ := c) (a₂ := c)
    hdim hv_rot hρ hρ hS0 hS1 hS2 hS3
  obtain ⟨hb0, hb1, hb2, hb3⟩ := ofScaledOrthonormal_basis_eq hdim hv_rot hρ hρ hS0 hS1 hS2 hS3
  refine ⟨ρ ^ 2, c, sq_pos_of_pos hρ, hc, bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0, hb1, smul_lie, lie_smul, smul_lie, lie_smul, ← lie_skew f₁ e₁, he1f1']
    simp only [neg_smul, neg_neg, smul_smul]; rw [← neg_smul]; congr 1
    dsimp only [ρ]; field_simp [hσμ.ne']
  · rw [hb0, hb2, hb3, smul_lie, lie_smul, smul_lie, hf1e2']; simp only [smul_smul]; congr 1
    dsimp only [ρ]; field_simp [hσμ.ne']
  · rw [hb0, hb3, smul_lie, lie_smul, smul_lie, h_f1f2]; simp
  · rw [hb1, hb2, smul_lie, lie_smul, smul_lie, he1e2']; simp only [smul_smul]; congr 1
    dsimp only [ρ]; field_simp [hσμ.ne']
  · rw [hb1, hb3, smul_lie, lie_smul, smul_lie, he1f2']; simp only [smul_smul]; congr 1
    dsimp only [ρ]; field_simp [hσμ.ne']
  · rw [hb2, hb3, smul_lie, lie_smul, he2f2']; simp

/-- Complete classification of $4$-dimensional real Kähler metric Lie algebras (single-eigenvalue
case `S = c • J` with `c > 0`, `J² = -I`, `IsSkewSymmetric J`, `IsParallelEnd J`). -/
theorem isFourDimParallelClass_of_kahler (hdim : Module.finrank ℝ H = 4)
    {J : H →ₗ[ℝ] H} (hJ_skew : IsSkewSymmetric J) (hJ_sq : ∀ x, J (J x) = -x)
    (hJ_par : IsParallelEnd J) {c : ℝ} (hc : 0 < c) :
    IsFourDimParallelClass H (c • J) := by
  have : LieAlgebra.IsSolvable H := isSolvable_of_fourDimKahler hdim hJ_skew hJ_sq hJ_par
  have hle3 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule ≤ 3 :=
    finrank_derivedSeries_one_le_three hdim
  have : LieRing.IsNilpotent (LieAlgebra.derivedSeries ℝ H 1) :=
    TauCeti.isNilpotent_derivedSeries_of_isSolvable (K := ℝ) (L := H)
      (LieAlgebra.derivedSeries ℝ H 1)
  match hd : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule with
  | 0 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (kahler_dim_derived_zero hdim hJ_skew hJ_sq hc hd)))))))
  | 1 =>
    exact Or.inr (Or.inl (kahler_dim_derived_one hdim hJ_skew hJ_sq hJ_par hc hd))
  | 2 =>
    have hDab : ∀ u ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule,
        ∀ v ∈ (LieAlgebra.derivedSeries ℝ H 1).toSubmodule, ⁅u, v⁆ = 0 := fun u hu v hv ↦
      congrArg Subtype.val (nilpotent_dim_two_abelian (D := LieAlgebra.derivedSeries ℝ H 1) hd
        ⟨u, hu⟩ ⟨v, hv⟩)
    let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
    let W := D ⊓ D.map J
    have hW_J : ∀ x ∈ W, J x ∈ W := by
      rintro x ⟨hxD, y, hyD, rfl⟩
      exact ⟨by rw [hJ_sq]; exact D.neg_mem hyD, J y, hxD, rfl⟩
    have hW_le : Module.finrank ℝ W ≤ 2 := by rw [← hd]; exact Submodule.finrank_mono inf_le_left
    have hW_ne1 : Module.finrank ℝ W ≠ 1 := fun h1 ↦ by
      obtain ⟨w, hwW, hw1⟩ := exists_unit_mem_of_finrank_pos W (by omega)
      have hWsp : W = ℝ ∙ w := eq_span_singleton_of_finrank_one h1 hwW (fun h ↦ by simp [h] at hw1)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hWsp ▸ hW_J w hwW)
      have h0 := hJ_skew.inner_self w
      rw [← hr, real_inner_smul_left, real_inner_self_eq_norm_sq, hw1, one_pow, mul_one] at h0
      rw [h0, zero_smul] at hr
      have hw0 : w = 0 := by
        have := congrArg J hr.symm; rw [hJ_sq, map_zero, neg_eq_zero] at this; exact this
      simp [hw0] at hw1
    have h02 : Module.finrank ℝ W = 0 ∨ Module.finrank ℝ W = 2 := by omega
    rcases h02 with hW0 | hW2
    · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
      have hdisj : ∀ u ∈ D, J u ∈ D → u = 0 := fun u huD hJuD ↦ by
        have hmem : J u ∈ W := ⟨hJuD, u, huD, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have := congrArg J hmem; rw [hJ_sq, map_zero, neg_eq_zero] at this; exact this
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (kahler_dim_derived_two_noninv hdim hJ_skew hJ_sq hJ_par hc hd hDab hdisj))))
    · have hW_eq : W = D := Submodule.eq_of_le_of_finrank_eq inf_le_left (hW2.trans hd.symm)
      have hJinv : ∀ u ∈ D, J u ∈ D := fun u huD ↦ (hW_J u (hW_eq.symm ▸ huD)).1
      exact Or.inl (kahler_dim_derived_two_inv hdim hJ_skew hJ_sq hJ_par hc hd hDab hJinv)
  | 3 =>
    rcases nilpotent_dim_three_dichotomy (D := LieAlgebra.derivedSeries ℝ H 1) hd with
      hDab | ⟨z, hzD, hz1, hcent, hspan_br, hnonab, hideal⟩
    · exact Or.inr (Or.inr (Or.inl
        (kahler_dim_derived_three_abelian hdim hJ_skew hJ_sq hJ_par hc hd hDab)))
    · let D := (LieAlgebra.derivedSeries ℝ H 1).toSubmodule
      obtain ⟨e₁, he₁1, hmemD_iff⟩ := exists_unit_orth_derived_three hdim hd
      by_cases halign : z ∈ ℝ ∙ J e₁
      · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp halign
        have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at ht; simp [← ht] at hz1
        have hJe₁_eq : J e₁ = t⁻¹ • z := by rw [← ht, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
        have hcent' : ∀ u ∈ D, ⁅u, J e₁⁆ = 0 := fun u hu ↦ by
          rw [hJe₁_eq, lie_smul, hcent u hu, smul_zero]
        have hspan' : ∀ u ∈ D, ∀ v ∈ D, ∃ r : ℝ, ⁅u, v⁆ = r • J e₁ := fun u hu v hv ↦ by
          obtain ⟨r, hr⟩ := hspan_br u hu v hv; exact ⟨r * t, by rw [hr, ← ht, smul_smul]⟩
        have hideal' : ∀ x : H, ∃ κ : ℝ, ⁅x, J e₁⁆ = κ • J e₁ := fun x ↦ by
          obtain ⟨κ, hκ⟩ := hideal x; exact ⟨κ, by rw [hJe₁_eq, lie_smul, hκ, smul_comm]⟩
        rcases kahler_dim_derived_three_heisenberg_aligned hdim hJ_skew hJ_sq hJ_par hc
            he₁1 hmemD_iff hcent' hspan' hnonab hideal' with h5 | h7
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (kahler_dim_derived_three_heisenberg_skew hdim hJ_skew hJ_sq hJ_par hc
            he₁1 hmemD_iff hzD hz1 hcent hspan_br hnonab hideal halign))))))
  | k + 4 => omega

end KahlerHighDerived

/-! ### 2. Spectral Decomposition of $S^2$ on $4$-Dimensional Real Inner Product Spaces -/

section SpectralDecomposition

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]
  [FiniteDimensional ℝ H]

private theorem exists_skew_plane_in_submodule {S : H →ₗ[ℝ] H}
    (hS_skew : IsSkewSymmetric S) (hS_bij : Function.Bijective S)
    (W : Submodule ℝ H) (hSW : ∀ w ∈ W, S w ∈ W) {n : ℕ}
    (hW : Module.finrank ℝ W = n + 1) :
    ∃ (α : ℝ) (u v : H), 0 < α ∧ u ∈ W ∧ v ∈ W ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      S u = α • v ∧ S v = -α • u := by
  let AW : W →ₗ[ℝ] W :=
    { toFun := fun w ↦ ⟨S (S w.1), hSW _ (hSW _ w.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hAWsym : AW.IsSymmetric := fun x y ↦ by
    change ⟪S (S x.1), y.1⟫ = ⟪x.1, S (S y.1)⟫
    rw [hS_skew (S x.1) y.1, hS_skew x.1 (S y.1), neg_neg]
  let ebW := hAWsym.eigenvectorBasis (n := n + 1) hW
  let μW := hAWsym.eigenvalues hW
  let u : H := (ebW 0).1
  have huW : u ∈ W := (ebW 0).2
  have hu1 : ‖u‖ = 1 := ebW.orthonormal.1 0
  have hAu : S (S u) = μW 0 • u := congrArg Subtype.val (hAWsym.apply_eigenvectorBasis hW 0)
  have hSu_ne : S u ≠ 0 := fun h ↦ by
    have hu0 : u = 0 := hS_bij.1 (by rw [h, map_zero]); simp [hu0] at hu1
  set α : ℝ := ‖S u‖
  have hα : 0 < α := norm_pos_iff.mpr hSu_ne
  have hμ0 : μW 0 = -(α ^ 2) := by
    have h1 := congrArg (fun w ↦ ⟪w, u⟫) hAu
    rw [hS_skew (S u) u, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu1, one_pow, mul_one] at h1; exact h1.symm
  let v : H := α⁻¹ • S u
  have hvW : v ∈ W := W.smul_mem _ (hSW u huW)
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), inv_mul_cancel₀ hα.ne']
  have hSu : S u = α • v := by dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  have hSv : S v = -α • u := by
    dsimp only [v]; rw [map_smul, hAu, hμ0, smul_smul]; congr 1; field_simp [hα.ne']
  have huv : ⟪u, v⟫ = 0 := by
    dsimp only [v]; rw [real_inner_smul_right, real_inner_comm, hS_skew.inner_self u, mul_zero]
  exact ⟨α, u, v, hα, huW, hvW, hu1, hv1, huv, hSu, hSv⟩

/-- Any bijective skew-symmetric endomorphism `S` on a $4$-dimensional real inner product space
admits an orthonormal basis `{u₁, v₁, u₂, v₂}` on which `S` acts by `2 × 2` skew blocks with
positive parameters `α₁, α₂ > 0`. -/
theorem exists_orthonormal_adapted_basis (hdim : Module.finrank ℝ H = 4) {S : H →ₗ[ℝ] H}
    (hS_skew : IsSkewSymmetric S) (hS_bij : Function.Bijective S) :
    ∃ (α₁ α₂ : ℝ), 0 < α₁ ∧ 0 < α₂ ∧
      ∃ (u₁ v₁ u₂ v₂ : H), Orthonormal ℝ ![u₁, v₁, u₂, v₂] ∧
        S u₁ = α₁ • v₁ ∧ S v₁ = -α₁ • u₁ ∧ S u₂ = α₂ • v₂ ∧ S v₂ = -α₂ • u₂ := by
  obtain ⟨α₁, u₁, v₁, hα₁, _, _, hu₁1, hv₁1, huv₁, hSu₁, hSv₁⟩ :=
    exists_skew_plane_in_submodule hS_skew hS_bij ⊤ (fun _ _ ↦ trivial)
      (n := 3) (by rw [finrank_top, hdim])
  let P : Submodule ℝ H := Submodule.span ℝ (Set.range ![u₁, v₁])
  have hP_orth : Orthonormal ℝ ![u₁, v₁] := by
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact huv₁ | rwa [real_inner_comm]
  have hP2 : Module.finrank ℝ P = 2 := by
    rw [finrank_span_eq_card hP_orth.linearIndependent, Fintype.card_fin]
  have hW2 : Module.finrank ℝ Pᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal P; rw [hP2, hdim] at h1; omega
  have hSW : ∀ w ∈ Pᗮ, S w ∈ Pᗮ := fun w hw ↦ by
    have hwu : ⟪w, u₁⟫ = 0 := by rw [real_inner_comm]; exact hw u₁ (Submodule.subset_span ⟨0, rfl⟩)
    have hwv : ⟪w, v₁⟫ = 0 := by rw [real_inner_comm]; exact hw v₁ (Submodule.subset_span ⟨1, rfl⟩)
    intro p hp; rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨f, rfl⟩ := hp; rw [Fin.sum_univ_two, real_inner_comm (S w)]
    simp only [inner_add_right, real_inner_smul_right, Matrix.cons_val_zero, Matrix.cons_val_one,
      hS_skew w u₁, hS_skew w v₁, hSu₁, hSv₁, hwv, hwu, mul_zero, neg_zero, add_zero]
  obtain ⟨α₂, u₂, v₂, hα₂, hu₂W, hv₂W, hu₂1, hv₂1, huv₂, hSu₂, hSv₂⟩ :=
    exists_skew_plane_in_submodule hS_skew hS_bij Pᗮ hSW (n := 1) hW2
  refine ⟨α₁, α₂, hα₁, hα₂, u₁, v₁, u₂, v₂, (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mpr
    ⟨⟨hu₁1, hv₁1, hu₂1, hv₂1⟩, huv₁,
      hu₂W u₁ (Submodule.subset_span ⟨0, rfl⟩), hv₂W u₁ (Submodule.subset_span ⟨0, rfl⟩),
      hu₂W v₁ (Submodule.subset_span ⟨1, rfl⟩), hv₂W v₁ (Submodule.subset_span ⟨1, rfl⟩),
      huv₂⟩, hSu₁, hSv₁, hSu₂, hSv₂⟩

end SpectralDecomposition

/-! ### 3. Distinct-Eigenvalue Classification ($\alpha_1 \ne \alpha_2$) -/

section DistinctEigenvalues

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

private theorem orthonormal_plane_rotation {u v : H} {c s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖c • u + s • v‖ = 1 ∧ ‖(-s) • u + c • v‖ = 1 ∧ ⟪c • u + s • v, (-s) • u + c • v⟫ = 0 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hnorm (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖a • u + b • v‖ = 1 := by
    have h1 : ‖a • u + b • v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huv, hvu, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hv]
      linarith only [hab]
    nlinarith only [h1, norm_nonneg (a • u + b • v)]
  refine ⟨hnorm c s hcs, hnorm (-s) c (by linear_combination hcs), ?_⟩
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huv, hvu, real_inner_self_eq_norm_sq, hu, hv]
  ring

/-- Inside an `S`-invariant $2$-plane spanned by an orthonormal pair `(u, v)` with `[u, v]` lying in
the plane, an `SO(2)` rotation yields an orthonormal pair `(u', v')` with the same `S`-action and
`⁅u', v'⁆ = q • v'` (`q ≥ 0`). -/
private theorem exists_rotated_plane_basis {S : H →ₗ[ℝ] H} {α : ℝ}
    {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hSu : S u = α • v) (hSv : S v = -α • u)
    (hbr : ⁅u, v⁆ = ⟪⁅u, v⁆, u⟫ • u + ⟪⁅u, v⁆, v⟫ • v) :
    ∃ (u' v' : H) (q : ℝ), 0 ≤ q ∧ ‖u'‖ = 1 ∧ ‖v'‖ = 1 ∧ ⟪u', v'⟫ = 0 ∧
      (∀ z : H, ⟪u, z⟫ = 0 → ⟪v, z⟫ = 0 → ⟪u', z⟫ = 0 ∧ ⟪v', z⟫ = 0) ∧
      S u' = α • v' ∧ S v' = -α • u' ∧ ⁅u', v'⁆ = q • v' := by
  by_cases h0 : ⁅u, v⁆ = 0
  · exact ⟨u, v, 0, le_rfl, hu, hv, huv, fun _ h1 h2 ↦ ⟨h1, h2⟩, hSu, hSv, by simp [h0]⟩
  · set x : ℝ := ⟪⁅u, v⁆, u⟫; set y : ℝ := ⟪⁅u, v⁆, v⟫; set q : ℝ := ‖⁅u, v⁆‖
    have hq : 0 < q := norm_pos_iff.mpr h0
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
    have hxy : x ^ 2 + y ^ 2 = q ^ 2 := by
      have h1 : q ^ 2 = ⟪⁅u, v⁆, ⁅u, v⁆⟫ := (real_inner_self_eq_norm_sq _).symm
      rw [hbr] at h1
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huv, hvu, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hv]
        at h1
      linarith only [h1]
    have hcs : (y / q) ^ 2 + (-x / q) ^ 2 = 1 := by field_simp [hq.ne']; linarith only [hxy]
    obtain ⟨hu'1, hv'1, huv'⟩ := orthonormal_plane_rotation hu hv huv hcs
    let u' : H := (y / q) • u + (-x / q) • v
    let v' : H := (-(-x / q)) • u + (y / q) • v
    have hSu' : S u' = α • v' := by simp only [u', v', map_add, map_smul, hSu, hSv]; module
    have hSv' : S v' = -α • u' := by simp only [u', v', map_add, map_smul, hSu, hSv]; module
    have hbr' : ⁅u', v'⁆ = q • v' := by
      have hvu_lie : ⁅v, u⁆ = -⁅u, v⁆ := by rw [← lie_skew v u]
      have h1 : ⁅u', v'⁆ = ((y / q) * (y / q) + (x / q) * (x / q)) • ⁅u, v⁆ := by
        simp only [u', v', add_lie, lie_add, smul_lie, lie_smul, lie_self, hvu_lie]; module
      rw [show (y / q) * (y / q) + (x / q) * (x / q) = 1 by
        field_simp [hq.ne']; linarith only [hxy], one_smul, hbr] at h1
      rw [h1]; dsimp only [v']; rw [smul_add, smul_smul, smul_smul, neg_div, neg_neg,
        mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq.ne']
    exact ⟨u', v', q, hq.le, hu'1, hv'1, huv',
      fun z hz1 hz2 ↦ ⟨by simp [u', inner_add_left, real_inner_smul_left, hz1, hz2],
        by simp [v', inner_add_left, real_inner_smul_left, hz1, hz2]⟩, hSu', hSv', hbr'⟩

/-- Helper for the distinct-eigenvalue case when one plane acts nontrivially by rotations on the
other (`(c₁, d₁) ≠ (0, 0)`, `c₂ = d₂ = q₂ = 0`): yields Case 1 (`ℝ × e(2)`) or Case 3
(`r'_{4,λ,0}`). -/
private theorem fourDimParallel_distinct_caseA (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} {α₁ α₂ q₁ c₁ d₁ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hq₁ : 0 ≤ q₁) (hqd : q₁ * d₁ = 0)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0)
    {u₁ v₁ u₂ v₂ : H} (hv : Orthonormal ℝ ![u₁, v₁, u₂, v₂])
    (hSu₁ : S u₁ = α₁ • v₁) (hSv₁ : S v₁ = -α₁ • u₁)
    (hSu₂ : S u₂ = α₂ • v₂) (hSv₂ : S v₂ = -α₂ • u₂)
    (h11 : ⁅u₁, v₁⁆ = q₁ • v₁) (h22 : ⁅u₂, v₂⁆ = 0)
    (h12 : ⁅u₁, u₂⁆ = c₁ • v₂) (h13 : ⁅u₁, v₂⁆ = -c₁ • u₂)
    (h21 : ⁅v₁, u₂⁆ = d₁ • v₂) (h23 : ⁅v₁, v₂⁆ = -d₁ • u₂) :
    IsCaseRe2 H S ∨ IsCaseR4Lam H S := by
  have horth := (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mp hv
  by_cases hq0 : q₁ = 0
  · left
    rw [hq0, zero_smul] at h11
    have hpos : 0 < c₁ ^ 2 + d₁ ^ 2 := by
      rcases hcd with hc | hd
      · nlinarith only [sq_pos_of_ne_zero hc, sq_nonneg d₁]
      · nlinarith only [sq_nonneg c₁, sq_pos_of_ne_zero hd]
    let ρ : ℝ := Real.sqrt (c₁ ^ 2 + d₁ ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hpos
    have hρsq : ρ ^ 2 = c₁ ^ 2 + d₁ ^ 2 := Real.sq_sqrt hpos.le
    have hcs : (-c₁ / ρ) ^ 2 + (-d₁ / ρ) ^ 2 = 1 := by field_simp [hρ.ne']; linarith only [hρsq]
    obtain ⟨he₁1, hf₁1, hef⟩ := orthonormal_plane_rotation horth.1.1 horth.1.2.1 horth.2.1 hcs
    let e₁ : H := (-c₁ / ρ) • u₁ + (-d₁ / ρ) • v₁
    let f₁ : H := (-(-d₁ / ρ)) • u₁ + (-c₁ / ρ) • v₁
    have hv_rot : Orthonormal ℝ ![e₁, f₁, u₂, v₂] := (orthonormal_fin4_iff e₁ f₁ u₂ v₂).mpr
      ⟨⟨he₁1, hf₁1, horth.1.2.2.1, horth.1.2.2.2⟩, hef,
        by simp [e₁, inner_add_left, real_inner_smul_left, horth.2.2.1, horth.2.2.2.2.1],
        by simp [e₁, inner_add_left, real_inner_smul_left, horth.2.2.2.1, horth.2.2.2.2.2.1],
        by simp [f₁, inner_add_left, real_inner_smul_left, horth.2.2.1, horth.2.2.2.2.1],
        by simp [f₁, inner_add_left, real_inner_smul_left, horth.2.2.2.1, horth.2.2.2.2.2.1],
        horth.2.2.2.2.2.2⟩
    have hSe₁ : S e₁ = α₁ • f₁ := by simp only [e₁, f₁, map_add, map_smul, hSu₁, hSv₁]; module
    have hSf₁ : S f₁ = -α₁ • e₁ := by simp only [e₁, f₁, map_add, map_smul, hSu₁, hSv₁]; module
    have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := S) (a₁ := α₁) (a₂ := α₂)
      hdim hv_rot hρi hρi hSe₁ hSf₁ hSu₂ hSv₂
    obtain ⟨hb0, hb1, hb2, hb3⟩ :=
      ofScaledOrthonormal_basis_eq hdim hv_rot hρi hρi hSe₁ hSf₁ hSu₂ hSv₂
    refine ⟨ρ⁻¹ ^ 2, α₁, α₂, sq_pos_of_pos hρi, hα₁, hα₂, bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h_ef : ⁅e₁, f₁⁆ = 0 := by
        have hvu' : ⁅v₁, u₁⁆ = 0 := by rw [← lie_skew v₁ u₁, h11, neg_zero]
        simp [e₁, f₁, add_lie, lie_add, smul_lie, lie_smul, lie_self, h11, hvu']
      rw [hb0, hb1, smul_lie, lie_smul, h_ef]; simp
    · rw [hb0, hb2, hb3, smul_lie, lie_smul]
      have hcalc : ⁅e₁, u₂⁆ = -ρ • v₂ := by
        simp only [e₁, add_lie, smul_lie, h12, h21, smul_smul, ← add_smul]
        congr 1; field_simp [hρ.ne']; linarith only [hρsq]
      rw [hcalc, smul_smul, smul_smul, ← neg_smul]; congr 1; field_simp [hρ.ne']
    · rw [hb0, hb3, hb2, smul_lie, lie_smul]
      have hcalc : ⁅e₁, v₂⁆ = ρ • u₂ := by
        simp only [e₁, add_lie, smul_lie, h13, h23, smul_smul, ← add_smul]
        congr 1; field_simp [hρ.ne']; linarith only [hρsq]
      rw [hcalc, smul_smul, smul_smul]; congr 1; field_simp [hρ.ne']
    · rw [hb1, hb2, smul_lie, lie_smul]
      have hcalc : ⁅f₁, u₂⁆ = 0 := by simp only [f₁, add_lie, smul_lie, h12, h21]; module
      rw [hcalc]; simp
    · rw [hb1, hb3, smul_lie, lie_smul]
      have hcalc : ⁅f₁, v₂⁆ = 0 := by simp only [f₁, add_lie, smul_lie, h13, h23]; module
      rw [hcalc]; simp
    · rw [hb2, hb3, smul_lie, lie_smul, h22]; simp
  · right
    have hq_pos : 0 < q₁ := lt_of_le_of_ne hq₁ (Ne.symm hq0)
    have hd₁0 : d₁ = 0 := (mul_eq_zero.mp hqd).resolve_left hq0
    have hc₁0 : c₁ ≠ 0 := hcd.resolve_right (not_not.mpr hd₁0)
    rw [hd₁0, zero_smul] at h21; rw [hd₁0, neg_zero, zero_smul] at h23
    obtain ⟨σ, hσ_abs, hσ_sq, hσ_ne, hσc⟩ := exists_sign_pos hc₁0
    have hv_fin := orthonormal_sign_scale hv (by norm_num : |(1 : ℝ)| = 1)
      (by norm_num : |(1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1) hσ_abs
    let r : ℝ := (σ * c₁)⁻¹
    have hr : 0 < r := inv_pos.mpr hσc
    have hS0 : S ((1 : ℝ) • u₁) = α₁ • ((1 : ℝ) • v₁) := by simp [hSu₁]
    have hS1 : S ((1 : ℝ) • v₁) = -α₁ • ((1 : ℝ) • u₁) := by simp [hSv₁]
    have hS2 : S ((1 : ℝ) • u₂) = (σ * α₂) • (σ • v₂) := by
      simp only [one_smul, hSu₂, smul_smul]; congr 1; linear_combination -α₂ * hσ_sq
    have hS3 : S (σ • v₂) = -(σ * α₂) • ((1 : ℝ) • u₂) := by
      simp only [one_smul, map_smul, hSv₂, neg_smul, smul_neg, smul_smul]
    let bs := FourDimAdaptedBasis.ofScaledOrthonormal (S := S) (a₁ := α₁) (a₂ := σ * α₂)
      hdim hv_fin hr hr hS0 hS1 hS2 hS3
    obtain ⟨hb0, hb1, hb2, hb3⟩ :=
      ofScaledOrthonormal_basis_eq hdim hv_fin hr hr hS0 hS1 hS2 hS3
    refine ⟨r * q₁, r ^ 2, α₁, σ * α₂, mul_pos hr hq_pos, sq_pos_of_pos hr, hα₁,
      mul_ne_zero hσ_ne hα₂.ne', bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0, hb1, one_smul, one_smul, smul_lie, lie_smul, h11]; simp only [smul_smul]; congr 1
      ring
    · rw [hb0, hb2, hb3, one_smul, one_smul, smul_lie, lie_smul, h12]; simp only [smul_smul]
      congr 1; dsimp only [r]; field_simp [hσc.ne']; linear_combination -hσ_sq
    · rw [hb0, hb3, hb2, one_smul, one_smul, smul_lie, lie_smul, lie_smul, h13]
      simp only [smul_smul, ← neg_smul]; congr 1; dsimp only [r]; field_simp [hσc.ne']
    · rw [hb1, hb2, one_smul, one_smul, smul_lie, lie_smul, h21]; simp
    · rw [hb1, hb3, one_smul, smul_lie, lie_smul, lie_smul, h23]; simp
    · rw [hb2, hb3, one_smul, smul_lie, lie_smul, lie_smul, h22]; simp

variable [FiniteDimensional ℝ H]

/-- Classification of $4$-dimensional metric Lie algebras with an invertible parallel
skew-symmetric endomorphism `S` having two distinct eigen-frequencies `α₁ ≠ α₂`:
yields one of Cases 1, 2, 3, 4, or 8. -/
theorem fourDimParallel_distinct_eigenvalues (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} (hS_skew : IsSkewSymmetric S) (hS_par : IsParallelEnd S)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hne : α₁ ≠ α₂)
    {u₁₀ v₁₀ u₂₀ v₂₀ : H} (hv₀ : Orthonormal ℝ ![u₁₀, v₁₀, u₂₀, v₂₀])
    (hSu₁₀ : S u₁₀ = α₁ • v₁₀) (hSv₁₀ : S v₁₀ = -α₁ • u₁₀)
    (hSu₂₀ : S u₂₀ = α₂ • v₂₀) (hSv₂₀ : S v₂₀ = -α₂ • u₂₀) :
    IsFourDimParallelClass H S := by
  have hp (a b : H) : LieAlgebra.metricLeviCivita a (S b) =
      S (LieAlgebra.metricLeviCivita a b) := by
    have h := congrArg (fun f : H →ₗ[ℝ] H ↦ f b) (hS_par a)
    simpa [covariantDerivEnd_apply, sub_eq_zero] using h
  have hS2_par (x y z : H) (hy : S (S y) = -(α₁ ^ 2) • y) (hz : S (S z) = -(α₂ ^ 2) • z) :
      ⟪LieAlgebra.metricLeviCivita x y, z⟫ = 0 := by
    have h1 : -(α₁ ^ 2) * ⟪LieAlgebra.metricLeviCivita x y, z⟫ =
        -(α₂ ^ 2) * ⟪LieAlgebra.metricLeviCivita x y, z⟫ := by
      calc -(α₁ ^ 2) * ⟪LieAlgebra.metricLeviCivita x y, z⟫
          = ⟪LieAlgebra.metricLeviCivita x (S (S y)), z⟫ := by
            rw [hy, LieAlgebra.metricLeviCivita_smul_right, real_inner_smul_left]
        _ = ⟪S (S (LieAlgebra.metricLeviCivita x y)), z⟫ := by rw [hp, hp]
        _ = ⟪LieAlgebra.metricLeviCivita x y, S (S z)⟫ := by
            rw [hS_skew (S _) z, hS_skew _ (S z), neg_neg]
        _ = -(α₂ ^ 2) * ⟪LieAlgebra.metricLeviCivita x y, z⟫ := by
            rw [hz, real_inner_smul_right]
    have hdiff : α₂ ^ 2 - α₁ ^ 2 ≠ 0 := fun h0 ↦ hne (by nlinarith only [h0, hα₁, hα₂])
    exact (mul_eq_zero.mp (by linarith only [h1] : (α₂ ^ 2 - α₁ ^ 2) * _ = 0)).resolve_left hdiff
  have mkS2 : ∀ {α : ℝ} {u v : H}, S u = α • v → S v = -α • u →
      S (S u) = -(α ^ 2) • u ∧ S (S v) = -(α ^ 2) • v := fun hu hv ↦
    ⟨by rw [hu, map_smul, hv, smul_smul]; congr 1; ring,
     by rw [hv, map_smul, hu, smul_smul]; congr 1; ring⟩
  obtain ⟨hS2_u10, hS2_v10⟩ := mkS2 hSu₁₀ hSv₁₀
  obtain ⟨hS2_u20, hS2_v20⟩ := mkS2 hSu₂₀ hSv₂₀
  have hbr10_orth (z : H) (hz : S (S z) = -(α₂ ^ 2) • z) : ⟪⁅u₁₀, v₁₀⁆, z⟫ = 0 := by
    rw [← LieAlgebra.metricLeviCivita_sub_swap, inner_sub_left,
      hS2_par u₁₀ v₁₀ z hS2_v10 hz, hS2_par v₁₀ u₁₀ z hS2_u10 hz, sub_self]
  have hbr20_orth (y : H) (hy : S (S y) = -(α₁ ^ 2) • y) : ⟪⁅u₂₀, v₂₀⁆, y⟫ = 0 := by
    rw [← LieAlgebra.metricLeviCivita_sub_swap, inner_sub_left]
    have h1 : ⟪LieAlgebra.metricLeviCivita u₂₀ v₂₀, y⟫ = 0 := by
      have h := LieAlgebra.inner_metricLeviCivita_add u₂₀ y v₂₀
      rw [hS2_par u₂₀ y v₂₀ hy hS2_v20, zero_add, real_inner_comm] at h; exact h
    have h2 : ⟪LieAlgebra.metricLeviCivita v₂₀ u₂₀, y⟫ = 0 := by
      have h := LieAlgebra.inner_metricLeviCivita_add v₂₀ y u₂₀
      rw [hS2_par v₂₀ y u₂₀ hy hS2_u20, zero_add, real_inner_comm] at h; exact h
    rw [h1, h2, sub_self]
  have horth0 := (orthonormal_fin4_iff u₁₀ v₁₀ u₂₀ v₂₀).mp hv₀
  have hbr10 : ⁅u₁₀, v₁₀⁆ = ⟪⁅u₁₀, v₁₀⁆, u₁₀⟫ • u₁₀ + ⟪⁅u₁₀, v₁₀⁆, v₁₀⟫ • v₁₀ := by
    have h := expand_orthonormal_fin4 hdim hv₀ ⁅u₁₀, v₁₀⁆
    rw [hbr10_orth u₂₀ hS2_u20, hbr10_orth v₂₀ hS2_v20] at h; simpa using h
  have hbr20 : ⁅u₂₀, v₂₀⁆ = ⟪⁅u₂₀, v₂₀⁆, u₂₀⟫ • u₂₀ + ⟪⁅u₂₀, v₂₀⁆, v₂₀⟫ • v₂₀ := by
    have h := expand_orthonormal_fin4 hdim hv₀ ⁅u₂₀, v₂₀⁆
    rw [hbr20_orth u₁₀ hS2_u10, hbr20_orth v₁₀ hS2_v10] at h; simpa using h
  obtain ⟨u₁, v₁, q₁, hq₁, hu₁1, hv₁1, huv₁, hperp1, hSu₁, hSv₁, h11⟩ :=
    exists_rotated_plane_basis horth0.1.1 horth0.1.2.1 horth0.2.1 hSu₁₀ hSv₁₀ hbr10
  obtain ⟨u₂, v₂, q₂, hq₂, hu₂1, hv₂1, huv₂, hperp2, hSu₂, hSv₂, h22⟩ :=
    exists_rotated_plane_basis horth0.1.2.2.1 horth0.1.2.2.2 horth0.2.2.2.2.2.2 hSu₂₀ hSv₂₀ hbr20
  have h1_u20 := hperp1 u₂₀ horth0.2.2.1 horth0.2.2.2.2.1
  have h1_v20 := hperp1 v₂₀ horth0.2.2.2.1 horth0.2.2.2.2.2.1
  have hu₁_2 := hperp2 u₁ (by rw [real_inner_comm]; exact h1_u20.1)
    (by rw [real_inner_comm]; exact h1_v20.1)
  have hv₁_2 := hperp2 v₁ (by rw [real_inner_comm]; exact h1_u20.2)
    (by rw [real_inner_comm]; exact h1_v20.2)
  have hv : Orthonormal ℝ ![u₁, v₁, u₂, v₂] := (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mpr
    ⟨⟨hu₁1, hv₁1, hu₂1, hv₂1⟩, huv₁,
      by rw [real_inner_comm]; exact hu₁_2.1, by rw [real_inner_comm]; exact hu₁_2.2,
      by rw [real_inner_comm]; exact hv₁_2.1, by rw [real_inner_comm]; exact hv₁_2.2, huv₂⟩
  obtain ⟨hS2_u1, hS2_v1⟩ := mkS2 hSu₁ hSv₁
  obtain ⟨hS2_u2, hS2_v2⟩ := mkS2 hSu₂ hSv₂
  have hkosz12 (x y z : H) (hx : S (S x) = -(α₁ ^ 2) • x) (hy : S (S y) = -(α₁ ^ 2) • y)
      (hz : S (S z) = -(α₂ ^ 2) • z) : ⟪⁅y, z⁆, x⟫ + ⟪⁅x, z⁆, y⟫ = 0 := by
    have hK := LieAlgebra.two_mul_inner_metricLeviCivita x y z
    rw [hS2_par x y z hy hz, mul_zero] at hK
    have hxy_z : ⟪⁅x, y⁆, z⟫ = 0 := by
      rw [← LieAlgebra.metricLeviCivita_sub_swap, inner_sub_left,
        hS2_par x y z hy hz, hS2_par y x z hx hz, sub_self]
    rw [hxy_z, zero_sub, ← lie_skew z x, inner_neg_left] at hK; linarith only [hK]
  have hkosz21 (x y z : H) (hx : S (S x) = -(α₂ ^ 2) • x) (hy : S (S y) = -(α₂ ^ 2) • y)
      (hz : S (S z) = -(α₁ ^ 2) • z) : ⟪⁅z, y⁆, x⟫ + ⟪⁅z, x⁆, y⟫ = 0 := by
    have hK := LieAlgebra.two_mul_inner_metricLeviCivita x y z
    have hnav : ⟪LieAlgebra.metricLeviCivita x y, z⟫ = 0 := by
      have h := LieAlgebra.inner_metricLeviCivita_add x z y
      rw [hS2_par x z y hz hy, zero_add, real_inner_comm] at h; exact h
    have hxy_z : ⟪⁅x, y⁆, z⟫ = 0 := by
      rw [← LieAlgebra.metricLeviCivita_sub_swap, inner_sub_left, hnav]
      have h := LieAlgebra.inner_metricLeviCivita_add y z x
      rw [hS2_par y z x hz hx, zero_add, real_inner_comm] at h; rw [h, sub_self]
    rw [hnav, mul_zero, hxy_z, zero_sub, ← lie_skew y z, inner_neg_left] at hK; linarith only [hK]
  set c₁ : ℝ := ⟪⁅u₁, u₂⁆, v₂⟫; set d₁ : ℝ := ⟪⁅v₁, u₂⁆, v₂⟫
  set c₂ : ℝ := ⟪⁅v₁, u₂⁆, u₁⟫; set d₂ : ℝ := ⟪⁅v₁, v₂⁆, u₁⟫
  have heq12 : ⁅u₁, u₂⁆ = -c₂ • v₁ + c₁ • v₂ := by
    have h := expand_orthonormal_fin4 hdim hv ⁅u₁, u₂⁆
    have h0 : ⟪⁅u₁, u₂⁆, u₁⟫ = 0 := by linarith only [hkosz12 u₁ u₁ u₂ hS2_u1 hS2_u1 hS2_u2]
    have h1 : ⟪⁅u₁, u₂⁆, v₁⟫ = -c₂ := by linarith only [hkosz12 u₁ v₁ u₂ hS2_u1 hS2_v1 hS2_u2]
    have h2 : ⟪⁅u₁, u₂⁆, u₂⟫ = 0 := by linarith only [hkosz21 u₂ u₂ u₁ hS2_u2 hS2_u2 hS2_u1]
    rw [h0, h1, h2] at h; simpa using h
  have heq13 : ⁅u₁, v₂⁆ = -d₂ • v₁ + -c₁ • u₂ := by
    have h := expand_orthonormal_fin4 hdim hv ⁅u₁, v₂⁆
    have h0 : ⟪⁅u₁, v₂⁆, u₁⟫ = 0 := by linarith only [hkosz12 u₁ u₁ v₂ hS2_u1 hS2_u1 hS2_v2]
    have h1 : ⟪⁅u₁, v₂⁆, v₁⟫ = -d₂ := by linarith only [hkosz12 u₁ v₁ v₂ hS2_u1 hS2_v1 hS2_v2]
    have h2 : ⟪⁅u₁, v₂⁆, u₂⟫ = -c₁ := by linarith only [hkosz21 u₂ v₂ u₁ hS2_u2 hS2_v2 hS2_u1]
    have h3 : ⟪⁅u₁, v₂⁆, v₂⟫ = 0 := by linarith only [hkosz21 v₂ v₂ u₁ hS2_v2 hS2_v2 hS2_u1]
    rw [h0, h1, h2, h3] at h; simpa using h
  have heq21 : ⁅v₁, u₂⁆ = c₂ • u₁ + d₁ • v₂ := by
    have h := expand_orthonormal_fin4 hdim hv ⁅v₁, u₂⁆
    have h1 : ⟪⁅v₁, u₂⁆, v₁⟫ = 0 := by linarith only [hkosz12 v₁ v₁ u₂ hS2_v1 hS2_v1 hS2_u2]
    have h2 : ⟪⁅v₁, u₂⁆, u₂⟫ = 0 := by linarith only [hkosz21 u₂ u₂ v₁ hS2_u2 hS2_u2 hS2_v1]
    rw [h1, h2] at h; simpa using h
  have heq23 : ⁅v₁, v₂⁆ = d₂ • u₁ + -d₁ • u₂ := by
    have h := expand_orthonormal_fin4 hdim hv ⁅v₁, v₂⁆
    have h1 : ⟪⁅v₁, v₂⁆, v₁⟫ = 0 := by linarith only [hkosz12 v₁ v₁ v₂ hS2_v1 hS2_v1 hS2_v2]
    have h2 : ⟪⁅v₁, v₂⁆, u₂⟫ = -d₁ := by linarith only [hkosz21 u₂ v₂ v₁ hS2_u2 hS2_v2 hS2_v1]
    have h3 : ⟪⁅v₁, v₂⁆, v₂⟫ = 0 := by linarith only [hkosz21 v₂ v₂ v₁ hS2_v2 hS2_v2 hS2_v1]
    rw [h1, h2, h3] at h; simpa using h
  have horth := (orthonormal_fin4_iff u₁ v₁ u₂ v₂).mp hv
  have h20 : ⁅u₂, u₁⁆ = -(-c₂ • v₁ + c₁ • v₂) := by rw [← lie_skew u₂ u₁, heq12]
  have h30 : ⁅v₂, u₁⁆ = -(-d₂ • v₁ + -c₁ • u₂) := by rw [← lie_skew v₂ u₁, heq13]
  have h31 : ⁅v₂, v₁⁆ = -(d₂ • u₁ + -d₁ • u₂) := by rw [← lie_skew v₂ v₁, heq23]
  have h21s : ⁅u₂, v₁⁆ = -(c₂ • u₁ + d₁ • v₂) := by rw [← lie_skew u₂ v₁, heq21]
  have hJ1 := leibniz_lie u₁ v₁ u₂
  rw [h11, heq21, heq12, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul, smul_lie,
    lie_self, lie_self, heq13, heq23, heq21] at hJ1
  have hJ2 := leibniz_lie u₁ v₁ v₂
  rw [h11, heq23, heq13, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul, smul_lie,
    lie_self, lie_self, heq12, heq21, heq23] at hJ2
  have hJ3 := leibniz_lie u₂ v₂ u₁
  rw [h22, h30, h20, lie_neg, lie_neg, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
    smul_lie, lie_self, lie_self, h21s, h31, h30] at hJ3
  have hJ4 := leibniz_lie u₂ v₂ v₁
  rw [h22, h31, h21s, lie_neg, lie_neg, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
    smul_lie, lie_self, lie_self, h20, h30, h31] at hJ4
  have hJ1_u1 := congrArg (fun w ↦ ⟪w, u₁⟫) hJ1; have hJ1_v1 := congrArg (fun w ↦ ⟪w, v₁⟫) hJ1
  have hJ1_v2 := congrArg (fun w ↦ ⟪w, v₂⟫) hJ1; have hJ2_u1 := congrArg (fun w ↦ ⟪w, u₁⟫) hJ2
  have hJ2_v1 := congrArg (fun w ↦ ⟪w, v₁⟫) hJ2; have hJ3_v1 := congrArg (fun w ↦ ⟪w, v₁⟫) hJ3
  have hJ3_u2 := congrArg (fun w ↦ ⟪w, u₂⟫) hJ3; have hJ4_u2 := congrArg (fun w ↦ ⟪w, u₂⟫) hJ4
  have hJ4_v2 := congrArg (fun w ↦ ⟪w, v₂⟫) hJ4
  have hsym {x y : H} (h : ⟪x, y⟫ = 0) : ⟪y, x⟫ = 0 := by rw [real_inner_comm]; exact h
  simp only [inner_add_left, inner_neg_left, inner_zero_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu₁1, hv₁1, hu₂1, hv₂1, horth.2.1, horth.2.2.1, horth.2.2.2.1,
    horth.2.2.2.2.1, horth.2.2.2.2.2.1, horth.2.2.2.2.2.2, hsym horth.2.1, hsym horth.2.2.1,
    hsym horth.2.2.2.1, hsym horth.2.2.2.2.1, hsym horth.2.2.2.2.2.1, hsym horth.2.2.2.2.2.2]
    at hJ1_u1 hJ1_v1 hJ1_v2 hJ2_u1 hJ2_v1 hJ3_v1 hJ3_u2 hJ4_u2 hJ4_v2
  have ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9⟩ :
      q₁ * c₂ + c₁ * d₂ = 0 ∧ d₁ * d₂ = 0 ∧ q₁ * d₁ = 0 ∧ q₁ * d₂ - c₁ * c₂ = 0 ∧ c₂ * d₁ = 0 ∧
      q₂ * d₂ = 0 ∧ q₂ * c₁ + c₂ * d₁ = 0 ∧ q₂ * d₁ - c₁ * c₂ = 0 ∧ c₁ * d₂ = 0 :=
    ⟨by linarith only [hJ1_u1], by linarith only [hJ1_v1], by linarith only [hJ1_v2],
     by linarith only [hJ2_u1], by linarith only [hJ2_v1], by linarith only [hJ3_v1],
     by linarith only [hJ3_u2], by linarith only [hJ4_u2], by linarith only [hJ4_v2]⟩
  have hc1c2 : c₁ * c₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination -c₁ * he4 + q₁ * he9 : c₁ * (c₁ * c₂) = 0)).elim
      (fun h ↦ by rw [h, zero_mul]) id
  have ⟨hq1c2, hq1d2, hq2c1, hq2d1⟩ :
      q₁ * c₂ = 0 ∧ q₁ * d₂ = 0 ∧ q₂ * c₁ = 0 ∧ q₂ * d₁ = 0 :=
    ⟨by linarith only [he1, he9], by linarith only [he4, hc1c2],
     by linarith only [he7, he5], by linarith only [he8, hc1c2]⟩
  by_cases hA : c₁ ≠ 0 ∨ d₁ ≠ 0
  · have hc20 : c₂ = 0 :=
      hA.elim (mul_eq_zero.mp hc1c2).resolve_left (mul_eq_zero.mp he5).resolve_right
    have hd20 : d₂ = 0 :=
      hA.elim (mul_eq_zero.mp he9).resolve_left (mul_eq_zero.mp he2).resolve_left
    have hq20 : q₂ = 0 :=
      hA.elim (mul_eq_zero.mp hq2c1).resolve_right (mul_eq_zero.mp hq2d1).resolve_right
    rw [hq20, zero_smul] at h22
    simp only [hc20, hd20, neg_zero, zero_smul, zero_add] at heq12 heq13 heq21 heq23
    exact (fourDimParallel_distinct_caseA hdim hα₁ hα₂ hq₁ he3 hA hv hSu₁ hSv₁ hSu₂ hSv₂
      h11 h22 heq12 heq13 heq21 heq23).elim Or.inl (fun h3 ↦ Or.inr (Or.inr (Or.inl h3)))
  · push Not at hA; obtain ⟨hc10, hd10⟩ := hA
    by_cases hB : c₂ ≠ 0 ∨ d₂ ≠ 0
    · have hq10 : q₁ = 0 :=
        hB.elim (mul_eq_zero.mp hq1c2).resolve_right (mul_eq_zero.mp hq1d2).resolve_right
      rw [hq10, zero_smul] at h11
      have h20' : ⁅u₂, u₁⁆ = c₂ • v₁ := by rw [h20, hc10]; simp
      have h21' : ⁅u₂, v₁⁆ = -c₂ • u₁ := by rw [h21s, hd10]; simp
      have h30' : ⁅v₂, u₁⁆ = d₂ • v₁ := by rw [h30, hc10]; simp
      have h31' : ⁅v₂, v₁⁆ = -d₂ • u₁ := by rw [h31, hd10]; simp
      exact (fourDimParallel_distinct_caseA hdim hα₂ hα₁ hq₂ he6 hB (orthonormal_swap_pairs hv)
        hSu₂ hSv₂ hSu₁ hSv₁ h22 h11 h20' h21' h30' h31').elim
          Or.inl (fun h3 ↦ Or.inr (Or.inr (Or.inl h3)))
    · push Not at hB; obtain ⟨hc20, hd20⟩ := hB
      simp only [hc10, hc20, hd10, hd20, neg_zero, zero_smul, add_zero]
        at heq12 heq13 heq21 heq23
      have hz {x y : H} (h : ⁅x, y⁆ = 0) : ⁅y, x⁆ = 0 := by rw [← lie_skew y x, h, neg_zero]
      by_cases hq10 : q₁ = 0
      · rw [hq10, zero_smul] at h11
        by_cases hq20 : q₂ = 0
        · rw [hq20, zero_smul] at h22
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
          by_cases hle : α₂ ≤ α₁
          · exact isCaseAbelian4_of_orthonormal hdim hv hα₂ hle hSu₁ hSv₁ hSu₂ hSv₂
              h11 heq12 heq13 heq21 heq23 h22
          · exact isCaseAbelian4_of_orthonormal hdim (orthonormal_swap_pairs hv) hα₁
              (le_of_not_ge hle) hSu₂ hSv₂ hSu₁ hSv₁ h22
              (hz heq12) (hz heq21) (hz heq13) (hz heq23) h11
        · exact Or.inr (Or.inl (isCaseR2Aff_of_orthonormal hdim hv
            (lt_of_le_of_ne hq₂ (Ne.symm hq20)) hα₁ hα₂ hSu₁ hSv₁ hSu₂ hSv₂
            h11 heq12 heq13 heq21 heq23 h22))
      · have hq1_pos : 0 < q₁ := lt_of_le_of_ne hq₁ (Ne.symm hq10)
        by_cases hq20 : q₂ = 0
        · rw [hq20, zero_smul] at h22
          exact Or.inr (Or.inl (isCaseR2Aff_of_orthonormal hdim (orthonormal_swap_pairs hv)
            hq1_pos hα₂ hα₁ hSu₂ hSv₂ hSu₁ hSv₁ h22
            (hz heq12) (hz heq21) (hz heq13) (hz heq23) h11))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (isCaseAffAff_of_orthonormal hdim hv hq1_pos (lt_of_le_of_ne hq₂ (Ne.symm hq20))
              hα₁ hα₂ hSu₁ hSv₁ hSu₂ hSv₂ h11 heq12 heq13 heq21 heq23 h22))))

end DistinctEigenvalues

/-! ### 4. Converse Verification and Complete Classification (`[Herrera, Section 3]`) -/

section ConverseAndMain

private def adaptedKoszulTerm (t₁ t₂ a₁ a₂ : ℝ)
    (u01 u02 u03 u12 u13 u23 : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  let z : Fin 4 → ℝ := ![0, 0, 0, 0]
  let c : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    ![![z, u01, u02, u03], ![fun l ↦ -u01 l, z, u12, u13],
      ![fun l ↦ -u02 l, fun l ↦ -u12 l, z, u23],
      ![fun l ↦ -u03 l, fun l ↦ -u13 l, fun l ↦ -u23 l, z]]
  let g : Fin 4 → ℝ := ![t₁, t₁, t₂, t₂]
  let s : Fin 4 → ℝ := ![a₁, -a₁, a₂, -a₂]
  let σ : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  s j * (c i (σ j) k * g k - c (σ j) k i * g i + c k i (σ j) * g (σ j)) +
  s k * (c i j (σ k) * g (σ k) - c j (σ k) i * g i + c (σ k) i j * g j)

variable {H : Type*} [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H]

private theorem FourDimAdaptedBasis.apply_basis {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) (i : Fin 4) :
    S (b.basis i) = (![a₁, -a₁, a₂, -a₂] i) • b.basis (![1, 0, 3, 2] i) := by
  fin_cases i <;>
    first | exact b.map_zero | exact b.map_one | exact b.map_two | exact b.map_three

private theorem FourDimAdaptedBasis.inner_basis {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) (i j : Fin 4) :
    ⟪b.basis i, b.basis j⟫ = if i = j then ![t₁, t₁, t₂, t₂] i else 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact b.inner_zero_self | exact b.inner_one_self
    | exact b.inner_two_self | exact b.inner_three_self
    | exact b.pairwise_inner_zero _ _ (by decide)

/-- Any endomorphism with a `FourDimAdaptedBasis` is skew-symmetric. -/
theorem FourDimAdaptedBasis.isSkewSymmetric {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) : IsSkewSymmetric S := by
  have hij (i j : Fin 4) : ⟪S (b.basis i), b.basis j⟫ = -⟪b.basis i, S (b.basis j)⟫ := by
    rw [b.apply_basis i, b.apply_basis j, real_inner_smul_left, real_inner_smul_right,
      b.inner_basis, b.inner_basis]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  intro x y
  rw [← b.basis.sum_repr x, ← b.basis.sum_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hij i j]; ring

/-- Any endomorphism with a `FourDimAdaptedBasis` and nonzero parameters `a₁, a₂ ≠ 0` is
bijective. -/
theorem FourDimAdaptedBasis.bijective {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Function.Bijective S := by
  let invF : Fin 4 → H := ![-a₁⁻¹ • b.basis 1, a₁⁻¹ • b.basis 0,
    -a₂⁻¹ • b.basis 3, a₂⁻¹ • b.basis 2]
  let Sinv : H →ₗ[ℝ] H := b.basis.constr ℝ invF
  have hSinv (i : Fin 4) : Sinv (b.basis i) = invF i := b.basis.constr_basis ℝ invF i
  have hleft : Function.LeftInverse Sinv S := fun x ↦ by
    rw [← b.basis.sum_repr x]; simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [b.apply_basis i, map_smul, hSinv]
    fin_cases i <;> dsimp [invF] <;> simp only [smul_smul, neg_mul, mul_neg, neg_neg]
    all_goals first | rw [mul_inv_cancel₀ ha₁, one_smul] | rw [mul_inv_cancel₀ ha₂, one_smul]
  have hright : Function.RightInverse Sinv S := fun x ↦ by
    rw [← b.basis.sum_repr x]; simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [hSinv i]
    fin_cases i <;> dsimp [invF] <;> simp only [map_smul, b.apply_basis] <;>
      dsimp <;> simp only [smul_smul, neg_mul, mul_neg, neg_neg]
    all_goals first | rw [inv_mul_cancel₀ ha₁, one_smul] | rw [inv_mul_cancel₀ ha₂, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

variable [FiniteDimensional ℝ H]

/-- Koszul basis criterion for `IsParallelEnd S` on a `FourDimAdaptedBasis`: by skew-symmetry of
`∇_x S`, it suffices to check the `24` triples `(i, j, k)` with `j < k`. -/
theorem FourDimAdaptedBasis.isParallelEnd_of_koszul {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂)
    (h : ∀ i j k : Fin 4, j < k →
      ⟪⁅b.basis i, S (b.basis j)⁆, b.basis k⟫ -
      ⟪⁅S (b.basis j), b.basis k⁆, b.basis i⟫ +
      ⟪⁅b.basis k, b.basis i⁆, S (b.basis j)⟫ +
      (⟪⁅b.basis i, b.basis j⁆, S (b.basis k)⟫ -
       ⟪⁅b.basis j, S (b.basis k)⁆, b.basis i⟫ +
       ⟪⁅S (b.basis k), b.basis i⁆, b.basis j⟫) = 0) :
    IsParallelEnd S := by
  have hS := b.isSkewSymmetric
  have hbasis : ∀ i j k : Fin 4, ⟪covariantDerivEnd (b.basis i) S (b.basis j), b.basis k⟫ = 0 := by
    intro i j k
    have hlt : ∀ j' k' : Fin 4, j' < k' →
        ⟪covariantDerivEnd (b.basis i) S (b.basis j'), b.basis k'⟫ = 0 := fun j' k' hjk ↦ by
      have h2 : 2 * ⟪covariantDerivEnd (b.basis i) S (b.basis j'), b.basis k'⟫ = 0 := by
        rw [inner_covariantDerivEnd (b.basis i) hS, mul_add,
          LieAlgebra.two_mul_inner_metricLeviCivita, LieAlgebra.two_mul_inner_metricLeviCivita]
        exact h i j' k' hjk
      linarith only [h2]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact hlt j k hjk
    · exact (isSkewSymmetric_covariantDerivEnd (b.basis i) hS).inner_self (b.basis j)
    · rw [(isSkewSymmetric_covariantDerivEnd (b.basis i) hS) (b.basis j) (b.basis k),
        real_inner_comm, hlt k j hkj, neg_zero]
  intro x; ext y; refine ext_inner_right ℝ fun z ↦ ?_
  rw [LinearMap.zero_apply, inner_zero_left, ← b.basis.sum_repr x, ← b.basis.sum_repr y,
    ← b.basis.sum_repr z]
  have hc_add : ∀ u₁ u₂ v : H, covariantDerivEnd (u₁ + u₂) S v =
      covariantDerivEnd u₁ S v + covariantDerivEnd u₂ S v := fun u₁ u₂ v ↦ by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_add_left, map_add]; abel
  have hc_smul : ∀ (r : ℝ) (u v : H), covariantDerivEnd (r • u) S v =
      r • covariantDerivEnd u S v := fun r u v ↦ by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_smul_left, map_smul, smul_sub]
  have hsum_x : ∀ (s : Finset (Fin 4)) (f : Fin 4 → H) (v : H),
      covariantDerivEnd (∑ i ∈ s, f i) S v = ∑ i ∈ s, covariantDerivEnd (f i) S v := by
    intro s f v; classical
    induction s using Finset.induction_on with
    | empty => simp [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_zero_left]
    | insert a s ha ih => rw [Finset.sum_insert ha, hc_add, ih, Finset.sum_insert ha]
  rw [hsum_x]; simp only [hc_smul, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, hbasis, mul_zero, Finset.sum_const_zero]

private theorem FourDimAdaptedBasis.converse_of_brackets
    {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ} (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (u01 u02 u03 u12 u13 u23 : Fin 4 → ℝ)
    (h01 : ⁅b.basis 0, b.basis 1⁆ = ∑ l : Fin 4, u01 l • b.basis l)
    (h02 : ⁅b.basis 0, b.basis 2⁆ = ∑ l : Fin 4, u02 l • b.basis l)
    (h03 : ⁅b.basis 0, b.basis 3⁆ = ∑ l : Fin 4, u03 l • b.basis l)
    (h12 : ⁅b.basis 1, b.basis 2⁆ = ∑ l : Fin 4, u12 l • b.basis l)
    (h13 : ⁅b.basis 1, b.basis 3⁆ = ∑ l : Fin 4, u13 l • b.basis l)
    (h23 : ⁅b.basis 2, b.basis 3⁆ = ∑ l : Fin 4, u23 l • b.basis l)
    (hkosz : ∀ i j k : Fin 4, j < k →
      adaptedKoszulTerm t₁ t₂ a₁ a₂ u01 u02 u03 u12 u13 u23 i j k = 0) :
    IsSkewSymmetric S ∧ Function.Bijective S ∧ IsParallelEnd S := by
  refine ⟨b.isSkewSymmetric, b.bijective ha₁ ha₂, ?_⟩
  let z : Fin 4 → ℝ := ![0, 0, 0, 0]
  let c : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    ![![z, u01, u02, u03], ![fun l ↦ -u01 l, z, u12, u13],
      ![fun l ↦ -u02 l, fun l ↦ -u12 l, z, u23],
      ![fun l ↦ -u03 l, fun l ↦ -u13 l, fun l ↦ -u23 l, z]]
  have hneg : ∀ {x y : H} {u : Fin 4 → ℝ}, ⁅x, y⁆ = ∑ l : Fin 4, u l • b.basis l →
      ⁅y, x⁆ = ∑ l : Fin 4, (-u l) • b.basis l := fun h ↦ by
    rw [← lie_skew, h, ← Finset.sum_neg_distrib]; simp [neg_smul]
  have hbr (i j : Fin 4) : ⁅b.basis i, b.basis j⁆ = ∑ l : Fin 4, c i j l • b.basis l := by
    fin_cases i <;> fin_cases j <;> dsimp [c, z]
    all_goals first
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact hneg h01 | exact hneg h02 | exact hneg h03 | exact hneg h12
      | exact hneg h13 | exact hneg h23 | simp [lie_self, Fin.sum_univ_four]
  have hbr_inn (i j k : Fin 4) :
      ⟪⁅b.basis i, b.basis j⁆, b.basis k⟫ = c i j k * ![t₁, t₁, t₂, t₂] k := by
    rw [hbr, sum_inner]
    simp only [real_inner_smul_left, b.inner_basis, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  refine b.isParallelEnd_of_koszul fun i j k hjk ↦ ?_
  rw [b.apply_basis j, b.apply_basis k, lie_smul, smul_lie, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, lie_smul, smul_lie,
    real_inner_smul_left, real_inner_smul_left, hbr_inn, hbr_inn, hbr_inn, hbr_inn, hbr_inn,
    hbr_inn]
  have h := hkosz i j k hjk
  dsimp only [adaptedKoszulTerm, c, z] at h ⊢
  linear_combination h

private theorem koszul_case1 (t a₁ a₂ : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t a₁ a₂ ![0, 0, 0, 0] ![0, 0, 0, -1] ![0, 0, 1, 0]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case2 (t a₁ a₂ : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t a₁ a₂ ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 1] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case3 (lam t a₁ a₂ : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t a₁ a₂ ![0, lam, 0, 0] ![0, 0, 0, 1] ![0, 0, -1, 0]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case4 (t s a₁ a₂ : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t (t * s) a₁ a₂ ![0, 1, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 1] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case5 (t c : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t c c ![0, 1, 0, 0] ![0, 0, 1 / 2, 0] ![0, 0, 0, 1 / 2]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 1, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case6 (t c : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t c c ![-1, 0, 0, 0] ![0, 0, 0, 1] ![0, 0, 0, 0]
      ![0, 0, -(1 / 2), 0] ![0, 0, 0, 1 / 2] ![0, 0, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case7 (delta t c : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm t t c c ![0, 1, 0, 0] ![0, 0, 1 / 2, -delta⁻¹] ![0, 0, delta⁻¹, 1 / 2]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 1, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem koszul_case8 (a₁ a₂ : ℝ) : ∀ i j k : Fin 4, j < k →
    adaptedKoszulTerm 1 1 a₁ a₂ ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0]
      ![0, 0, 0, 0] ![0, 0, 0, 0] ![0, 0, 0, 0] i j k = 0 := by
  intro i j k hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) |
      (simp only [adaptedKoszulTerm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

/-- Converse of `[Herrera, Section 3]`: every member of the eight canonical $4$-dimensional
families (`IsFourDimParallelClass H S`) has `S` skew-symmetric, bijective, and parallel. -/
theorem IsFourDimParallelClass.isSkewSymmetric_bijective_parallel {S : H →ₗ[ℝ] H}
    (h : IsFourDimParallelClass H S) :
    IsSkewSymmetric S ∧ Function.Bijective S ∧ IsParallelEnd S := by
  let z : Fin 4 → ℝ := ![0, 0, 0, 0]
  rcases h with ⟨t, a₁, a₂, _, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, a₁, a₂, _, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨lam, t, a₁, a₂, _, _, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, s, a₁, a₂, _, _, _, ha₁, ha₂, _, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, c, _, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, c, _, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨delta, t, c, _, _, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨a₁, a₂, ha₂, hle, b, h01, h02, h03, h12, h13, h23⟩
  · exact b.converse_of_brackets ha₁.ne' ha₂.ne' z ![0, 0, 0, -1] ![0, 0, 1, 0] z z z
      (by simp [z, Fin.sum_univ_four, h01]) (by simp [Fin.sum_univ_four, h02])
      (by simp [Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [z, Fin.sum_univ_four, h23])
      (koszul_case1 t a₁ a₂)
  · exact b.converse_of_brackets ha₁.ne' ha₂.ne' z z z z z ![0, 0, 0, 1]
      (by simp [z, Fin.sum_univ_four, h01]) (by simp [z, Fin.sum_univ_four, h02])
      (by simp [z, Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [Fin.sum_univ_four, h23])
      (koszul_case2 t a₁ a₂)
  · exact b.converse_of_brackets ha₁.ne' ha₂ ![0, lam, 0, 0] ![0, 0, 0, 1] ![0, 0, -1, 0] z z z
      (by simp [Fin.sum_univ_four, h01]) (by simp [Fin.sum_univ_four, h02])
      (by simp [Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [z, Fin.sum_univ_four, h23])
      (koszul_case3 lam t a₁ a₂)
  · exact b.converse_of_brackets ha₁.ne' ha₂.ne' ![0, 1, 0, 0] z z z z ![0, 0, 0, 1]
      (by simp [Fin.sum_univ_four, h01]) (by simp [z, Fin.sum_univ_four, h02])
      (by simp [z, Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [Fin.sum_univ_four, h23])
      (koszul_case4 t s a₁ a₂)
  · exact b.converse_of_brackets hc.ne' hc.ne' ![0, 1, 0, 0] ![0, 0, 1 / 2, 0] ![0, 0, 0, 1 / 2]
      z z ![0, 1, 0, 0]
      (by simp [Fin.sum_univ_four, h01]) (by simp [Fin.sum_univ_four, h02])
      (by simp [Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [Fin.sum_univ_four, h23])
      (koszul_case5 t c)
  · exact b.converse_of_brackets hc.ne' hc.ne' ![-1, 0, 0, 0] ![0, 0, 0, 1] z
      ![0, 0, -(1 / 2), 0] ![0, 0, 0, 1 / 2] z
      (by simp [Fin.sum_univ_four, h01]) (by simp [Fin.sum_univ_four, h02])
      (by simp [z, Fin.sum_univ_four, h03]) (by simp [Fin.sum_univ_four, h12])
      (by simp [Fin.sum_univ_four, h13]) (by simp [z, Fin.sum_univ_four, h23])
      (koszul_case6 t c)
  · exact b.converse_of_brackets hc hc ![0, 1, 0, 0] ![0, 0, 1 / 2, -delta⁻¹]
      ![0, 0, delta⁻¹, 1 / 2] z z ![0, 1, 0, 0]
      (by simp [Fin.sum_univ_four, h01])
      (by simp [Fin.sum_univ_four, sub_eq_add_neg, h02])
      (by simp [Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [Fin.sum_univ_four, h23])
      (koszul_case7 delta t c)
  · exact b.converse_of_brackets (lt_of_lt_of_le ha₂ hle).ne' ha₂.ne' z z z z z z
      (by simp [z, Fin.sum_univ_four, h01]) (by simp [z, Fin.sum_univ_four, h02])
      (by simp [z, Fin.sum_univ_four, h03]) (by simp [z, Fin.sum_univ_four, h12])
      (by simp [z, Fin.sum_univ_four, h13]) (by simp [z, Fin.sum_univ_four, h23])
      (koszul_case8 a₁ a₂)

/-- Complete classification of $4$-dimensional real metric Lie algebras admitting an invertible
parallel skew-symmetric endomorphism (`[Herrera, Section 3]`, underlying Table 1 of
`arXiv:2012.11054`). -/
theorem exists_fourDimParallelBasis (hdim : Module.finrank ℝ H = 4)
    {S : H →ₗ[ℝ] H} (hS_skew : IsSkewSymmetric S) (hS_bij : Function.Bijective S)
    (hS_par : IsParallelEnd S) :
    IsFourDimParallelClass H S := by
  obtain ⟨α₁, α₂, hα₁, hα₂, u₁, v₁, u₂, v₂, hv, hSu₁, hSv₁, hSu₂, hSv₂⟩ :=
    exists_orthonormal_adapted_basis hdim hS_skew hS_bij
  by_cases heq : α₁ = α₂
  · subst heq
    let J : H →ₗ[ℝ] H := α₁⁻¹ • S
    have hJ_skew : IsSkewSymmetric J := hS_skew.smul α₁⁻¹
    have hJ_sq : ∀ x : H, J (J x) = -x := fun x ↦ by
      have hS2 (w : H) (h : S (S w) = -(α₁ ^ 2) • w) : J (J w) = -w := by
        simp only [J, LinearMap.smul_apply, map_smul, h, smul_smul]
        rw [show α₁⁻¹ * (α₁⁻¹ * -(α₁ ^ 2)) = -1 by field_simp [hα₁.ne'], neg_one_smul]
      have h0 := hS2 u₁ (by rw [hSu₁, map_smul, hSv₁, smul_smul]; congr 1; ring)
      have h1 := hS2 v₁ (by rw [hSv₁, map_smul, hSu₁, smul_smul]; congr 1; ring)
      have h2 := hS2 u₂ (by rw [hSu₂, map_smul, hSv₂, smul_smul]; congr 1; ring)
      have h3 := hS2 v₂ (by rw [hSv₂, map_smul, hSu₂, smul_smul]; congr 1; ring)
      conv_lhs => rw [expand_orthonormal_fin4 hdim hv x]
      conv_rhs => rw [expand_orthonormal_fin4 hdim hv x]
      simp only [map_add, map_smul, h0, h1, h2, h3, smul_neg]; abel
    have hJ_par : IsParallelEnd J := fun x ↦ by
      ext y; simp only [J, covariantDerivEnd_apply, LinearMap.smul_apply,
        LieAlgebra.metricLeviCivita_smul_right, LinearMap.zero_apply, ← smul_sub]
      have h := congrArg (fun f : H →ₗ[ℝ] H ↦ f y) (hS_par x)
      simp only [covariantDerivEnd_apply, LinearMap.zero_apply] at h; rw [h, smul_zero]
    rw [show S = α₁ • J by ext x; simp [J, smul_smul, mul_inv_cancel₀ hα₁.ne']]
    exact isFourDimParallelClass_of_kahler hdim hJ_skew hJ_sq hJ_par hα₁
  · exact fourDimParallel_distinct_eigenvalues hdim hS_skew hS_par hα₁ hα₂ heq
      hv hSu₁ hSv₁ hSu₂ hSv₂

/-- Bidirectional characterization of $4$-dimensional real metric Lie algebras with an invertible
parallel skew-symmetric endomorphism (`[Herrera, Section 3]`). -/
theorem isFourDimParallelClass_iff (hdim : Module.finrank ℝ H = 4) (S : H →ₗ[ℝ] H) :
    (IsSkewSymmetric S ∧ Function.Bijective S ∧ IsParallelEnd S) ↔
      IsFourDimParallelClass H S :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ exists_fourDimParallelBasis hdim h1 h2 h3,
   fun h ↦ h.isSkewSymmetric_bijective_parallel⟩

end ConverseAndMain

end Papers.arxiv_2012_11054
