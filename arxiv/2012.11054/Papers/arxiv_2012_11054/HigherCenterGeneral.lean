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

public import Papers.arxiv_2012_11054.GeneralStructure

/-!
# CKY Tensors on Metric Lie Algebras with Higher-Dimensional Center

Formalizes Section 4 (general constraints and converse characterization for CKY tensors on metric
Lie algebras with $\dim \mathfrak{z} \ge 2$) and Section 5.1 Lemma 5.1 (non-existence for
$5$-dimensional metric Lie algebras with $\dim \mathfrak{z} = 3$).

## Main declarations

* `Papers.arxiv_2012_11054.two_mul_ckyLHS`: Koszul bracket expansion of the symmetrized CKY
  left-hand side.
* `Papers.arxiv_2012_11054.IsCKYWith.inner_center_eq_zero`,
  `Papers.arxiv_2012_11054.IsCKYWith.mem_center_orthogonal`: Lemma 4.1.
* `Papers.arxiv_2012_11054.IsCKYWith.inner_lie_apply_xi_center`,
  `Papers.arxiv_2012_11054.IsCKYWith.apply_notMem_center`,
  `Papers.arxiv_2012_11054.IsCKYWith.not_mapsTo_center`: Lemma 4.2.
* `Papers.arxiv_2012_11054.IsCKYWith.center_eq_lema21_1`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_lema22simple`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_lema21simple`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_xyz1`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_xyz2`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_031`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_031_unit`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_032`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_032_unit`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_xixix`,
  `Papers.arxiv_2012_11054.IsCKYWith.center_eq_ky`: Lemma 4.3.
* `Papers.arxiv_2012_11054.isCKYWith_of_center_equations`,
  `Papers.arxiv_2012_11054.isStrictCKY_of_center_equations_unit`: Proposition 4.4.
* `Papers.arxiv_2012_11054.not_exists_isStrictCKY_of_finrank_center_eq_three`: Lemma 5.1.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 4: `\label{centro}`, `\label{enough}`.
* Section 5.1: `\label{centro3}`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Section 4: General Constraints for Metric Lie Algebras with $\dim\mathfrak{z} \ge 2$ -/

private theorem lie_right_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) :
    ⁅x, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz x

private theorem lie_left_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) :
    ⁅z, x⁆ = 0 := by
  rw [← lie_skew z x, lie_right_eq_zero_of_mem_center hz x, neg_zero]

section HigherCenterGeneral

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Koszul bracket expansion of the symmetrized CKY left-hand side
`2 (⟪(∇_u T) v, w⟫ + ⟪(∇_v T) u, w⟫)` for any skew-symmetric endomorphism `T`. -/
theorem two_mul_ckyLHS {T : L →ₗ[ℝ] L} (hT : IsSkewSymmetric T) (u v w : L) :
    2 * (⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫) =
      ⟪⁅u, T v⁆, w⟫ - ⟪⁅T v, w⁆, u⟫ + ⟪⁅w, u⁆, T v⟫ +
        ⟪⁅v, T u⁆, w⟫ - ⟪⁅T u, w⁆, v⟫ + ⟪⁅w, v⁆, T u⟫ +
        2 * ⟪⁅T w, v⁆, u⟫ + 2 * ⟪⁅T w, u⁆, v⟫ := by
  rw [inner_covariantDerivEnd u hT, inner_covariantDerivEnd v hT]
  have h1 := LieAlgebra.two_mul_inner_metricLeviCivita u (T v) w
  have h2 := LieAlgebra.two_mul_inner_metricLeviCivita u v (T w)
  have h3 := LieAlgebra.two_mul_inner_metricLeviCivita v (T u) w
  have h4 := LieAlgebra.two_mul_inner_metricLeviCivita v u (T w)
  have hs1 : ⟪⁅v, u⁆, T w⟫ = -⟪⁅u, v⁆, T w⟫ := by rw [← lie_skew v u, inner_neg_left]
  have hs2 : ⟪⁅v, T w⁆, u⟫ = -⟪⁅T w, v⁆, u⟫ := by rw [← lie_skew v (T w), inner_neg_left]
  have hs3 : ⟪⁅u, T w⁆, v⟫ = -⟪⁅T w, u⁆, v⟫ := by rw [← lie_skew u (T w), inner_neg_left]
  linarith

/-- **Lemma 4.1**: if `dim 𝔷 ≥ 2` and `T` is a CKY tensor with associated
vector `ξ`, then `⟪ξ, z⟫ = 0` for all `z ∈ 𝔷`. -/
theorem IsCKYWith.inner_center_eq_zero (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z : L} (hz : z ∈ LieAlgebra.center ℝ L) :
    ⟪ξ, z⟫ = 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · let Z := (LieAlgebra.center ℝ L).toSubmodule
    let zSub : Z := ⟨z, hz⟩
    have hzSub0 : zSub ≠ 0 := fun h0 ↦ hz0 (congrArg Subtype.val h0)
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ zSub)
    have hspan : Module.finrank ℝ (ℝ ∙ zSub) = 1 := finrank_span_singleton hzSub0
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ zSub)ᗮ := by
      have hZ : 2 ≤ Module.finrank ℝ Z := hdim
      omega
    have : Nontrivial (ℝ ∙ zSub)ᗮ := Module.finrank_pos_iff.mp hpos
    obtain ⟨w, hw0⟩ := exists_ne (0 : (ℝ ∙ zSub)ᗮ)
    have hw0' : (w : Z) ≠ 0 := fun h0 ↦ hw0 (Subtype.ext h0)
    let z₁ : L := ((w : Z) : L)
    have hz₁_mem : z₁ ∈ LieAlgebra.center ℝ L := (w : Z).2
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hw0' (Subtype.ext h0)
    have horth : ⟪z₁, z⟫ = 0 := by
      have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      exact hmem
    have hcky := h.2 z₁ z₁ z
    have hlhs := two_mul_ckyLHS h.1 z₁ z₁ z
    simp only [lie_left_eq_zero_of_mem_center hz₁_mem, lie_right_eq_zero_of_mem_center hz₁_mem,
      lie_right_eq_zero_of_mem_center hz, inner_zero_left] at hlhs
    have hprod : ⟪z₁, z₁⟫ * ⟪ξ, z⟫ = 0 := by rw [horth] at hcky; linarith
    exact (mul_eq_zero.mp hprod).resolve_left (inner_self_ne_zero.mpr hz₁_ne)

/-- **Lemma 4.1**, orthogonal-complement form: `ξ ∈ 𝔷ᗮ` whenever `dim 𝔷 ≥ 2`. -/
theorem IsCKYWith.mem_center_orthogonal (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) :
    ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := by
  intro z hz
  rw [real_inner_comm]
  exact h.inner_center_eq_zero hdim hz

/-- **Lemma 4.2 (explicit identity)**: for `z ∈ 𝔷` orthogonal to `ξ`,
`⟪[T z, ξ], z⟫ = -2 ‖z‖² ‖ξ‖²`. -/
theorem IsCKYWith.inner_lie_apply_xi_center {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (hperp : ⟪ξ, z⟫ = 0) :
    ⟪⁅T z, ξ⁆, z⟫ = -2 * ⟪z, z⟫ * ⟪ξ, ξ⟫ := by
  have hcky := h.2 z z ξ
  have hlhs := two_mul_ckyLHS h.1 z z ξ
  simp only [lie_left_eq_zero_of_mem_center hz, lie_right_eq_zero_of_mem_center hz,
    h.apply_eq_zero, inner_zero_left] at hlhs
  have hcomm : ⟪z, ξ⟫ = 0 := by rw [real_inner_comm]; exact hperp
  rw [hcomm, hperp] at hcky
  linarith

/-- **Lemma 4.2 (pointwise)**: if `ξ ≠ 0` is orthogonal to a nonzero central
element `z ∈ 𝔷`, then `T z ∉ 𝔷`. -/
theorem IsCKYWith.apply_notMem_center {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (hz0 : z ≠ 0) (hperp : ⟪ξ, z⟫ = 0) :
    T z ∉ LieAlgebra.center ℝ L := by
  intro hTz
  have heq := h.inner_lie_apply_xi_center hz hperp
  rw [lie_left_eq_zero_of_mem_center hTz, inner_zero_left] at heq
  have hzz : ⟪z, z⟫ ≠ 0 := inner_self_ne_zero.mpr hz0
  have hξξ : ⟪ξ, ξ⟫ ≠ 0 := inner_self_ne_zero.mpr hξ
  have hmul : ⟪z, z⟫ * ⟪ξ, ξ⟫ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).elim hzz hξξ

/-- **Lemma 4.2**: if `dim 𝔷 ≥ 2` and `T` is a strict CKY tensor, then `T`
does not preserve `𝔷` (and hence does not preserve `L = 𝔷 ⊕ 𝔷ᗮ`). -/
theorem IsCKYWith.not_mapsTo_center (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    ∃ z ∈ LieAlgebra.center ℝ L, T z ∉ LieAlgebra.center ℝ L := by
  have hpos : 0 < Module.finrank ℝ (LieAlgebra.center ℝ L) := by omega
  have : Nontrivial (LieAlgebra.center ℝ L) := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨z, hz⟩, hz0⟩ := exists_ne (0 : LieAlgebra.center ℝ L)
  have hz0' : z ≠ 0 := fun h0 ↦ hz0 (Subtype.ext h0)
  exact ⟨z, hz, h.apply_notMem_center hξ hz hz0' (h.inner_center_eq_zero hdim hz)⟩

/-- **Lemma 4.3 (i)**: for `z₁, z₂ ∈ 𝔷` and `x ∈ L`,
`⟪[x, T z₁], z₂⟫ = ⟪[x, T z₂], z₁⟫ = 2 ⟪z₁, z₂⟫ ⟪ξ, x⟫`. -/
theorem IsCKYWith.center_eq_lema21_1 (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z₁ z₂ : L}
    (hz₁ : z₁ ∈ LieAlgebra.center ℝ L) (hz₂ : z₂ ∈ LieAlgebra.center ℝ L) (x : L) :
    ⟪⁅x, T z₁⁆, z₂⟫ = 2 * ⟪z₁, z₂⟫ * ⟪ξ, x⟫ ∧
      ⟪⁅x, T z₂⁆, z₁⟫ = 2 * ⟪z₁, z₂⟫ * ⟪ξ, x⟫ := by
  have hξ1 := h.inner_center_eq_zero hdim hz₁
  have hξ2 := h.inner_center_eq_zero hdim hz₂
  have h1 := h.2 x z₁ z₂
  have hl1 := two_mul_ckyLHS h.1 x z₁ z₂
  simp only [lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₁,
    lie_left_eq_zero_of_mem_center hz₂, lie_right_eq_zero_of_mem_center hz₂,
    inner_zero_left] at hl1
  have hskew2 : ⟪⁅T z₂, x⁆, z₁⟫ = -⟪⁅x, T z₂⁆, z₁⟫ := by
    rw [← lie_skew (T z₂) x, inner_neg_left]
  have h2 := h.2 z₂ z₁ x
  have hl2 := two_mul_ckyLHS h.1 z₂ z₁ x
  simp only [lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₁,
    lie_left_eq_zero_of_mem_center hz₂, lie_right_eq_zero_of_mem_center hz₂,
    inner_zero_left] at hl2
  have hskew1 : ⟪⁅T z₁, x⁆, z₂⟫ = -⟪⁅x, T z₁⁆, z₂⟫ := by
    rw [← lie_skew (T z₁) x, inner_neg_left]
  have hcomm : ⟪z₂, z₁⟫ = ⟪z₁, z₂⟫ := real_inner_comm z₁ z₂
  rw [hξ1, hξ2] at h1 h2
  rw [hcomm] at h2
  constructor <;> linarith

/-- **Equation `\label{lema22simple}`**: for orthogonal `z₁, z₂ ∈ 𝔷`,
`⟪[T z₁, x], z₂⟫ = ⟪[T z₂, x], z₁⟫ = 0`. -/
theorem IsCKYWith.center_eq_lema22simple (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z₁ z₂ : L}
    (hz₁ : z₁ ∈ LieAlgebra.center ℝ L) (hz₂ : z₂ ∈ LieAlgebra.center ℝ L)
    (horth : ⟪z₁, z₂⟫ = 0) (x : L) :
    ⟪⁅T z₁, x⁆, z₂⟫ = 0 ∧ ⟪⁅T z₂, x⁆, z₁⟫ = 0 := by
  obtain ⟨ha, hb⟩ := h.center_eq_lema21_1 hdim hz₁ hz₂ x
  rw [horth, mul_zero, zero_mul] at ha hb
  rw [← lie_skew (T z₁) x, ← lie_skew (T z₂) x, inner_neg_left, inner_neg_left]
  exact ⟨by linarith, by linarith⟩

/-- **Equation `\label{lema21simple}`**: for `z ∈ 𝔷` and `x ∈ L`,
`⟪[T z, x], z⟫ = -2 ‖z‖² ⟪ξ, x⟫`. -/
theorem IsCKYWith.center_eq_lema21simple (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z : L} (hz : z ∈ LieAlgebra.center ℝ L)
    (x : L) :
    ⟪⁅T z, x⁆, z⟫ = -2 * ‖z‖ ^ 2 * ⟪ξ, x⟫ := by
  have ha := (h.center_eq_lema21_1 hdim hz hz x).1
  rw [real_inner_self_eq_norm_sq] at ha
  rw [← lie_skew (T z) x, inner_neg_left]
  linarith

/-- **Lemma 4.3 (ii), equation `\label{xyz1}`**: for `z ∈ 𝔷` and `x, y ∈ 𝔷ᗮ`,
`⟪[x, T y], z⟫ + 2⟪[T z, x], y⟫ + 2⟪[T z, y], x⟫ + ⟪[y, T x], z⟫ = 0`. -/
theorem IsCKYWith.center_eq_xyz1 (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z x y : L}
    (hz : z ∈ LieAlgebra.center ℝ L) (hx : x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ)
    (hy : y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ) :
    ⟪⁅x, T y⁆, z⟫ + 2 * ⟪⁅T z, x⁆, y⟫ + 2 * ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, T x⁆, z⟫ = 0 := by
  have hcky := h.2 x y z
  have hlhs := two_mul_ckyLHS h.1 x y z
  simp only [lie_left_eq_zero_of_mem_center hz, lie_right_eq_zero_of_mem_center hz,
    inner_zero_left] at hlhs
  have hxz : ⟪x, z⟫ = 0 := by rw [real_inner_comm]; exact hx z hz
  have hyz : ⟪y, z⟫ = 0 := by rw [real_inner_comm]; exact hy z hz
  have hξz : ⟪ξ, z⟫ = 0 := h.inner_center_eq_zero hdim hz
  rw [hxz, hyz, hξz] at hcky
  linarith

/-- **Lemma 4.3 (ii), equation `\label{xyz2}`**: for `z ∈ 𝔷` and `x, y ∈ 𝔷ᗮ`,
`-⟪[T z, x], y⟫ - ⟪[T z, y], x⟫ + ⟪[y, x], T z⟫ + 2⟪[T y, x], z⟫ - ⟪[T x, y], z⟫ = 0`. -/
theorem IsCKYWith.center_eq_xyz2 (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {z x y : L}
    (hz : z ∈ LieAlgebra.center ℝ L) (hx : x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ)
    (hy : y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ) :
    -⟪⁅T z, x⁆, y⟫ - ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, x⁆, T z⟫ + 2 * ⟪⁅T y, x⁆, z⟫ -
      ⟪⁅T x, y⁆, z⟫ = 0 := by
  have hcky := h.2 x z y
  have hlhs := two_mul_ckyLHS h.1 x z y
  simp only [lie_left_eq_zero_of_mem_center hz, lie_right_eq_zero_of_mem_center hz,
    inner_zero_left] at hlhs
  have hxz : ⟪x, z⟫ = 0 := by rw [real_inner_comm]; exact hx z hz
  have hzy : ⟪z, y⟫ = 0 := hy z hz
  have hξz : ⟪ξ, z⟫ = 0 := h.inner_center_eq_zero hdim hz
  have hsk : ⟪⁅x, T z⁆, y⟫ = -⟪⁅T z, x⁆, y⟫ := by rw [← lie_skew x (T z), inner_neg_left]
  rw [hxz, hzy, hξz] at hcky
  linarith

/-- **Lemma 4.3 (iii), equation `\label{031}` (general `ξ`)**: for `x, y ⊥ ξ`,
`⟪[ξ, T x], y⟫ - ⟪[T x, y], ξ⟫ + ⟪[y, ξ], T x⟫ + 2⟪[T y, ξ], x⟫ + 2⟪[T y, x], ξ⟫
 = -2⟪x, y⟫⟪ξ, ξ⟫`. -/
theorem IsCKYWith.center_eq_031 {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {x y : L}
    (hx : ⟪x, ξ⟫ = 0) (hy : ⟪y, ξ⟫ = 0) :
    ⟪⁅ξ, T x⁆, y⟫ - ⟪⁅T x, y⁆, ξ⟫ + ⟪⁅y, ξ⁆, T x⟫ + 2 * ⟪⁅T y, ξ⁆, x⟫ +
      2 * ⟪⁅T y, x⁆, ξ⟫ = -2 * ⟪x, y⟫ * ⟪ξ, ξ⟫ := by
  have hcky := h.2 ξ x y
  have hlhs := two_mul_ckyLHS h.1 ξ x y
  simp only [h.apply_eq_zero, lie_zero, zero_lie, inner_zero_left, inner_zero_right] at hlhs
  have hx' : ⟪ξ, x⟫ = 0 := by rw [real_inner_comm]; exact hx
  have hy' : ⟪ξ, y⟫ = 0 := by rw [real_inner_comm]; exact hy
  rw [hx', hy'] at hcky
  linarith

/-- **Lemma 4.3 (iii), equation `\label{031}`** (unit-norm `‖ξ‖ = 1` specialization). -/
theorem IsCKYWith.center_eq_031_unit {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    (hξ : ‖ξ‖ = 1) {x y : L} (hx : ⟪x, ξ⟫ = 0) (hy : ⟪y, ξ⟫ = 0) :
    ⟪⁅ξ, T x⁆, y⟫ - ⟪⁅T x, y⁆, ξ⟫ + ⟪⁅y, ξ⁆, T x⟫ + 2 * ⟪⁅T y, ξ⁆, x⟫ +
      2 * ⟪⁅T y, x⁆, ξ⟫ = -2 * ⟪x, y⟫ := by
  have heq := h.center_eq_031 hx hy
  rw [real_inner_self_eq_norm_sq, hξ, one_pow, mul_one] at heq
  exact heq

/-- **Lemma 4.3 (iii), equation `\label{032}` (general `ξ`)**: for `x, y ⊥ ξ`,
`⟪[x, T y], ξ⟫ - ⟪[T y, ξ], x⟫ + ⟪[ξ, x], T y⟫ + ⟪[y, T x], ξ⟫ - ⟪[T x, ξ], y⟫ + ⟪[ξ, y], T x⟫
 = 4⟪x, y⟫⟪ξ, ξ⟫`. -/
theorem IsCKYWith.center_eq_032 {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {x y : L}
    (hx : ⟪x, ξ⟫ = 0) (hy : ⟪y, ξ⟫ = 0) :
    ⟪⁅x, T y⁆, ξ⟫ - ⟪⁅T y, ξ⁆, x⟫ + ⟪⁅ξ, x⁆, T y⟫ + ⟪⁅y, T x⁆, ξ⟫ - ⟪⁅T x, ξ⁆, y⟫ +
      ⟪⁅ξ, y⁆, T x⟫ = 4 * ⟪x, y⟫ * ⟪ξ, ξ⟫ := by
  have hcky := h.2 x y ξ
  have hlhs := two_mul_ckyLHS h.1 x y ξ
  simp only [h.apply_eq_zero, zero_lie, inner_zero_left] at hlhs
  have hx' : ⟪ξ, x⟫ = 0 := by rw [real_inner_comm]; exact hx
  have hy' : ⟪ξ, y⟫ = 0 := by rw [real_inner_comm]; exact hy
  rw [hx, hy, hx', hy'] at hcky
  linarith

/-- **Lemma 4.3 (iii), equation `\label{032}`** (unit-norm `‖ξ‖ = 1` specialization). -/
theorem IsCKYWith.center_eq_032_unit {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    (hξ : ‖ξ‖ = 1) {x y : L} (hx : ⟪x, ξ⟫ = 0) (hy : ⟪y, ξ⟫ = 0) :
    ⟪⁅x, T y⁆, ξ⟫ - ⟪⁅T y, ξ⁆, x⟫ + ⟪⁅ξ, x⁆, T y⟫ + ⟪⁅y, T x⁆, ξ⟫ - ⟪⁅T x, ξ⁆, y⟫ +
      ⟪⁅ξ, y⁆, T x⟫ = 4 * ⟪x, y⟫ := by
  have heq := h.center_eq_032 hx hy
  rw [real_inner_self_eq_norm_sq, hξ, one_pow, mul_one] at heq
  exact heq

/-- **Lemma 4.3 (iii), equation `\label{xixix}`**: `⟪[ξ, T x], ξ⟫ = 0` for all `x ∈ L`. -/
theorem IsCKYWith.center_eq_xixix {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (x : L) :
    ⟪⁅ξ, T x⁆, ξ⟫ = 0 := by
  have hcky := h.2 ξ x ξ
  have hlhs := two_mul_ckyLHS h.1 ξ x ξ
  simp only [h.apply_eq_zero, lie_self, lie_zero, zero_lie, inner_zero_left,
    inner_zero_right] at hlhs
  have hsk : ⟪⁅T x, ξ⁆, ξ⟫ = -⟪⁅ξ, T x⁆, ξ⟫ := by rw [← lie_skew (T x) ξ, inner_neg_left]
  have hcomm : ⟪x, ξ⟫ = ⟪ξ, x⟫ := real_inner_comm ξ x
  rw [hcomm] at hcky
  linarith

/-- **Lemma 4.3 (iv), equation `\label{ky_equation}`**: for `x, y, z ⊥ ξ`,
`⟪(∇_x T) y, z⟫ + ⟪(∇_y T) x, z⟫ = 0`. -/
theorem IsCKYWith.center_eq_ky {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) {x y z : L}
    (hx : ⟪x, ξ⟫ = 0) (hy : ⟪y, ξ⟫ = 0) (hz : ⟪z, ξ⟫ = 0) :
    ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ = 0 := by
  have hcky := h.2 x y z
  have hx' : ⟪ξ, x⟫ = 0 := by rw [real_inner_comm]; exact hx
  have hy' : ⟪ξ, y⟫ = 0 := by rw [real_inner_comm]; exact hy
  have hz' : ⟪ξ, z⟫ = 0 := by rw [real_inner_comm]; exact hz
  rw [hx', hy', hz'] at hcky
  linarith

private theorem ckyTriple_add_left {T : L →ₗ[ℝ] L} {ξ : L} {u₁ u₂ v w : L}
    (h1 : ⟪covariantDerivEnd u₁ T v, w⟫ + ⟪covariantDerivEnd v T u₁, w⟫ =
      2 * ⟪u₁, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u₁⟫ - ⟪u₁, w⟫ * ⟪ξ, v⟫)
    (h2 : ⟪covariantDerivEnd u₂ T v, w⟫ + ⟪covariantDerivEnd v T u₂, w⟫ =
      2 * ⟪u₂, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u₂⟫ - ⟪u₂, w⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd (u₁ + u₂) T v, w⟫ + ⟪covariantDerivEnd v T (u₁ + u₂), w⟫ =
      2 * ⟪u₁ + u₂, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u₁ + u₂⟫ - ⟪u₁ + u₂, w⟫ * ⟪ξ, v⟫ := by
  have ha : covariantDerivEnd (u₁ + u₂) T v =
      covariantDerivEnd u₁ T v + covariantDerivEnd u₂ T v := by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_add_left, map_add]; abel
  rw [ha, map_add, inner_add_left, inner_add_left, inner_add_left, inner_add_right, inner_add_left]
  linarith

private theorem ckyTriple_add_mid {T : L →ₗ[ℝ] L} {ξ : L} {u v₁ v₂ w : L}
    (h1 : ⟪covariantDerivEnd u T v₁, w⟫ + ⟪covariantDerivEnd v₁ T u, w⟫ =
      2 * ⟪u, v₁⟫ * ⟪ξ, w⟫ - ⟪v₁, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v₁⟫)
    (h2 : ⟪covariantDerivEnd u T v₂, w⟫ + ⟪covariantDerivEnd v₂ T u, w⟫ =
      2 * ⟪u, v₂⟫ * ⟪ξ, w⟫ - ⟪v₂, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v₂⟫) :
    ⟪covariantDerivEnd u T (v₁ + v₂), w⟫ + ⟪covariantDerivEnd (v₁ + v₂) T u, w⟫ =
      2 * ⟪u, v₁ + v₂⟫ * ⟪ξ, w⟫ - ⟪v₁ + v₂, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v₁ + v₂⟫ := by
  have ha : covariantDerivEnd (v₁ + v₂) T u =
      covariantDerivEnd v₁ T u + covariantDerivEnd v₂ T u := by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_add_left, map_add]; abel
  rw [map_add, ha, inner_add_left, inner_add_left, inner_add_right, inner_add_left, inner_add_right]
  linarith

private theorem ckyTriple_add_right {T : L →ₗ[ℝ] L} {ξ : L} {u v w₁ w₂ : L}
    (h1 : ⟪covariantDerivEnd u T v, w₁⟫ + ⟪covariantDerivEnd v T u, w₁⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w₁⟫ - ⟪v, w₁⟫ * ⟪ξ, u⟫ - ⟪u, w₁⟫ * ⟪ξ, v⟫)
    (h2 : ⟪covariantDerivEnd u T v, w₂⟫ + ⟪covariantDerivEnd v T u, w₂⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w₂⟫ - ⟪v, w₂⟫ * ⟪ξ, u⟫ - ⟪u, w₂⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd u T v, w₁ + w₂⟫ + ⟪covariantDerivEnd v T u, w₁ + w₂⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w₁ + w₂⟫ - ⟪v, w₁ + w₂⟫ * ⟪ξ, u⟫ - ⟪u, w₁ + w₂⟫ * ⟪ξ, v⟫ := by
  simp only [inner_add_right]; linarith

private theorem ckyTriple_smul_left {T : L →ₗ[ℝ] L} {ξ : L} (c : ℝ) {u v w : L}
    (h : ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd (c • u) T v, w⟫ + ⟪covariantDerivEnd v T (c • u), w⟫ =
      2 * ⟪c • u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, c • u⟫ - ⟪c • u, w⟫ * ⟪ξ, v⟫ := by
  have hs : covariantDerivEnd (c • u) T v = c • covariantDerivEnd u T v := by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_smul_left, map_smul, smul_sub]
  rw [hs, map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left]
  linear_combination c * h

private theorem ckyTriple_smul_mid {T : L →ₗ[ℝ] L} {ξ : L} (c : ℝ) {u v w : L}
    (h : ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd u T (c • v), w⟫ + ⟪covariantDerivEnd (c • v) T u, w⟫ =
      2 * ⟪u, c • v⟫ * ⟪ξ, w⟫ - ⟪c • v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, c • v⟫ := by
  have hs : covariantDerivEnd (c • v) T u = c • covariantDerivEnd v T u := by
    simp only [covariantDerivEnd_apply, LieAlgebra.metricLeviCivita_smul_left, map_smul, smul_sub]
  rw [map_smul, hs, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination c * h

private theorem ckyTriple_smul_right {T : L →ₗ[ℝ] L} {ξ : L} (c : ℝ) {u v w : L}
    (h : ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd u T v, c • w⟫ + ⟪covariantDerivEnd v T u, c • w⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, c • w⟫ - ⟪v, c • w⟫ * ⟪ξ, u⟫ - ⟪u, c • w⟫ * ⟪ξ, v⟫ := by
  simp only [real_inner_smul_right]; linear_combination c * h

private theorem ckyTriple_symm {T : L →ₗ[ℝ] L} {ξ : L} {u v w : L}
    (h : ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
      2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫) :
    ⟪covariantDerivEnd v T u, w⟫ + ⟪covariantDerivEnd u T v, w⟫ =
      2 * ⟪v, u⟫ * ⟪ξ, w⟫ - ⟪u, w⟫ * ⟪ξ, v⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ := by
  rw [real_inner_comm u v]; linarith

/-- **Proposition 4.4**: converse characterization of `IsCKYWith T ξ` from the
seven decomposed equations of Lemma 4.3 (`\eqref{lema21-1}`–`\eqref{ky_equation}`). -/
theorem isCKYWith_of_center_equations {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsSkewSymmetric T)
    (hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ) (hTξ : T ξ = 0)
    (h21 : ∀ z₁ ∈ LieAlgebra.center ℝ L, ∀ z₂ ∈ LieAlgebra.center ℝ L,
      ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪⁅x, T z₁⁆, z₂⟫ = 2 * ⟪z₁, z₂⟫ * ⟪ξ, x⟫)
    (hxyz1 : ∀ z ∈ LieAlgebra.center ℝ L, ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪⁅x, T y⁆, z⟫ + 2 * ⟪⁅T z, x⁆, y⟫ + 2 * ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, T x⁆, z⟫ = 0)
    (hxyz2 : ∀ z ∈ LieAlgebra.center ℝ L, ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        -⟪⁅T z, x⁆, y⟫ - ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, x⁆, T z⟫ + 2 * ⟪⁅T y, x⁆, z⟫ -
          ⟪⁅T x, y⁆, z⟫ = 0)
    (h031 : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 →
        ⟪⁅ξ, T x⁆, y⟫ - ⟪⁅T x, y⁆, ξ⟫ + ⟪⁅y, ξ⁆, T x⟫ + 2 * ⟪⁅T y, ξ⁆, x⟫ +
          2 * ⟪⁅T y, x⁆, ξ⟫ = -2 * ⟪x, y⟫ * ⟪ξ, ξ⟫)
    (h032 : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 →
        ⟪⁅x, T y⁆, ξ⟫ - ⟪⁅T y, ξ⁆, x⟫ + ⟪⁅ξ, x⁆, T y⟫ + ⟪⁅y, T x⁆, ξ⟫ - ⟪⁅T x, ξ⁆, y⟫ +
          ⟪⁅ξ, y⁆, T x⟫ = 4 * ⟪x, y⟫ * ⟪ξ, ξ⟫)
    (hxixix : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪⁅ξ, T x⁆, ξ⟫ = 0)
    (hky : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ∀ z ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 → ⟪z, ξ⟫ = 0 →
          ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ = 0) :
    IsCKYWith T ξ := by
  let Z := (LieAlgebra.center ℝ L).toSubmodule
  have hξ_mem : ∀ z ∈ LieAlgebra.center ℝ L, ⟪ξ, z⟫ = 0 := fun z hz ↦ by
    rw [real_inner_comm]; exact hξz z hz
  -- Helper: check CKY triple on `Zᗮ × Zᗮ × Zᗮ` by splitting along `(Zᗮ ∩ ξᗮ) ⊕ ℝξ`
  have hPPP : ∀ u ∈ Zᗮ, ∀ v ∈ Zᗮ, ∀ w ∈ Zᗮ,
      ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
        2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫ := by
    -- Base cases on `{W, ξ}`
    have hξξξ : ⟪covariantDerivEnd ξ T ξ, ξ⟫ + ⟪covariantDerivEnd ξ T ξ, ξ⟫ =
        2 * ⟪ξ, ξ⟫ * ⟪ξ, ξ⟫ - ⟪ξ, ξ⟫ * ⟪ξ, ξ⟫ - ⟪ξ, ξ⟫ * ⟪ξ, ξ⟫ := by
      have h0 := (isSkewSymmetric_covariantDerivEnd ξ hT).inner_self ξ
      linarith
    have hξξW : ∀ w ∈ Zᗮ, ⟪w, ξ⟫ = 0 →
        ⟪covariantDerivEnd ξ T ξ, w⟫ + ⟪covariantDerivEnd ξ T ξ, w⟫ =
          2 * ⟪ξ, ξ⟫ * ⟪ξ, w⟫ - ⟪ξ, w⟫ * ⟪ξ, ξ⟫ - ⟪ξ, w⟫ * ⟪ξ, ξ⟫ := by
      intro w hw hw0
      have hlhs := two_mul_ckyLHS hT ξ ξ w
      simp only [hTξ, lie_zero, zero_lie, inner_zero_left, inner_zero_right] at hlhs
      have hsk : ⟪⁅T w, ξ⁆, ξ⟫ = -⟪⁅ξ, T w⁆, ξ⟫ := by rw [← lie_skew (T w) ξ, inner_neg_left]
      have hx0 := hxixix w hw hw0
      have hw' : ⟪ξ, w⟫ = 0 := by rw [real_inner_comm]; exact hw0
      rw [hw']; linarith
    have hξWξ : ∀ v ∈ Zᗮ, ⟪v, ξ⟫ = 0 →
        ⟪covariantDerivEnd ξ T v, ξ⟫ + ⟪covariantDerivEnd v T ξ, ξ⟫ =
          2 * ⟪ξ, v⟫ * ⟪ξ, ξ⟫ - ⟪v, ξ⟫ * ⟪ξ, ξ⟫ - ⟪ξ, ξ⟫ * ⟪ξ, v⟫ := by
      intro v hv hv0
      have hlhs := two_mul_ckyLHS hT ξ v ξ
      simp only [hTξ, lie_self, lie_zero, zero_lie, inner_zero_left, inner_zero_right] at hlhs
      have hsk : ⟪⁅T v, ξ⁆, ξ⟫ = -⟪⁅ξ, T v⁆, ξ⟫ := by rw [← lie_skew (T v) ξ, inner_neg_left]
      have hx0 := hxixix v hv hv0
      have hv' : ⟪ξ, v⟫ = 0 := by rw [real_inner_comm]; exact hv0
      rw [hv0, hv']; linarith
    have hξWW : ∀ v ∈ Zᗮ, ⟪v, ξ⟫ = 0 → ∀ w ∈ Zᗮ, ⟪w, ξ⟫ = 0 →
        ⟪covariantDerivEnd ξ T v, w⟫ + ⟪covariantDerivEnd v T ξ, w⟫ =
          2 * ⟪ξ, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, ξ⟫ - ⟪ξ, w⟫ * ⟪ξ, v⟫ := by
      intro v hv hv0 w hw hw0
      have hlhs := two_mul_ckyLHS hT ξ v w
      simp only [hTξ, lie_zero, zero_lie, inner_zero_left, inner_zero_right] at hlhs
      have heq := h031 v hv w hw hv0 hw0
      have hv' : ⟪ξ, v⟫ = 0 := by rw [real_inner_comm]; exact hv0
      have hw' : ⟪ξ, w⟫ = 0 := by rw [real_inner_comm]; exact hw0
      rw [hv', hw']; linarith
    have hWWξ : ∀ u ∈ Zᗮ, ⟪u, ξ⟫ = 0 → ∀ v ∈ Zᗮ, ⟪v, ξ⟫ = 0 →
        ⟪covariantDerivEnd u T v, ξ⟫ + ⟪covariantDerivEnd v T u, ξ⟫ =
          2 * ⟪u, v⟫ * ⟪ξ, ξ⟫ - ⟪v, ξ⟫ * ⟪ξ, u⟫ - ⟪u, ξ⟫ * ⟪ξ, v⟫ := by
      intro u hu hu0 v hv hv0
      have hlhs := two_mul_ckyLHS hT u v ξ
      simp only [hTξ, zero_lie, inner_zero_left] at hlhs
      have heq := h032 u hu v hv hu0 hv0
      have hu' : ⟪ξ, u⟫ = 0 := by rw [real_inner_comm]; exact hu0
      have hv' : ⟪ξ, v⟫ = 0 := by rw [real_inner_comm]; exact hv0
      rw [hu0, hv0, hu', hv']; linarith
    have hWWW : ∀ u ∈ Zᗮ, ⟪u, ξ⟫ = 0 → ∀ v ∈ Zᗮ, ⟪v, ξ⟫ = 0 → ∀ w ∈ Zᗮ, ⟪w, ξ⟫ = 0 →
        ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
          2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫ := by
      intro u hu hu0 v hv hv0 w hw hw0
      have hu' : ⟪ξ, u⟫ = 0 := by rw [real_inner_comm]; exact hu0
      have hv' : ⟪ξ, v⟫ = 0 := by rw [real_inner_comm]; exact hv0
      have hw' : ⟪ξ, w⟫ = 0 := by rw [real_inner_comm]; exact hw0
      rw [hu', hv', hw', hky u hu v hv w hw hu0 hv0 hw0]; ring
    have hsplit : ∀ x ∈ Zᗮ, ∃ (x₀ : L) (c : ℝ), x₀ ∈ Zᗮ ∧ ⟪x₀, ξ⟫ = 0 ∧ x = x₀ + c • ξ := by
      intro x hx
      by_cases hξ0 : ξ = 0
      · exact ⟨x, 0, hx, by simp [hξ0], by simp [hξ0]⟩
      · refine ⟨x - (⟪x, ξ⟫ / ⟪ξ, ξ⟫) • ξ, ⟪x, ξ⟫ / ⟪ξ, ξ⟫,
          Zᗮ.sub_mem hx (Zᗮ.smul_mem _ hξz), ?_, by abel⟩
        have hne : ⟪ξ, ξ⟫ ≠ 0 := inner_self_ne_zero.mpr hξ0
        rw [inner_sub_left, real_inner_smul_left]
        field_simp [hne]; ring
    have hPPw : ∀ u ∈ Zᗮ, ∀ v ∈ Zᗮ, ∀ w ∈ Zᗮ, ⟪w, ξ⟫ = 0 →
        ⟪covariantDerivEnd u T v, w⟫ + ⟪covariantDerivEnd v T u, w⟫ =
          2 * ⟪u, v⟫ * ⟪ξ, w⟫ - ⟪v, w⟫ * ⟪ξ, u⟫ - ⟪u, w⟫ * ⟪ξ, v⟫ := by
      intro u hu v hv w hw hw0
      obtain ⟨u₀, a, hu₀, hu₀0, rfl⟩ := hsplit u hu
      obtain ⟨v₀, b, hv₀, hv₀0, rfl⟩ := hsplit v hv
      exact ckyTriple_add_left
        (ckyTriple_add_mid (hWWW u₀ hu₀ hu₀0 v₀ hv₀ hv₀0 w hw hw0)
          (ckyTriple_smul_mid b (ckyTriple_symm (hξWW u₀ hu₀ hu₀0 w hw hw0))))
        (ckyTriple_smul_left a (ckyTriple_add_mid (hξWW v₀ hv₀ hv₀0 w hw hw0)
          (ckyTriple_smul_mid b (hξξW w hw hw0))))
    have hPPξ : ∀ u ∈ Zᗮ, ∀ v ∈ Zᗮ,
        ⟪covariantDerivEnd u T v, ξ⟫ + ⟪covariantDerivEnd v T u, ξ⟫ =
          2 * ⟪u, v⟫ * ⟪ξ, ξ⟫ - ⟪v, ξ⟫ * ⟪ξ, u⟫ - ⟪u, ξ⟫ * ⟪ξ, v⟫ := by
      intro u hu v hv
      obtain ⟨u₀, a, hu₀, hu₀0, rfl⟩ := hsplit u hu
      obtain ⟨v₀, b, hv₀, hv₀0, rfl⟩ := hsplit v hv
      exact ckyTriple_add_left
        (ckyTriple_add_mid (hWWξ u₀ hu₀ hu₀0 v₀ hv₀ hv₀0)
          (ckyTriple_smul_mid b (ckyTriple_symm (hξWξ u₀ hu₀ hu₀0))))
        (ckyTriple_smul_left a (ckyTriple_add_mid (hξWξ v₀ hv₀ hv₀0)
          (ckyTriple_smul_mid b hξξξ)))
    intro u hu v hv w hw
    obtain ⟨w₀, c, hw₀, hw₀0, rfl⟩ := hsplit w hw
    exact ckyTriple_add_right (hPPw u hu v hv w₀ hw₀ hw₀0) (ckyTriple_smul_right c (hPPξ u hu v hv))
  -- Now check the remaining `(Z, Zᗮ)` blocks
  have hZZZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ∀ z₃ ∈ Z,
      ⟪covariantDerivEnd z₁ T z₂, z₃⟫ + ⟪covariantDerivEnd z₂ T z₁, z₃⟫ =
        2 * ⟪z₁, z₂⟫ * ⟪ξ, z₃⟫ - ⟪z₂, z₃⟫ * ⟪ξ, z₁⟫ - ⟪z₁, z₃⟫ * ⟪ξ, z₂⟫ := by
    intro z₁ hz₁ z₂ hz₂ z₃ hz₃
    have hlhs := two_mul_ckyLHS hT z₁ z₂ z₃
    simp only [lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₁,
      lie_left_eq_zero_of_mem_center hz₂, lie_right_eq_zero_of_mem_center hz₂,
      lie_right_eq_zero_of_mem_center hz₃, inner_zero_left] at hlhs
    rw [hξ_mem z₁ hz₁, hξ_mem z₂ hz₂, hξ_mem z₃ hz₃]; linarith
  have hZZP : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ∀ x ∈ Zᗮ,
      ⟪covariantDerivEnd z₁ T z₂, x⟫ + ⟪covariantDerivEnd z₂ T z₁, x⟫ =
        2 * ⟪z₁, z₂⟫ * ⟪ξ, x⟫ - ⟪z₂, x⟫ * ⟪ξ, z₁⟫ - ⟪z₁, x⟫ * ⟪ξ, z₂⟫ := by
    intro z₁ hz₁ z₂ hz₂ x hx
    have hlhs := two_mul_ckyLHS hT z₁ z₂ x
    simp only [lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₁,
      lie_left_eq_zero_of_mem_center hz₂, lie_right_eq_zero_of_mem_center hz₂,
      inner_zero_left] at hlhs
    have hsk1 : ⟪⁅T z₂, x⁆, z₁⟫ = -⟪⁅x, T z₂⁆, z₁⟫ := by
      rw [← lie_skew (T z₂) x, inner_neg_left]
    have hsk2 : ⟪⁅T z₁, x⁆, z₂⟫ = -⟪⁅x, T z₁⁆, z₂⟫ := by
      rw [← lie_skew (T z₁) x, inner_neg_left]
    have he1 := h21 z₁ hz₁ z₂ hz₂ x hx
    have he2 := h21 z₂ hz₂ z₁ hz₁ x hx
    have hcomm : ⟪z₂, z₁⟫ = ⟪z₁, z₂⟫ := real_inner_comm z₁ z₂
    rw [hcomm] at he2
    rw [hξ_mem z₁ hz₁, hξ_mem z₂ hz₂]; linarith
  have hPZZ : ∀ x ∈ Zᗮ, ∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
      ⟪covariantDerivEnd x T z₁, z₂⟫ + ⟪covariantDerivEnd z₁ T x, z₂⟫ =
        2 * ⟪x, z₁⟫ * ⟪ξ, z₂⟫ - ⟪z₁, z₂⟫ * ⟪ξ, x⟫ - ⟪x, z₂⟫ * ⟪ξ, z₁⟫ := by
    intro x hx z₁ hz₁ z₂ hz₂
    have hlhs := two_mul_ckyLHS hT x z₁ z₂
    simp only [lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₁,
      lie_left_eq_zero_of_mem_center hz₂, lie_right_eq_zero_of_mem_center hz₂,
      inner_zero_left] at hlhs
    have hsk2 : ⟪⁅T z₂, x⁆, z₁⟫ = -⟪⁅x, T z₂⁆, z₁⟫ := by
      rw [← lie_skew (T z₂) x, inner_neg_left]
    have he1 := h21 z₁ hz₁ z₂ hz₂ x hx
    have he2 := h21 z₂ hz₂ z₁ hz₁ x hx
    have hcomm : ⟪z₂, z₁⟫ = ⟪z₁, z₂⟫ := real_inner_comm z₁ z₂
    rw [hcomm] at he2
    rw [hξ_mem z₁ hz₁, hξ_mem z₂ hz₂]; linarith
  have hPPZ : ∀ x ∈ Zᗮ, ∀ y ∈ Zᗮ, ∀ z ∈ Z,
      ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ =
        2 * ⟪x, y⟫ * ⟪ξ, z⟫ - ⟪y, z⟫ * ⟪ξ, x⟫ - ⟪x, z⟫ * ⟪ξ, y⟫ := by
    intro x hx y hy z hz
    have hlhs := two_mul_ckyLHS hT x y z
    simp only [lie_left_eq_zero_of_mem_center hz, lie_right_eq_zero_of_mem_center hz,
      inner_zero_left] at hlhs
    have hxz : ⟪x, z⟫ = 0 := by rw [real_inner_comm]; exact hx z hz
    have hyz : ⟪y, z⟫ = 0 := by rw [real_inner_comm]; exact hy z hz
    have h1 := hxyz1 z hz x hx y hy
    rw [hxz, hyz, hξ_mem z hz]; linarith
  have hPZP : ∀ x ∈ Zᗮ, ∀ z ∈ Z, ∀ y ∈ Zᗮ,
      ⟪covariantDerivEnd x T z, y⟫ + ⟪covariantDerivEnd z T x, y⟫ =
        2 * ⟪x, z⟫ * ⟪ξ, y⟫ - ⟪z, y⟫ * ⟪ξ, x⟫ - ⟪x, y⟫ * ⟪ξ, z⟫ := by
    intro x hx z hz y hy
    have hlhs := two_mul_ckyLHS hT x z y
    simp only [lie_left_eq_zero_of_mem_center hz, lie_right_eq_zero_of_mem_center hz,
      inner_zero_left] at hlhs
    have hsk : ⟪⁅x, T z⁆, y⟫ = -⟪⁅T z, x⁆, y⟫ := by rw [← lie_skew x (T z), inner_neg_left]
    have hxz : ⟪x, z⟫ = 0 := by rw [real_inner_comm]; exact hx z hz
    have hzy : ⟪z, y⟫ = 0 := hy z hz
    have h2 := hxyz2 z hz x hx y hy
    rw [hxz, hzy, hξ_mem z hz]; linarith
  -- Decompose arbitrary `u, v, w ∈ L = Z ⊕ Zᗮ`
  have hdecomp : ∀ x : L, ∃ z ∈ Z, ∃ p ∈ Zᗮ, x = z + p := fun x ↦ by
    have hmem : x ∈ Z ⊔ Zᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨z, hz, p, hp, hxp⟩ := Submodule.mem_sup.mp hmem
    exact ⟨z, hz, p, hp, hxp.symm⟩
  refine ⟨hT, fun u v w ↦ ?_⟩
  obtain ⟨uZ, huZ, uP, huP, rfl⟩ := hdecomp u
  obtain ⟨vZ, hvZ, vP, hvP, rfl⟩ := hdecomp v
  obtain ⟨wZ, hwZ, wP, hwP, rfl⟩ := hdecomp w
  exact ckyTriple_add_right
    (ckyTriple_add_left
      (ckyTriple_add_mid (hZZZ uZ huZ vZ hvZ wZ hwZ)
        (ckyTriple_symm (hPZZ vP hvP uZ huZ wZ hwZ)))
      (ckyTriple_add_mid (hPZZ uP huP vZ hvZ wZ hwZ) (hPPZ uP huP vP hvP wZ hwZ)))
    (ckyTriple_add_left
      (ckyTriple_add_mid (hZZP uZ huZ vZ hvZ wP hwP)
        (ckyTriple_symm (hPZP vP hvP uZ huZ wP hwP)))
      (ckyTriple_add_mid (hPZP uP huP vZ hvZ wP hwP) (hPPP uP huP vP hvP wP hwP)))

/-- **Proposition 4.4**, unit-norm (`‖ξ‖ = 1`) specialization directly matching
the printed right-hand sides `-2 ⟪x, y⟫` and `4 ⟪x, y⟫` of `\eqref{031}` and `\eqref{032}`. -/
theorem isStrictCKY_of_center_equations_unit {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsSkewSymmetric T)
    (hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ) (hξ : ‖ξ‖ = 1) (hTξ : T ξ = 0)
    (h21 : ∀ z₁ ∈ LieAlgebra.center ℝ L, ∀ z₂ ∈ LieAlgebra.center ℝ L,
      ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪⁅x, T z₁⁆, z₂⟫ = 2 * ⟪z₁, z₂⟫ * ⟪ξ, x⟫)
    (hxyz1 : ∀ z ∈ LieAlgebra.center ℝ L, ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪⁅x, T y⁆, z⟫ + 2 * ⟪⁅T z, x⁆, y⟫ + 2 * ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, T x⁆, z⟫ = 0)
    (hxyz2 : ∀ z ∈ LieAlgebra.center ℝ L, ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        -⟪⁅T z, x⁆, y⟫ - ⟪⁅T z, y⁆, x⟫ + ⟪⁅y, x⁆, T z⟫ + 2 * ⟪⁅T y, x⁆, z⟫ -
          ⟪⁅T x, y⁆, z⟫ = 0)
    (h031 : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 →
        ⟪⁅ξ, T x⁆, y⟫ - ⟪⁅T x, y⁆, ξ⟫ + ⟪⁅y, ξ⁆, T x⟫ + 2 * ⟪⁅T y, ξ⁆, x⟫ +
          2 * ⟪⁅T y, x⁆, ξ⟫ = -2 * ⟪x, y⟫)
    (h032 : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 →
        ⟪⁅x, T y⁆, ξ⟫ - ⟪⁅T y, ξ⁆, x⟫ + ⟪⁅ξ, x⁆, T y⟫ + ⟪⁅y, T x⁆, ξ⟫ - ⟪⁅T x, ξ⁆, y⟫ +
          ⟪⁅ξ, y⁆, T x⟫ = 4 * ⟪x, y⟫)
    (hxixix : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ⟪x, ξ⟫ = 0 → ⟪⁅ξ, T x⁆, ξ⟫ = 0)
    (hky : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
      ∀ y ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, ∀ z ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ,
        ⟪x, ξ⟫ = 0 → ⟪y, ξ⟫ = 0 → ⟪z, ξ⟫ = 0 →
          ⟪covariantDerivEnd x T y, z⟫ + ⟪covariantDerivEnd y T x, z⟫ = 0) :
    IsCKYWith T ξ ∧ IsStrictCKY T := by
  have hξ1 : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  have hcky : IsCKYWith T ξ := isCKYWith_of_center_equations hT hξz hTξ h21 hxyz1 hxyz2
    (fun x hx y hy hx0 hy0 ↦ by rw [hξ1, mul_one]; exact h031 x hx y hy hx0 hy0)
    (fun x hx y hy hx0 hy0 ↦ by rw [hξ1, mul_one]; exact h032 x hx y hy hx0 hy0)
    hxixix hky
  exact ⟨hcky, ⟨ξ, fun h0 ↦ by simp [h0] at hξ, hcky⟩⟩

end HigherCenterGeneral

/-! ### 2. Section 5.1: Non-Existence when $\dim\mathfrak{g} = 5$ and $\dim\mathfrak{z} = 3$ -/

section CenterDimThree

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Lemma 5.1**: a `5`-dimensional metric Lie algebra with `3`-dimensional
center does not admit any strict CKY tensor. -/
theorem not_exists_isStrictCKY_of_finrank_center_eq_three (h5 : Module.finrank ℝ L = 5)
    (h3 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 3) :
    ¬∃ T : L →ₗ[ℝ] L, IsStrictCKY T := by
  rintro ⟨T₀, hstrict⟩
  obtain ⟨c₀, ξ, _, hξ1, hcky⟩ := hstrict.unitRescale
  let T := c₀ • T₀
  have hdim2 : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) := by omega
  have hξz : ξ ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ := hcky.mem_center_orthogonal hdim2
  have hξne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1
  let Z := (LieAlgebra.center ℝ L).toSubmodule
  have hZ : Module.finrank ℝ Z = 3 := h3
  have hdisj : Z ⊓ (ℝ ∙ ξ) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvZ, hvξ⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvξ
    have h0 : ⟪t • ξ, ξ⟫ = 0 := hξz (t • ξ) hvZ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hξ1, one_pow, mul_one] at h0
    simp [h0]
  have hsup_dim : Module.finrank ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L) = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Z (ℝ ∙ ξ)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hξne] at h
    omega
  have horth_dim : Module.finrank ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)
    omega
  let bz := stdOrthonormalBasis ℝ Z
  let z₁ : L := (bz ⟨0, by omega⟩ : L)
  let z₂ : L := (bz ⟨1, by omega⟩ : L)
  have hz₁ : z₁ ∈ LieAlgebra.center ℝ L := (bz ⟨0, by omega⟩).2
  have hz₂ : z₂ ∈ LieAlgebra.center ℝ L := (bz ⟨1, by omega⟩).2
  have hz₁_norm : ‖z₁‖ = 1 := bz.orthonormal.1 _
  have hz₂_norm : ‖z₂‖ = 1 := bz.orthonormal.1 _
  have hz₁₂ : ⟪z₁, z₂⟫ = 0 := bz.orthonormal.2 (Fin.ne_of_val_ne (by simp))
  let bw := stdOrthonormalBasis ℝ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ
  let x : L := (bw ⟨0, by omega⟩ : L)
  have hx_mem : x ∈ (Z ⊔ ℝ ∙ ξ : Submodule ℝ L)ᗮ := (bw ⟨0, by omega⟩).2
  have hx_norm : ‖x‖ = 1 := bw.orthonormal.1 _
  have hxξ : ⟪x, ξ⟫ = 0 := by
    rw [real_inner_comm]
    exact hx_mem ξ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ξ))
  have hZ_eq : (ℝ ∙ ξ ⊔ ℝ ∙ x : Submodule ℝ L)ᗮ = Z := by
    have hle : Z ≤ (ℝ ∙ ξ ⊔ ℝ ∙ x : Submodule ℝ L)ᗮ := by
      intro z hz u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm z ξ, hξz z hz, real_inner_comm z x,
        hx_mem z (Submodule.mem_sup_left hz)]
      ring
    have hdisj2 : (ℝ ∙ ξ : Submodule ℝ L) ⊓ (ℝ ∙ x) = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      have h0 : ⟪t • x, ξ⟫ = 0 := by rw [real_inner_smul_left, hxξ, mul_zero]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hv1
      rw [← hs, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ1, one_pow, mul_one] at h0
      rw [← hs, h0, zero_smul]; exact Submodule.zero_mem _
    have hxne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have hspan2 : Module.finrank ℝ (ℝ ∙ ξ ⊔ ℝ ∙ x : Submodule ℝ L) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ ξ) (ℝ ∙ x)
      rw [hdisj2, finrank_bot, add_zero, finrank_span_singleton hξne,
        finrank_span_singleton hxne] at h
      exact h
    have hcod : Module.finrank ℝ (ℝ ∙ ξ ⊔ ℝ ∙ x : Submodule ℝ L)ᗮ = 3 := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ ⊔ ℝ ∙ x : Submodule ℝ L)
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hT_lie : ∀ z ∈ LieAlgebra.center ℝ L, ⁅T z, ξ⁆ = ⟪T z, x⟫ • ⁅x, ξ⁆ := by
    intro z _
    have hmem : T z - ⟪T z, x⟫ • x ∈ Z := by
      rw [← hZ_eq]
      intro u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hTzξ : ⟪T z, ξ⟫ = 0 := by
        rw [hcky.1, hcky.apply_eq_zero, inner_zero_right, neg_zero]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (T z) ξ, hTzξ, real_inner_comm x ξ, hxξ,
        real_inner_comm (T z) x, real_inner_self_eq_norm_sq, hx_norm]
      ring
    have h0 := lie_left_eq_zero_of_mem_center hmem ξ
    rw [sub_lie, smul_lie, sub_eq_zero] at h0
    exact h0
  have h1 := hcky.center_eq_lema21simple hdim2 hz₁ ξ
  have h2 := hcky.center_eq_lema21simple hdim2 hz₂ ξ
  have h12 := (hcky.center_eq_lema22simple hdim2 hz₁ hz₂ hz₁₂ ξ).1
  rw [hT_lie z₁ hz₁, real_inner_smul_left, hz₁_norm, real_inner_self_eq_norm_sq, hξ1] at h1
  rw [hT_lie z₂ hz₂, real_inner_smul_left, hz₂_norm, real_inner_self_eq_norm_sq, hξ1] at h2
  rw [hT_lie z₁ hz₁, real_inner_smul_left] at h12
  have hc1 : ⟪T z₁, x⟫ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; norm_num at h1
  have ha4 : ⟪⁅x, ξ⁆, z₂⟫ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; norm_num at h2
  exact (mul_eq_zero.mp h12).elim hc1 ha4

end CenterDimThree

end Papers.arxiv_2012_11054
