module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.VectorRbfQr

/-!
# Vector RBF-QR Collocation System, Interpolant, and $\mathcal{O}(\varepsilon^2)$ Flat Limit

Formalizes Section 3 and Section 4 of Kathryn P. Drake and Grady B. Wright, *A stable algorithm
for divergence-free radial basis functions in the flat limit* (`arXiv:2001.04557v2`):

1. **Uniform $\mathcal{O}(\varepsilon^2)$ entrywise stability of `rbfQrCollocMatrix`**: Explicit
   kernel-coefficient factorization `(B₁⁻¹ B₂)_c = diag(d₁)⁻¹ (V₁⁻¹ V₂) diag(d₂)`, uniform
   $\mathcal{O}(\varepsilon^2)$ basis and collocation matrix perturbation bounds, and neighborhood
   invertibility of `rbfQrCollocMatrix` around $\varepsilon = 0$ for any unisolvent node set and
   any family of kernel expansion coefficients continuous at $\varepsilon = 0$ with
   $c_{0,\mu} \ne 0$.
2. **Vector RBF-QR interpolant and exact geometric properties**: Defines `vectorRbfQrCoeffs`,
   `vectorRbfQrInterpolant`, and `vectorRbfQrStreamFunction`, proving global $C^\infty$ smoothness,
   tangency everywhere in $\mathbb{R}^3$, exact pointwise surface divergence-freeness on
   $\mathbb{S}^2$, exact tangential nodal interpolation whenever `rbfQrCollocMatrix` is invertible,
   and exact identity with `SphericalHarmonic.vshInterpolant` at $\varepsilon = 0$.
3. **$\mathcal{O}(\varepsilon^2)$ flat-limit convergence on $\mathbb{S}^2$**: Proves uniform
   $\mathcal{O}(\varepsilon^2)$ convergence of `vectorRbfQrInterpolant` to `vshInterpolant`
   (`‖vectorRbfQrInterpolant - vshInterpolant‖ ≤ C * B * ε^2`) and `Tendsto` at `ε = 0`, uniform
   $\mathcal{O}(\varepsilon^2)$ convergence of `vectorRbfQrStreamFunction` modulo an additive
   constant on $\mathbb{S}^2$, and explicit specializations to all four Table 1 radial kernels (MQ,
   IMQ, IQ, GA).

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Sections 3 & 4: `rbfQrCollocMatrix` neighborhood invertibility, `vectorRbfQrInterpolant`,
  `vectorRbfQrInterpolant_zero_eq_vshInterpolant`, `exists_delta_vectorRbfQr_flat_limit`,
  `exists_const_vectorRbfQrStreamFunction_flat_limit`, and Table 1 kernel specializations.

## Formalization notes

None.
-/

public section

open Filter Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Pure-Nodal Factorization and Uniform $\mathcal{O}(\varepsilon^2)$ Stability -/

/-- Interleaved `2n`-vector of meridional and zonal components of nodal data `u` at `y`. -/
def meridionalZonalCoords {n : ℕ} (y : Fin n → S2) (u : Fin n → Fin 3 → ℝ) : Fin (2 * n) → ℝ :=
  interleaveFrameDots (fun i ↦ TangentialCalculus.meridionalVec (y i).1.ofLp)
    (fun i ↦ TangentialCalculus.zonalVec (y i).1.ofLp) u

theorem meridionalZonalCoords_def {n : ℕ} (y : Fin n → S2) (u : Fin n → Fin 3 → ℝ) :
    meridionalZonalCoords y u =
      interleaveFrameDots (fun i ↦ TangentialCalculus.meridionalVec (y i).1.ofLp)
        (fun i ↦ TangentialCalculus.zonalVec (y i).1.ofLp) u := by rfl

@[simp, grind =]
theorem meridionalZonalCoords_even {n : ℕ} (y : Fin n → S2) (u : Fin n → Fin 3 → ℝ) (i : Fin n) :
    meridionalZonalCoords y u ⟨2 * i.1, by omega⟩ =
      dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp) (u i) :=
  interleaveFrameDots_even _ _ u i

@[simp, grind =]
theorem meridionalZonalCoords_odd {n : ℕ} (y : Fin n → S2) (u : Fin n → Fin 3 → ℝ) (i : Fin n) :
    meridionalZonalCoords y u ⟨2 * i.1 + 1, by omega⟩ =
      dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp) (u i) :=
  interleaveFrameDots_odd _ _ u i

private lemma abs_dotProduct_unitNormal_le {v w : Fin 3 → ℝ}
    (hv : TangentialCalculus.IsUnitNormal v) :
    |dotProduct v w| ≤ ‖(WithLp.toLp 2 w : E3)‖ := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 v : E3) (WithLp.toLp 2 w : E3)
  have hinner : ⟪(WithLp.toLp 2 v : E3), (WithLp.toLp 2 w : E3)⟫_ℝ = dotProduct v w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hv_norm : ‖(WithLp.toLp 2 v : E3)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 v : E3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using hv.dotProduct_self
    nlinarith [norm_nonneg (WithLp.toLp 2 v : E3)]
  simpa [hinner, hv_norm] using hcs

/-- Every entry of `meridionalZonalCoords y u` is bounded by `B` when `∀ i, ‖u i‖ ≤ B`. -/
theorem abs_meridionalZonalCoords_le {n : ℕ} (y : Fin n → S2) {u : Fin n → Fin 3 → ℝ}
    {B : ℝ} (hB : ∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) (r : Fin (2 * n)) :
    |meridionalZonalCoords y u r| ≤ B := by
  let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  have hf := TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere (y i)
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · have hr : r = ⟨2 * i.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr, meridionalZonalCoords_even]
    exact (abs_dotProduct_unitNormal_le hf.isUnitNormal_first).trans (hB i)
  · have hr : r = ⟨2 * i.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr, meridionalZonalCoords_odd]
    exact (abs_dotProduct_unitNormal_le hf.isUnitNormal_second).trans (hB i)

/-- Invertibility of `leftSquareBlock (vshNodalPureB M hsplit y)` under `μ₀`-unisolvence. -/
theorem isUnit_det_leftSquareBlock_vshNodalPureB {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    IsUnit (Matrix.leftSquareBlock (vshNodalPureB M hsplit y)).det := by
  have heq : Matrix.leftSquareBlock (vshNodalPureB M hsplit y) =
      Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsize.symm)
        (SphericalHarmonic.vshNodalMatrix μ₀ y) := by
    ext i j; have hi := i.2
    simp only [Matrix.leftSquareBlock_apply, vshNodalPureB_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    let idx : Fin n := ⟨i.1 / 2, Nat.div_lt_of_lt_mul hi⟩
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · have him : i = ⟨2 * idx.1, by change 2 * (i.1 / 2) < 2 * n; omega⟩ :=
        Fin.ext (by change i.1 = 2 * (i.1 / 2); omega)
      rw [him, SphericalHarmonic.vshNodalMatrix_apply_even,
        SphericalHarmonic.vshNodalMatrix_apply_even]; rfl
    · have him : i = ⟨2 * idx.1 + 1, by change 2 * (i.1 / 2) + 1 < 2 * n; omega⟩ :=
        Fin.ext (by change i.1 = 2 * (i.1 / 2) + 1; omega)
      rw [him, SphericalHarmonic.vshNodalMatrix_apply_odd,
        SphericalHarmonic.vshNodalMatrix_apply_odd]; rfl
  rw [heq]; exact (SphericalHarmonic.isDivFreeVSHUnisolvent_iff_isUnit_det hsize y).mp hy

/-- Explicit entrywise formula for `(B₁⁻¹ B₂)_{j, l}` of `vshTruncatedCoeffB` in terms of the
pure-nodal ratio `(V₁⁻¹ V₂)_{j, l}` and the kernel coefficients `c` (requiring `c μ ≠ 0` only on
`1 ≤ μ ≤ μ₀`). -/
theorem inv_leftSquareBlock_mul_rightRectBlock_vshTruncatedCoeffB_apply {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ)
    (hc : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0) (j : Fin (2 * n)) (l : Fin N₂) :
    ((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
        Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j l =
      (c (SphericalHarmonic.vshModeDegree j.1) *
          SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder j.1))⁻¹ *
        ((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l *
        (c (SphericalHarmonic.vshModeDegree (2 * n + l.1)) *
          SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder (2 * n + l.1))) := by
  let d : Fin (2 * n + N₂) → ℝ := fun k ↦
    c (SphericalHarmonic.vshModeDegree k.1) *
      SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder k.1)
  let D₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.diagonal fun i ↦ d (Fin.castAdd N₂ i)
  let D₂ : Matrix (Fin N₂) (Fin N₂) ℝ := Matrix.diagonal fun m ↦ d (Fin.natAdd (2 * n) m)
  have hd₁ : ∀ i : Fin (2 * n), d (Fin.castAdd N₂ i) ≠ 0 := fun i ↦
    mul_ne_zero (hc _ (SphericalHarmonic.one_le_vshModeDegree i.1)
      (SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (hsize ▸ i.2)))
      (SphericalHarmonic.halvedOrderWeight_pos _).ne'
  have hD₁ : IsUnit D₁.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hd₁ i
  have hV₁ : IsUnit (Matrix.leftSquareBlock (vshNodalPureB M hsplit y)).det :=
    isUnit_det_leftSquareBlock_vshNodalPureB hsize hsplit hy
  have hinv_eq :
      (Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
          Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c) =
        D₁⁻¹ * ((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) * D₂ := by
    rw [vshTruncatedCoeffB_eq_vshNodalPureB_mul_diagonal, Matrix.leftSquareBlock_mul_diagonal,
      Matrix.rightRectBlock_mul_diagonal]
    change (Matrix.leftSquareBlock (vshNodalPureB M hsplit y) * D₁)⁻¹ *
        (Matrix.rightRectBlock (vshNodalPureB M hsplit y) * D₂) = _
    have hmul_inv :
        (Matrix.leftSquareBlock (vshNodalPureB M hsplit y) * D₁)⁻¹ =
          D₁⁻¹ * (Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ := by
      apply Matrix.inv_eq_left_inv
      calc D₁⁻¹ * (Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
            (Matrix.leftSquareBlock (vshNodalPureB M hsplit y) * D₁)
          = D₁⁻¹ * ((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
              Matrix.leftSquareBlock (vshNodalPureB M hsplit y)) * D₁ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hV₁, Matrix.mul_one, Matrix.nonsing_inv_mul _ hD₁]
    rw [hmul_inv]
    simp only [Matrix.mul_assoc]
  rw [hinv_eq, Matrix.mul_diagonal, Matrix.inv_diagonal_eq_of_ne_zero hd₁, Matrix.diagonal_mul]
  rfl

private lemma abs_inv_leftSquareBlock_mul_rightRectBlock_le {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) {c : ℕ → ℝ} {c_lo c_hi : ℝ}
    (hc_lo_pos : 0 < c_lo) (hc_lo : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c_lo ≤ |c μ|)
    (hc_hi : ∀ μ, μ₀ < μ → μ ≤ M → |c μ| ≤ c_hi) (j : Fin (2 * n)) (l : Fin N₂) :
    |((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
        Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j l| ≤
      (2 * c_hi / c_lo) *
        |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| := by
  have hc_ne : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0 := fun μ h1 h2 h0 ↦ by
    have hle := hc_lo μ h1 h2; rw [h0, abs_zero] at hle; linarith
  rw [inv_leftSquareBlock_mul_rightRectBlock_vshTruncatedCoeffB_apply hsize hsplit hy c hc_ne,
    abs_mul, abs_mul, abs_inv, abs_mul, abs_mul]
  have hw_j : (1 / 2 : ℝ) ≤ |SphericalHarmonic.halvedOrderWeight
      (SphericalHarmonic.vshModeOrder j.1)| := by
    rw [abs_of_pos (SphericalHarmonic.halvedOrderWeight_pos _),
      SphericalHarmonic.halvedOrderWeight_def]; split_ifs <;> norm_num
  have hw_l : |SphericalHarmonic.halvedOrderWeight
      (SphericalHarmonic.vshModeOrder (2 * n + l.1))| ≤ 1 := by
    rw [abs_of_pos (SphericalHarmonic.halvedOrderWeight_pos _),
      SphericalHarmonic.halvedOrderWeight_def]; split_ifs <;> norm_num
  have hc_j : c_lo ≤ |c (SphericalHarmonic.vshModeDegree j.1)| :=
    hc_lo _ (SphericalHarmonic.one_le_vshModeDegree j.1)
      (SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (hsize ▸ j.2))
  have hc_l : |c (SphericalHarmonic.vshModeDegree (2 * n + l.1))| ≤ c_hi :=
    hc_hi _ ((SphericalHarmonic.mul_add_two_le_iff_lt_vshModeDegree).mp (by
        have := Nat.le_add_right (2 * n) l.1; omega))
      (SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (by omega))
  have hc_hi_nn : 0 ≤ c_hi := (abs_nonneg _).trans hc_l
  have h1 : (|c (SphericalHarmonic.vshModeDegree j.1)| *
      |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder j.1)|)⁻¹ ≤
      2 / c_lo := by
    have hprod : c_lo * (1 / 2 : ℝ) ≤ |c (SphericalHarmonic.vshModeDegree j.1)| *
        |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder j.1)| :=
      mul_le_mul hc_j hw_j (by positivity) (abs_nonneg _)
    calc (|c (SphericalHarmonic.vshModeDegree j.1)| *
          |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder j.1)|)⁻¹
        ≤ (c_lo * (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hprod
      _ = 2 / c_lo := by ring
  have h2 : |c (SphericalHarmonic.vshModeDegree (2 * n + l.1))| *
      |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder (2 * n + l.1))| ≤
      c_hi := by
    calc |c (SphericalHarmonic.vshModeDegree (2 * n + l.1))| *
          |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder (2 * n + l.1))|
        ≤ c_hi * 1 := mul_le_mul hc_l hw_l (abs_nonneg _) hc_hi_nn
      _ = c_hi := mul_one c_hi
  calc (|c (SphericalHarmonic.vshModeDegree j.1)| *
          |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder j.1)|)⁻¹ *
        |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| *
        (|c (SphericalHarmonic.vshModeDegree (2 * n + l.1))| *
          |SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder (2 * n + l.1))|)
      ≤ (2 / c_lo) * |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| * c_hi := by gcongr
    _ = (2 * c_hi / c_lo) * |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
          Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| := by ring

/-- Uniform $\mathcal{O}(\varepsilon^2)$ bound on `vectorRbfQrFieldBasis - divFreeVSH` over
`x : S2` and `c` satisfying uniform upper/lower coefficient bounds. -/
theorem norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le_uniform {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) {c : ℕ → ℝ} {c_lo c_hi : ℝ}
    (hc_lo_pos : 0 < c_lo) (hc_lo : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c_lo ≤ |c μ|)
    (hc_hi : ∀ μ, μ₀ < μ → μ ≤ M → |c μ| ≤ c_hi) {ε : ℝ} (hε : |ε| ≤ 1)
    (j : Fin (2 * n)) (x : S2) :
    ‖WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y c ε j x.1.ofLp -
        SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp)‖ ≤
      ((2 * c_hi / c_lo) * ∑ l : Fin N₂,
          |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
            Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| *
            (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2) *
        ε ^ 2 := by
  refine (norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le hsize hsplit y c hε j x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  calc |((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
          Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j l| *
        (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2
      ≤ ((2 * c_hi / c_lo) * |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
            Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l|) *
          (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_inv_leftSquareBlock_mul_rightRectBlock_le hsize hsplit hy
          hc_lo_pos hc_lo hc_hi j l) (by positivity)
    _ = _ := by ring

/-- Entrywise $\mathcal{O}(\varepsilon^2)$ perturbation bound on
`rbfQrCollocMatrix M hsplit y c ε - rbfQrCollocMatrix M hsplit y c₀ 0`. -/
theorem abs_rbfQrCollocMatrix_sub_zero_le {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) {c c₀ : ℕ → ℝ} {c_lo c_hi : ℝ}
    (hc_lo_pos : 0 < c_lo) (hc_lo : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c_lo ≤ |c μ|)
    (hc_hi : ∀ μ, μ₀ < μ → μ ≤ M → |c μ| ≤ c_hi) {ε : ℝ} (hε : |ε| ≤ 1)
    (r j : Fin (2 * n)) :
    |rbfQrCollocMatrix M hsplit y c ε r j - rbfQrCollocMatrix M hsplit y c₀ 0 r j| ≤
      ((2 * c_hi / c_lo) * ∑ l : Fin N₂,
          |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
            Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| *
            (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2) *
        ε ^ 2 := by
  let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  have hf := TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere (y i)
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · have hr : r = ⟨2 * i.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr, rbfQrCollocMatrix_apply_even, rbfQrCollocMatrix_apply_even,
      vectorRbfQrFieldBasis_zero hsize, ← dotProduct_sub]
    exact (abs_dotProduct_unitNormal_le hf.isUnitNormal_first).trans
      (norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le_uniform hsize hsplit hy hc_lo_pos hc_lo
        hc_hi hε j (y i))
  · have hr : r = ⟨2 * i.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr, rbfQrCollocMatrix_apply_odd, rbfQrCollocMatrix_apply_odd,
      vectorRbfQrFieldBasis_zero hsize, ← dotProduct_sub]
    exact (abs_dotProduct_unitNormal_le hf.isUnitNormal_second).trans
      (norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le_uniform hsize hsplit hy hc_lo_pos hc_lo
        hc_hi hε j (y i))

/-! ## Section 2: Vector RBF-QR Interpolant and Exact Geometric Properties -/

/-- The `2n`-vector of Vector RBF-QR expansion coefficients solving `rbfQrCollocMatrix *ᵥ c = rhs`.
-/
def vectorRbfQrCoeffs (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) : Fin (2 * n) → ℝ :=
  (rbfQrCollocMatrix M hsplit y c ε)⁻¹ *ᵥ meridionalZonalCoords y u

theorem vectorRbfQrCoeffs_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) :
    vectorRbfQrCoeffs M hsplit y c ε u =
      (rbfQrCollocMatrix M hsplit y c ε)⁻¹ *ᵥ meridionalZonalCoords y u := by rfl

/-- The Vector RBF-QR divergence-free vector field interpolant on $\mathbb{R}^3$ / $\mathbb{S}^2$
using the division-free basis `vectorRbfQrFieldBasis`. -/
def vectorRbfQrInterpolant (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ∑ j : Fin (2 * n),
    vectorRbfQrCoeffs M hsplit y c ε u j • vectorRbfQrFieldBasis M hsplit y c ε j x

theorem vectorRbfQrInterpolant_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    vectorRbfQrInterpolant M hsplit y c ε u x =
      ∑ j : Fin (2 * n),
        vectorRbfQrCoeffs M hsplit y c ε u j • vectorRbfQrFieldBasis M hsplit y c ε j x := by rfl

/-- Scalar global stream function generating `vectorRbfQrInterpolant` via `surfaceCurl`. -/
def vectorRbfQrStreamFunction (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin (2 * n), vectorRbfQrCoeffs M hsplit y c ε u j *
    ∑ k : Fin (2 * n + N₂),
      Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
        SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1) x

/-- Global $C^\infty$ smoothness of `vectorRbfQrStreamFunction` on $\mathbb{R}^3$. -/
theorem contDiff_vectorRbfQrStreamFunction (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorRbfQrStreamFunction M hsplit y c ε u) := by
  have heq : vectorRbfQrStreamFunction M hsplit y c ε u = fun x ↦
      ∑ j : Fin (2 * n), vectorRbfQrCoeffs M hsplit y c ε u j *
        ∑ k : Fin (2 * n + N₂),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
            SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
              (SphericalHarmonic.vshModeOrder k.1) x := rfl
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul <| ContDiff.sum fun k _ ↦
    contDiff_const.mul (SphericalHarmonic.contDiff_cartesianRealHarmonic _ _)

/-- Global $C^\infty$ smoothness of `vectorRbfQrInterpolant` on $\mathbb{R}^3$. -/
theorem contDiff_vectorRbfQrInterpolant (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (u : Fin n → Fin 3 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorRbfQrInterpolant M hsplit y c ε u) := by
  have heq : vectorRbfQrInterpolant M hsplit y c ε u = fun x ↦
      ∑ j : Fin (2 * n),
        vectorRbfQrCoeffs M hsplit y c ε u j • vectorRbfQrFieldBasis M hsplit y c ε j x := rfl
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (contDiff_vectorRbfQrFieldBasis M hsplit y c ε j).const_smul _

/-- Exact tangency of `vectorRbfQrInterpolant` everywhere in $\mathbb{R}^3$. -/
@[simp, grind =]
theorem dotProduct_self_vectorRbfQrInterpolant (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (vectorRbfQrInterpolant M hsplit y c ε u x) = 0 := by
  rw [vectorRbfQrInterpolant_def, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [dotProduct_smul, dotProduct_self_vectorRbfQrFieldBasis, smul_zero]

/-- `surfaceCurl vectorRbfQrStreamFunction = vectorRbfQrInterpolant` identically on $\mathbb{R}^3$.
-/
theorem surfaceCurl_vectorRbfQrStreamFunction (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    TangentialCalculus.surfaceCurl (vectorRbfQrStreamFunction M hsplit y c ε u) x =
      vectorRbfQrInterpolant M hsplit y c ε u x := by
  have hinner_diff (j : Fin (2 * n)) (k : Fin (2 * n + N₂)) : DifferentiableAt ℝ (fun z ↦
      Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
        SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1) z) x :=
    ((contDiff_const.mul (SphericalHarmonic.contDiff_cartesianRealHarmonic _ _)).differentiable
      (by simp)).differentiableAt
  have houter_diff (j : Fin (2 * n)) : DifferentiableAt ℝ (fun z ↦
      vectorRbfQrCoeffs M hsplit y c ε u j * ∑ k : Fin (2 * n + N₂),
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
          SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) z) x :=
    (DifferentiableAt.fun_sum fun k _ ↦ hinner_diff j k).const_mul _
  have hind_outer : ∀ S : Finset (Fin (2 * n)),
      TangentialCalculus.surfaceCurl (fun z ↦ ∑ j ∈ S,
        vectorRbfQrCoeffs M hsplit y c ε u j * ∑ k : Fin (2 * n + N₂),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
            SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
              (SphericalHarmonic.vshModeOrder k.1) z) x =
      ∑ j ∈ S, vectorRbfQrCoeffs M hsplit y c ε u j •
        TangentialCalculus.surfaceCurl (fun z ↦ ∑ k : Fin (2 * n + N₂),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
            SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
              (SphericalHarmonic.vshModeOrder k.1) z) x := by
    intro S; induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      simp only [Finset.sum_cons]
      rw [TangentialCalculus.surfaceCurl_add (houter_diff a)
        (DifferentiableAt.fun_sum fun b (_ : b ∈ S) ↦ houter_diff b),
        ih, TangentialCalculus.surfaceCurl_const_smul]
  have hind_inner (j : Fin (2 * n)) : ∀ T : Finset (Fin (2 * n + N₂)),
      TangentialCalculus.surfaceCurl (fun z ↦ ∑ k ∈ T,
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
          SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) z) x =
      ∑ k ∈ T, Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k •
        SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1) x := by
    intro T; induction T using Finset.cons_induction with
    | empty => simp
    | cons b T hb ih =>
      simp only [Finset.sum_cons]
      rw [TangentialCalculus.surfaceCurl_add (hinner_diff j b)
        (DifferentiableAt.fun_sum fun k (_ : k ∈ T) ↦ hinner_diff j k),
        ih, TangentialCalculus.surfaceCurl_const_smul, SphericalHarmonic.divFreeVSH_def]
  change TangentialCalculus.surfaceCurl (fun z ↦ ∑ j : Fin (2 * n), _) x = _
  rw [hind_outer Finset.univ, vectorRbfQrInterpolant_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hind_inner j Finset.univ, vectorRbfQrFieldBasis_def]

/-- Exact surface divergence-freeness of `vectorRbfQrInterpolant` everywhere on $\mathbb{S}^2$. -/
@[simp, grind =]
theorem vecSurfaceDiv_vectorRbfQrInterpolant_sphere (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (u : Fin n → Fin 3 → ℝ) (x : S2) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (vectorRbfQrInterpolant M hsplit y c ε u) x.1.ofLp = 0 := by
  rw [show vectorRbfQrInterpolant M hsplit y c ε u =
      TangentialCalculus.surfaceCurl (vectorRbfQrStreamFunction M hsplit y c ε u) from
    funext fun z ↦ (surfaceCurl_vectorRbfQrStreamFunction M hsplit y c ε u z).symm]
  exact TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
    (contDiff_vectorRbfQrStreamFunction M hsplit y c ε u) x

/-- **Exact nodal interpolation**: whenever `rbfQrCollocMatrix M hsplit y c ε` is invertible and
`u` is tangential at the nodes `y`, `vectorRbfQrInterpolant` matches `u` at every node. -/
theorem vectorRbfQrInterpolant_apply_node (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (hdet : IsUnit (rbfQrCollocMatrix M hsplit y c ε).det) {u : Fin n → Fin 3 → ℝ}
    (hu : ∀ i, dotProduct (y i).1.ofLp (u i) = 0) (i : Fin n) :
    vectorRbfQrInterpolant M hsplit y c ε u (y i).1.ofLp = u i := by
  have hsys : rbfQrCollocMatrix M hsplit y c ε *ᵥ vectorRbfQrCoeffs M hsplit y c ε u =
      meridionalZonalCoords y u := by
    rw [vectorRbfQrCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hframe := TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere (y i)
  have hdot_even :
      dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp)
          (vectorRbfQrInterpolant M hsplit y c ε u (y i).1.ofLp) =
        dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp) (u i) := by
    have h0 := congrFun hsys ⟨2 * i.1, by omega⟩
    rw [meridionalZonalCoords_even] at h0
    rw [← h0, vectorRbfQrInterpolant_def, dotProduct_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, rbfQrCollocMatrix_apply_even, mul_comm]
  have hdot_odd :
      dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp)
          (vectorRbfQrInterpolant M hsplit y c ε u (y i).1.ofLp) =
        dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp) (u i) := by
    have h1 := congrFun hsys ⟨2 * i.1 + 1, by omega⟩
    rw [meridionalZonalCoords_odd] at h1
    rw [← h1, vectorRbfQrInterpolant_def, dotProduct_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, rbfQrCollocMatrix_apply_odd, mul_comm]
  have hexp1 := (hframe.dotProduct_eq_zero_iff_expansion
    (vectorRbfQrInterpolant M hsplit y c ε u (y i).1.ofLp)).mp
    (dotProduct_self_vectorRbfQrInterpolant M hsplit y c ε u (y i).1.ofLp)
  have hexp2 := (hframe.dotProduct_eq_zero_iff_expansion (u i)).mp (hu i)
  rw [← hexp1, ← hexp2, hdot_even, hdot_odd]

/-- **Exact identity at $\varepsilon = 0$**: for any `c : ℕ → ℝ`, `vectorRbfQrInterpolant` at
`ε = 0` coincides identically with `SphericalHarmonic.vshInterpolant` on all of $\mathbb{R}^3$. -/
theorem vectorRbfQrInterpolant_zero_eq_vshInterpolant {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ)
    (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    vectorRbfQrInterpolant M hsplit y c 0 u x = SphericalHarmonic.vshInterpolant μ₀ y hy u x := by
  let e : Fin (2 * n) ≃ Fin (μ₀ * (μ₀ + 2)) := finCongr hsize
  let wqr := vectorRbfQrCoeffs M hsplit y c 0 u
  let rhs := meridionalZonalCoords y u
  have hbij : Function.Bijective (SphericalHarmonic.vshNodalMatrix μ₀ y).mulVecLin :=
    (SphericalHarmonic.isDivFreeVSHUnisolvent_def μ₀ y).mp hy
  let c0 : Fin (μ₀ * (μ₀ + 2)) → ℝ :=
    (LinearEquiv.ofBijective (SphericalHarmonic.vshNodalMatrix μ₀ y).mulVecLin hbij).symm rhs
  have hc0_eq : (SphericalHarmonic.vshNodalMatrix μ₀ y).mulVecLin c0 = rhs :=
    (LinearEquiv.ofBijective
      (SphericalHarmonic.vshNodalMatrix μ₀ y).mulVecLin hbij).apply_symm_apply rhs
  have hdet0 : IsUnit (rbfQrCollocMatrix M hsplit y c 0).det :=
    isUnit_det_rbfQrCollocMatrix_zero hsize hsplit hy c
  have hwqr_eq : rbfQrCollocMatrix M hsplit y c 0 *ᵥ wqr = rhs := by
    rw [show wqr = (rbfQrCollocMatrix M hsplit y c 0)⁻¹ *ᵥ rhs from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mulVec]
  have hw_vsh : (SphericalHarmonic.vshNodalMatrix μ₀ y).mulVecLin (fun k ↦ wqr (e.symm k)) =
      rhs := by
    ext r
    have hr := congrFun hwqr_eq r
    rw [← hr, rbfQrCollocMatrix_zero_eq hsize]
    change ∑ k : Fin (μ₀ * (μ₀ + 2)),
        SphericalHarmonic.vshNodalMatrix μ₀ y r k * wqr (e.symm k) =
      ∑ j : Fin (2 * n),
        SphericalHarmonic.vshNodalMatrix μ₀ y r ((finCongr hsize.symm).symm j) * wqr j
    exact (e.sum_comp fun k ↦ SphericalHarmonic.vshNodalMatrix μ₀ y r k * wqr (e.symm k)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by
        have h1 : (finCongr hsize.symm).symm j = e j := rfl
        have h2 : e.symm (e j) = j := e.symm_apply_apply j
        rw [h1, h2])
  have hcoeff : ∀ j : Fin (2 * n), wqr j = c0 (e j) := by
    have hfun : (fun k ↦ wqr (e.symm k)) = c0 := hbij.1 (hw_vsh.trans hc0_eq.symm)
    intro j
    have := congrFun hfun (e j)
    simpa [e.symm_apply_apply] using this
  have hval_rhs : SphericalHarmonic.vshInterpolant μ₀ y hy u x =
      SphericalHarmonic.vshExpansion μ₀ c0 x := by
    rw [SphericalHarmonic.vshInterpolant_def]
    have hrhs_eq : (fun r : Fin (2 * n) ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
        if r.1 % 2 = 0 then dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp) (u i)
        else dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp) (u i)) = rhs := by
      ext r; let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
      · have hr : r = ⟨2 * i.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
          Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
        have hhalf0 : (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
          ext; change (2 * i.1) / 2 = i.1; omega
        rw [hr, hhalf0]; simp [rhs, meridionalZonalCoords_even]
      · have hr : r = ⟨2 * i.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
          Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
        have hhalf1 : (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
          ext; change (2 * i.1 + 1) / 2 = i.1; omega
        rw [hr, hhalf1]; simp [rhs, meridionalZonalCoords_odd]
    dsimp only [c0]; rw [hrhs_eq]
  rw [hval_rhs, vectorRbfQrInterpolant_def, SphericalHarmonic.vshExpansion_def]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (e.sum_comp fun k ↦ c0 k •
    SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
      (SphericalHarmonic.vshModeOrder k.1) x)
  rw [vectorRbfQrFieldBasis_zero hsize]
  change wqr j • _ = _
  rw [hcoeff j]; rfl

/-! ## Section 3: Neighborhood Invertibility and Uniform $\mathcal{O}(\varepsilon^2)$ Flat Limit -/

/-- **Main flat-limit convergence theorem for Vector RBF-QR**: for any $\mu_0$-unisolvent
node set `y` (`2 * n = μ₀ * (μ₀ + 2)`), truncation `M ≥ μ₀` (`M * (M + 2) = 2 * n + N₂`), and any
kernel coefficient family `c : ℝ → ℕ → ℝ` continuous at `ε = 0` for `1 ≤ μ ≤ M` with
`c 0 μ ≠ 0` on `1 ≤ μ ≤ μ₀`, there exist `δ ∈ (0, 1]` and `C > 0` such that for all `|ε| ≤ δ`:
1. `rbfQrCollocMatrix M hsplit y (c ε) ε` is invertible (well-conditioned all the way to `ε = 0`),
2. `‖vectorRbfQrInterpolant ... ε u x - vshInterpolant μ₀ y hy u x‖ ≤ C * B * ε^2` uniformly over
   `x ∈ 𝕊²` whenever `0 ≤ B` and `∀ i, ‖u i‖ ≤ B`, and
3. `vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp → vshInterpolant μ₀ y hy u x.1.ofLp` as
   `ε → 0`. -/
theorem exists_delta_vectorRbfQr_flat_limit {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) {c : ℝ → ℕ → ℝ}
    (hc_cont : ∀ μ, 1 ≤ μ → μ ≤ M → ContinuousAt (fun ε ↦ c ε μ) 0)
    (hc0 : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c 0 μ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → IsUnit (rbfQrCollocMatrix M hsplit y (c ε) ε).det) ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2) ∧
      (∀ (u : Fin n → Fin 3 → ℝ) (x : S2),
        Tendsto (fun ε : ℝ ↦ vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp)
          (𝓝 0) (𝓝 (SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp))) := by
  let A₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := rbfQrCollocMatrix M hsplit y (c 0) 0
  have hA₀ : IsUnit A₀.det := isUnit_det_rbfQrCollocMatrix_zero hsize hsplit hy (c 0)
  obtain ⟨K, hK, hpert⟩ := exists_inv_perturb_bound hA₀
  have hlo_all : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ c_lo : ℝ, 0 < c_lo ∧
      ∀ {ε : ℝ}, |ε| ≤ δ₁ → ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c_lo ≤ |c ε μ| := by
    have hμ_ex : ∀ μ : Fin (μ₀ + 1), ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧
        ∀ ε : ℝ, |ε| ≤ d → μ.1 = 0 ∨ r ≤ |c ε μ.1| := by
      intro μ
      rcases eq_or_ne μ.1 0 with h0 | hne
      · exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ Or.inl h0⟩
      · have hpos : 1 ≤ μ.1 := Nat.pos_of_ne_zero hne
        have hle : μ.1 ≤ μ₀ := Nat.le_of_lt_succ μ.2
        have h0 : 0 < |c 0 μ.1| := abs_pos.mpr (hc0 μ.1 hpos hle)
        have hcont : ContinuousAt (fun ε ↦ |c ε μ.1|) 0 :=
          continuous_abs.continuousAt.comp (hc_cont μ.1 hpos (hle.trans hμM))
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont (|c 0 μ.1| / 2) (by positivity)
        refine ⟨d / 2, by positivity, |c 0 μ.1| / 2, by positivity, fun ε hε ↦ Or.inr ?_⟩
        have hd_lt : dist ε 0 < d := by rw [Real.dist_eq, sub_zero]; linarith
        have hdist := hball hd_lt
        rw [Real.dist_eq] at hdist
        linarith [(abs_sub_le_iff.mp hdist.le).2]
    choose d hd r hr hbd using hμ_ex
    let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    let c_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    have hc_lo : 0 < c_lo := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
    refine ⟨δ₁, hδ₁, c_lo, hc_lo, fun {ε} hε μ h1 h2 ↦ ?_⟩
    have hm : c_lo ≤ r ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le r (Finset.mem_univ _)
    have hdm : δ₁ ≤ d ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le d (Finset.mem_univ _)
    rcases hbd ⟨μ, Nat.lt_succ_of_le h2⟩ ε (hε.trans hdm) with h0 | hge
    · exfalso; change μ = 0 at h0; omega
    · exact hm.trans hge
  obtain ⟨δ₁, hδ₁, c_lo, hc_lo_pos, hc_lo⟩ := hlo_all
  have hhi_all : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ c_hi : ℝ, 0 < c_hi ∧
      ∀ {ε : ℝ}, |ε| ≤ δ₂ → ∀ μ, μ₀ < μ → μ ≤ M → |c ε μ| ≤ c_hi := by
    have hμ_ex : ∀ μ : Fin (M + 1), ∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, 0 < R ∧
        ∀ ε : ℝ, |ε| ≤ d → μ.1 = 0 ∨ |c ε μ.1| ≤ R := by
      intro μ
      rcases eq_or_ne μ.1 0 with h0 | hne
      · exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ Or.inl h0⟩
      · have hpos : 1 ≤ μ.1 := Nat.pos_of_ne_zero hne
        have hle : μ.1 ≤ M := Nat.le_of_lt_succ μ.2
        have hcont : ContinuousAt (fun ε ↦ |c ε μ.1|) 0 :=
          continuous_abs.continuousAt.comp (hc_cont μ.1 hpos hle)
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
        refine ⟨d / 2, by positivity, |c 0 μ.1| + 1, by positivity, fun ε hε ↦ Or.inr ?_⟩
        have hd_lt : dist ε 0 < d := by rw [Real.dist_eq, sub_zero]; linarith
        have hdist := hball hd_lt
        rw [Real.dist_eq] at hdist
        linarith [(abs_sub_le_iff.mp hdist.le).1]
    choose d hd R hR hbd using hμ_ex
    let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    let c_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty R
    have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    have hc_hi : 0 < c_hi :=
      lt_of_lt_of_le (hR ⟨0, Nat.succ_pos M⟩) (Finset.le_sup' R (Finset.mem_univ _))
    refine ⟨δ₂, hδ₂, c_hi, hc_hi, fun {ε} hε μ h1 h2 ↦ ?_⟩
    have hm : R ⟨μ, Nat.lt_succ_of_le h2⟩ ≤ c_hi := Finset.le_sup' R (Finset.mem_univ _)
    have hdm : δ₂ ≤ d ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le d (Finset.mem_univ _)
    rcases hbd ⟨μ, Nat.lt_succ_of_le h2⟩ ε (hε.trans hdm) with h0 | hle
    · exfalso; change μ = 0 at h0; omega
    · exact hle.trans hm
  obtain ⟨δ₂, hδ₂, c_hi, hc_hi_pos, hc_hi⟩ := hhi_all
  let cTerm (j : Fin (2 * n)) : ℝ := (2 * c_hi / c_lo) * ∑ l : Fin N₂,
    |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
      Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| *
      (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2
  have hcTerm_nn (j : Fin (2 * n)) : 0 ≤ cTerm j := by
    dsimp only [cTerm]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let C_mat : ℝ := (∑ j : Fin (2 * n), cTerm j) + 1
  have hC_mat : 0 < C_mat := by
    have hsum : 0 ≤ ∑ j : Fin (2 * n), cTerm j := Finset.sum_nonneg fun j _ ↦ hcTerm_nn j
    linarith
  have hcTerm_le (j : Fin (2 * n)) : cTerm j ≤ C_mat :=
    (Finset.single_le_sum (fun i _ ↦ hcTerm_nn i) (Finset.mem_univ j)).trans (by linarith)
  let δ : ℝ := min 1 (min (min δ₁ δ₂) (1 / (Real.sqrt (2 * K * C_mat) + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_1 : δ ≤ δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_2 : δ ≤ δ₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_K : δ ≤ 1 / (Real.sqrt (2 * K * C_mat) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let C₀ : ℝ := ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), |A₀⁻¹ j k|
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA₀_inv_bd : ∀ (rhs : Fin (2 * n) → ℝ) {B : ℝ}, 0 ≤ B →
      (∀ k, |rhs k| ≤ B) → ∀ j, |(A₀⁻¹ *ᵥ rhs) j| ≤ C₀ * B := by
    intro rhs B hBnn hB j
    rw [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∑ k : Fin (2 * n), |A₀⁻¹ j k| ≤ C₀ :=
      Finset.single_le_sum (f := fun i : Fin (2 * n) ↦ ∑ k : Fin (2 * n), |A₀⁻¹ i k|)
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    calc ∑ k : Fin (2 * n), |A₀⁻¹ j k * rhs k|
        ≤ ∑ k : Fin (2 * n), |A₀⁻¹ j k| * B := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
      _ = (∑ k : Fin (2 * n), |A₀⁻¹ j k|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ C₀ * B := mul_le_mul_of_nonneg_right hrow hBnn
  let C : ℝ := ((2 * n : ℕ) : ℝ) *
    ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) + 1
  have hC_pos : 0 < C := by positivity
  have hstep : ∀ {ε : ℝ}, |ε| ≤ δ →
      IsUnit (rbfQrCollocMatrix M hsplit y (c ε) ε).det ∧
      ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2 := by
    intro ε hε
    have hε1 : |ε| ≤ 1 := hε.trans hδ_le_one
    have hε_lo := hc_lo (hε.trans hδ_le_1)
    have hε_hi := hc_hi (hε.trans hδ_le_2)
    let E : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := rbfQrCollocMatrix M hsplit y (c ε) ε - A₀
    have hE_eq : rbfQrCollocMatrix M hsplit y (c ε) ε = A₀ + E := (add_sub_cancel A₀ _).symm
    have hE_bd (r j : Fin (2 * n)) : |E r j| ≤ C_mat * ε ^ 2 := by
      refine (abs_rbfQrCollocMatrix_sub_zero_le hsize hsplit hy hc_lo_pos hε_lo hε_hi hε1 r
        j).trans ?_
      exact mul_le_mul_of_nonneg_right (hcTerm_le j) (sq_nonneg ε)
    have hK_small : K * (C_mat * ε ^ 2) ≤ 1 / 2 := by
      have hsq_le : ε ^ 2 ≤ (1 / (Real.sqrt (2 * K * C_mat) + 1)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg ε) (hε.trans hδ_le_K) 2
      have hden : 2 * K * C_mat ≤ (Real.sqrt (2 * K * C_mat) + 1) ^ 2 := by
        have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * K * C_mat)
        have hs_nn : 0 ≤ Real.sqrt (2 * K * C_mat) := Real.sqrt_nonneg _
        nlinarith
      calc K * (C_mat * ε ^ 2) = (2 * K * C_mat) * ε ^ 2 / 2 := by ring
        _ ≤ (2 * K * C_mat) * (1 / (Real.sqrt (2 * K * C_mat) + 1)) ^ 2 / 2 := by gcongr
        _ = ((2 * K * C_mat) / (Real.sqrt (2 * K * C_mat) + 1) ^ 2) / 2 := by
            rw [div_pow, one_pow, mul_one_div]
        _ ≤ 1 / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact (div_le_one (by positivity)).mpr hden
    obtain ⟨hdet, hdiff_inv⟩ := hpert (mul_nonneg hC_mat.le (sq_nonneg ε)) hE_bd hK_small
    rw [← hE_eq] at hdet hdiff_inv
    refine ⟨hdet, fun u {B} hBnn hB x ↦ ?_⟩
    rw [← vectorRbfQrInterpolant_zero_eq_vshInterpolant (M := M) (N₂ := N₂) hsize hsplit hy (c 0),
      vectorRbfQrInterpolant_def, vectorRbfQrInterpolant_def, ← Finset.sum_sub_distrib]
    have hlp :
        (WithLp.toLp 2 (∑ j : Fin (2 * n),
            (vectorRbfQrCoeffs M hsplit y (c ε) ε u j •
                vectorRbfQrFieldBasis M hsplit y (c ε) ε j x.1.ofLp -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j •
                vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp)) : E3) =
          ∑ j : Fin (2 * n),
            ((vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
                vectorRbfQrCoeffs M hsplit y (c 0) 0 u j) •
              (WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3) +
            vectorRbfQrCoeffs M hsplit y (c ε) ε u j •
              (WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c ε) ε j x.1.ofLp -
                vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)) := by
      ext coord
      simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlp]
    refine (norm_sum_le _ _).trans ?_
    have hrhs : ∀ r : Fin (2 * n), |meridionalZonalCoords y u r| ≤ B :=
      abs_meridionalZonalCoords_le y hB
    have hterm (j : Fin (2 * n)) :
        ‖(vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j) •
            (WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3) +
          vectorRbfQrCoeffs M hsplit y (c ε) ε u j •
            (WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c ε) ε j x.1.ofLp -
              vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)‖ ≤
          ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) * B * ε ^ 2 := by
      have hw_diff :
          |vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| ≤
            2 * K * K * (C_mat * ε ^ 2) * B := by
        have heq_mv :
            vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
                vectorRbfQrCoeffs M hsplit y (c 0) 0 u j =
              (((rbfQrCollocMatrix M hsplit y (c ε) ε)⁻¹ - A₀⁻¹) *ᵥ
                meridionalZonalCoords y u) j := by
          rw [vectorRbfQrCoeffs_def, vectorRbfQrCoeffs_def, Matrix.sub_mulVec]; rfl
        rw [heq_mv]
        exact hdiff_inv (meridionalZonalCoords y u) B hBnn hrhs j
      have hw0 : |vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| ≤ C₀ * B :=
        hA₀_inv_bd (meridionalZonalCoords y u) hBnn hrhs j
      have hw_eps : |vectorRbfQrCoeffs M hsplit y (c ε) ε u j| ≤ (C₀ + K) * B := by
        have h1 : |vectorRbfQrCoeffs M hsplit y (c ε) ε u j| ≤
            |vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| +
              |vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
                vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| := by
          simpa using abs_add_le (vectorRbfQrCoeffs M hsplit y (c 0) 0 u j)
            (vectorRbfQrCoeffs M hsplit y (c ε) ε u j - vectorRbfQrCoeffs M hsplit y (c 0) 0 u j)
        have h2 : 2 * K * K * (C_mat * ε ^ 2) * B ≤ K * B := by
          calc 2 * K * K * (C_mat * ε ^ 2) * B = 2 * K * (K * (C_mat * ε ^ 2)) * B := by ring
            _ ≤ 2 * K * (1 / 2) * B := by gcongr
            _ = K * B := by ring
        linarith
      have hφ0 :
          ‖(WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)‖ ≤
            ((μ₀ : ℝ) + 1) ^ 2 := by
        rw [vectorRbfQrFieldBasis_zero hsize]
        have hdeg : SphericalHarmonic.vshModeDegree j.1 ≤ μ₀ :=
          SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (hsize ▸ j.2)
        refine (SphericalHarmonic.norm_divFreeVSH_sphere_le_pow _ _ x).trans ?_
        have hle : ((SphericalHarmonic.vshModeDegree j.1 : ℕ) : ℝ) + 1 ≤ (μ₀ : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hdeg 1
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hφ_diff :
          ‖(WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c ε) ε j x.1.ofLp -
              vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)‖ ≤ C_mat * ε ^ 2 := by
        rw [vectorRbfQrFieldBasis_zero hsize]
        refine (norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le_uniform hsize hsplit hy hc_lo_pos
          hε_lo hε_hi hε1 j x).trans ?_
        exact mul_le_mul_of_nonneg_right (hcTerm_le j) (sq_nonneg ε)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| *
            ‖(WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)‖ +
          |vectorRbfQrCoeffs M hsplit y (c ε) ε u j| *
            ‖(WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y (c ε) ε j x.1.ofLp -
              vectorRbfQrFieldBasis M hsplit y (c 0) 0 j x.1.ofLp) : E3)‖
          ≤ (2 * K * K * (C_mat * ε ^ 2) * B) * ((μ₀ : ℝ) + 1) ^ 2 +
              ((C₀ + K) * B) * (C_mat * ε ^ 2) := by gcongr
        _ = ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) * B * ε ^ 2 := by ring
    calc ∑ j : Fin (2 * n), ‖_‖
        ≤ ∑ _j : Fin (2 * n),
            ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) * B * ε ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((2 * n : ℕ) : ℝ) *
            (((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) * B * ε ^ 2) := by
          simp
      _ ≤ C * B * ε ^ 2 := by
          have hBε : 0 ≤ B * ε ^ 2 := mul_nonneg hBnn (sq_nonneg ε)
          have hC_ge : ((2 * n : ℕ) : ℝ) *
              ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) ≤ C := by
            dsimp only [C]; linarith
          calc ((2 * n : ℕ) : ℝ) *
                (((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat) * B * ε ^ 2)
              = (((2 * n : ℕ) : ℝ) *
                  ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) ^ 2 + (C₀ + K) * C_mat)) *
                  (B * ε ^ 2) := by ring
            _ ≤ C * (B * ε ^ 2) := mul_le_mul_of_nonneg_right hC_ge hBε
            _ = C * B * ε ^ 2 := by ring
  refine ⟨δ, hδ_pos, hδ_le_one, C, hC_pos, fun hε ↦ (hstep hε).1, fun {ε} hε u {B} hBnn hB x ↦
    (hstep hε).2 u hBnn hB x, fun u x ↦ ?_⟩
  let B : ℝ := ∑ i : Fin n, ‖(WithLp.toLp 2 (u i) : E3)‖
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB : ∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B := fun i ↦
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖(WithLp.toLp 2 (u j) : E3)‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have ht_lim : Tendsto (fun ε : ℝ ↦ C * B * ε ^ 2) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using h0.const_mul (C * B)
  have hball : Metric.closedBall (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hδ_pos
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_of_mem hball fun ε hε ↦ ?_) ht_lim
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hε
  have hbd := (hstep hε).2 u hBnn hB x
  have hpi : ‖vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp -
      SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp‖ ≤
      ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp -
        SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun coord ↦ ?_
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y (c ε) ε u x.1.ofLp -
        SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3) coord
  exact hpi.trans hbd

/-- **$\mathcal{O}(\varepsilon^2)$ flat-limit convergence of the stream function modulo constant**:
for any smooth scalar stream function `ψ₀` on $\mathbb{R}^3$ satisfying
`surfaceCurl ψ₀ = vshInterpolant μ₀ y hy u` on $\mathbb{S}^2$, there exists a constant `κ : ℝ`
such that `vectorRbfQrStreamFunction ... ε u - ψ₀ - κ = O(ε^2)` uniformly on $\mathbb{S}^2$. -/
theorem exists_const_vectorRbfQrStreamFunction_flat_limit {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) {c : ℝ → ℕ → ℝ}
    (hc_cont : ∀ μ, 1 ≤ μ → μ ≤ M → ContinuousAt (fun ε ↦ c ε μ) 0)
    (hc0 : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c 0 μ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C_sf : ℝ, 0 < C_sf ∧
      ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B → (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) →
        ∀ (ψ₀ : (Fin 3 → ℝ) → ℝ),
          (∀ x : S2, DifferentiableAt ℝ ψ₀ x.1.ofLp) →
          (∀ x : S2, TangentialCalculus.surfaceCurl ψ₀ x.1.ofLp =
            SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) →
          ∃ κ : ℝ, ∀ {ε : ℝ}, |ε| ≤ δ → ∀ x : S2,
            |(vectorRbfQrStreamFunction M hsplit y (c ε) ε u x.1.ofLp - ψ₀ x.1.ofLp) - κ| ≤
              C_sf * B * ε ^ 2 := by
  let A₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := rbfQrCollocMatrix M hsplit y (c 0) 0
  have hA₀ : IsUnit A₀.det := isUnit_det_rbfQrCollocMatrix_zero hsize hsplit hy (c 0)
  obtain ⟨K, hK, hpert⟩ := exists_inv_perturb_bound hA₀
  have hlo_all : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ c_lo : ℝ, 0 < c_lo ∧
      ∀ {ε : ℝ}, |ε| ≤ δ₁ → ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c_lo ≤ |c ε μ| := by
    have hμ_ex : ∀ μ : Fin (μ₀ + 1), ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧
        ∀ ε : ℝ, |ε| ≤ d → μ.1 = 0 ∨ r ≤ |c ε μ.1| := by
      intro μ
      rcases eq_or_ne μ.1 0 with h0 | hne
      · exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ Or.inl h0⟩
      · have hpos : 1 ≤ μ.1 := Nat.pos_of_ne_zero hne
        have hle : μ.1 ≤ μ₀ := Nat.le_of_lt_succ μ.2
        have h0 : 0 < |c 0 μ.1| := abs_pos.mpr (hc0 μ.1 hpos hle)
        have hcont : ContinuousAt (fun ε ↦ |c ε μ.1|) 0 :=
          continuous_abs.continuousAt.comp (hc_cont μ.1 hpos (hle.trans hμM))
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont (|c 0 μ.1| / 2) (by positivity)
        refine ⟨d / 2, by positivity, |c 0 μ.1| / 2, by positivity, fun ε hε ↦ Or.inr ?_⟩
        have hd_lt : dist ε 0 < d := by rw [Real.dist_eq, sub_zero]; linarith
        have hdist := hball hd_lt
        rw [Real.dist_eq] at hdist
        linarith [(abs_sub_le_iff.mp hdist.le).2]
    choose d hd r hr hbd using hμ_ex
    let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    let c_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    have hc_lo : 0 < c_lo := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
    refine ⟨δ₁, hδ₁, c_lo, hc_lo, fun {ε} hε μ h1 h2 ↦ ?_⟩
    have hm : c_lo ≤ r ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le r (Finset.mem_univ _)
    have hdm : δ₁ ≤ d ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le d (Finset.mem_univ _)
    rcases hbd ⟨μ, Nat.lt_succ_of_le h2⟩ ε (hε.trans hdm) with h0 | hge
    · exfalso; change μ = 0 at h0; omega
    · exact hm.trans hge
  obtain ⟨δ₁, hδ₁, c_lo, hc_lo_pos, hc_lo⟩ := hlo_all
  have hhi_all : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ c_hi : ℝ, 0 < c_hi ∧
      ∀ {ε : ℝ}, |ε| ≤ δ₂ → ∀ μ, μ₀ < μ → μ ≤ M → |c ε μ| ≤ c_hi := by
    have hμ_ex : ∀ μ : Fin (M + 1), ∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, 0 < R ∧
        ∀ ε : ℝ, |ε| ≤ d → μ.1 = 0 ∨ |c ε μ.1| ≤ R := by
      intro μ
      rcases eq_or_ne μ.1 0 with h0 | hne
      · exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ Or.inl h0⟩
      · have hpos : 1 ≤ μ.1 := Nat.pos_of_ne_zero hne
        have hle : μ.1 ≤ M := Nat.le_of_lt_succ μ.2
        have hcont : ContinuousAt (fun ε ↦ |c ε μ.1|) 0 :=
          continuous_abs.continuousAt.comp (hc_cont μ.1 hpos hle)
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
        refine ⟨d / 2, by positivity, |c 0 μ.1| + 1, by positivity, fun ε hε ↦ Or.inr ?_⟩
        have hd_lt : dist ε 0 < d := by rw [Real.dist_eq, sub_zero]; linarith
        have hdist := hball hd_lt
        rw [Real.dist_eq] at hdist
        linarith [(abs_sub_le_iff.mp hdist.le).1]
    choose d hd R hR hbd using hμ_ex
    let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    let c_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty R
    have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    have hc_hi : 0 < c_hi :=
      lt_of_lt_of_le (hR ⟨0, Nat.succ_pos M⟩) (Finset.le_sup' R (Finset.mem_univ _))
    refine ⟨δ₂, hδ₂, c_hi, hc_hi, fun {ε} hε μ h1 h2 ↦ ?_⟩
    have hm : R ⟨μ, Nat.lt_succ_of_le h2⟩ ≤ c_hi := Finset.le_sup' R (Finset.mem_univ _)
    have hdm : δ₂ ≤ d ⟨μ, Nat.lt_succ_of_le h2⟩ := Finset.inf'_le d (Finset.mem_univ _)
    rcases hbd ⟨μ, Nat.lt_succ_of_le h2⟩ ε (hε.trans hdm) with h0 | hle
    · exfalso; change μ = 0 at h0; omega
    · exact hle.trans hm
  obtain ⟨δ₂, hδ₂, c_hi, hc_hi_pos, hc_hi⟩ := hhi_all
  let cTerm (j : Fin (2 * n)) : ℝ := (2 * c_hi / c_lo) * ∑ l : Fin N₂,
    |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
      Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j l| *
      (((SphericalHarmonic.vshModeDegree (2 * n + l.1) : ℕ) : ℝ) + 1) ^ 2
  have hcTerm_nn (j : Fin (2 * n)) : 0 ≤ cTerm j := by
    dsimp only [cTerm]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let C_mat : ℝ := (∑ j : Fin (2 * n), cTerm j) + 1
  have hC_mat : 0 < C_mat := by
    have hsum : 0 ≤ ∑ j : Fin (2 * n), cTerm j := Finset.sum_nonneg fun j _ ↦ hcTerm_nn j
    linarith
  have hcTerm_le (j : Fin (2 * n)) : cTerm j ≤ C_mat :=
    (Finset.single_le_sum (fun i _ ↦ hcTerm_nn i) (Finset.mem_univ j)).trans (by linarith)
  let δ : ℝ := min 1 (min (min δ₁ δ₂) (1 / (Real.sqrt (2 * K * C_mat) + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_1 : δ ≤ δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_2 : δ ≤ δ₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_K : δ ≤ 1 / (Real.sqrt (2 * K * C_mat) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let C₀ : ℝ := ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), |A₀⁻¹ j k|
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA₀_inv_bd : ∀ (rhs : Fin (2 * n) → ℝ) {B : ℝ}, 0 ≤ B →
      (∀ k, |rhs k| ≤ B) → ∀ j, |(A₀⁻¹ *ᵥ rhs) j| ≤ C₀ * B := by
    intro rhs B hBnn hB j
    rw [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∑ k : Fin (2 * n), |A₀⁻¹ j k| ≤ C₀ :=
      Finset.single_le_sum (f := fun i : Fin (2 * n) ↦ ∑ k : Fin (2 * n), |A₀⁻¹ i k|)
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    calc ∑ k : Fin (2 * n), |A₀⁻¹ j k * rhs k|
        ≤ ∑ k : Fin (2 * n), |A₀⁻¹ j k| * B := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
      _ = (∑ k : Fin (2 * n), |A₀⁻¹ j k|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ C₀ * B := mul_le_mul_of_nonneg_right hrow hBnn
  have hY_bd (μ : ℕ) (ν : ℤ) (x : S2) :
      |SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp| ≤ (μ : ℝ) + 1 := by
    let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ :=
      ⟨SphericalHarmonic.cartesianRealHarmonicSphere μ ν,
        SphericalHarmonic.cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule μ ν⟩
    have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp μ Y
    set fLp := ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure E3) ℝ Y.1
    have hnorm_sq : ‖fLp‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : ∫ u : S2, ⟪fLp u, fLp u⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E3 =
          ∫ u : S2, (Y.1 u) ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
          (TauCeti.Probability.uniformSphereMeasure E3) (𝕜 := ℝ) Y.1] with u hu
        rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hae]
      have heq_int : (∫ u : S2, (Y.1 u) ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) =
          (1 / (4 * π)) * ∫ u : S2, (Y.1 u) ^ 2 ∂(volume : Measure E3).toSphere := by
        have hvol := MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure
        have h4pi : (0 : ℝ) < 4 * π := by positivity
        have hs : ∫ u : S2, (Y.1 u) ^ 2 ∂(volume : Measure E3).toSphere =
            (4 * π) * ∫ u : S2, (Y.1 u) ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
          rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal h4pi.le, smul_eq_mul]
        field_simp [h4pi.ne']; linarith
      rw [heq_int]
      have h_l2 : ∫ u : S2, (Y.1 u) ^ 2 ∂(volume : Measure E3).toSphere ≤ 1 := by
        have hsq_eq (u : S2) : (Y.1 u) ^ 2 =
            SphericalHarmonic.cartesianRealHarmonic μ ν u.1.ofLp *
              SphericalHarmonic.cartesianRealHarmonic μ ν u.1.ofLp := by
          dsimp [Y]; rw [sq]
        simp_rw [hsq_eq]
        by_cases hν : |ν| ≤ (μ : ℤ)
        · rw [SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul hν hν]
          split_ifs <;> norm_num
        · simp [SphericalHarmonic.cartesianRealHarmonic_eq_zero_of_abs_gt (not_le.mp hν)]
      have hdiv : (1 / (4 * π)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
      have hint_nn : 0 ≤ ∫ u : S2, (Y.1 u) ^ 2 ∂(volume : Measure E3).toSphere :=
        integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have hnorm1 : ‖fLp‖ ≤ 1 := by nlinarith [norm_nonneg fLp]
    have hnik' : |Y.1 x| ≤ Real.sqrt (2 * (μ : ℝ) + 1) * ‖fLp‖ := by
      rw [MvPolynomial.finrank_harmonicSubmodule_fin_three] at hnik
      exact (ContinuousMap.norm_coe_le_norm Y.1 x).trans
        (by simpa [Nat.cast_add, Nat.cast_mul, fLp] using hnik)
    have hYx : |Y.1 x| ≤ Real.sqrt (2 * (μ : ℝ) + 1) :=
      hnik'.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hnorm1)
    have hle : Real.sqrt (2 * (μ : ℝ) + 1) ≤ (μ : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (μ : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (μ : ℝ)])
    simpa [Y] using hYx.trans hle
  let C_sf : ℝ := ((2 * n : ℕ) : ℝ) *
    ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) + 1
  refine ⟨δ, hδ_pos, hδ_le_one, C_sf, by positivity, fun u {B} hBnn hB ψ₀ hψ₀ hcurl ↦ ?_⟩
  have hdiff0 : ∀ x : S2,
      DifferentiableAt ℝ (vectorRbfQrStreamFunction M hsplit y (c 0) 0 u) x.1.ofLp := fun _ ↦
    ((contDiff_vectorRbfQrStreamFunction M hsplit y (c 0) 0 u).differentiable
      (by simp)).differentiableAt
  have hcurl0 : ∀ x : S2,
      TangentialCalculus.surfaceCurl (vectorRbfQrStreamFunction M hsplit y (c 0) 0 u) x.1.ofLp =
        TangentialCalculus.surfaceCurl ψ₀ x.1.ofLp := fun x ↦ by
    rw [surfaceCurl_vectorRbfQrStreamFunction, vectorRbfQrInterpolant_zero_eq_vshInterpolant hsize
      hsplit hy, hcurl x]
  obtain ⟨κ, hκ⟩ := TangentialCalculus.exists_const_sub_eq_of_surfaceCurl_eq_on_sphere hdiff0 hψ₀
    hcurl0
  refine ⟨κ, fun {ε} hε x ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans hδ_le_one
  have hε_lo := hc_lo (hε.trans hδ_le_1)
  have hε_hi := hc_hi (hε.trans hδ_le_2)
  let E : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := rbfQrCollocMatrix M hsplit y (c ε) ε - A₀
  have hE_eq : rbfQrCollocMatrix M hsplit y (c ε) ε = A₀ + E := (add_sub_cancel A₀ _).symm
  have hE_bd (r j : Fin (2 * n)) : |E r j| ≤ C_mat * ε ^ 2 := by
    refine (abs_rbfQrCollocMatrix_sub_zero_le hsize hsplit hy hc_lo_pos hε_lo hε_hi hε1 r
      j).trans ?_
    exact mul_le_mul_of_nonneg_right (hcTerm_le j) (sq_nonneg ε)
  have hK_small : K * (C_mat * ε ^ 2) ≤ 1 / 2 := by
    have hsq_le : ε ^ 2 ≤ (1 / (Real.sqrt (2 * K * C_mat) + 1)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg ε) (hε.trans hδ_le_K) 2
    have hden : 2 * K * C_mat ≤ (Real.sqrt (2 * K * C_mat) + 1) ^ 2 := by
      have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * K * C_mat)
      have hs_nn : 0 ≤ Real.sqrt (2 * K * C_mat) := Real.sqrt_nonneg _
      nlinarith
    calc K * (C_mat * ε ^ 2) = (2 * K * C_mat) * ε ^ 2 / 2 := by ring
      _ ≤ (2 * K * C_mat) * (1 / (Real.sqrt (2 * K * C_mat) + 1)) ^ 2 / 2 := by gcongr
      _ = ((2 * K * C_mat) / (Real.sqrt (2 * K * C_mat) + 1) ^ 2) / 2 := by
          rw [div_pow, one_pow, mul_one_div]
      _ ≤ 1 / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact (div_le_one (by positivity)).mpr hden
  obtain ⟨_, hdiff_inv⟩ := hpert (mul_nonneg hC_mat.le (sq_nonneg ε)) hE_bd hK_small
  rw [← hE_eq] at hdiff_inv
  have heq_sub :
      (vectorRbfQrStreamFunction M hsplit y (c ε) ε u x.1.ofLp - ψ₀ x.1.ofLp) - κ =
        vectorRbfQrStreamFunction M hsplit y (c ε) ε u x.1.ofLp -
          vectorRbfQrStreamFunction M hsplit y (c 0) 0 u x.1.ofLp := by
    linarith [hκ x]
  rw [heq_sub, vectorRbfQrStreamFunction, vectorRbfQrStreamFunction, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrhs : ∀ r : Fin (2 * n), |meridionalZonalCoords y u r| ≤ B :=
    abs_meridionalZonalCoords_le y hB
  let S_bas (c' : ℕ → ℝ) (ε' : ℝ) (j : Fin (2 * n)) : ℝ := ∑ k : Fin (2 * n + N₂),
    Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c') ε' j k *
      SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
        (SphericalHarmonic.vshModeOrder k.1) x.1.ofLp
  have hS0 (j : Fin (2 * n)) : |S_bas (c 0) 0 j| ≤ (μ₀ : ℝ) + 1 := by
    dsimp only [S_bas]
    let e : Fin (2 * n) ⊕ Fin N₂ ≃ Fin (2 * n + N₂) := finSumFinEquiv
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hL : (∑ i : Fin (2 * n), Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c 0)) 0 j
          (e (Sum.inl i)) * SphericalHarmonic.cartesianRealHarmonic
          (SphericalHarmonic.vshModeDegree (e (Sum.inl i)).1)
          (SphericalHarmonic.vshModeOrder (e (Sum.inl i)).1) x.1.ofLp) =
        SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp := by
      rw [Finset.sum_eq_single j]
      · have hfin : e (Sum.inl j) = Fin.castAdd N₂ j := rfl
        rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_eq, one_mul]; rfl
      · intro i _ hi
        have hfin : e (Sum.inl i) = Fin.castAdd N₂ i := rfl
        rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_ne hi.symm, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hR : (∑ i : Fin N₂, Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c 0)) 0 j
          (e (Sum.inr i)) * SphericalHarmonic.cartesianRealHarmonic
          (SphericalHarmonic.vshModeDegree (e (Sum.inr i)).1)
          (SphericalHarmonic.vshModeOrder (e (Sum.inr i)).1) x.1.ofLp) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfin : e (Sum.inr i) = Fin.natAdd (2 * n) i := rfl
      have h0 : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i = 0 := by
        have hid := Matrix.rbfQrEtilde_zero μ₀ N₂
        have hre : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i =
            Matrix.rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ 0 (finCongr hsize j) i := by
          simp [Matrix.rbfQrEtilde_apply, hsize]
        rw [hre, hid, Matrix.zero_apply]
      rw [hfin, Matrix.rbfQrBtilde_apply_natAdd, Matrix.hadamard_apply, h0, mul_zero, zero_mul]
    rw [hL, hR, add_zero]
    have hdeg : SphericalHarmonic.vshModeDegree j.1 ≤ μ₀ :=
      SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (hsize ▸ j.2)
    refine (hY_bd _ _ x).trans ?_
    exact_mod_cast Nat.add_le_add_right hdeg 1
  have hS_diff (j : Fin (2 * n)) : |S_bas (c ε) ε j - S_bas (c 0) 0 j| ≤ C_mat * ε ^ 2 := by
    dsimp only [S_bas]
    let e : Fin (2 * n) ⊕ Fin N₂ ≃ Fin (2 * n + N₂) := finSumFinEquiv
    have heq0 : (∑ k : Fin (2 * n + N₂),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c 0)) 0 j k *
            SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
              (SphericalHarmonic.vshModeOrder k.1) x.1.ofLp) =
        SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have hL : (∑ i : Fin (2 * n), Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c 0)) 0 j
            (e (Sum.inl i)) * SphericalHarmonic.cartesianRealHarmonic
            (SphericalHarmonic.vshModeDegree (e (Sum.inl i)).1)
            (SphericalHarmonic.vshModeOrder (e (Sum.inl i)).1) x.1.ofLp) =
          SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree j.1)
            (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp := by
        rw [Finset.sum_eq_single j]
        · have hfin : e (Sum.inl j) = Fin.castAdd N₂ j := rfl
          rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_eq, one_mul]; rfl
        · intro i _ hi
          have hfin : e (Sum.inl i) = Fin.castAdd N₂ i := rfl
          rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_ne hi.symm, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hR : (∑ i : Fin N₂, Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c 0)) 0 j
            (e (Sum.inr i)) * SphericalHarmonic.cartesianRealHarmonic
            (SphericalHarmonic.vshModeDegree (e (Sum.inr i)).1)
            (SphericalHarmonic.vshModeOrder (e (Sum.inr i)).1) x.1.ofLp) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hfin : e (Sum.inr i) = Fin.natAdd (2 * n) i := rfl
        have h0 : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i = 0 := by
          have hid := Matrix.rbfQrEtilde_zero μ₀ N₂
          have hre : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i =
              Matrix.rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ 0 (finCongr hsize j) i := by
            simp [Matrix.rbfQrEtilde_apply, hsize]
          rw [hre, hid, Matrix.zero_apply]
        rw [hfin, Matrix.rbfQrBtilde_apply_natAdd, Matrix.hadamard_apply, h0, mul_zero, zero_mul]
      rw [hL, hR, add_zero]
    rw [heq0, ← e.sum_comp, Fintype.sum_sum_type]
    have hL : (∑ i : Fin (2 * n), Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y (c ε)) ε j
          (e (Sum.inl i)) * SphericalHarmonic.cartesianRealHarmonic
          (SphericalHarmonic.vshModeDegree (e (Sum.inl i)).1)
          (SphericalHarmonic.vshModeOrder (e (Sum.inl i)).1) x.1.ofLp) =
        SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp := by
      rw [Finset.sum_eq_single j]
      · have hfin : e (Sum.inl j) = Fin.castAdd N₂ j := rfl
        rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_eq, one_mul]; rfl
      · intro i _ hi
        have hfin : e (Sum.inl i) = Fin.castAdd N₂ i := rfl
        rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_ne hi.symm, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hL, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum
      (g := fun i : Fin N₂ ↦
        (2 * c_hi / c_lo) * (|((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
            Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j i| *
          (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2) * ε ^ 2)
      fun i _ ↦ ?_).trans ?_
    · have hfin : e (Sum.inr i) = Fin.natAdd (2 * n) i := rfl
      have hdeg : (e (Sum.inr i)).1 = 2 * n + i.1 := rfl
      rw [abs_mul, hdeg, hfin, Matrix.rbfQrBtilde_apply_natAdd, Matrix.hadamard_apply, abs_mul]
      have h1 := abs_inv_leftSquareBlock_mul_rightRectBlock_le hsize hsplit hy hc_lo_pos
        hε_lo hε_hi j i
      have he_le : |Matrix.rbfQrEtilde (2 * n) N₂ ε j i| ≤ ε ^ 2 := by
        have hre : Matrix.rbfQrEtilde (2 * n) N₂ ε j i =
            Matrix.rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε (finCongr hsize j) i := by
          simp [Matrix.rbfQrEtilde_apply, hsize]
        rw [hre]; exact Matrix.abs_rbfQrEtilde_le_sq hε1 (finCongr hsize j) i
      have h2 : |SphericalHarmonic.cartesianRealHarmonic
          (SphericalHarmonic.vshModeDegree (2 * n + i.1))
          (SphericalHarmonic.vshModeOrder (2 * n + i.1)) x.1.ofLp| ≤
          (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2 := by
        refine (hY_bd _ _ x).trans ?_
        have hnn : (1 : ℝ) ≤ ((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (SphericalHarmonic.vshModeDegree (2 * n + i.1))]
        exact le_self_pow₀ hnn (by decide)
      calc _ ≤ ((2 * c_hi / c_lo) * |((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
              Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j i| * ε ^ 2) *
            (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2 := by gcongr
        _ = (2 * c_hi / c_lo) * (|((Matrix.leftSquareBlock (vshNodalPureB M hsplit y))⁻¹ *
              Matrix.rightRectBlock (vshNodalPureB M hsplit y)) j i| *
              (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2) * ε ^ 2 := by
            ring
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (hcTerm_le j) (sq_nonneg ε)
  have hterm (j : Fin (2 * n)) :
      |vectorRbfQrCoeffs M hsplit y (c ε) ε u j * S_bas (c ε) ε j -
          vectorRbfQrCoeffs M hsplit y (c 0) 0 u j * S_bas (c 0) 0 j| ≤
        ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) * B * ε ^ 2 := by
    have hw_diff :
        |vectorRbfQrCoeffs M hsplit y (c ε) ε u j - vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| ≤
          2 * K * K * (C_mat * ε ^ 2) * B := by
      have heq_mv :
          vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j =
            (((rbfQrCollocMatrix M hsplit y (c ε) ε)⁻¹ - A₀⁻¹) *ᵥ
              meridionalZonalCoords y u) j := by
        rw [vectorRbfQrCoeffs_def, vectorRbfQrCoeffs_def, Matrix.sub_mulVec]; rfl
      rw [heq_mv]; exact hdiff_inv (meridionalZonalCoords y u) B hBnn hrhs j
    have hw0 : |vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| ≤ C₀ * B :=
      hA₀_inv_bd (meridionalZonalCoords y u) hBnn hrhs j
    have hw_eps : |vectorRbfQrCoeffs M hsplit y (c ε) ε u j| ≤ (C₀ + K) * B := by
      have h1 : |vectorRbfQrCoeffs M hsplit y (c ε) ε u j| ≤
          |vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| +
            |vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
              vectorRbfQrCoeffs M hsplit y (c 0) 0 u j| := by
        simpa using abs_add_le (vectorRbfQrCoeffs M hsplit y (c 0) 0 u j)
          (vectorRbfQrCoeffs M hsplit y (c ε) ε u j - vectorRbfQrCoeffs M hsplit y (c 0) 0 u j)
      have h2 : 2 * K * K * (C_mat * ε ^ 2) * B ≤ K * B := by
        calc 2 * K * K * (C_mat * ε ^ 2) * B = 2 * K * (K * (C_mat * ε ^ 2)) * B := by ring
          _ ≤ 2 * K * (1 / 2) * B := by gcongr
          _ = K * B := by ring
      linarith
    have hid : vectorRbfQrCoeffs M hsplit y (c ε) ε u j * S_bas (c ε) ε j -
          vectorRbfQrCoeffs M hsplit y (c 0) 0 u j * S_bas (c 0) 0 j =
        (vectorRbfQrCoeffs M hsplit y (c ε) ε u j -
            vectorRbfQrCoeffs M hsplit y (c 0) 0 u j) * S_bas (c 0) 0 j +
          vectorRbfQrCoeffs M hsplit y (c ε) ε u j * (S_bas (c ε) ε j - S_bas (c 0) 0 j) := by
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (2 * K * K * (C_mat * ε ^ 2) * B) * ((μ₀ : ℝ) + 1) +
            ((C₀ + K) * B) * (C_mat * ε ^ 2) := by
          gcongr
          · exact hS0 j
          · exact hS_diff j
      _ = ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) * B * ε ^ 2 := by ring
  calc ∑ j : Fin (2 * n), _
      ≤ ∑ _j : Fin (2 * n),
          ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) * B * ε ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((2 * n : ℕ) : ℝ) *
          (((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) * B * ε ^ 2) := by simp
    _ ≤ C_sf * B * ε ^ 2 := by
        have hBε : 0 ≤ B * ε ^ 2 := mul_nonneg hBnn (sq_nonneg ε)
        have hC_ge : ((2 * n : ℕ) : ℝ) *
            ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) ≤ C_sf := by
          dsimp only [C_sf]; linarith
        calc ((2 * n : ℕ) : ℝ) *
              (((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat) * B * ε ^ 2)
            = (((2 * n : ℕ) : ℝ) *
                ((2 * K * K * C_mat) * ((μ₀ : ℝ) + 1) + (C₀ + K) * C_mat)) * (B * ε ^ 2) := by
              ring
          _ ≤ C_sf * (B * ε ^ 2) := mul_le_mul_of_nonneg_right hC_ge hBε
          _ = C_sf * B * ε ^ 2 := by ring

/-! ## Section 4: Table 1 Kernel Specializations (MQ, IMQ, IQ, GA) -/

/-- Vector RBF-QR flat-limit convergence theorem specialized to the **Multiquadric (MQ)** kernel. -/
theorem exists_delta_vectorRbfQr_flat_limit_mq {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ {ε : ℝ}, |ε| ≤ δ →
        IsUnit (rbfQrCollocMatrix M hsplit y (fun μ ↦ mqSphericalCoeff μ ε) ε).det) ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ mqSphericalCoeff μ ε) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2) ∧
      (∀ (u : Fin n → Fin 3 → ℝ) (x : S2),
        Tendsto (fun ε : ℝ ↦ vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ mqSphericalCoeff μ ε) ε u x.1.ofLp)
          (𝓝 0) (𝓝 (SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp))) :=
  exists_delta_vectorRbfQr_flat_limit hμM hsize hsplit hy (c := fun ε μ ↦ mqSphericalCoeff μ ε)
    (fun μ _ _ ↦ continuousAt_mqSphericalCoeff_zero μ)
    (fun μ _ _ ↦ mqSphericalCoeff_ne_zero μ 0)

/-- Vector RBF-QR flat-limit convergence theorem specialized to the **Inverse Multiquadric (IMQ)**
kernel. -/
theorem exists_delta_vectorRbfQr_flat_limit_imq {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ {ε : ℝ}, |ε| ≤ δ →
        IsUnit (rbfQrCollocMatrix M hsplit y (fun μ ↦ imqSphericalCoeff μ ε) ε).det) ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ imqSphericalCoeff μ ε) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2) ∧
      (∀ (u : Fin n → Fin 3 → ℝ) (x : S2),
        Tendsto (fun ε : ℝ ↦ vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ imqSphericalCoeff μ ε) ε u x.1.ofLp)
          (𝓝 0) (𝓝 (SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp))) :=
  exists_delta_vectorRbfQr_flat_limit hμM hsize hsplit hy (c := fun ε μ ↦ imqSphericalCoeff μ ε)
    (fun μ _ _ ↦ continuousAt_imqSphericalCoeff_zero μ)
    (fun μ _ _ ↦ imqSphericalCoeff_ne_zero μ 0)

/-- Vector RBF-QR flat-limit convergence theorem specialized to the **Inverse Quadratic (IQ)**
kernel. -/
theorem exists_delta_vectorRbfQr_flat_limit_iq {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ {ε : ℝ}, |ε| ≤ δ →
        IsUnit (rbfQrCollocMatrix M hsplit y (fun μ ↦ iqSphericalCoeff μ ε) ε).det) ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ iqSphericalCoeff μ ε) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2) ∧
      (∀ (u : Fin n → Fin 3 → ℝ) (x : S2),
        Tendsto (fun ε : ℝ ↦ vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ iqSphericalCoeff μ ε) ε u x.1.ofLp)
          (𝓝 0) (𝓝 (SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp))) :=
  exists_delta_vectorRbfQr_flat_limit hμM hsize hsplit hy (c := fun ε μ ↦ iqSphericalCoeff μ ε)
    (fun μ _ _ ↦ continuousAt_iqSphericalCoeff_zero μ)
    (fun μ _ _ ↦ iqSphericalCoeff_ne_zero μ 0)

/-- Vector RBF-QR flat-limit convergence theorem specialized to the **Gaussian (GA)** kernel
(using the continuous even extension `gaSphericalCoeff μ |ε|`, equal to `gaSphericalCoeff μ ε`
for all `ε ≥ 0`). -/
theorem exists_delta_vectorRbfQr_flat_limit_ga {μ₀ M n N₂ : ℕ} (hμM : μ₀ ≤ M)
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ {ε : ℝ}, |ε| ≤ δ →
        IsUnit (rbfQrCollocMatrix M hsplit y (fun μ ↦ gaSphericalCoeff μ |ε|) ε).det) ∧
      (∀ {ε : ℝ}, |ε| ≤ δ → ∀ (u : Fin n → Fin 3 → ℝ) {B : ℝ}, 0 ≤ B →
        (∀ i, ‖(WithLp.toLp 2 (u i) : E3)‖ ≤ B) → ∀ x : S2,
        ‖(WithLp.toLp 2 (vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ gaSphericalCoeff μ |ε|) ε u x.1.ofLp -
          SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp) : E3)‖ ≤ C * B * ε ^ 2) ∧
      (∀ (u : Fin n → Fin 3 → ℝ) (x : S2),
        Tendsto (fun ε : ℝ ↦ vectorRbfQrInterpolant M hsplit y
            (fun μ ↦ gaSphericalCoeff μ |ε|) ε u x.1.ofLp)
          (𝓝 0) (𝓝 (SphericalHarmonic.vshInterpolant μ₀ y hy u x.1.ofLp))) :=
  exists_delta_vectorRbfQr_flat_limit hμM hsize hsplit hy
    (c := fun ε μ ↦ gaSphericalCoeff μ |ε|)
    (fun μ _ _ ↦ continuousAt_gaSphericalCoeff_abs_zero μ)
    (fun μ _ _ ↦ by simpa only [abs_zero] using gaSphericalCoeff_ne_zero μ 0)

end RadialBasis

end

end Papers.arxiv_2001_04557
