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

public import Papers.arxiv_2001_04557.MatrixFactorization
public import Papers.arxiv_2001_04557.VectorSphericalHarmonics

/-!
# Meridional/Zonal VSH Components, Evaluation Matrices, and Nodal Unisolvence on $\mathbb{S}^2$

Formalizes the meridional and zonal divergence-free vector spherical harmonic components
$G_\mu^\nu, H_\mu^\nu$, the evaluation matrix $Y(\mathbf{x})$ and nodal matrix $V_{\mu_0}$,
orthogonal tangent-frame invariance of unisolvence, unique smooth VSH interpolation, the bridge to
`Matrix.leftSquareBlock`, and a concrete 4-node unisolvent witness on $\mathbb{S}^2$ at degree
$\mu_0 = 2$ from Sections 2.3 and 3 of Drake & Wright (`arXiv:2001.04557v2`).

## Main declarations

* `SphericalHarmonic.meridionalDivFreeVSH`, `SphericalHarmonic.zonalDivFreeVSH`,
  `SphericalHarmonic.vshEvalMatrixY`, `SphericalHarmonic.vshNodalMatrix`,
  `SphericalHarmonic.vshScaledMatrixB`: meridional/zonal VSH components and evaluation matrices.
* `SphericalHarmonic.IsDivFreeVSHUnisolvent`,
  `SphericalHarmonic.isFrameDivFreeVSHUnisolvent_iff_isDivFreeVSHUnisolvent`,
  `SphericalHarmonic.isDivFreeVSHUnisolvent_iff_isUnit_det`,
  `SphericalHarmonic.isUnit_det_leftSquareBlock_vshScaledMatrixB`: frame-invariant nodal
  unisolvence and invertibility of the leading square block of $B$.
* `SphericalHarmonic.vshExpansion`, `SphericalHarmonic.vshInterpolant`,
  `SphericalHarmonic.fourSphereNodes`, `SphericalHarmonic.isDivFreeVSHUnisolvent_fourSphereNodes`:
  unique smooth VSH interpolant and 4-node rational witness on $\mathbb{S}^2$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Sections 2.3 & 3 (Eq. (12) and Eqs. (19)–(23)).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557
open _root_.SphericalHarmonic

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 3: Meridional/Zonal Components, Matrices $Y$ and $V_{\mu_0}$, and Unisolvence -/

/-- General-frame first tangent component $a \cdot \mathbf{w}_\mu^\nu(x)$ of `divFreeVSH`. -/
def frameMeridionalDivFreeVSH (a : Fin 3 → ℝ) (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct a (divFreeVSH μ ν x)
theorem frameMeridionalDivFreeVSH_def (a : Fin 3 → ℝ) (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    frameMeridionalDivFreeVSH a μ ν x = dotProduct a (divFreeVSH μ ν x) := by rfl
/-- General-frame second tangent component $b \cdot \mathbf{w}_\mu^\nu(x)$ of `divFreeVSH`. -/
def frameZonalDivFreeVSH (b : Fin 3 → ℝ) (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct b (divFreeVSH μ ν x)
theorem frameZonalDivFreeVSH_def (b : Fin 3 → ℝ) (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    frameZonalDivFreeVSH b μ ν x = dotProduct b (divFreeVSH μ ν x) := by rfl
/-- Meridional component $G_\mu^\nu(\mathbf{x}) = \mathbf{d}_{\mathbf{x}}^\mathrm{T}
\mathbf{w}_\mu^\nu(\mathbf{x})$. -/
def meridionalDivFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  frameMeridionalDivFreeVSH (TangentialCalculus.meridionalVec x) μ ν x
theorem meridionalDivFreeVSH_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : meridionalDivFreeVSH μ ν x =
    dotProduct (TangentialCalculus.meridionalVec x) (divFreeVSH μ ν x) := by rfl
/-- Zonal component $H_\mu^\nu(\mathbf{x}) = \mathbf{e}_{\mathbf{x}}^\mathrm{T}
\mathbf{w}_\mu^\nu(\mathbf{x})$. -/
def zonalDivFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  frameZonalDivFreeVSH (TangentialCalculus.zonalVec x) μ ν x
theorem zonalDivFreeVSH_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    zonalDivFreeVSH μ ν x = dotProduct (TangentialCalculus.zonalVec x) (divFreeVSH μ ν x) := by rfl
@[simp, grind =] theorem meridionalDivFreeVSH_zero_left (ν : ℤ) (x : Fin 3 → ℝ) :
    meridionalDivFreeVSH 0 ν x = 0 := by simp [meridionalDivFreeVSH_def]
@[simp, grind =] theorem zonalDivFreeVSH_zero_left (ν : ℤ) (x : Fin 3 → ℝ) :
    zonalDivFreeVSH 0 ν x = 0 := by simp [zonalDivFreeVSH_def]
/-- Tangent-frame expansion of `divFreeVSH μ ν x` in any orthonormal sphere tangent frame. -/
theorem divFreeVSH_eq_frameMeridional_add_zonal {x a b : Fin 3 → ℝ}
    (hf : TangentialCalculus.IsSphereTangentFrame x a b) (μ : ℕ) (ν : ℤ) : divFreeVSH μ ν x =
      frameMeridionalDivFreeVSH a μ ν x • a + frameZonalDivFreeVSH b μ ν x • b :=
  ((hf.dotProduct_eq_zero_iff_expansion (divFreeVSH μ ν x)).mp
    (dotProduct_self_divFreeVSH μ ν x)).symm
/-- Standard meridional/zonal tangent expansion of `divFreeVSH μ ν x`. -/
theorem divFreeVSH_eq_meridional_add_zonal {x : Fin 3 → ℝ}
    (hx : TangentialCalculus.IsUnitNormal x) (μ : ℕ) (ν : ℤ) :
    divFreeVSH μ ν x = meridionalDivFreeVSH μ ν x • TangentialCalculus.meridionalVec x +
      zonalDivFreeVSH μ ν x • TangentialCalculus.zonalVec x :=
  divFreeVSH_eq_frameMeridional_add_zonal
    (TangentialCalculus.isSphereTangentFrame_meridional_zonal hx) μ ν
/-- General-frame `M(M + 2) × 2` mode-evaluation matrix $Y$ at `x`. -/
def vshFrameEvalMatrixY (M : ℕ) (a b x : Fin 3 → ℝ) : Matrix (Fin (M * (M + 2))) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ Fin.cases (frameMeridionalDivFreeVSH a (vshModeDegree k.1)
    (vshModeOrder k.1) x) (fun _ ↦ frameZonalDivFreeVSH b (vshModeDegree k.1)
      (vshModeOrder k.1) x) j
theorem vshFrameEvalMatrixY_def (M : ℕ) (a b x : Fin 3 → ℝ) :
    vshFrameEvalMatrixY M a b x = Matrix.of fun k j ↦ Fin.cases
      (frameMeridionalDivFreeVSH a (vshModeDegree k.1) (vshModeOrder k.1) x)
      (fun _ ↦ frameZonalDivFreeVSH b (vshModeDegree k.1) (vshModeOrder k.1) x) j := by rfl
@[simp, grind =] theorem vshFrameEvalMatrixY_apply_zero (M : ℕ) (a b x : Fin 3 → ℝ)
    (k : Fin (M * (M + 2))) : vshFrameEvalMatrixY M a b x k 0 =
      frameMeridionalDivFreeVSH a (vshModeDegree k.1) (vshModeOrder k.1) x := by rfl
@[simp, grind =] theorem vshFrameEvalMatrixY_apply_one (M : ℕ) (a b x : Fin 3 → ℝ)
    (k : Fin (M * (M + 2))) : vshFrameEvalMatrixY M a b x k 1 =
      frameZonalDivFreeVSH b (vshModeDegree k.1) (vshModeOrder k.1) x := by rfl
/-- Standard `M(M + 2) × 2` meridional/zonal VSH mode-evaluation matrix $Y$ at `x`. -/
def vshEvalMatrixY (M : ℕ) (x : Fin 3 → ℝ) : Matrix (Fin (M * (M + 2))) (Fin 2) ℝ :=
  vshFrameEvalMatrixY M (TangentialCalculus.meridionalVec x) (TangentialCalculus.zonalVec x) x
theorem vshEvalMatrixY_def (M : ℕ) (x : Fin 3 → ℝ) : vshEvalMatrixY M x = vshFrameEvalMatrixY M
    (TangentialCalculus.meridionalVec x) (TangentialCalculus.zonalVec x) x := by rfl
@[simp, grind =] theorem vshEvalMatrixY_apply_zero (M : ℕ) (x : Fin 3 → ℝ)
    (k : Fin (M * (M + 2))) : vshEvalMatrixY M x k 0 =
      meridionalDivFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x := by rfl
@[simp, grind =] theorem vshEvalMatrixY_apply_one (M : ℕ) (x : Fin 3 → ℝ)
    (k : Fin (M * (M + 2))) : vshEvalMatrixY M x k 1 =
      zonalDivFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x := by rfl
/-- Right multiplication of `vshFrameEvalMatrixY M a b x` by `[a b]ᵀ` recovers `divFreeVSH`. -/
theorem vshFrameEvalMatrixY_mul_transpose_tangentBasisMatrix {x a b : Fin 3 → ℝ}
    (hf : TangentialCalculus.IsSphereTangentFrame x a b) (M : ℕ) (k : Fin (M * (M + 2))) :
    (vshFrameEvalMatrixY M a b x * (TangentialCalculus.tangentBasisMatrix a b)ᵀ) k =
      divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x := by
  ext c; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
    TangentialCalculus.tangentBasisMatrix_apply_zero,
    TangentialCalculus.tangentBasisMatrix_apply_one]
  change frameMeridionalDivFreeVSH a (vshModeDegree k.1) (vshModeOrder k.1) x * a c +
      frameZonalDivFreeVSH b (vshModeDegree k.1) (vshModeOrder k.1) x * b c = _
  have h := congrFun (divFreeVSH_eq_frameMeridional_add_zonal hf
    (vshModeDegree k.1) (vshModeOrder k.1)) c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h; linarith
/-- Frame-generalized `2n × M(M + 2)` nodal divergence-free VSH interpolation matrix. -/
def vshFrameNodalMatrix (M : ℕ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    Matrix (Fin (2 * n)) (Fin (M * (M + 2))) ℝ :=
  Matrix.of fun r k ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    if r.1 % 2 = 0 then
      frameMeridionalDivFreeVSH (a i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp
    else frameZonalDivFreeVSH (b i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp
theorem vshFrameNodalMatrix_def (M : ℕ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    vshFrameNodalMatrix M y a b = Matrix.of fun r k ↦
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      if r.1 % 2 = 0 then
        frameMeridionalDivFreeVSH (a i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp
      else frameZonalDivFreeVSH (b i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp := by
  rfl
@[simp, grind =] theorem vshFrameNodalMatrix_apply_even (M : ℕ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (i : Fin n) (k : Fin (M * (M + 2))) :
    vshFrameNodalMatrix M y a b ⟨2 * i.1, by omega⟩ k =
      frameMeridionalDivFreeVSH (a i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp := by
  have hi : (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
    ext; change (2 * i.1) / 2 = i.1; omega
  rw [vshFrameNodalMatrix_def, Matrix.of_apply]; dsimp only
  rw [ite_eq_left (by omega : (2 * i.1) % 2 = 0), hi]
@[simp, grind =] theorem vshFrameNodalMatrix_apply_odd (M : ℕ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (i : Fin n) (k : Fin (M * (M + 2))) :
    vshFrameNodalMatrix M y a b ⟨2 * i.1 + 1, by omega⟩ k =
      frameZonalDivFreeVSH (b i) (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp := by
  have hi : (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
    ext; change (2 * i.1 + 1) / 2 = i.1; omega
  rw [vshFrameNodalMatrix_def, Matrix.of_apply]; dsimp only
  rw [ite_eq_right (by omega : (2 * i.1 + 1) % 2 ≠ 0), hi]
/-- Standard `2n × M(M + 2)` nodal divergence-free VSH evaluation matrix `V_M(y)`. -/
def vshNodalMatrix (M : ℕ) {n : ℕ} (y : Fin n → S2) :
    Matrix (Fin (2 * n)) (Fin (M * (M + 2))) ℝ :=
  vshFrameNodalMatrix M y (fun i ↦ TangentialCalculus.meridionalVec (y i).1.ofLp)
    (fun i ↦ TangentialCalculus.zonalVec (y i).1.ofLp)
theorem vshNodalMatrix_def (M : ℕ) {n : ℕ} (y : Fin n → S2) : vshNodalMatrix M y =
    vshFrameNodalMatrix M y (fun i ↦ TangentialCalculus.meridionalVec (y i).1.ofLp)
      (fun i ↦ TangentialCalculus.zonalVec (y i).1.ofLp) := by rfl
@[simp, grind =] theorem vshNodalMatrix_apply_even (M : ℕ) {n : ℕ} (y : Fin n → S2) (i : Fin n)
    (k : Fin (M * (M + 2))) : vshNodalMatrix M y ⟨2 * i.1, by omega⟩ k =
      meridionalDivFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp := by
  rw [vshNodalMatrix_def, vshFrameNodalMatrix_apply_even]; rfl
@[simp, grind =] theorem vshNodalMatrix_apply_odd (M : ℕ) {n : ℕ} (y : Fin n → S2) (i : Fin n)
    (k : Fin (M * (M + 2))) : vshNodalMatrix M y ⟨2 * i.1 + 1, by omega⟩ k =
      zonalDivFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp := by
  rw [vshNodalMatrix_def, vshFrameNodalMatrix_apply_odd]; rfl
/-- Column-scaled `2n × M(M + 2)` VSH coefficient matrix `B` weighted by `c μ * ω(ν)`. -/
def vshScaledMatrixB (M : ℕ) {n : ℕ} (y : Fin n → S2) (c : ℕ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (M * (M + 2))) ℝ :=
  vshNodalMatrix M y * Matrix.diagonal fun k : Fin (M * (M + 2)) ↦
    c (vshModeDegree k.1) * halvedOrderWeight (vshModeOrder k.1)
theorem vshScaledMatrixB_def (M : ℕ) {n : ℕ} (y : Fin n → S2) (c : ℕ → ℝ) :
    vshScaledMatrixB M y c = vshNodalMatrix M y * Matrix.diagonal fun k : Fin (M * (M + 2)) ↦
      c (vshModeDegree k.1) * halvedOrderWeight (vshModeOrder k.1) := by rfl
@[simp, grind =] theorem vshScaledMatrixB_apply (M : ℕ) {n : ℕ} (y : Fin n → S2) (c : ℕ → ℝ)
    (r : Fin (2 * n)) (k : Fin (M * (M + 2))) :
    vshScaledMatrixB M y c r k = vshNodalMatrix M y r k *
      (c (vshModeDegree k.1) * halvedOrderWeight (vshModeOrder k.1)) := by
  simp [vshScaledMatrixB_def]
/-- Frame-change `2 × 2` orthogonal transition matrix `T_j = [a₁ j  b₁ j]ᵀ * [a₂ j  b₂ j]`. -/
def tangentFrameChangeBlock (a₁ b₁ a₂ b₂ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (TangentialCalculus.tangentBasisMatrix a₁ b₁)ᵀ * TangentialCalculus.tangentBasisMatrix a₂ b₂
/-- Orthogonality of `tangentFrameChangeBlock`: `T * Tᵀ = 1` for two tangent frames at `y`. -/
theorem tangentFrameChangeBlock_mul_transpose {y a₁ b₁ a₂ b₂ : Fin 3 → ℝ}
    (h₁ : TangentialCalculus.IsSphereTangentFrame y a₁ b₁)
    (h₂ : TangentialCalculus.IsSphereTangentFrame y a₂ b₂) :
    tangentFrameChangeBlock a₁ b₁ a₂ b₂ * (tangentFrameChangeBlock a₁ b₁ a₂ b₂)ᵀ = 1 := by
  let B₁ := TangentialCalculus.tangentBasisMatrix a₁ b₁
  let B₂ := TangentialCalculus.tangentBasisMatrix a₂ b₂
  calc (B₁ᵀ * B₂) * (B₁ᵀ * B₂)ᵀ = B₁ᵀ * (B₂ * B₂ᵀ) * B₁ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = B₁ᵀ * TangentialCalculus.tangentProj y * B₁ := by
        rw [h₂.tangentBasisMatrix_mul_transpose_self]
    _ = B₁ᵀ * (B₁ * B₁ᵀ) * B₁ := by rw [h₁.tangentBasisMatrix_mul_transpose_self]
    _ = (B₁ᵀ * B₁) * (B₁ᵀ * B₁) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₁.transpose_tangentBasisMatrix_mul_self, Matrix.mul_one]
/-- Block-diagonal `2n × 2n` orthogonal matrix transforming `vshFrameNodalMatrix M y a₂ b₂` to
`vshFrameNodalMatrix M y a₁ b₁`. -/
def frameChangeBlockDiag {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Fin 3 → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r s ↦ if r.1 / 2 = s.1 / 2 then tangentFrameChangeBlock
      (a₁ ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩) (b₁ ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩)
      (a₂ ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩) (b₂ ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩)
      ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ ⟨s.1 % 2, Nat.mod_lt s.1 two_pos⟩ else 0
private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) : ∑ t : Fin (2 * n), f t =
    ∑ i : Fin n, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨i, p⟩ ↦ ⟨2 * i.1 + p.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩, ⟨t.1 % 2, Nat.mod_lt t.1 two_pos⟩)
      left_inv := fun ⟨i, p⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun t ↦ by ext; simp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; rfl
private lemma frameChangeBlockDiag_mul_transpose {n : ℕ} {y : Fin n → S2}
    {a₁ b₁ a₂ b₂ : Fin n → Fin 3 → ℝ}
    (h₁ : ∀ i, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a₁ i) (b₁ i))
    (h₂ : ∀ i, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a₂ i) (b₂ i)) :
    frameChangeBlockDiag a₁ b₁ a₂ b₂ * (frameChangeBlockDiag a₁ b₁ a₂ b₂)ᵀ = 1 := by
  ext r s; rw [Matrix.mul_apply, Matrix.one_apply, sum_fin_two_mul]
  set i₀ : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  set j₀ : Fin n := ⟨s.1 / 2, Nat.div_lt_of_lt_mul s.2⟩
  have hdiv_e (i : Fin n) : (2 * i.1) / 2 = i.1 := by omega
  have hmod_e (i : Fin n) : (2 * i.1) % 2 = 0 := by omega
  have hdiv_o (i : Fin n) : (2 * i.1 + 1) / 2 = i.1 := by omega
  have hmod_o (i : Fin n) : (2 * i.1 + 1) % 2 = 1 := by omega
  by_cases hij : i₀ = j₀
  · have hblock : ∑ i : Fin n, (frameChangeBlockDiag a₁ b₁ a₂ b₂ r ⟨2 * i.1, by omega⟩ *
          (frameChangeBlockDiag a₁ b₁ a₂ b₂)ᵀ ⟨2 * i.1, by omega⟩ s +
        frameChangeBlockDiag a₁ b₁ a₂ b₂ r ⟨2 * i.1 + 1, by omega⟩ *
          (frameChangeBlockDiag a₁ b₁ a₂ b₂)ᵀ ⟨2 * i.1 + 1, by omega⟩ s) =
        ∑ p : Fin 2, tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀) (b₂ i₀)
            ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ p * (tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀)
            (b₂ i₀))ᵀ p ⟨s.1 % 2, Nat.mod_lt s.1 two_pos⟩ := by
      rw [Finset.sum_eq_single i₀, Fin.sum_univ_two]
      · have hs : s.1 / 2 = i₀.1 := (congrArg Fin.val hij).symm
        change frameChangeBlockDiag a₁ b₁ a₂ b₂ r ⟨2 * i₀.1, by omega⟩ *
            frameChangeBlockDiag a₁ b₁ a₂ b₂ s ⟨2 * i₀.1, by omega⟩ +
          frameChangeBlockDiag a₁ b₁ a₂ b₂ r ⟨2 * i₀.1 + 1, by omega⟩ *
            frameChangeBlockDiag a₁ b₁ a₂ b₂ s ⟨2 * i₀.1 + 1, by omega⟩ = _
        simp only [frameChangeBlockDiag, Matrix.of_apply, hdiv_e, hdiv_o, hmod_e, hmod_o,
          show r.1 / 2 = i₀.1 from rfl, hs, ↓reduceIte]
        rw [show (⟨i₀.1, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i₀ by rfl]; rfl
      · intro i _ hi; simp [frameChangeBlockDiag, hdiv_e, hdiv_o,
          show r.1 / 2 ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    rw [hblock, ← Matrix.mul_apply, tangentFrameChangeBlock_mul_transpose (h₁ i₀) (h₂ i₀),
      Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hmod_ne : (⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ : Fin 2) ≠
          ⟨s.1 % 2, Nat.mod_lt s.1 two_pos⟩ := fun hm ↦ hrs <| by
        ext; have h1 : r.1 / 2 = s.1 / 2 := congrArg Fin.val hij
        have h2 : r.1 % 2 = s.1 % 2 := congrArg Fin.val hm; omega
      simp [hrs, hmod_ne]
  · rw [ite_eq_right fun h ↦ hij (by subst h; rfl)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hri : r.1 / 2 = i.1
    · simp [frameChangeBlockDiag, hdiv_e, hdiv_o,
        show s.1 / 2 ≠ i.1 from fun h ↦ hij (Fin.ext (by change r.1 / 2 = s.1 / 2; omega))]
    · simp [frameChangeBlockDiag, hdiv_e, hdiv_o, hri]
/-- **Frame-change matrix identity**: switching from `(a₂, b₂)` to `(a₁, b₁)` multiplies
`vshFrameNodalMatrix M y a₂ b₂` on the left by `frameChangeBlockDiag`. -/
theorem frameChangeBlockDiag_mul_vshFrameNodalMatrix (M : ℕ) {n : ℕ} {y : Fin n → S2}
    {a₁ b₁ a₂ b₂ : Fin n → Fin 3 → ℝ}
    (h₂ : ∀ i, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a₂ i) (b₂ i)) :
    frameChangeBlockDiag a₁ b₁ a₂ b₂ * vshFrameNodalMatrix M y a₂ b₂ =
      vshFrameNodalMatrix M y a₁ b₁ := by
  ext r k; rw [Matrix.mul_apply, sum_fin_two_mul]
  set i₀ : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  have hdiv_e (i : Fin n) : (2 * i.1) / 2 = i.1 := by omega
  have hmod_e (i : Fin n) : (2 * i.1) % 2 = 0 := by omega
  have hdiv_o (i : Fin n) : (2 * i.1 + 1) / 2 = i.1 := by omega
  have hmod_o (i : Fin n) : (2 * i.1 + 1) % 2 = 1 := by omega
  rw [Finset.sum_eq_single i₀]
  · simp only [frameChangeBlockDiag, Matrix.of_apply, hdiv_e, hdiv_o, hmod_e, hmod_o,
      show r.1 / 2 = i₀.1 from rfl, ↓reduceIte, vshFrameNodalMatrix_apply_even,
      vshFrameNodalMatrix_apply_odd]
    set p : Fin 2 := ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩
    have hw :=
      divFreeVSH_eq_frameMeridional_add_zonal (h₂ i₀) (vshModeDegree k.1) (vshModeOrder k.1)
    have hproj (v : Fin 3 → ℝ) :
        tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀) (b₂ i₀) p 0 * dotProduct (a₂ i₀) v +
          tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀) (b₂ i₀) p 1 * dotProduct (b₂ i₀) v =
        dotProduct (Fin.cases (a₁ i₀) (fun _ ↦ b₁ i₀) p)
          (dotProduct (a₂ i₀) v • a₂ i₀ + dotProduct (b₂ i₀) v • b₂ i₀) := by
      simp only [tangentFrameChangeBlock, Matrix.mul_apply, Matrix.transpose_apply,
        TangentialCalculus.tangentBasisMatrix_apply_zero,
        TangentialCalculus.tangentBasisMatrix_apply_one, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have heq0 (j : Fin 3) :
          TangentialCalculus.tangentBasisMatrix (a₁ i₀) (b₁ i₀) j 0 = a₁ i₀ j :=
        TangentialCalculus.tangentBasisMatrix_apply_zero _ _ _
      have heq1 (j : Fin 3) :
          TangentialCalculus.tangentBasisMatrix (a₁ i₀) (b₁ i₀) j 1 = b₁ i₀ j :=
        TangentialCalculus.tangentBasisMatrix_apply_one _ _ _
      by_cases hp : p = 0
      · rw [hp]; simp_rw [heq0]
        have h0 : Fin.cases (a₁ i₀) (fun _ ↦ b₁ i₀) (0 : Fin 2) = a₁ i₀ := rfl
        rw [h0]; simp [Fin.sum_univ_three, dotProduct]; ring
      · have hp1 : p = 1 := Fin.eq_one_of_ne_zero p hp
        rw [hp1]; simp_rw [heq1]
        have h1 : Fin.cases (a₁ i₀) (fun _ ↦ b₁ i₀) (1 : Fin 2) = b₁ i₀ := rfl
        rw [h1]; simp [Fin.sum_univ_three, dotProduct]; ring
    have hdot := hproj (divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i₀).1.ofLp)
    rw [← frameMeridionalDivFreeVSH_def, ← frameZonalDivFreeVSH_def, ← hw] at hdot
    change tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀) (b₂ i₀) p 0 *
        frameMeridionalDivFreeVSH (a₂ i₀) (vshModeDegree k.1) (vshModeOrder k.1) (y i₀).1.ofLp +
      tangentFrameChangeBlock (a₁ i₀) (b₁ i₀) (a₂ i₀) (b₂ i₀) p 1 *
        frameZonalDivFreeVSH (b₂ i₀) (vshModeDegree k.1) (vshModeOrder k.1) (y i₀).1.ofLp = _
    rw [hdot]
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
    · have hzero : Fin.cases (a₁ i₀) (fun _ ↦ b₁ i₀) p = a₁ i₀ := by
        rw [show p = 0 from Fin.ext hm]; rfl
      rw [hzero, vshFrameNodalMatrix_def, Matrix.of_apply]; dsimp only; rw [ite_eq_left hm]; rfl
    · have hsucc : Fin.cases (a₁ i₀) (fun _ ↦ b₁ i₀) p = b₁ i₀ := by
        rw [show p = 1 from Fin.ext hm]; rfl
      rw [hsucc, vshFrameNodalMatrix_def, Matrix.of_apply]
      dsimp only; rw [ite_eq_right (by omega : r.1 % 2 ≠ 0)]; rfl
  · intro i _ hi; simp [frameChangeBlockDiag, hdiv_e, hdiv_o,
      show r.1 / 2 ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
  · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
private lemma mulVecLin_bijective_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) : Function.Bijective A.mulVecLin := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨A⁻¹ *ᵥ w, ?_⟩⟩
  · simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using congrArg (A⁻¹ *ᵥ ·) huv
  · change A *ᵥ (A⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
/-- Nodal unisolvence of a sphere node set `y : Fin n → S2` for divergence-free vector spherical
harmonics of degree `≤ μ₀`. -/
def IsDivFreeVSHUnisolvent (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2) : Prop :=
  Function.Bijective (vshNodalMatrix μ₀ y).mulVecLin
theorem isDivFreeVSHUnisolvent_def (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2) :
    IsDivFreeVSHUnisolvent μ₀ y ↔ Function.Bijective (vshNodalMatrix μ₀ y).mulVecLin := Iff.rfl
/-- **Frame invariance of divergence-free VSH unisolvence**. -/
theorem isFrameDivFreeVSHUnisolvent_iff_isDivFreeVSHUnisolvent {μ₀ n : ℕ} (y : Fin n → S2)
    {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    Function.Bijective (vshFrameNodalMatrix μ₀ y a b).mulVecLin ↔
      IsDivFreeVSHUnisolvent μ₀ y := by
  let a₀ : Fin n → Fin 3 → ℝ := fun i ↦ TangentialCalculus.meridionalVec (y i).1.ofLp
  let b₀ : Fin n → Fin 3 → ℝ := fun i ↦ TangentialCalculus.zonalVec (y i).1.ofLp
  have h₀ : ∀ i, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a₀ i) (b₀ i) :=
    fun i ↦ TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere (y i)
  let C := frameChangeBlockDiag a b a₀ b₀
  have hC_bij : Function.Bijective C.mulVecLin := mulVecLin_bijective_of_isUnit_det
    (Matrix.isUnit_det_of_right_inverse (frameChangeBlockDiag_mul_transpose hf h₀))
  have hcomp : (vshFrameNodalMatrix μ₀ y a b).mulVecLin =
      C.mulVecLin.comp (vshNodalMatrix μ₀ y).mulVecLin := by
    rw [← frameChangeBlockDiag_mul_vshFrameNodalMatrix μ₀ h₀, Matrix.mulVecLin_mul]; rfl
  rw [isDivFreeVSHUnisolvent_def, hcomp, LinearMap.coe_comp]
  exact ⟨fun hb ↦ ⟨fun u v huv ↦ hb.1 (by simp [huv]), fun w ↦ by
    obtain ⟨u, hu⟩ := hb.2 (C.mulVecLin w); exact ⟨u, hC_bij.1 hu⟩⟩, fun hb ↦ hC_bij.comp hb⟩
/-- Determinant-unit characterization of `IsDivFreeVSHUnisolvent` when `2 * n = μ₀ * (μ₀ + 2)`. -/
theorem isDivFreeVSHUnisolvent_iff_isUnit_det {μ₀ n : ℕ} (hsize : 2 * n = μ₀ * (μ₀ + 2))
    (y : Fin n → S2) : IsDivFreeVSHUnisolvent μ₀ y ↔ IsUnit (Matrix.reindex
      (Equiv.refl (Fin (2 * n))) (finCongr hsize.symm) (vshNodalMatrix μ₀ y)).det := by
  let e := finCongr hsize.symm
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    Matrix.reindex (Equiv.refl (Fin (2 * n))) e (vshNodalMatrix μ₀ y)
  have hcomp : A.mulVecLin =
      (vshNodalMatrix μ₀ y).mulVecLin.comp (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap := by
    refine LinearMap.ext fun c ↦ funext fun r ↦ ?_
    change ∑ j : Fin (2 * n), vshNodalMatrix μ₀ y r (e.symm j) * c j =
      ∑ k : Fin (μ₀ * (μ₀ + 2)), vshNodalMatrix μ₀ y r k * c (e k)
    exact (e.sum_comp fun j : Fin (2 * n) ↦ vshNodalMatrix μ₀ y r (e.symm j) * c j).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [e.symm_apply_apply])
  have he_bij := (LinearEquiv.funCongrLeft ℝ ℝ e).bijective
  have hbij_iff : Function.Bijective (vshNodalMatrix μ₀ y).mulVecLin ↔
      Function.Bijective A.mulVecLin := by
    rw [hcomp, LinearMap.coe_comp]
    exact ⟨fun h ↦ h.comp he_bij, fun h ↦ ⟨fun u v huv ↦ by
        obtain ⟨u', rfl⟩ := he_bij.2 u; obtain ⟨v', rfl⟩ := he_bij.2 v
        exact congrArg _ (h.1 huv), fun w ↦ by obtain ⟨z, hz⟩ := h.2 w; exact ⟨_, hz⟩⟩⟩
  rw [isDivFreeVSHUnisolvent_def, hbij_iff]
  constructor
  · intro hbij
    let L : (Fin (2 * n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) := LinearEquiv.ofBijective A.mulVecLin hbij
    let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun i j ↦ L.symm (Pi.single j 1) i
    refine Matrix.isUnit_det_of_right_inverse (A := A) (B := B) ?_
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (L.apply_symm_apply (Pi.single j (1 : ℝ))) i
    change A.mulVecLin (L.symm (Pi.single j 1)) i = _ at h
    simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
  · exact mulVecLin_bijective_of_isUnit_det
/-- **Dimension constraint of unisolvence**:
`IsDivFreeVSHUnisolvent μ₀ y → 2 * n = μ₀ * (μ₀ + 2)`. -/
theorem two_mul_eq_of_isDivFreeVSHUnisolvent {μ₀ n : ℕ} {y : Fin n → S2}
    (hy : IsDivFreeVSHUnisolvent μ₀ y) : 2 * n = μ₀ * (μ₀ + 2) := by
  simpa using (LinearEquiv.ofBijective (vshNodalMatrix μ₀ y).mulVecLin hy).finrank_eq.symm
/-- **Distinctness of unisolvent nodes**: any `μ₀`-unisolvent node set is injective. -/
theorem injective_of_isDivFreeVSHUnisolvent {μ₀ n : ℕ} {y : Fin n → S2}
    (hy : IsDivFreeVSHUnisolvent μ₀ y) : Function.Injective y := by
  intro i j hij; by_contra hne
  have hrow0 : (vshNodalMatrix μ₀ y) ⟨2 * i.1, by omega⟩ =
      (vshNodalMatrix μ₀ y) ⟨2 * j.1, by omega⟩ := by
    ext k; rw [vshNodalMatrix_apply_even, vshNodalMatrix_apply_even, hij]
  let b : Fin (2 * n) → ℝ := fun r ↦ if r.1 = 2 * i.1 then 1 else 0
  obtain ⟨c, hc⟩ := hy.2 b
  have h0 := congrFun hc ⟨2 * i.1, by omega⟩; have h1 := congrFun hc ⟨2 * j.1, by omega⟩
  have heq_mul : (vshNodalMatrix μ₀ y).mulVecLin c ⟨2 * i.1, by omega⟩ =
      (vshNodalMatrix μ₀ y).mulVecLin c ⟨2 * j.1, by omega⟩ := by
    change dotProduct ((vshNodalMatrix μ₀ y) ⟨2 * i.1, by omega⟩) c =
      dotProduct ((vshNodalMatrix μ₀ y) ⟨2 * j.1, by omega⟩) c; rw [hrow0]
  rw [h0, h1] at heq_mul
  have hij_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  simp [b, hij_val.symm] at heq_mul
/-- Leading square block bridge with `MatrixFactorization`: invertibility of `leftSquareBlock` of
`vshScaledMatrixB M y c` when `IsDivFreeVSHUnisolvent μ₀ y` and `∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0`. -/
theorem isUnit_det_leftSquareBlock_vshScaledMatrixB {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ) (hc : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0) :
    IsUnit (Matrix.leftSquareBlock (N₁ := 2 * n) (N₂ := N₂) (Matrix.reindex
      (Equiv.refl (Fin (2 * n))) (finCongr hsplit) (vshScaledMatrixB M y c))).det := by
  let Vsq : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsize.symm) (vshNodalMatrix μ₀ y)
  let D : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.diagonal fun i : Fin (2 * n) ↦
    c (vshModeDegree i.1) * halvedOrderWeight (vshModeOrder i.1)
  have heq : Matrix.leftSquareBlock (N₁ := 2 * n) (N₂ := N₂)
      (Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsplit) (vshScaledMatrixB M y c)) =
      Vsq * D := by
    ext i j; have hi := i.2
    simp only [Matrix.leftSquareBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, vshScaledMatrixB, Matrix.mul_diagonal, Vsq, D]
    have hnd : vshNodalMatrix M y i ⟨j.1, by omega⟩ = vshNodalMatrix μ₀ y i ⟨j.1, by omega⟩ := by
      let idx : Fin n := ⟨i.1 / 2, Nat.div_lt_of_lt_mul hi⟩
      rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · have him : i = ⟨2 * idx.1, by change 2 * (i.1 / 2) < 2 * n; omega⟩ :=
          Fin.ext (by change i.1 = 2 * (i.1 / 2); omega)
        rw [him, vshNodalMatrix_apply_even, vshNodalMatrix_apply_even]
      · have him : i = ⟨2 * idx.1 + 1, by change 2 * (i.1 / 2) + 1 < 2 * n; omega⟩ :=
          Fin.ext (by change i.1 = 2 * (i.1 / 2) + 1; omega)
        rw [him, vshNodalMatrix_apply_odd, vshNodalMatrix_apply_odd]
    exact congrArg (· * (c (vshModeDegree j.1) * halvedOrderWeight (vshModeOrder j.1))) hnd
  rw [heq, Matrix.det_mul]; refine ((isDivFreeVSHUnisolvent_iff_isUnit_det hsize y).mp hy).mul ?_
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _; exact mul_ne_zero (hc _ (one_le_vshModeDegree i.1)
    (lt_mul_add_two_iff_vshModeDegree_le.mp (hsize ▸ i.2))) (halvedOrderWeight_pos _).ne'
/-- The degree-`≤ μ₀` divergence-free VSH expansion of coefficients `c`. -/
def vshExpansion (μ₀ : ℕ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ k : Fin (μ₀ * (μ₀ + 2)), c k • divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x
theorem vshExpansion_def (μ₀ : ℕ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ) (x : Fin 3 → ℝ) :
    vshExpansion μ₀ c x =
      ∑ k : Fin (μ₀ * (μ₀ + 2)), c k • divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x := by
  rfl
/-- Global $C^\infty$ smoothness of `vshExpansion μ₀ c` on `Fin 3 → ℝ`. -/
theorem contDiff_vshExpansion (μ₀ : ℕ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vshExpansion μ₀ c) :=
  ContDiff.sum fun k _ ↦ (contDiff_divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1)).const_smul _
@[simp, grind =] theorem dotProduct_self_vshExpansion (μ₀ : ℕ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ)
    (x : Fin 3 → ℝ) : dotProduct x (vshExpansion μ₀ c x) = 0 := by
  rw [vshExpansion_def, dotProduct_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [dotProduct_smul, dotProduct_self_divFreeVSH, smul_zero]
/-- Exact surface divergence-freeness of `vshExpansion μ₀ c` on $\mathbb{S}^2$. -/
@[simp, grind =] theorem vecSurfaceDiv_vshExpansion_sphere (μ₀ : ℕ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ)
    (x : S2) : TangentialCalculus.vecSurfaceDiv x.1.ofLp (vshExpansion μ₀ c) x.1.ofLp = 0 := by
  have heq : vshExpansion μ₀ c = TangentialCalculus.surfaceCurl
      (fun y ↦ ∑ k : Fin (μ₀ * (μ₀ + 2)),
        c k * cartesianRealHarmonic (vshModeDegree k.1) (vshModeOrder k.1) y) := by
    funext y; rw [vshExpansion_def]
    have hdiff (k : Fin (μ₀ * (μ₀ + 2))) : DifferentiableAt ℝ (fun z ↦ c k *
        cartesianRealHarmonic (vshModeDegree k.1) (vshModeOrder k.1) z) y :=
      ((contDiff_const.mul (contDiff_cartesianRealHarmonic _ _)).differentiable
        (by simp)).differentiableAt
    have hind : ∀ S : Finset (Fin (μ₀ * (μ₀ + 2))), TangentialCalculus.surfaceCurl (fun z ↦
          ∑ k ∈ S, c k * cartesianRealHarmonic (vshModeDegree k.1) (vshModeOrder k.1) z) y =
        ∑ k ∈ S, c k • divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) y := by
      intro S; induction S using Finset.cons_induction with
      | empty => simp [TangentialCalculus.surfaceCurl_const]
      | cons a S ha ih =>
        simp only [Finset.sum_cons]
        have hS := DifferentiableAt.fun_sum fun k (_ : k ∈ S) ↦ hdiff k
        rw [TangentialCalculus.surfaceCurl_add (hdiff a) hS, ih,
          TangentialCalculus.surfaceCurl_const_smul, divFreeVSH_def]
    exact (hind Finset.univ).symm
  rw [heq]; exact TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_cartesianRealHarmonic _ _)) x
/-- The unique degree-`≤ μ₀` divergence-free VSH interpolant matching tangential samples
`u : Fin n → Fin 3 → ℝ` at a `μ₀`-unisolvent node set `y : Fin n → S2`. -/
def vshInterpolant (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2) (hy : IsDivFreeVSHUnisolvent μ₀ y)
    (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let rhs : Fin (2 * n) → ℝ := fun r ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    if r.1 % 2 = 0 then dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp) (u i)
    else dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp) (u i)
  vshExpansion μ₀ ((LinearEquiv.ofBijective (vshNodalMatrix μ₀ y).mulVecLin hy).symm rhs) x
theorem vshInterpolant_def (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2) (hy : IsDivFreeVSHUnisolvent μ₀ y)
    (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    vshInterpolant μ₀ y hy u x =
      let rhs : Fin (2 * n) → ℝ := fun r ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
        if r.1 % 2 = 0 then dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp) (u i)
        else dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp) (u i)
      vshExpansion μ₀ ((LinearEquiv.ofBijective (vshNodalMatrix μ₀ y).mulVecLin
        ((isDivFreeVSHUnisolvent_def μ₀ y).mp hy)).symm rhs) x :=
  by rfl
/-- Smoothness (`C^∞`) of the divergence-free VSH interpolant `vshInterpolant`. -/
theorem contDiff_vshInterpolant (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2)
    (hy : IsDivFreeVSHUnisolvent μ₀ y) (u : Fin n → Fin 3 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vshInterpolant μ₀ y hy u) := contDiff_vshExpansion μ₀ _
@[simp, grind =] theorem dotProduct_self_vshInterpolant (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2)
    (hy : IsDivFreeVSHUnisolvent μ₀ y) (u : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (vshInterpolant μ₀ y hy u x) = 0 := dotProduct_self_vshExpansion μ₀ _ x
/-- Exact pointwise surface divergence-freeness of `vshInterpolant` on $\mathbb{S}^2$. -/
@[simp, grind =] theorem vecSurfaceDiv_vshInterpolant_sphere (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2)
    (hy : IsDivFreeVSHUnisolvent μ₀ y) (u : Fin n → Fin 3 → ℝ) (x : S2) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp (vshInterpolant μ₀ y hy u) x.1.ofLp = 0 :=
  vecSurfaceDiv_vshExpansion_sphere μ₀ _ x
/-- **Exact tangential nodal interpolation property**: for tangential `u`,
`vshInterpolant μ₀ y hy u (y i).1.ofLp = u i`. -/
theorem vshInterpolant_apply_node (μ₀ : ℕ) {n : ℕ} (y : Fin n → S2)
    (hy : IsDivFreeVSHUnisolvent μ₀ y) {u : Fin n → Fin 3 → ℝ}
    (hu : ∀ i, dotProduct (y i).1.ofLp (u i) = 0) (i : Fin n) :
    vshInterpolant μ₀ y hy u (y i).1.ofLp = u i := by
  let rhs : Fin (2 * n) → ℝ := fun r ↦ let j : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    if r.1 % 2 = 0 then dotProduct (TangentialCalculus.meridionalVec (y j).1.ofLp) (u j)
    else dotProduct (TangentialCalculus.zonalVec (y j).1.ofLp) (u j)
  let c := (LinearEquiv.ofBijective (vshNodalMatrix μ₀ y).mulVecLin hy).symm rhs
  have hc : (vshNodalMatrix μ₀ y).mulVecLin c = rhs :=
    (LinearEquiv.ofBijective (vshNodalMatrix μ₀ y).mulVecLin hy).apply_symm_apply rhs
  have hframe := TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere (y i)
  have hdot_step (w : Fin 3 → ℝ) (r : Fin (2 * n)) (hw : ∀ k, (vshNodalMatrix μ₀ y) r k =
      dotProduct w (divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp))
      (hr : rhs r = dotProduct w (u i)) :
      dotProduct w (vshExpansion μ₀ c (y i).1.ofLp) = dotProduct w (u i) := by
    have h0 := congrFun hc r; rw [hr] at h0; rw [← h0, vshExpansion_def, dotProduct_sum]
    change ∑ k, dotProduct w (c k • divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp)
      = dotProduct ((vshNodalMatrix μ₀ y) r) c
    rw [dotProduct_comm _ c, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, hw k, mul_comm]
  have hi_e : (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
    ext; change (2 * i.1) / 2 = i.1; omega
  have hi_o : (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
    ext; change (2 * i.1 + 1) / 2 = i.1; omega
  have ha := hdot_step (TangentialCalculus.meridionalVec (y i).1.ofLp) ⟨2 * i.1, by omega⟩
    (fun k ↦ by rw [vshNodalMatrix_apply_even]; rfl)
    (by dsimp [rhs]; rw [ite_eq_left (by omega : (2 * i.1) % 2 = 0), hi_e])
  have hb := hdot_step (TangentialCalculus.zonalVec (y i).1.ofLp) ⟨2 * i.1 + 1, by omega⟩
    (fun k ↦ by rw [vshNodalMatrix_apply_odd]; rfl)
    (by dsimp [rhs]; rw [ite_eq_right (by omega : (2 * i.1 + 1) % 2 ≠ 0), hi_o])
  have hexp1 := (hframe.dotProduct_eq_zero_iff_expansion (vshExpansion μ₀ c (y i).1.ofLp)).mp
    (dotProduct_self_vshExpansion μ₀ c (y i).1.ofLp)
  have hexp2 := (hframe.dotProduct_eq_zero_iff_expansion (u i)).mp (hu i)
  change vshExpansion μ₀ c (y i).1.ofLp = u i
  rw [← hexp1, ← hexp2, ha, hb]
/-- **Uniqueness of the degree-`≤ μ₀` divergence-free VSH interpolant**. -/
theorem eq_of_vshExpansion_eq_on_nodes {μ₀ n : ℕ} {y : Fin n → S2}
    (hy : IsDivFreeVSHUnisolvent μ₀ y) {c₁ c₂ : Fin (μ₀ * (μ₀ + 2)) → ℝ}
    (heq : ∀ i, vshExpansion μ₀ c₁ (y i).1.ofLp = vshExpansion μ₀ c₂ (y i).1.ofLp) :
    c₁ = c₂ := by
  apply hy.1; ext r; let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  change dotProduct ((vshNodalMatrix μ₀ y) r) c₁ = dotProduct ((vshNodalMatrix μ₀ y) r) c₂
  have heq_sub (w : Fin 3 → ℝ) (c : Fin (μ₀ * (μ₀ + 2)) → ℝ) :
      dotProduct w (vshExpansion μ₀ c (y i).1.ofLp) = ∑ k : Fin (μ₀ * (μ₀ + 2)),
        dotProduct w (divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) (y i).1.ofLp) * c k := by
    rw [vshExpansion_def, dotProduct_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · have hr : r = ⟨2 * i.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr]
    have hdot := congrArg (dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp)) (heq i)
    rw [heq_sub, heq_sub] at hdot
    simpa only [dotProduct, vshNodalMatrix_apply_even, meridionalDivFreeVSH_def,
      frameMeridionalDivFreeVSH_def] using hdot
  · have hr : r = ⟨2 * i.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr]; have hdot := congrArg (dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp)) (heq i)
    rw [heq_sub, heq_sub] at hdot
    simpa only [dotProduct, vshNodalMatrix_apply_odd, zonalDivFreeVSH_def,
      frameZonalDivFreeVSH_def] using hdot

/-! ### Explicit 4-Node Rational Unisolvence Witness at Degree $\mu_0 = 2$ -/

/-- Explicit 4-node rational point set on $\mathbb{S}^2$:
$p_0 = (1, 0, 0)$, $p_1 = (0, 1, 0)$, $p_2 = (4/5, 0, 3/5)$, $p_3 = (0, -4/5, 3/5)$. -/
def fourSphereNodes : Fin 4 → S2
  | 0 => ⟨WithLp.toLp 2 ![1, 0, 0], (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
      (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
  | 1 => ⟨WithLp.toLp 2 ![0, 1, 0], (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
      (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
  | 2 => ⟨WithLp.toLp 2 ![4 / 5, 0, 3 / 5],
      (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
        (by rw [TangentialCalculus.isUnitNormal_def]; norm_num [dotProduct, Fin.sum_univ_three])⟩
  | 3 => ⟨WithLp.toLp 2 ![0, -4 / 5, 3 / 5],
      (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
        (by rw [TangentialCalculus.isUnitNormal_def]; norm_num [dotProduct, Fin.sum_univ_three])⟩
private def fourNodesRationalRow (r : Fin 8) : Fin 8 → ℚ := match r with
  | 0 => ![1, 0, 0, 1, 0, 0, 0, 0] | 1 => ![0, -1, 0, 0, 0, 0, -1, 0]
  | 2 => ![0, 0, -1, -1, 0, 0, 0, 0] | 3 => ![0, -1, 0, 0, -1, 0, 0, 0]
  | 4 => ![1, 0, 0, 4 / 5, 3 / 5, 0, 0, 0]
  | 5 => ![0, -4 / 5, 3 / 5, 0, 0, -24 / 25, -7 / 25, 24 / 25]
  | 6 => ![0, 0, 1, -4 / 5, 0, 0, 3 / 5, 0]
  | 7 => ![-3 / 5, -4 / 5, 0, 0, 7 / 25, -24 / 25, 0, -24 / 25]
private def fourNodesRationalInvRow (r : Fin 8) : Fin 8 → ℚ := match r with
  | 0 => ![13 / 8, 3 / 8, 5 / 8, -3 / 8, -5 / 8, 0, 5 / 8, 0]
  | 1 => ![15 / 8, 1 / 8, 5 / 24, -9 / 8, -15 / 8, 0, 5 / 24, 0]
  | 2 => ![5 / 8, 3 / 8, -3 / 8, -3 / 8, -5 / 8, 0, 5 / 8, 0]
  | 3 => ![-5 / 8, -3 / 8, -5 / 8, 3 / 8, 5 / 8, 0, -5 / 8, 0]
  | 4 => ![-15 / 8, -1 / 8, -5 / 24, 1 / 8, 15 / 8, 0, -5 / 24, 0]
  | 5 => ![-15 / 8, 1 / 24, -35 / 72, 19 / 24, 25 / 16, -25 / 48, -25 / 144, -25 / 48]
  | 6 => ![-15 / 8, -9 / 8, -5 / 24, 9 / 8, 15 / 8, 0, -5 / 24, 0]
  | 7 => ![-5 / 4, -5 / 12, -5 / 36, 5 / 12, 15 / 16, 25 / 48, -65 / 144, -25 / 48]
private def fourNodesRationalMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun r k ↦ fourNodesRationalRow r k
private def fourNodesRationalMatrixInv : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun r k ↦ fourNodesRationalInvRow r k
private lemma fourNodesRationalMatrix_mul_inv :
    fourNodesRationalMatrix * fourNodesRationalMatrixInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_eight, fourNodesRationalMatrix,
      fourNodesRationalMatrixInv, fourNodesRationalRow, fourNodesRationalInvRow]
private def fourNodesModeScale : Fin 8 → ℝ
  | 0 => normFactor 1 1 | 1 => normFactor 1 0 | 2 => -normFactor 1 1 | 3 => 6 * normFactor 2 2
  | 4 => 3 * normFactor 2 1 | 5 => (3 / 2 : ℝ) * normFactor 2 0 | 6 => -3 * normFactor 2 1
  | 7 => 3 * normFactor 2 2
private lemma fourNodesModeScale_ne_zero (k : Fin 8) : fourNodesModeScale k ≠ 0 := by
  have hnf (μ : ℕ) (m : ℤ) (hm : |m| ≤ (μ : ℤ)) : normFactor μ m ≠ 0 := by
    rw [normFactor_of_abs_le hm]; refine (Real.sqrt_pos.mpr ?_).ne'
    have h1 : (0 : ℝ) < ((μ - m).toNat.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℝ) < ((μ + m).toNat.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  fin_cases k <;> simp only [fourNodesModeScale]
  · exact hnf 1 1 (by norm_num)
  · exact hnf 1 0 (by norm_num)
  · exact neg_ne_zero.mpr (hnf 1 1 (by norm_num))
  all_goals exact mul_ne_zero (by norm_num) (hnf _ _ (by norm_num))
private def fourNodesModePoly : Fin 8 → MvPolynomial (Fin 3) ℝ
  | 0 => MvPolynomial.X 1 | 1 => MvPolynomial.X 2 | 2 => MvPolynomial.X 0
  | 3 => MvPolynomial.X 0 * MvPolynomial.X 1 | 4 => MvPolynomial.X 1 * MvPolynomial.X 2
  | 5 => MvPolynomial.X 2 ^ 2 | 6 => MvPolynomial.X 0 * MvPolynomial.X 2
  | 7 => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
private lemma divFreeVSH_deg_two_eq_smul_surfaceCurl (k : Fin 8) (x : Fin 3 → ℝ) :
    divFreeVSH (vshModeDegree k.1) (vshModeOrder k.1) x = fourNodesModeScale k •
      TangentialCalculus.surfaceCurl (fun y ↦ MvPolynomial.aeval y (fourNodesModePoly k)) x := by
  have hdeg2 (m : ℕ) (ν : ℤ) (hm : m = vshModeIndex 2 ν) (hν : |ν| ≤ (2 : ℤ)) :
      vshModeDegree m = 2 ∧ vshModeOrder m = ν := by
    have hidx : 1 ≤ (2 : ℕ) := by norm_num
    rw [hm, vshModeDegree_vshModeIndex hidx hν, vshModeOrder_vshModeIndex hidx hν]; exact ⟨rfl, rfl⟩
  have h2m2 := hdeg2 3 (-2) (by rw [vshModeIndex_def]; norm_num) (by norm_num)
  have h2m1 := hdeg2 4 (-1) (by rw [vshModeIndex_def]; norm_num) (by norm_num)
  have h20 := hdeg2 5 0 (by rw [vshModeIndex_def]; norm_num) (by norm_num)
  have h21 := hdeg2 6 1 (by rw [vshModeIndex_def]; norm_num) (by norm_num)
  have h22 := hdeg2 7 2 (by rw [vshModeIndex_def]; norm_num) (by norm_num)
  have hd2_1 :
      Polynomial.derivative (Polynomial.legendre 2) = Polynomial.C (3 : ℝ) * Polynomial.X := by
    rw [Polynomial.legendre_two, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero]
    ext n; simp [Polynomial.coeff_C_mul]; ring
  have hd2_2 : (Polynomial.derivative^[2] (Polynomial.legendre 2)) = Polynomial.C (3 : ℝ) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hd2_1, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one]
  have hnf11 : normFactor 1 1 = Real.sqrt (3 / (8 * π)) := by
    rw [normFactor_of_abs_le (by norm_num)]; congr 1; norm_num [Nat.factorial]; ring
  have hnf10 : normFactor 1 0 = Real.sqrt (3 / (4 * π)) := by
    rw [normFactor_of_abs_le (by norm_num)]; congr 1; norm_num [Nat.factorial]
  fin_cases k
  · simp only [Fin.isValue, vshModeDegree_zero, vshModeOrder_zero, fourNodesModeScale,
      fourNodesModePoly, MvPolynomial.aeval_X]
    rw [divFreeVSH_def, show cartesianRealHarmonic 1 (-1) = fun y ↦ normFactor 1 1 * y 1 from
      funext fun y ↦ by rw [cartesianRealHarmonic_one_neg_one, hnf11],
      TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, vshModeDegree_one, vshModeOrder_one, fourNodesModeScale,
      fourNodesModePoly, MvPolynomial.aeval_X]
    rw [divFreeVSH_def, show cartesianRealHarmonic 1 0 = fun y ↦ normFactor 1 0 * y 2 from
      funext fun y ↦ by rw [cartesianRealHarmonic_one_zero, hnf10],
      TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, vshModeDegree_two, vshModeOrder_two, fourNodesModeScale,
      fourNodesModePoly, MvPolynomial.aeval_X]
    rw [divFreeVSH_def, show cartesianRealHarmonic 1 1 = fun y ↦ (-normFactor 1 1) * y 0 from
      funext fun y ↦ by rw [cartesianRealHarmonic_one_one, hnf11],
      TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, h2m2.1, h2m2.2, fourNodesModeScale, fourNodesModePoly, map_mul,
      MvPolynomial.aeval_X]
    have hc : cartesianRealHarmonic 2 (-2) = fun y ↦ (6 * normFactor 2 2) * (y 0 * y 1) := by
      funext y; simp only [cartesianRealHarmonic_def, show |(-2 : ℤ)| ≤ (2 : ℤ) by norm_num,
        ↓reduceIte, show ¬(0 : ℤ) ≤ -2 by norm_num, show (-2 : ℤ).natAbs = 2 by rfl, Nat.cast_ofNat,
        hd2_2, Polynomial.eval_C, sq]; simp [Complex.add_im, Complex.mul_im]; ring
    rw [divFreeVSH_def, hc, TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, h2m1.1, h2m1.2, fourNodesModeScale, fourNodesModePoly, map_mul,
      MvPolynomial.aeval_X]
    have hc : cartesianRealHarmonic 2 (-1) = fun y ↦ (3 * normFactor 2 1) * (y 1 * y 2) := by
      funext y; simp only [cartesianRealHarmonic_def, ↓reduceIte, show ¬(0 : ℤ) ≤ -1 by norm_num,
        show (-1 : ℤ).natAbs = 1 by rfl, Nat.cast_one, Function.iterate_one, hd2_1,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pow_one]
      simp [Complex.add_im, Complex.mul_im]; ring
    rw [divFreeVSH_def, hc, TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, h20.1, h20.2, fourNodesModeScale, fourNodesModePoly, map_pow,
      MvPolynomial.aeval_X]
    have hc : cartesianRealHarmonic 2 0 =
        fun y ↦ ((3 / 2 : ℝ) * normFactor 2 0) * (y 2 ^ 2) - (1 / 2 : ℝ) * normFactor 2 0 := by
      funext y; rw [cartesianRealHarmonic_zero_right, Polynomial.legendre_two]
      have hnf0 : normFactor 2 0 = Real.sqrt (5 / (4 * π)) := by
        rw [normFactor_of_abs_le (by norm_num)]; congr 1; norm_num [Nat.factorial]; ring
      rw [hnf0]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]; ring_nf
    rw [divFreeVSH_def, hc, TangentialCalculus.surfaceCurl_sub_const,
      TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, h21.1, h21.2, fourNodesModeScale, fourNodesModePoly, map_mul,
      MvPolynomial.aeval_X]
    have hc : cartesianRealHarmonic 2 1 = fun y ↦ (-3 * normFactor 2 1) * (y 0 * y 2) := by
      funext y; simp only [cartesianRealHarmonic_def, ↓reduceIte, show (0 : ℤ) ≤ 1 by norm_num,
        show (1 : ℤ).natAbs = 1 by rfl, Nat.cast_one, Function.iterate_one, hd2_1,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pow_one]
      simp [Complex.add_re, Complex.mul_re]; ring
    rw [divFreeVSH_def, hc, TangentialCalculus.surfaceCurl_const_smul]
  · simp only [Fin.isValue, h22.1, h22.2, fourNodesModeScale, fourNodesModePoly, map_sub, map_pow,
      MvPolynomial.aeval_X]
    have hc : cartesianRealHarmonic 2 2 = fun y ↦ (3 * normFactor 2 2) * (y 0 ^ 2 - y 1 ^ 2) := by
      funext y; simp only [cartesianRealHarmonic_def, show |(2 : ℤ)| ≤ (2 : ℤ) by norm_num,
        ↓reduceIte, show (0 : ℤ) ≤ 2 by norm_num, show (2 : ℤ).natAbs = 2 by rfl, Nat.cast_ofNat,
        hd2_2, Polynomial.eval_C, sq]
      simp [Complex.add_re, Complex.mul_re]
      ring_nf; simp
    rw [divFreeVSH_def, hc, TangentialCalculus.surfaceCurl_const_smul]
private lemma meridionalVec_fourSphereNodes (i : Fin 4) :
    TangentialCalculus.meridionalVec (fourSphereNodes i).1.ofLp = match i with
      | 0 => ![0, 0, 1] | 1 => ![0, 0, 1] | 2 => ![-3 / 5, 0, 4 / 5]
      | 3 => ![0, 3 / 5, 4 / 5] := by
  have hs : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases i <;>
  · rw [TangentialCalculus.meridionalVec_of_sq_lt_one
      (TangentialCalculus.isUnitNormal_ofLp_mem_sphere _) (by norm_num [fourSphereNodes])]
    ext c; fin_cases c <;> simp [fourSphereNodes, hs] <;> norm_num
private lemma zonalVec_fourSphereNodes (i : Fin 4) :
    TangentialCalculus.zonalVec (fourSphereNodes i).1.ofLp = match i with
      | 0 => ![0, 1, 0] | 1 => ![-1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 0, 0] := by
  have hs : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases i <;>
  · rw [TangentialCalculus.zonalVec_of_sq_lt_one
      (TangentialCalculus.isUnitNormal_ofLp_mem_sphere _) (by norm_num [fourSphereNodes])]
    ext c; fin_cases c <;> simp [fourSphereNodes, hs]
private lemma surfaceCurl_fourNodesModePoly (k : Fin 8) (x : Fin 3 → ℝ) :
    TangentialCalculus.surfaceCurl (fun y ↦ MvPolynomial.aeval y (fourNodesModePoly k)) x =
      match k with
      | 0 => ![-x 2, 0, x 0] | 1 => ![x 1, -x 0, 0] | 2 => ![0, x 2, -x 1]
      | 3 => ![-x 0 * x 2, x 1 * x 2, x 0 ^ 2 - x 1 ^ 2]
      | 4 => ![x 1 ^ 2 - x 2 ^ 2, -x 0 * x 1, x 0 * x 2]
      | 5 => ![2 * x 1 * x 2, -2 * x 0 * x 2, 0]
      | 6 => ![x 0 * x 1, x 2 ^ 2 - x 0 ^ 2, -x 1 * x 2]
      | 7 => ![2 * x 1 * x 2, 2 * x 0 * x 2, -4 * x 0 * x 1] := by
  rw [surfaceCurl_aeval_mvPoly]; fin_cases k <;> ext c <;> fin_cases c <;>
    simp [fourNodesModePoly, MvPolynomial.angularDeriv_apply, MvPolynomial.pderiv_X] <;> ring
private lemma dot_meridional_fourSphereNodes (i : Fin 4) (k : Fin 8) :
    dotProduct (TangentialCalculus.meridionalVec (fourSphereNodes i).1.ofLp)
      (TangentialCalculus.surfaceCurl
        (fun y ↦ MvPolynomial.aeval y (fourNodesModePoly k)) (fourSphereNodes i).1.ofLp) =
      (fourNodesRationalRow ⟨2 * i.1, by omega⟩ k : ℝ) := by
  rw [surfaceCurl_fourNodesModePoly, meridionalVec_fourSphereNodes]; fin_cases i <;> fin_cases k <;>
    norm_num [fourNodesRationalRow, fourSphereNodes, dotProduct, Fin.sum_univ_three]
private lemma dot_zonal_fourSphereNodes (i : Fin 4) (k : Fin 8) :
    dotProduct (TangentialCalculus.zonalVec (fourSphereNodes i).1.ofLp)
      (TangentialCalculus.surfaceCurl
        (fun y ↦ MvPolynomial.aeval y (fourNodesModePoly k)) (fourSphereNodes i).1.ofLp) =
      (fourNodesRationalRow ⟨2 * i.1 + 1, by omega⟩ k : ℝ) := by
  rw [surfaceCurl_fourNodesModePoly, zonalVec_fourSphereNodes]; fin_cases i <;> fin_cases k <;>
    norm_num [fourNodesRationalRow, fourSphereNodes, dotProduct, Fin.sum_univ_three]
private lemma vshNodalMatrix_fourSphereNodes_eq : vshNodalMatrix 2 fourSphereNodes =
    fourNodesRationalMatrix.map (algebraMap ℚ ℝ) * Matrix.diagonal fourNodesModeScale := by
  ext r k; rw [Matrix.mul_diagonal, Matrix.map_apply, fourNodesRationalMatrix, Matrix.of_apply]
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · let i : Fin 4 := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    have hr : r = ⟨2 * i.1, by omega⟩ := Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr, vshNodalMatrix_apply_even, meridionalDivFreeVSH_def,
      divFreeVSH_deg_two_eq_smul_surfaceCurl, dotProduct_smul, smul_eq_mul,
      dot_meridional_fourSphereNodes, mul_comm]; rfl
  · let i : Fin 4 := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    have hr : r = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr, vshNodalMatrix_apply_odd, zonalDivFreeVSH_def,
      divFreeVSH_deg_two_eq_smul_surfaceCurl, dotProduct_smul, smul_eq_mul,
      dot_zonal_fourSphereNodes, mul_comm]; rfl
/-- **Explicit 4-node sphere unisolvence witness** at degree $\mu_0 = 2$. -/
theorem isDivFreeVSHUnisolvent_fourSphereNodes : IsDivFreeVSHUnisolvent 2 fourSphereNodes := by
  rw [isDivFreeVSHUnisolvent_iff_isUnit_det (by norm_num : 2 * 4 = 2 * (2 + 2))]
  have hre : Matrix.reindex (Equiv.refl (Fin 8)) (finCongr (by norm_num : 2 * 4 = 2 * (2 + 2)).symm)
      (vshNodalMatrix 2 fourSphereNodes) = vshNodalMatrix 2 fourSphereNodes := by ext i j; rfl
  rw [hre, vshNodalMatrix_fourSphereNodes_eq, Matrix.det_mul,
    ← RingHom.mapMatrix_apply (algebraMap ℚ ℝ) fourNodesRationalMatrix,
    ← RingHom.map_det (algebraMap ℚ ℝ) fourNodesRationalMatrix]
  refine (RingHom.isUnit_map (algebraMap ℚ ℝ)
    (Matrix.isUnit_det_of_right_inverse fourNodesRationalMatrix_mul_inv)).mul ?_
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _; exact fourNodesModeScale_ne_zero k

end SphericalHarmonic

end Papers.arxiv_2001_04557

end
