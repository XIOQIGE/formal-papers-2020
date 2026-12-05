module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2012_13863.AppendixSBP
public import Papers.arxiv_2012_13863.CompatibleTransfer
public import Papers.arxiv_2012_13863.Staggered3D

/-!
# Nonconforming 3D Staggered Interface SATs and Concrete Operator Bundles

Formalizes the three-dimensional modified vertical derivative simultaneous approximation terms
(SATs) across horizontal nonconforming staggered-grid interfaces, their exact six-component
interface energy cancellation, symmetric orientation of 2D interface transfer pairs, and concrete
1D/3D staggered operator bundles combining wrapped fourth-order periodic horizontal Levander
stencils with fourth-order interior / second-order boundary vertical SBP operators.

## Main declarations

* `Papers.arxiv_2012_13863.InterfaceTransfer1DPair.symm`,
  `Papers.arxiv_2012_13863.InterfaceTransfer1DPair.isCompatible1D_symm_iff`
* `Papers.arxiv_2012_13863.gaoStaggeredDir1D`,
  `Papers.arxiv_2012_13863.isSBP_gaoStaggeredDir1D`,
  `Papers.arxiv_2012_13863.periodicLevanderDir1D`,
  `Papers.arxiv_2012_13863.isPeriodic_periodicLevanderDir1D`,
  `Papers.arxiv_2012_13863.periodicGaoGrid3D`,
  `Papers.arxiv_2012_13863.isSBP_periodicGaoGrid3D`
* `Papers.arxiv_2012_13863.interfacePlusZPenalty`,
  `Papers.arxiv_2012_13863.interfaceMinusZPenalty`,
  `Papers.arxiv_2012_13863.zVolumePower3D_interfacePlusZPenalty`,
  `Papers.arxiv_2012_13863.zVolumePower3D_interfaceMinusZPenalty`,
  `Papers.arxiv_2012_13863.zVolumePower3D_interface_sat_cancel`

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`):

* Section 2.5:
  `\eqref{3D_modified_spatial_derivative_approximations_plus}` (`interfacePlusZPenalty`),
  `\eqref{3D_modified_spatial_derivative_approximations_minus}` (`interfaceMinusZPenalty`),
  `\eqref{1D_interpolation_operators_properties}` (`InterfaceTransfer1DPair.symm`,
  `isCompatible1D_symm_iff`), and `\eqref{3D_discrete_energy_time_derivative_interface}`
  (`zVolumePower3D_interface_sat_cancel`).
* Section 3 and Appendix C:
  `gaoStaggeredDir1D`, `periodicLevanderDir1D`, `periodicGaoGrid3D`.

## Formalization Notes

None in this module (see `InterfaceAnalysis` and `AppendixSBP` for the typographical sign and
superscript discrepancies in Section 2.5 and Appendix C).
-/

@[expose] public section

namespace Papers.arxiv_2012_13863

open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Symmetric Orientation of 1D/2D Interface Transfer Pairs -/

namespace InterfaceTransfer1DPair

section Symm
variable {nxP mxP nyP myP nxM mxM nyM myM : ℕ}

/-- Reverses the plus (`+`) and minus (`-`) sides of a 1D/2D interface transfer bundle, allowing a
single compatible stencil pair to couple either fine-above-coarse or coarse-above-fine layers. -/
def symm (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    InterfaceTransfer1DPair nxM mxM nyM myM nxP mxP nyP myP where
  txNMinus := B.txNPlus
  txNPlus := B.txNMinus
  txMMinus := B.txMPlus
  txMPlus := B.txMMinus
  tyNMinus := B.tyNPlus
  tyNPlus := B.tyNMinus
  tyMMinus := B.tyMPlus
  tyMPlus := B.tyMMinus

@[simp] theorem symm_txzMinus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.txzMinus = B.txzPlus := by rw [txzMinus_def, txzPlus_def, symm]

@[simp] theorem symm_txzPlus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.txzPlus = B.txzMinus := by rw [txzPlus_def, txzMinus_def, symm]

@[simp] theorem symm_tyzMinus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.tyzMinus = B.tyzPlus := by rw [tyzMinus_def, tyzPlus_def, symm]

@[simp] theorem symm_tyzPlus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.tyzPlus = B.tyzMinus := by rw [tyzPlus_def, tyzMinus_def, symm]

@[simp] theorem symm_tzzMinus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.tzzMinus = B.tzzPlus := by rw [tzzMinus_def, tzzPlus_def, symm]

@[simp] theorem symm_tzzPlus
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM) :
    B.symm.tzzPlus = B.tzzMinus := by rw [tzzPlus_def, tzzMinus_def, symm]

/-- Norm-compatibility of `B.symm` is equivalent to norm-compatibility of `B`. -/
theorem isCompatible1D_symm_iff
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (axNP : Fin nxP → ℝ) (axMP : Fin mxP → ℝ) (ayNP : Fin nyP → ℝ) (ayMP : Fin myP → ℝ)
    (axNM : Fin nxM → ℝ) (axMM : Fin mxM → ℝ) (ayNM : Fin nyM → ℝ) (ayMM : Fin myM → ℝ) :
    B.symm.IsCompatible1D axNM axMM ayNM ayMM axNP axMP ayNP ayMP ↔
      B.IsCompatible1D axNP axMP ayNP ayMP axNM axMM ayNM ayMM := by
  simp only [isCompatible1D_iff, symm]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩⟩

end Symm
end InterfaceTransfer1DPair

/-! ### 2. Concrete 1D and 3D Staggered Operator Bundles -/

/-- Explicit 1D staggered SBP directional bundle built from the fourth-order interior /
second-order boundary operators `(gaoAN, gaoAM, gaoDN, gaoDM, gaoEL, gaoER, gaoPL, gaoPR)`. -/
noncomputable def gaoStaggeredDir1D (n : ℕ) (dx : ℝ) : StaggeredDir1D n (n - 1) where
  aN := gaoAN n dx
  aM := gaoAM n dx
  DN := gaoDN n dx
  DM := gaoDM n dx
  eL := gaoEL n
  eR := gaoER n
  pL := gaoPL n
  pR := gaoPR n

/-- For `8 ≤ n` and `0 < dx`, `gaoStaggeredDir1D n dx` is a valid 1D staggered SBP operator. -/
theorem isSBP_gaoStaggeredDir1D {n : ℕ} (hn : 8 ≤ n) {dx : ℝ} (hdx : 0 < dx) :
    (gaoStaggeredDir1D n dx).IsSBP :=
  isStaggeredSBPOperator_gao hn hdx

/-- Explicit 1D periodic staggered directional bundle built from the wrapped fourth-order Levander
stencil `(periodicLevanderAN, periodicLevanderAM, periodicLevanderDN, periodicLevanderDM)`. -/
noncomputable def periodicLevanderDir1D (n : ℕ) (dx : ℝ) : StaggeredDir1D n n where
  aN := periodicLevanderAN n dx
  aM := periodicLevanderAM n dx
  DN := periodicLevanderDN n dx
  DM := periodicLevanderDM n dx
  eL := 0
  eR := 0
  pL := 0
  pR := 0

/-- For `0 < dx`, `periodicLevanderDir1D n dx` satisfies `StaggeredDir1D.IsPeriodic`. -/
theorem isPeriodic_periodicLevanderDir1D {n : ℕ} {dx : ℝ} (hdx : 0 < dx) :
    (periodicLevanderDir1D n dx).IsPeriodic :=
  ⟨rfl, rfl, rfl, rfl, isPeriodicStaggeredSBP_periodicLevander hdx⟩

/-- Concrete 3D cuboid staggered operator bundle combining wrapped fourth-order periodic Levander
operators along `x` and `y` with `gaoStaggeredDir1D` along `z`. -/
noncomputable def periodicGaoGrid3D (nx ny nz : ℕ) (dx dy dz : ℝ) :
    Grid3DOps nx nx ny ny nz (nz - 1) where
  ox := periodicLevanderDir1D nx dx
  oy := periodicLevanderDir1D ny dy
  oz := gaoStaggeredDir1D nz dz

/-- For `8 ≤ nz` and positive grid spacings `dx, dy, dz > 0`, `periodicGaoGrid3D` satisfies
`Grid3DOps.IsSBP`. -/
theorem isSBP_periodicGaoGrid3D {nx ny nz : ℕ} (hnz : 8 ≤ nz) {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    (periodicGaoGrid3D nx ny nz dx dy dz).IsSBP :=
  ⟨(isPeriodic_periodicLevanderDir1D hdx).isSBP,
    (isPeriodic_periodicLevanderDir1D hdy).isSBP,
    isSBP_gaoStaggeredDir1D hnz hdz⟩

/-! ### 3. Nonconforming 3D Interface `z`-Derivative SAT Penalties and Energy Cancellation -/

section InterfacePenalties
variable {nxP mxP nyP myP nzP mzP nxM mxM nyM myM nzM mzM : ℕ}

/-- Plus-side (`z = z^+_L`) modified `z`-derivative SAT penalty increments for `(σ_{xz}, v_x,
σ_{yz}, v_y, σ_{zz}, v_z)` across a horizontal nonconforming interface against the minus-side
(`z = z^-_R`) trace interpolated by `B` (with split penalty weight `+1/2`). -/
noncomputable def interfacePlusZPenalty
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    ZDerivApprox nxP mxP nyP myP nzP mzP where
  dzSxz := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin mxP) (Fin mxP) ℝ)
    (1 : Matrix (Fin nyP) (Fin nyP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aN)⁻¹ *ᵥ GPlus.oz.eL)) *ᵥ
      fun q : Fin mxP × Fin nyP × Unit ↦
        (trace3D3 GPlus.oz.pL UPlus.sxz - B.txzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.sxz)
          (q.1, q.2.1))
  dzSyz := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxP) (Fin nxP) ℝ)
    (1 : Matrix (Fin myP) (Fin myP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aN)⁻¹ *ᵥ GPlus.oz.eL)) *ᵥ
      fun q : Fin nxP × Fin myP × Unit ↦
        (trace3D3 GPlus.oz.pL UPlus.syz - B.tyzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.syz)
          (q.1, q.2.1))
  dzSzz := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxP) (Fin nxP) ℝ)
    (1 : Matrix (Fin nyP) (Fin nyP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aM)⁻¹ *ᵥ GPlus.oz.pL)) *ᵥ
      fun q : Fin nxP × Fin nyP × Unit ↦
        (trace3D3 GPlus.oz.eL UPlus.szz - B.tzzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.szz)
          (q.1, q.2.1))
  dzVx := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin mxP) (Fin mxP) ℝ)
    (1 : Matrix (Fin nyP) (Fin nyP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aM)⁻¹ *ᵥ GPlus.oz.pL)) *ᵥ
      fun q : Fin mxP × Fin nyP × Unit ↦
        (trace3D3 GPlus.oz.eL UPlus.vx - B.txzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.vx)
          (q.1, q.2.1))
  dzVy := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxP) (Fin nxP) ℝ)
    (1 : Matrix (Fin myP) (Fin myP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aM)⁻¹ *ᵥ GPlus.oz.pL)) *ᵥ
      fun q : Fin nxP × Fin myP × Unit ↦
        (trace3D3 GPlus.oz.eL UPlus.vy - B.tyzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.vy)
          (q.1, q.2.1))
  dzVz := (1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxP) (Fin nxP) ℝ)
    (1 : Matrix (Fin nyP) (Fin nyP) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GPlus.oz.aN)⁻¹ *ᵥ GPlus.oz.eL)) *ᵥ
      fun q : Fin nxP × Fin nyP × Unit ↦
        (trace3D3 GPlus.oz.pL UPlus.vz - B.tzzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.vz)
          (q.1, q.2.1))

/-- Minus-side (`z = z^-_R`) modified `z`-derivative SAT penalty increments for `(σ_{xz}, v_x,
σ_{yz}, v_y, σ_{zz}, v_z)` across a horizontal nonconforming interface against the plus-side
(`z = z^+_L`) trace interpolated by `B` (with split penalty weight `-1/2`). -/
noncomputable def interfaceMinusZPenalty
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    ZDerivApprox nxM mxM nyM myM nzM mzM where
  dzSxz := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin mxM) (Fin mxM) ℝ)
    (1 : Matrix (Fin nyM) (Fin nyM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR)) *ᵥ
      fun q : Fin mxM × Fin nyM × Unit ↦
        (trace3D3 GMinus.oz.pR UMinus.sxz - B.txzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.sxz)
          (q.1, q.2.1))
  dzSyz := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxM) (Fin nxM) ℝ)
    (1 : Matrix (Fin myM) (Fin myM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR)) *ᵥ
      fun q : Fin nxM × Fin myM × Unit ↦
        (trace3D3 GMinus.oz.pR UMinus.syz - B.tyzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.syz)
          (q.1, q.2.1))
  dzSzz := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxM) (Fin nxM) ℝ)
    (1 : Matrix (Fin nyM) (Fin nyM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aM)⁻¹ *ᵥ GMinus.oz.pR)) *ᵥ
      fun q : Fin nxM × Fin nyM × Unit ↦
        (trace3D3 GMinus.oz.eR UMinus.szz - B.tzzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.szz)
          (q.1, q.2.1))
  dzVx := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin mxM) (Fin mxM) ℝ)
    (1 : Matrix (Fin nyM) (Fin nyM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aM)⁻¹ *ᵥ GMinus.oz.pR)) *ᵥ
      fun q : Fin mxM × Fin nyM × Unit ↦
        (trace3D3 GMinus.oz.eR UMinus.vx - B.txzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.vx)
          (q.1, q.2.1))
  dzVy := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxM) (Fin nxM) ℝ)
    (1 : Matrix (Fin myM) (Fin myM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aM)⁻¹ *ᵥ GMinus.oz.pR)) *ᵥ
      fun q : Fin nxM × Fin myM × Unit ↦
        (trace3D3 GMinus.oz.eR UMinus.vy - B.tyzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.vy)
          (q.1, q.2.1))
  dzVz := -(1 / 2 : ℝ) • (kronecker3 (1 : Matrix (Fin nxM) (Fin nxM) ℝ)
    (1 : Matrix (Fin nyM) (Fin nyM) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal GMinus.oz.aN)⁻¹ *ᵥ GMinus.oz.eR)) *ᵥ
      fun q : Fin nxM × Fin nyM × Unit ↦
        (trace3D3 GMinus.oz.pR UMinus.vz - B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz)
          (q.1, q.2.1))

private lemma dotProduct_diag3D_smul_lift {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] [DecidableEq Iz] (c : ℝ) (wx : Ix → ℝ) (wy : Iy → ℝ)
    {az : Iz → ℝ} (haz : ∀ i, 0 < az i) (b : Iz → ℝ) (g : Ix × Iy → ℝ) (u : Ix × Iy × Iz → ℝ) :
    u ⬝ᵥ (Matrix.diagonal (fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * az p.2.2) *ᵥ
        (c • (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
          (Matrix.replicateCol Unit ((Matrix.diagonal az)⁻¹ *ᵥ b)) *ᵥ
            fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1)))) =
      c * wInner (faceWeight2D wx wy) (trace3D3 b u) g := by
  have hdiag : (Matrix.diagonal az)⁻¹ = Matrix.diagonal (fun i ↦ (az i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          mul_inv_cancel₀ (haz i).ne']
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  have hmul : Matrix.diagonal (fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * az p.2.2) *ᵥ
      (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
        (Matrix.replicateCol Unit ((Matrix.diagonal az)⁻¹ *ᵥ b)) *ᵥ
          fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1)) =
      fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * b p.2.2 * g (p.1, p.2.1) := by
    ext ⟨ix, iy, iz⟩
    have hrep : ∀ v : Iz → ℝ, (Matrix.replicateCol Unit v *ᵥ
        fun jz : Unit ↦ g ((ix, iy, iz).1, (ix, iy, iz).2.1)) iz = v iz * g (ix, iy) := fun v ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol]
    rw [Matrix.mulVec_diagonal, kronecker3_one_one_mulVec, hdiag]
    dsimp only
    rw [hrep, Matrix.mulVec_diagonal]
    calc wx ix * wy iy * az iz * ((az iz)⁻¹ * b iz * g (ix, iy))
        = wx ix * wy iy * (az iz * (az iz)⁻¹) * b iz * g (ix, iy) := by ring
      _ = wx ix * wy iy * b iz * g (ix, iy) := by rw [mul_inv_cancel₀ (haz iz).ne', mul_one]
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hmul, dotProduct_lift3D3]

/-- Reduction of `zVolumePower3D` on `interfacePlusZPenalty` to the six `+1/2`-weighted 2D
interface inner products on the plus side (`z = z^+_L`). -/
theorem zVolumePower3D_interfacePlusZPenalty
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP} (hGP : GPlus.IsSBP)
    (GMinus : Grid3DOps nxM mxM nyM myM nzM mzM)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    zVolumePower3D GPlus UPlus (interfacePlusZPenalty GPlus GMinus B UPlus UMinus) =
      (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aM GPlus.oy.aN)
        (trace3D3 GPlus.oz.eL UPlus.vx)
        (trace3D3 GPlus.oz.pL UPlus.sxz - B.txzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.sxz) +
      (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aM GPlus.oy.aN)
        (trace3D3 GPlus.oz.pL UPlus.sxz)
        (trace3D3 GPlus.oz.eL UPlus.vx - B.txzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.vx) +
      ((1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aM)
        (trace3D3 GPlus.oz.eL UPlus.vy)
        (trace3D3 GPlus.oz.pL UPlus.syz - B.tyzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.syz) +
      (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aM)
        (trace3D3 GPlus.oz.pL UPlus.syz)
        (trace3D3 GPlus.oz.eL UPlus.vy - B.tyzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.vy)) +
      ((1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
        (trace3D3 GPlus.oz.pL UPlus.vz)
        (trace3D3 GPlus.oz.eL UPlus.szz - B.tzzMinus *ᵥ trace3D3 GMinus.oz.eR UMinus.szz) +
      (1 / 2 : ℝ) * wInner (faceWeight2D GPlus.ox.aN GPlus.oy.aN)
        (trace3D3 GPlus.oz.eL UPlus.szz)
        (trace3D3 GPlus.oz.pL UPlus.vz - B.tzzMinus *ᵥ trace3D3 GMinus.oz.pR UMinus.vz)) := by
  have hzN := hGP.2.2.aN_pos; have hzM := hGP.2.2.aM_pos
  rw [zVolumePower3D_def, norm3DVx_eq_diagonal, norm3DSxz_eq_diagonal, norm3DVy_eq_diagonal,
    norm3DSyz_eq_diagonal, norm3DVz_eq_diagonal, norm3DSzz_eq_diagonal]
  simp only [interfacePlusZPenalty]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (dotProduct_diag3D_smul_lift _ GPlus.ox.aM GPlus.oy.aN hzN _ _ _)
        (dotProduct_diag3D_smul_lift _ GPlus.ox.aM GPlus.oy.aN hzM _ _ _))
      (congrArg₂ (· + ·)
        (dotProduct_diag3D_smul_lift _ GPlus.ox.aN GPlus.oy.aM hzN _ _ _)
        (dotProduct_diag3D_smul_lift _ GPlus.ox.aN GPlus.oy.aM hzM _ _ _)))
    (congrArg₂ (· + ·)
      (dotProduct_diag3D_smul_lift _ GPlus.ox.aN GPlus.oy.aN hzM _ _ _)
      (dotProduct_diag3D_smul_lift _ GPlus.ox.aN GPlus.oy.aN hzN _ _ _))

/-- Reduction of `zVolumePower3D` on `interfaceMinusZPenalty` to the six `-1/2`-weighted 2D
interface inner products on the minus side (`z = z^-_R`). -/
theorem zVolumePower3D_interfaceMinusZPenalty
    (GPlus : Grid3DOps nxP mxP nyP myP nzP mzP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM} (hGM : GMinus.IsSBP)
    (B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    zVolumePower3D GMinus UMinus (interfaceMinusZPenalty GPlus GMinus B UPlus UMinus) =
      -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aM GMinus.oy.aN)
        (trace3D3 GMinus.oz.eR UMinus.vx)
        (trace3D3 GMinus.oz.pR UMinus.sxz - B.txzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.sxz) +
      -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aM GMinus.oy.aN)
        (trace3D3 GMinus.oz.pR UMinus.sxz)
        (trace3D3 GMinus.oz.eR UMinus.vx - B.txzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.vx) +
      (-(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aM)
        (trace3D3 GMinus.oz.eR UMinus.vy)
        (trace3D3 GMinus.oz.pR UMinus.syz - B.tyzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.syz) +
      -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aM)
        (trace3D3 GMinus.oz.pR UMinus.syz)
        (trace3D3 GMinus.oz.eR UMinus.vy - B.tyzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.vy)) +
      (-(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.pR UMinus.vz)
        (trace3D3 GMinus.oz.eR UMinus.szz - B.tzzPlus *ᵥ trace3D3 GPlus.oz.eL UPlus.szz) +
      -(1 / 2 : ℝ) * wInner (faceWeight2D GMinus.ox.aN GMinus.oy.aN)
        (trace3D3 GMinus.oz.eR UMinus.szz)
        (trace3D3 GMinus.oz.pR UMinus.vz - B.tzzPlus *ᵥ trace3D3 GPlus.oz.pL UPlus.vz)) := by
  have hzN := hGM.2.2.aN_pos; have hzM := hGM.2.2.aM_pos
  rw [zVolumePower3D_def, norm3DVx_eq_diagonal, norm3DSxz_eq_diagonal, norm3DVy_eq_diagonal,
    norm3DSyz_eq_diagonal, norm3DVz_eq_diagonal, norm3DSzz_eq_diagonal]
  simp only [interfaceMinusZPenalty]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (dotProduct_diag3D_smul_lift _ GMinus.ox.aM GMinus.oy.aN hzN _ _ _)
        (dotProduct_diag3D_smul_lift _ GMinus.ox.aM GMinus.oy.aN hzM _ _ _))
      (congrArg₂ (· + ·)
        (dotProduct_diag3D_smul_lift _ GMinus.ox.aN GMinus.oy.aM hzN _ _ _)
        (dotProduct_diag3D_smul_lift _ GMinus.ox.aN GMinus.oy.aM hzM _ _ _)))
    (congrArg₂ (· + ·)
      (dotProduct_diag3D_smul_lift _ GMinus.ox.aN GMinus.oy.aN hzM _ _ _)
      (dotProduct_diag3D_smul_lift _ GMinus.ox.aN GMinus.oy.aN hzN _ _ _))

/-- Exact 3D nonconforming interface energy cancellation: under `GPlus.IsSBP`, `GMinus.IsSBP`, and
`B.IsCompatible1D`, the sum of the unpenalized interface fluxes `xyFaceFlux3DTop GPlus UPlus` and
`xyFaceFlux3DBottom GMinus UMinus` and the split-SAT volume powers `interfacePlusZPenalty` and
`interfaceMinusZPenalty` vanishes identically. -/
theorem zVolumePower3D_interface_sat_cancel
    {GPlus : Grid3DOps nxP mxP nyP myP nzP mzP} (hGP : GPlus.IsSBP)
    {GMinus : Grid3DOps nxM mxM nyM myM nzM mzM} (hGM : GMinus.IsSBP)
    {B : InterfaceTransfer1DPair nxP mxP nyP myP nxM mxM nyM myM}
    (hCompat : B.IsCompatible1D GPlus.ox.aN GPlus.ox.aM GPlus.oy.aN GPlus.oy.aM
      GMinus.ox.aN GMinus.ox.aM GMinus.oy.aN GMinus.oy.aM)
    (UPlus : StaggeredWaveField nxP mxP nyP myP nzP mzP)
    (UMinus : StaggeredWaveField nxM mxM nyM myM nzM mzM) :
    xyFaceFlux3DTop GPlus UPlus + xyFaceFlux3DBottom GMinus UMinus +
      zVolumePower3D GPlus UPlus (interfacePlusZPenalty GPlus GMinus B UPlus UMinus) +
      zVolumePower3D GMinus UMinus (interfaceMinusZPenalty GPlus GMinus B UPlus UMinus) = 0 := by
  have hsat := hCompat.horizontal_interface_sat_cancel
    (trace3D3 GPlus.oz.pL UPlus.sxz) (trace3D3 GPlus.oz.eL UPlus.vx)
    (trace3D3 GMinus.oz.pR UMinus.sxz) (trace3D3 GMinus.oz.eR UMinus.vx)
    (trace3D3 GPlus.oz.pL UPlus.syz) (trace3D3 GPlus.oz.eL UPlus.vy)
    (trace3D3 GMinus.oz.pR UMinus.syz) (trace3D3 GMinus.oz.eR UMinus.vy)
    (trace3D3 GPlus.oz.eL UPlus.szz) (trace3D3 GPlus.oz.pL UPlus.vz)
    (trace3D3 GMinus.oz.eR UMinus.szz) (trace3D3 GMinus.oz.pR UMinus.vz)
  dsimp only at hsat
  rw [zVolumePower3D_interfacePlusZPenalty hGP, zVolumePower3D_interfaceMinusZPenalty _ hGM,
    xyFaceFlux3DTop_def, xyFaceFlux3DBottom_def]
  linarith [hsat]

end InterfacePenalties

end Papers.arxiv_2012_13863
