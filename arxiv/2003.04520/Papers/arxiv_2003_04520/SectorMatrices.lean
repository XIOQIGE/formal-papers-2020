module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralSet
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2003_04520.PartialTraceTranspose

import PaperLib.Analysis.Matrix.Fischer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Complex Sectors, Sector Matrices, and Determinant and Partial-Trace Inequalities

Formalization of Section 2 of Yongtao Li, *Extensions of some matrix inequalities related to trace
and partial traces* (`arXiv:2003.04520v2`, `main.tex`,
lines 280–405), developing the open-right-half-plane sector $S_\alpha$, complex sector matrices,
Lin's determinant bound, the Hermitian-part singular-value and Ostrowski–Taussky / Taussky
determinant inequalities (with the $n = 1$ Taussky counterexample and sharp $n \ge 2$ condition),
Fischer's block-matrix inequality, partial-trace closure for sector matrices, and a concrete
non-Hermitian `Fin 2 × Fin 2` witness at $\alpha = \pi / 4$.

## Main declarations

* `Papers.arxiv_2003_04520.sectorSet`, `sectorSet_def`, `mem_sectorSet_iff`,
  `mem_sectorSet_iff_exists_polar`, `sectorSet_add_mem`, `sectorSet_smul_pos`,
  `sectorSet_sum_mem`, `zero_notMem_sectorSet`, `sectorSet_mono`, `star_mem_sectorSet_iff`,
  `convex_sectorSet`: the complex sector $S_\alpha$, polar characterization, and cone properties.
* `Papers.arxiv_2003_04520.IsSectorMatrix`, `isSectorMatrix_def`, `isSectorMatrix_iff`,
  `IsSectorMatrix.posDef_hermitianPart`, `isSectorMatrix_zero_iff_posDef`,
  `IsSectorMatrix.submatrix_inj`, `IsSectorMatrix.blockSwap`, `IsSectorMatrix.unitary_conj`,
  `IsSectorMatrix.conjTranspose`: sector matrices and their invariance properties.
* `Papers.arxiv_2003_04520.IsSectorMatrix.norm_det_le`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le`: Lin's sector-matrix determinant inequality.
* `Papers.arxiv_2003_04520.eigenvalues₀_hermitianPart_le_singularValues`,
  `eigenvalues₀_hermitianPart_le_singularValues_fin`, `det_hermitianPart_le_norm_det`,
  `det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det`,
  `not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one`: Hermitian-part eigenvalue vs.
  singular-value bound, Ostrowski–Taussky and Taussky inequalities, and the $1 \times 1$
  counterexample.
* `Papers.arxiv_2003_04520.det_le_prod_blockMatrix`, `re_det_le_prod_blockMatrix`,
  `IsSectorMatrix.partialTraceLeft`, `IsSectorMatrix.partialTraceRight`, `sectorWitness`,
  `isSectorMatrix_sectorWitness`, `sectorWitness_section2_properties`: Fischer's block inequality,
  partial-trace closure, and concrete non-Hermitian `Fin 2 × Fin 2` witness.

## Source correspondence

Corresponds to `main.tex`, Section 2 (,
lines 280–405):
* Sector $S_\alpha$ & sector matrices (lines 286–306): `sectorSet`, `IsSectorMatrix`,
  `IsSectorMatrix.posDef_hermitianPart`, `isSectorMatrix_zero_iff_posDef`.
*  (lines 314–318): `IsSectorMatrix.norm_det_le`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le`.
*  (lines 322–327): `eigenvalues₀_hermitianPart_le_singularValues`,
  `eigenvalues₀_hermitianPart_le_singularValues_fin`, `det_hermitianPart_le_norm_det`,
  `det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det`,
  `not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one`.
*  (lines 337–340): `det_le_prod_blockMatrix`, `re_det_le_prod_blockMatrix`.
*  (lines 344–349): `IsSectorMatrix.partialTraceLeft`,
  `IsSectorMatrix.partialTraceRight`.

## Formalization Notes

* Statement discrepancy (, line 326): the second inequality
  `\det \Re X + |\det \Im X| \le |\det X|` is stated for arbitrary square order $n$ whenever $\Re X$
  is positive definite, whereas it requires `2 ≤ n`. At $n = 1$, $X = [1 + i]$ has positive
  definite real part $[1]$ while $1 + 1 = 2 > \sqrt{2} = |\det X|$
  (`not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one`); at $n = 0$, empty
  determinants equal $1$, giving $1 + 1 = 2 > 1$. The weaker Ostrowski–Taussky inequality
  `\det \Re X \le |\det X|` (`det_hermitianPart_le_norm_det`) holds for all $n$, and the
  strengthened Taussky inequality (`det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det`)
  holds under `2 ≤ Fintype.card n`.
-/

public section
noncomputable section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### 1. Complex sector $S_\alpha$ -/

section SectorSet

/-- The complex sector
$S_\alpha = \{z \in \mathbb{C} : \Re z > 0,\ |\Im z| \le (\Re z) \tan \alpha\}$. -/
@[expose] def sectorSet (α : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ |z.im| ≤ z.re * Real.tan α}
/-- Definitional expansion of `sectorSet`. -/
theorem sectorSet_def (α : ℝ) :
    sectorSet α = {z : ℂ | 0 < z.re ∧ |z.im| ≤ z.re * Real.tan α} := rfl
/-- Membership characterization for `sectorSet`. -/
@[simp, grind =] theorem mem_sectorSet_iff {α : ℝ} {z : ℂ} :
    z ∈ sectorSet α ↔ 0 < z.re ∧ |z.im| ≤ z.re * Real.tan α := Iff.rfl

/-- Polar characterization of `sectorSet` for `0 ≤ α < π / 2`:
`z ∈ sectorSet α ↔ ∃ r θ : ℝ, 0 < r ∧ |θ| ≤ α ∧ z = r * exp (θ * I)`. -/
theorem mem_sectorSet_iff_exists_polar {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2) {z : ℂ} :
    z ∈ sectorSet α ↔
      ∃ r θ : ℝ, 0 < r ∧ |θ| ≤ α ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨hzre, hzim⟩
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hzre
    let r : ℝ := ‖z‖; let x : ℝ := z.im / z.re; let θ : ℝ := Real.arctan x
    have hr_pos : 0 < r := norm_pos_iff.mpr hz_ne
    have hx_abs : |x| ≤ Real.tan α := by
      rw [abs_div, abs_of_pos hzre]; exact (div_le_iff₀ hzre).mpr (by linarith [hzim])
    have harc : Real.arctan (Real.tan α) = α := Real.arctan_tan (by linarith [Real.pi_pos]) hα.2
    have hθ_abs : |θ| ≤ α := abs_le.mpr
      ⟨by calc -α = Real.arctan (-Real.tan α) := by rw [Real.arctan_neg, harc]
          _ ≤ Real.arctan x := Real.arctan_mono (abs_le.mp hx_abs).1,
        (Real.arctan_mono (abs_le.mp hx_abs).2).trans_eq harc⟩
    have h1x : 1 + x ^ 2 = (r / z.re) ^ 2 := by
      have hnsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      dsimp only [x]; field_simp [hzre.ne']; exact hnsq
    have hsqrt : Real.sqrt (1 + x ^ 2) = r / z.re :=
      h1x ▸ Real.sqrt_sq (div_nonneg hr_pos.le hzre.le)
    refine ⟨r, θ, hr_pos, hθ_abs, Complex.ext ?_ ?_⟩
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero, Real.cos_arctan, hsqrt]; field_simp [hr_pos.ne', hzre.ne']
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_mul, add_zero, Real.sin_arctan, hsqrt]
      dsimp only [x]; field_simp [hr_pos.ne', hzre.ne']
  · rintro ⟨r, θ, hr_pos, hθ_abs, rfl⟩
    have hθ_lo : -(Real.pi / 2) < θ := by linarith [(abs_le.mp hθ_abs).1]
    have hθ_hi : θ < Real.pi / 2 := by linarith [(abs_le.mp hθ_abs).2]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
    have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [mem_sectorSet_iff, hre, him]
    refine ⟨mul_pos hr_pos hcos_pos, ?_⟩
    have htan_mono := Real.strictMonoOn_tan.monotoneOn
    have htan_abs : |Real.tan θ| ≤ Real.tan α := by
      have hlo := htan_mono ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨hθ_lo, hθ_hi⟩ (abs_le.mp hθ_abs).1
      rw [Real.tan_neg] at hlo
      exact abs_le.mpr ⟨hlo,
        htan_mono ⟨hθ_lo, hθ_hi⟩ ⟨by linarith [Real.pi_pos], hα.2⟩ (abs_le.mp hθ_abs).2⟩
    calc |r * Real.sin θ| = r * |Real.sin θ| := by rw [abs_mul, abs_of_pos hr_pos]
      _ = r * (Real.cos θ * |Real.tan θ|) := by
          rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos,
            mul_div_cancel₀ _ hcos_pos.ne']
      _ ≤ r * (Real.cos θ * Real.tan α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htan_abs hcos_pos.le) hr_pos.le
      _ = r * Real.cos θ * Real.tan α := by ring

/-- `sectorSet α` is closed under addition. -/
theorem sectorSet_add_mem {α : ℝ} {z w : ℂ} (hz : z ∈ sectorSet α) (hw : w ∈ sectorSet α) :
    z + w ∈ sectorSet α := by
  rw [mem_sectorSet_iff] at hz ⊢
  refine ⟨add_pos hz.1 hw.1, (abs_add_le z.im w.im).trans (by
    calc |z.im| + |w.im| ≤ z.re * Real.tan α + w.re * Real.tan α := add_le_add hz.2 hw.2
      _ = (z + w).re * Real.tan α := by simp [add_mul])⟩

/-- `sectorSet α` is closed under positive real scalar multiplication. -/
theorem sectorSet_smul_pos {α c : ℝ} {z : ℂ} (hc : 0 < c) (hz : z ∈ sectorSet α) :
    c • z ∈ sectorSet α := by
  rw [mem_sectorSet_iff] at hz ⊢
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.mul_im, add_zero]
  refine ⟨mul_pos hc hz.1, ?_⟩
  rw [abs_mul, abs_of_pos hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hz.2 hc.le

/-- `sectorSet α` is closed under nonempty finite sums. -/
theorem sectorSet_sum_mem {ι : Type*} {α : ℝ} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℂ}
    (hf : ∀ i ∈ s, f i ∈ sectorSet α) : (∑ i ∈ s, f i) ∈ sectorSet α := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s _ _ ih =>
      rw [Finset.sum_cons]
      exact sectorSet_add_mem (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Zero does not belong to `sectorSet α`. -/
theorem zero_notMem_sectorSet (α : ℝ) : (0 : ℂ) ∉ sectorSet α := by simp
/-- Monotonicity of `sectorSet α` on `(-π / 2, π / 2)`. -/
theorem sectorSet_mono {α β : ℝ} (hαβ : α ≤ β) (hα : -(Real.pi / 2) < α)
    (hβ : β < Real.pi / 2) : sectorSet α ⊆ sectorSet β := fun _ hz ↦ by
  rw [mem_sectorSet_iff] at hz ⊢
  exact ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_left
    (Real.strictMonoOn_tan.monotoneOn ⟨hα, hαβ.trans_lt hβ⟩ ⟨hα.trans_le hαβ, hβ⟩ hαβ) hz.1.le)⟩
/-- `sectorSet α` is invariant under complex conjugation (`star`). -/
theorem star_mem_sectorSet_iff {α : ℝ} {z : ℂ} :
    star z ∈ sectorSet α ↔ z ∈ sectorSet α := by simp [mem_sectorSet_iff]

/-- `sectorSet α` is a convex subset of `ℂ` over `ℝ`. -/
theorem convex_sectorSet (α : ℝ) : Convex ℝ (sectorSet α) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simpa [show a = 1 by linarith] using hx
    · exact sectorSet_add_mem (sectorSet_smul_pos ha_pos hx) (sectorSet_smul_pos hb_pos hy)

end SectorSet

/-! ### 2. Sector matrices -/

section IsSectorMatrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex square matrix `A` is a sector matrix of angle `α` if its numerical range
`A.numericalRange` is contained in `sectorSet α`. -/
@[expose] def IsSectorMatrix (A : Matrix n n ℂ) (α : ℝ) : Prop := A.numericalRange ⊆ sectorSet α
/-- Definitional expansion of `IsSectorMatrix`. -/
theorem isSectorMatrix_def (A : Matrix n n ℂ) (α : ℝ) :
    IsSectorMatrix A α = (A.numericalRange ⊆ sectorSet α) := rfl
/-- Characterization of `IsSectorMatrix`. -/
@[simp, grind =] theorem isSectorMatrix_iff {A : Matrix n n ℂ} {α : ℝ} :
    IsSectorMatrix A α ↔ A.numericalRange ⊆ sectorSet α := Iff.rfl

private lemma quadratic_mem_sectorSet_of_ne_zero {A : Matrix n n ℂ} {α : ℝ}
    (hA : IsSectorMatrix A α) {x : EuclideanSpace ℂ n} (hx : x ≠ 0) :
    ⟪x, A.toEuclideanLin x⟫_ℂ ∈ sectorSet α := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hx_eq : x = (‖x‖ : ℂ) • u :=
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') x).symm
  have hquad : ⟪x, A.toEuclideanLin x⟫_ℂ = (‖x‖ ^ 2) • ⟪u, A.toEuclideanLin u⟫_ℂ := by
    conv_lhs => rw [hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, Complex.real_smul]
  rw [hquad]
  exact sectorSet_smul_pos (sq_pos_of_pos hnorm_pos)
    (hA (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩))

/-- Monotonicity of `IsSectorMatrix` in the sector angle on `(-π / 2, π / 2)`. -/
theorem IsSectorMatrix.mono {A : Matrix n n ℂ} {α β : ℝ} (hA : IsSectorMatrix A α)
    (hαβ : α ≤ β) (hα : -(Real.pi / 2) < α) (hβ : β < Real.pi / 2) : IsSectorMatrix A β :=
  hA.trans (sectorSet_mono hαβ hα hβ)
/-- Closure of `IsSectorMatrix` under addition. -/
theorem IsSectorMatrix.add {A B : Matrix n n ℂ} {α : ℝ} (hA : IsSectorMatrix A α)
    (hB : IsSectorMatrix B α) : IsSectorMatrix (A + B) α := fun _ hz ↦ by
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Set.mem_add.mp (numericalRange_add_subset A B hz)
  exact sectorSet_add_mem (hA hz₁) (hB hz₂)
/-- Closure of `IsSectorMatrix` under nonempty finite sums. -/
theorem IsSectorMatrix.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Matrix n n ℂ} {α : ℝ} (hf : ∀ i ∈ s, IsSectorMatrix (f i) α) :
    IsSectorMatrix (∑ i ∈ s, f i) α := fun _ hz ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  rw [show ⟪x, (∑ i ∈ s, f i).toEuclideanLin x⟫_ℂ = ∑ i ∈ s, ⟪x, (f i).toEuclideanLin x⟫_ℂ by
    simp only [map_sum, LinearMap.sum_apply, inner_sum]]
  exact sectorSet_sum_mem hs fun i hi ↦ hf i hi (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
/-- Closure of `IsSectorMatrix` under positive real scalar multiplication. -/
theorem IsSectorMatrix.smul_pos {A : Matrix n n ℂ} {α c : ℝ} (hc : 0 < c)
    (hA : IsSectorMatrix A α) : IsSectorMatrix (c • A) α := fun _ hz ↦ by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), numericalRange_smul] at hz
  obtain ⟨w, hw, rfl⟩ := hz; simpa [Complex.real_smul] using sectorSet_smul_pos hc (hA hw)

/-- If `A` is a sector matrix of any angle `α`, then its Hermitian part `A.hermitianPart` is
positive definite. -/
theorem IsSectorMatrix.posDef_hermitianPart {A : Matrix n n ℂ} {α : ℝ}
    (hA : IsSectorMatrix A α) : A.hermitianPart.PosDef := by
  have hstr : A.IsStrictlyAccretive := isStrictlyAccretive_iff.mpr fun x hx ↦
    (mem_sectorSet_iff.mp (quadratic_mem_sectorSet_of_ne_zero hA hx)).1
  have hpos : (A + Aᴴ).PosDef := isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hstr
  have hhalf : A.hermitianPart = (1 / 2 : ℝ) • (A + Aᴴ) := by
    rw [hermitianPart_def, RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl
  rw [hhalf]; exact hpos.smul (by norm_num)

/-- `A` is a `0`-sector matrix if and only if `A` is positive definite. -/
theorem isSectorMatrix_zero_iff_posDef (A : Matrix n n ℂ) : IsSectorMatrix A 0 ↔ A.PosDef := by
  constructor
  · intro hA
    have hH : A.IsHermitian := forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mp fun z hz ↦ by
      simpa [Real.tan_zero] using (mem_sectorSet_iff.mp (hA hz)).2
    have hpd := hA.posDef_hermitianPart; rwa [hH.hermitianPart_eq] at hpd
  · intro hA z hz
    have him := forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mpr hA.isHermitian z hz
    rw [mem_sectorSet_iff, Real.tan_zero, mul_zero, him, abs_zero]; refine ⟨?_, le_rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hsum_pd : (A + Aᴴ).PosDef := by rw [hA.isHermitian.eq]; exact hA.add hA
    exact isStrictlyAccretive_iff.mp
      (isStrictlyAccretive_iff_posDef_add_conjTranspose.mpr hsum_pd) x (fun h ↦ by simp [h] at hx)

/-- Every principal submatrix of a sector matrix along an injective map is a sector matrix. -/
theorem IsSectorMatrix.submatrix_inj {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {α : ℝ} (hA : IsSectorMatrix A α) {f : m → n}
    (hf : Function.Injective f) : IsSectorMatrix (A.submatrix f f) α :=
  (numericalRange_submatrix_subset A ⟨f, hf⟩).trans hA
/-- Block swap preserves the sector-matrix property. -/
theorem IsSectorMatrix.blockSwap {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix (m × n) (m × n) ℂ} {α : ℝ} (hA : IsSectorMatrix A α) :
    IsSectorMatrix (Papers.arxiv_2003_04520.blockSwap A) α := by
  rw [blockSwap_def]; exact hA.submatrix_inj (Equiv.prodComm n m).injective
/-- Block swap preserves `IsSectorMatrix`. -/
theorem isSectorMatrix_blockSwap_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (m × n) (m × n) ℂ) (α : ℝ) :
    IsSectorMatrix (blockSwap A) α ↔ IsSectorMatrix A α :=
  ⟨fun h ↦ by simpa [blockSwap_blockSwap] using h.blockSwap, fun h ↦ h.blockSwap⟩
/-- Unitary conjugation preserves `IsSectorMatrix`. -/
theorem isSectorMatrix_unitary_conj_iff {A U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (α : ℝ) : IsSectorMatrix (U * A * Uᴴ) α ↔ IsSectorMatrix A α := by
  have hUstar : Uᴴ ∈ unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  have hnr : (U * A * Uᴴ).numericalRange = A.numericalRange := by
    simpa [conjTranspose_conjTranspose] using numericalRange_conjTranspose_mul_mul_unitary hUstar A
  simp only [isSectorMatrix_iff, hnr]
/-- Unitary conjugation preserves the sector-matrix property. -/
theorem IsSectorMatrix.unitary_conj {A U : Matrix n n ℂ} {α : ℝ} (hA : IsSectorMatrix A α)
    (hU : U ∈ unitaryGroup n ℂ) : IsSectorMatrix (U * A * Uᴴ) α :=
  (isSectorMatrix_unitary_conj_iff hU α).mpr hA
/-- Conjugate transposition preserves the sector-matrix property. -/
theorem IsSectorMatrix.conjTranspose {A : Matrix n n ℂ} {α : ℝ} (hA : IsSectorMatrix A α) :
    IsSectorMatrix Aᴴ α := fun z hz ↦ by
  rw [numericalRange_conjTranspose] at hz
  obtain ⟨w, hw, rfl⟩ := hz; exact star_mem_sectorSet_iff.mpr (hA hw)
/-- Conjugate transposition preserves `IsSectorMatrix`. -/
theorem isSectorMatrix_conjTranspose_iff (A : Matrix n n ℂ) (α : ℝ) :
    IsSectorMatrix Aᴴ α ↔ IsSectorMatrix A α :=
  ⟨fun h ↦ by simpa using h.conjTranspose, fun h ↦ h.conjTranspose⟩
end IsSectorMatrix

/-! ### 3. Congruence diagonalization and Lin's determinant inequality -/

section SpectralCongruence

private lemma norm_det_unitary_mul_conjTranspose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : U.det * Uᴴ.det = 1 := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [← det_mul, hUU, det_one]

private lemma exists_eigenvalues_cartesian_ratio {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hH : X.hermitianPart.PosDef) :
    ∃ (μ : n → ℝ),
      0 < X.hermitianPart.det.re ∧
      ‖X.det‖ = X.hermitianPart.det.re * ∏ i : n, Real.sqrt (1 + μ i ^ 2) ∧
      ‖X.skewHermitianPart.det‖ = X.hermitianPart.det.re * ∏ i : n, |μ i| ∧
      (∀ i : n, ∃ w : EuclideanSpace ℂ n, w ≠ 0 ∧
        ⟪w, X.toEuclideanLin w⟫_ℂ = 1 + Complex.I * (μ i : ℂ)) := by
  let H : Matrix n n ℂ := X.hermitianPart; let S : Matrix n n ℂ := X.skewHermitianPart
  have hH_herm : H.IsHermitian := X.isHermitian_hermitianPart
  have hS_herm : S.IsHermitian := X.isHermitian_skewHermitianPart
  let U : Matrix n n ℂ := hH_herm.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := hH_herm.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  let d : n → ℝ := hH_herm.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hH.eigenvalues_pos
  have hH_spec : H = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    simpa [H, U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH_herm.spectral_theorem
  let R : Matrix n n ℂ := U * diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) * Uᴴ
  let Rinv : Matrix n n ℂ := U * diagonal (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hdiag_herm : ∀ f : n → ℝ,
      (U * diagonal (fun i ↦ (f i : ℂ)) * Uᴴ)ᴴ = U * diagonal (fun i ↦ (f i : ℂ)) * Uᴴ := by
    intro f; simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
    rw [show (star fun i ↦ (f i : ℂ)) = fun i ↦ (f i : ℂ) from funext fun _ ↦ by simp]
  have hdiag_mul : ∀ f g : n → ℝ,
      (U * diagonal (fun i ↦ (f i : ℂ)) * Uᴴ) * (U * diagonal (fun i ↦ (g i : ℂ)) * Uᴴ) =
        U * diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * Uᴴ := by
    intro f g
    have hd : diagonal (fun i ↦ (f i : ℂ)) * diagonal (fun i ↦ (g i : ℂ)) =
        diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]; congr 1; funext i; rw [← Complex.ofReal_mul]
    calc (U * diagonal (fun i ↦ (f i : ℂ)) * Uᴴ) * (U * diagonal (fun i ↦ (g i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i ↦ (f i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ (g i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * Uᴴ := by rw [hUU', Matrix.mul_one, hd]
  have hR_herm : Rᴴ = R := hdiag_herm _
  have hRinv_herm : Rinvᴴ = Rinv := hdiag_herm _
  have hRR : R * R = H := by
    have hd_sq (i : n) : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd_pos i).le
    rw [hdiag_mul]; simp_rw [hd_sq]; exact hH_spec.symm
  have hRRinv : R * Rinv = 1 := by
    have hd_one (i : n) : Real.sqrt (d i) * (Real.sqrt (d i))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [hdiag_mul]; simp_rw [hd_one]; simpa [diagonal_one] using hUU
  have hRinvR : Rinv * R = 1 := by
    have hd_one (i : n) : (Real.sqrt (d i))⁻¹ * Real.sqrt (d i) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [hdiag_mul]; simp_rw [hd_one]; simpa [diagonal_one] using hUU
  have hH_det_eq : H.det = ((∏ i : n, d i : ℝ) : ℂ) := by
    rw [hH_spec, det_mul, det_mul, mul_right_comm, norm_det_unitary_mul_conjTranspose_eq_one hU,
      one_mul, det_diagonal, Complex.ofReal_prod]
  have hH_det_pos : 0 < H.det.re := by
    rw [hH_det_eq, Complex.ofReal_re]; exact Finset.prod_pos fun i _ ↦ hd_pos i
  have hH_norm_det : ‖H.det‖ = H.det.re := by
    rw [hH_det_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hd_pos i).le), Complex.ofReal_re]
  let K : Matrix n n ℂ := Rinv * S * Rinv
  have hK : K.IsHermitian := by
    simp only [K, IsHermitian, conjTranspose_mul, hRinv_herm, hS_herm.eq, Matrix.mul_assoc]
  have hS_eq : R * K * R = S := by
    calc R * (Rinv * S * Rinv) * R = (R * Rinv) * S * (Rinv * R) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hRRinv, hRinvR, Matrix.one_mul, Matrix.mul_one]
  have hX_eq : R * (1 + Complex.I • K) * R = X := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      hRR, hS_eq]
    exact (eq_hermitianPart_add_I_smul_skewHermitianPart X).symm
  let V : Matrix n n ℂ := hK.eigenvectorUnitary
  have hV : V ∈ unitaryGroup n ℂ := hK.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  let μ : n → ℝ := hK.eigenvalues
  have hK_spec : K = V * diagonal (fun i ↦ (μ i : ℂ)) * Vᴴ := by
    simpa [V, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hK.spectral_theorem
  have hIK_spec : 1 + Complex.I • K = V * diagonal (fun i ↦ 1 + Complex.I * (μ i : ℂ)) * Vᴴ := by
    have hdiag : (1 : Matrix n n ℂ) + Complex.I • diagonal (fun i ↦ (μ i : ℂ)) =
        diagonal (fun i ↦ 1 + Complex.I * (μ i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV, Matrix.mul_smul,
      Matrix.smul_mul, ← hK_spec]
  have hdet_conj : ∀ D : n → ℂ, ‖(R * (V * diagonal D * Vᴴ) * R).det‖ =
      H.det.re * ∏ i : n, ‖D i‖ := fun D ↦ by
    have hVdet : (V * diagonal D * Vᴴ).det = ∏ i : n, D i := by
      rw [det_mul, det_mul, mul_right_comm, norm_det_unitary_mul_conjTranspose_eq_one hV,
        one_mul, det_diagonal]
    rw [det_mul, det_mul, hVdet, mul_right_comm R.det, ← det_mul, hRR, norm_mul, hH_norm_det,
      norm_prod]
  refine ⟨μ, hH_det_pos, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hX_eq, hIK_spec]
    rw [hdet_conj]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  · change ‖S.det‖ = H.det.re * ∏ i : n, |μ i|
    conv_lhs => rw [← hS_eq, hK_spec]
    rw [hdet_conj]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
  · intro i
    let v : EuclideanSpace ℂ n := hK.eigenvectorBasis i
    let w : EuclideanSpace ℂ n := Rinv.toEuclideanLin v
    have hv_norm : ‖v‖ = 1 := hK.eigenvectorBasis.norm_eq_one i
    have hRw : R.toEuclideanLin w = v := WithLp.ofLp_injective 2 (by
      change R *ᵥ (Rinv *ᵥ v.ofLp) = v.ofLp; rw [mulVec_mulVec, hRRinv, one_mulVec])
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h, ← hRw] at hv_norm
    have hKv : K.toEuclideanLin v = (μ i : ℂ) • v := WithLp.ofLp_injective 2 (by
      ext j; simpa [v, μ] using congrFun (hK.mulVec_eigenvectorBasis i) j)
    have h1v : (1 : Matrix n n ℂ).toEuclideanLin v = v :=
      WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
    have hvv : ⟪v, v⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow]
    refine ⟨w, hw_ne, ?_⟩
    calc ⟪w, X.toEuclideanLin w⟫_ℂ
        = ⟪w, (Rᴴ * (1 + Complex.I • K) * R).toEuclideanLin w⟫_ℂ := by rw [hR_herm, hX_eq]
      _ = ⟪R.toEuclideanLin w, (1 + Complex.I • K).toEuclideanLin (R.toEuclideanLin w)⟫_ℂ :=
          (Matrix.inner_toEuclideanLin_toEuclideanLin R (1 + Complex.I • K) w).symm
      _ = ⟪v, v + (Complex.I * (μ i : ℂ)) • v⟫_ℂ := by
          rw [hRw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1v, hKv,
            smul_smul]
      _ = 1 + Complex.I * (μ i : ℂ) := by rw [inner_add_right, inner_smul_right, hvv, mul_one]

end SpectralCongruence

section LinDetInequality
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lin's sector-matrix determinant inequality: for `0 ≤ α < π / 2` and `IsSectorMatrix A α`,
`‖A.det‖ ≤ (Real.cos α)⁻¹ ^ Fintype.card n * A.hermitianPart.det.re`. -/
theorem IsSectorMatrix.norm_det_le {A : Matrix n n ℂ} {α : ℝ}
    (hα : 0 ≤ α ∧ α < Real.pi / 2) (hA : IsSectorMatrix A α) :
    ‖A.det‖ ≤ (Real.cos α)⁻¹ ^ Fintype.card n * A.hermitianPart.det.re := by
  obtain ⟨μ, hH_pos, hdet_eq, -, hquad⟩ :=
    exists_eigenvalues_cartesian_ratio hA.posDef_hermitianPart
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hμ_le : ∀ i : n, |μ i| ≤ Real.tan α := fun i ↦ by
    obtain ⟨w, hw_ne, hw_eq⟩ := hquad i
    have hmem := quadratic_mem_sectorSet_of_ne_zero hA hw_ne
    rw [hw_eq, mem_sectorSet_iff] at hmem; simpa using hmem.2
  have hterm_le : ∀ i : n, Real.sqrt (1 + μ i ^ 2) ≤ (Real.cos α)⁻¹ := fun i ↦ by
    have htan_sq : μ i ^ 2 ≤ Real.tan α ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hμ_le i) 2
    have hid : 1 + Real.tan α ^ 2 = (Real.cos α)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]; have hcs := Real.cos_sq_add_sin_sq α
      field_simp [hcos_pos.ne']; linarith
    exact Real.sqrt_le_iff.mpr ⟨(inv_pos.mpr hcos_pos).le, by linarith⟩
  have hprod_le : ∏ i : n, Real.sqrt (1 + μ i ^ 2) ≤ (Real.cos α)⁻¹ ^ Fintype.card n :=
    (Finset.prod_le_prod₀ (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hterm_le i)).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])
  rw [hdet_eq, mul_comm]; exact mul_le_mul_of_nonneg_right hprod_le hH_pos.le

/-- Equivalent cosine-power form of Lin's sector-matrix determinant inequality:
`Real.cos α ^ Fintype.card n * ‖A.det‖ ≤ A.hermitianPart.det.re`. -/
theorem IsSectorMatrix.cos_pow_mul_norm_det_le {A : Matrix n n ℂ} {α : ℝ}
    (hα : 0 ≤ α ∧ α < Real.pi / 2) (hA : IsSectorMatrix A α) :
    Real.cos α ^ Fintype.card n * ‖A.det‖ ≤ A.hermitianPart.det.re := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hle := mul_le_mul_of_nonneg_left (hA.norm_det_le hα) (pow_pos hcos_pos (Fintype.card n)).le
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcos_pos.ne', one_pow, one_mul] at hle
end LinDetInequality

/-! ### 4. Hermitian-part eigenvalues, Ostrowski–Taussky, Taussky (`2 ≤ card n`), and `n = 1` -/

section OstrowskiTaussky
private lemma one_add_prod_le_prod_sqrt_one_add_sq {ι : Type*} (k : ℕ) (s : Finset ι)
    (hs : s.card = k + 2) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∏ i ∈ s, f i ≤ ∏ i ∈ s, Real.sqrt (1 + f i ^ 2) := by
  classical
  induction k generalizing s with
  | zero =>
      obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp hs
      have ha : 0 ≤ f a := hf a (by simp [habs]); have hb : 0 ≤ f b := hf b (by simp [habs])
      rw [habs, Finset.prod_pair hab, Finset.prod_pair hab]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (f a - f b)]
  | succ k ih =>
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      let s' : Finset ι := s.erase a
      have ih' := ih s' (by rw [Finset.card_erase_of_mem ha, hs]; omega)
        fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
      let p : ℝ := ∏ i ∈ s', f i; let q : ℝ := ∏ i ∈ s', Real.sqrt (1 + f i ^ 2)
      have hp : 0 ≤ p := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
      have hfa : 0 ≤ f a := hf a ha
      rw [← Finset.mul_prod_erase s f ha,
        ← Finset.mul_prod_erase s (fun i ↦ Real.sqrt (1 + f i ^ 2)) ha]
      change 1 + f a * p ≤ Real.sqrt (1 + f a ^ 2) * q
      have hstep : 1 + f a * p ≤ Real.sqrt (1 + f a ^ 2) * (1 + p) := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (f a - 1), sq_nonneg (f a), sq_nonneg p]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih' (Real.sqrt_nonneg _))

/-- For any square complex matrix `X`, the `i`-th largest eigenvalue of `X.hermitianPart` is
bounded above by the `i`-th largest singular value of `X`. -/
theorem eigenvalues₀_hermitianPart_le_singularValues {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (i : Fin (Fintype.card n)) :
    X.isHermitian_hermitianPart.eigenvalues₀ i ≤ (toEuclideanLin X).singularValues i := by
  let hH := X.isHermitian_hermitianPart
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  obtain ⟨V, hVdim, hVlow⟩ :=
    hT.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace i
  let A : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := toEuclideanLin X
  let k' : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) := Fin.cast finrank_euclideanSpace.symm i
  let W : Submodule ℂ (EuclideanSpace ℂ n) := A.rightSingularBasis.spanIndices ↑(Finset.Ici k')
  have hWdim : Module.finrank ℂ W = Fintype.card n - (i : ℕ) := by
    rw [A.rightSingularBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
      finrank_euclideanSpace]
  have hinf : V ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
    rw [hVdim, hWdim, finrank_euclideanSpace]; have := i.2; omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
  let x : EuclideanSpace ℂ n := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hnx : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hxW :
      x ∈ A.rightSingularBasis.spanIndices
        {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) | (i : ℕ) ≤ (j : ℕ)} := by
    have hset : (↑(Finset.Ici k') : Set (Fin (Module.finrank ℂ (EuclideanSpace ℂ n)))) =
        {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) | (i : ℕ) ≤ (j : ℕ)} := by
      ext j; simp [k', Fin.le_def]
    rw [← hset]; exact W.smul_mem _ hzW
  have hre : RCLike.re ⟪X.hermitianPart.toEuclideanLin x, x⟫_ℂ =
      (⟪x, X.toEuclideanLin x⟫_ℂ).re := by
    rw [← RCLike.conj_re, inner_conj_symm, X.inner_hermitianPart_eq_re x]; simp
  have hcs : (⟪x, X.toEuclideanLin x⟫_ℂ).re ≤ ‖A x‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hnx, one_mul]))
  have hsv : ‖A x‖ ≤ A.singularValues (i : ℕ) := by
    simpa [hnx] using A.norm_apply_le_singularValues_mul_norm hxW
  exact ((hVlow x (V.smul_mem _ hzV) hnx).trans_eq hre).trans (hcs.trans hsv)

/-- Specialization of `eigenvalues₀_hermitianPart_le_singularValues` to `Fin n`. -/
theorem eigenvalues₀_hermitianPart_le_singularValues_fin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) :
    X.isHermitian_hermitianPart.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) ≤
      (toEuclideanLin X).singularValues i :=
  eigenvalues₀_hermitianPart_le_singularValues X (Fin.cast (Fintype.card_fin n).symm i)

/-- Ostrowski–Taussky determinant inequality: if `X.hermitianPart` is positive definite, then
`X.hermitianPart.det.re ≤ ‖X.det‖`. -/
theorem det_hermitianPart_le_norm_det {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.hermitianPart.PosDef) :
    X.hermitianPart.det.re ≤ ‖X.det‖ := by
  obtain ⟨μ, hH_pos, hdet_eq, -, -⟩ := exists_eigenvalues_cartesian_ratio hX
  have hprod_ge : 1 ≤ ∏ i : n, Real.sqrt (1 + μ i ^ 2) :=
    Finset.one_le_prod₀ fun i _ ↦ Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (μ i)])
  rw [hdet_eq]; simpa using mul_le_mul_of_nonneg_left hprod_ge hH_pos.le

/-- Taussky's determinant inequality: if `2 ≤ Fintype.card n` and `X.hermitianPart` is positive
definite, then `X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖ ≤ ‖X.det‖`. -/
theorem det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det
    {n : Type*} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {X : Matrix n n ℂ} (hX : X.hermitianPart.PosDef) :
    X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖ ≤ ‖X.det‖ := by
  obtain ⟨μ, hH_pos, hdet_eq, hS_eq, -⟩ := exists_eigenvalues_cartesian_ratio hX
  have hcard : (Finset.univ : Finset n).card = (Fintype.card n - 2) + 2 := by
    rw [Finset.card_univ]; omega
  have hineq := one_add_prod_le_prod_sqrt_one_add_sq (Fintype.card n - 2) Finset.univ hcard
    (fun i ↦ |μ i|) fun _ _ ↦ abs_nonneg _
  simp_rw [sq_abs] at hineq; rw [hdet_eq, hS_eq]
  linarith [mul_le_mul_of_nonneg_left hineq hH_pos.le]

/-- At order `1`, `X = [[1 + i]] : Matrix (Fin 1) (Fin 1) ℂ` has positive definite Hermitian part
`[[1]]`, yet `‖X.det‖ = √2 < 2 = X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖`, showing that
`2 ≤ Fintype.card n` is sharp in Taussky's determinant inequality. -/
theorem not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one :
    let X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1 + Complex.I
    X.hermitianPart.PosDef ∧ ‖X.det‖ < X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖ := by
  dsimp only
  let X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1 + Complex.I
  have hH_eq : X.hermitianPart 0 0 = 1 := by rw [hermitianPart_apply]; simp [X]; ring
  have hS_eq : X.skewHermitianPart 0 0 = 1 := by
    rw [skewHermitianPart_apply]; simp only [X, of_apply, Complex.star_def, map_add, Complex.conj_I]
    apply Complex.ext <;> simp; ring
  have hX_det : ‖X.det‖ = Real.sqrt 2 := by
    rw [det_fin_one]; change ‖1 + Complex.I‖ = Real.sqrt 2
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hsqrt2 : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  refine ⟨by rw [posDef_fin_one_iff, hH_eq]; exact zero_lt_one, ?_⟩
  rw [hX_det, det_fin_one, hH_eq, Complex.one_re, det_fin_one, hS_eq, norm_one]; linarith

end OstrowskiTaussky

/-! ### 5. Fischer's block-matrix inequality -/

section Fischer

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

private lemma det_submatrix_fst_fiber (H : Matrix (m × k) (m × k) 𝕜) (i : m) :
    (H.submatrix (fun x : {p : m × k // p.1 = i} ↦ x.1)
      (fun x : {p : m × k // p.1 = i} ↦ x.1)).det = (blockMatrix H i i).det := by
  let e : k ≃ {p : m × k // p.1 = i} :=
    { toFun := fun j ↦ ⟨(i, j), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by subst hab; rfl }
  have hsub : (H.submatrix (fun x : {p : m × k // p.1 = i} ↦ x.1)
      (fun x : {p : m × k // p.1 = i} ↦ x.1)).submatrix e e = blockMatrix H i i := by
    ext a b; simp [blockMatrix_apply, e]
  rw [← hsub, det_submatrix_equiv_self e]

/-- Fischer's inequality for positive semidefinite block matrices indexed by `m × k`:
`H.det ≤ ∏ i : m, (blockMatrix H i i).det`. -/
theorem det_le_prod_blockMatrix {H : Matrix (m × k) (m × k) 𝕜} (hH : H.PosSemidef) :
    H.det ≤ ∏ i : m, (blockMatrix H i i).det :=
  (hH.det_le_prod_submatrix Prod.fst).trans_eq
    (Finset.prod_congr rfl fun i _ ↦ det_submatrix_fst_fiber H i)

/-- Real-part formulation of Fischer's inequality for positive semidefinite block matrices indexed
by `m × k`: `RCLike.re H.det ≤ ∏ i : m, RCLike.re (blockMatrix H i i).det`. -/
theorem re_det_le_prod_blockMatrix {H : Matrix (m × k) (m × k) 𝕜} (hH : H.PosSemidef) :
    RCLike.re H.det ≤ ∏ i : m, RCLike.re (blockMatrix H i i).det :=
  (hH.re_det_le_prod_re_submatrix Prod.fst).trans_eq
    (Finset.prod_congr rfl fun i _ ↦ congrArg RCLike.re (det_submatrix_fst_fiber H i))
end Fischer

/-! ### 6. Partial-trace closure for sector matrices -/

section PartialTrace
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If `H` is a sector matrix of angle `α` and `Nonempty m`, then `H.partialTraceLeft` is a sector
matrix of angle `α`. -/
theorem IsSectorMatrix.partialTraceLeft [Nonempty m] {H : Matrix (m × n) (m × n) ℂ} {α : ℝ}
    (hH : IsSectorMatrix H α) : IsSectorMatrix H.partialTraceLeft α := by
  rw [partialTraceLeft_eq_sum_blockMatrix]
  refine IsSectorMatrix.sum Finset.univ_nonempty fun k _ ↦ ?_
  rw [blockMatrix_def]; exact hH.submatrix_inj fun _ _ h ↦ (Prod.mk.inj h).2

/-- If `H` is a sector matrix of angle `α` and `Nonempty n`, then `H.partialTraceRight` is a sector
matrix of angle `α`. -/
theorem IsSectorMatrix.partialTraceRight [Nonempty n] {H : Matrix (m × n) (m × n) ℂ} {α : ℝ}
    (hH : IsSectorMatrix H α) : IsSectorMatrix H.partialTraceRight α := by
  rw [partialTraceRight_eq_partialTraceLeft_blockSwap]; exact hH.blockSwap.partialTraceLeft
end PartialTrace

/-! ### 7. Concrete non-Hermitian `Fin 2 × Fin 2` sector matrix witness ($\alpha = \pi / 4$) -/

section Witness
/-- Concrete non-Hermitian `Fin 2 × Fin 2` sector matrix of angle `π / 4`, defined as
`2 • 1 + u uᴴ + i diag(1, 0, 0, -1)` for `u = (1, 1, 1, 0)`. -/
def sectorWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (if p = q then (2 : ℂ) + Complex.I * (if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
    else 0) + (if p = (1, 1) then (0 : ℂ) else 1) * (if q = (1, 1) then (0 : ℂ) else 1)
/-- Definitional expansion of `sectorWitness`. -/
theorem sectorWitness_def :
    sectorWitness = Matrix.of fun p q ↦
      (if p = q then (2 : ℂ) + Complex.I * (if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
      else 0) + (if p = (1, 1) then (0 : ℂ) else 1) * (if q = (1, 1) then (0 : ℂ) else 1) := by rfl
/-- Entrywise evaluation of `sectorWitness`. -/
@[simp, grind =] theorem sectorWitness_apply (p q : Fin 2 × Fin 2) :
    sectorWitness p q =
      (if p = q then (2 : ℂ) + Complex.I * (if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
      else 0) + (if p = (1, 1) then (0 : ℂ) else 1) * (if q = (1, 1) then (0 : ℂ) else 1) := by rfl
/-- `sectorWitness` is not Hermitian. -/
theorem sectorWitness_ne_conjTranspose : sectorWitness ≠ sectorWitnessᴴ := by
  intro h; have h00 := congrArg Complex.im (congrFun (congrFun h (0, 0)) (0, 0))
  simp [sectorWitness_apply] at h00; norm_num at h00

/-- `sectorWitness` is a sector matrix of angle `π / 4`. -/
theorem isSectorMatrix_sectorWitness : IsSectorMatrix sectorWitness (Real.pi / 4) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  have hx_sq : ∑ p : Fin 2 × Fin 2, ‖x p‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow] at h; exact h.symm
  let u : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 1) then 0 else 1
  let d : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hu_star : star u = u := by ext p; by_cases hp : p = (1, 1) <;> simp [u, hp]
  have hmat : sectorWitness =
      (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        vecMulVec u (star u) + Complex.I • diagonal d := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp only [sectorWitness_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, vecMulVec_apply, diagonal_apply_eq, u, d,
        hu_star]; ring
    · simp [sectorWitness_apply, hpq, vecMulVec_apply, u, hu_star]
  let s : ℂ := ∑ p : Fin 2 × Fin 2, star (u p) * x p
  have hq : ⟪x, sectorWitness.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ sectorWitness *ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h1 : star x.ofLp ⬝ᵥ ((2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *ᵥ x.ofLp =
      2 := by
    have hxx : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hx]; simp
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hxx, mul_one]
  have h2 : star x.ofLp ⬝ᵥ (vecMulVec u (star u) *ᵥ x.ofLp) = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    have hm : star x.ofLp ⬝ᵥ (vecMulVec u (star u) *ᵥ x.ofLp) = star s * s := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
      calc ∑ i, star (x.ofLp i) * ∑ j, u i * star (u j) * x.ofLp j
          = ∑ i, (star (x.ofLp i) * u i) * ∑ j, star (u j) * x.ofLp j :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc, ← Finset.mul_sum]
        _ = (∑ i, star (x.ofLp i) * u i) * ∑ j, star (u j) * x.ofLp j := (Finset.sum_mul _ _ _).symm
        _ = star s * s := by congr 1; simp [s, star_sum, mul_comm]
    rw [hm, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have h3 : star x.ofLp ⬝ᵥ ((Complex.I • diagonal d) *ᵥ x.ofLp) =
      Complex.I * ((‖x (0, 0)‖ ^ 2 - ‖x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    have hterm (p : Fin 2 × Fin 2) : star (x.ofLp p) * (d p * x.ofLp p) =
        d p * ((‖x.ofLp p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (x.ofLp p)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, d]; ring
  have hinner : ⟪x, sectorWitness.toEuclideanLin x⟫_ℂ =
      ((2 + ‖s‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖x (0, 0)‖ ^ 2 - ‖x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hq, hmat, add_mulVec, dotProduct_add, add_mulVec, dotProduct_add, h1, h2, h3]
    push_cast; ring
  have hre_eq : (⟪x, sectorWitness.toEuclideanLin x⟫_ℂ).re = 2 + ‖s‖ ^ 2 := by
    rw [hinner]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have him_eq : (⟪x, sectorWitness.toEuclideanLin x⟫_ℂ).im = ‖x (0, 0)‖ ^ 2 - ‖x (1, 1)‖ ^ 2 := by
    rw [hinner]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]; ring
  rw [mem_sectorSet_iff, Real.tan_pi_div_four, mul_one, hre_eq, him_eq]
  have hsum_00_11 : ‖x (0, 0)‖ ^ 2 + ‖x (1, 1)‖ ^ 2 ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin 2 × Fin 2 ↦ ‖x p‖ ^ 2)
      (s := ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ ↦ sq_nonneg _)
    rwa [Finset.sum_pair (by decide), hx_sq] at hle
  refine ⟨by positivity, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [sq_nonneg ‖s‖, sq_nonneg ‖x (0, 0)‖, sq_nonneg ‖x (1, 1)‖]

/-- Verification of non-Hermiticity, positive definiteness of `sectorWitness.hermitianPart`,
partial-trace sector preservation, Lin's determinant bound, and the Hermitian-part spectral and
Taussky bounds on `sectorWitness.partialTraceLeft`. -/
theorem sectorWitness_section2_properties :
    sectorWitness ≠ sectorWitnessᴴ ∧ sectorWitness.hermitianPart.PosDef ∧
      IsSectorMatrix sectorWitness.partialTraceLeft (Real.pi / 4) ∧
      IsSectorMatrix sectorWitness.partialTraceRight (Real.pi / 4) ∧
      ‖sectorWitness.det‖ ≤ (Real.cos (Real.pi / 4))⁻¹ ^ Fintype.card (Fin 2 × Fin 2) *
          sectorWitness.hermitianPart.det.re ∧
      sectorWitness.partialTraceLeft.hermitianPart.PosDef ∧
      sectorWitness.partialTraceLeft.hermitianPart.det.re +
        ‖sectorWitness.partialTraceLeft.skewHermitianPart.det‖ ≤
        ‖sectorWitness.partialTraceLeft.det‖ ∧
      ∀ i : Fin 2, sectorWitness.partialTraceLeft.isHermitian_hermitianPart.eigenvalues₀
          (Fin.cast (Fintype.card_fin 2).symm i) ≤
          (toEuclideanLin sectorWitness.partialTraceLeft).singularValues i := by
  have hα : (0 : ℝ) ≤ Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsw := isSectorMatrix_sectorWitness
  have htr1 := hsw.partialTraceLeft
  exact ⟨sectorWitness_ne_conjTranspose, hsw.posDef_hermitianPart, htr1,
    hsw.partialTraceRight, hsw.norm_det_le hα, htr1.posDef_hermitianPart,
    det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det (by simp)
      htr1.posDef_hermitianPart,
    fun i ↦ eigenvalues₀_hermitianPart_le_singularValues_fin sectorWitness.partialTraceLeft i⟩

end Witness
end Papers.arxiv_2003_04520
