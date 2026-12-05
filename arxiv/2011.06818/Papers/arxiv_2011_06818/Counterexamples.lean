module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06818.UniformQ1

/-!
# Statement Discrepancies, Non-Diagonal Counterexamples, and Sharp Repairs

Formalization of two statement discrepancies in the compiled source of Davod Khojasteh Salkuyeh,
*"A new iterative method for solving a class of two-by-two block complex linear systems"*
(`arXiv:2011.06818v2`), together with non-diagonal positive definite counterexamples and sharp
repairs proved under standard Lean axioms:

1. **Intermediate `‖ℛ_α‖₂²` spectral radius display (`ASSS-Rev.tex:472`)**:
   - The intermediate display in the proof of Theorem 1 includes a spurious trailing
     `(α I + ℳ)⁻¹` factor, writing `ρ((α I + ℳ)⁻² (α² I + ℳ²) (α I + ℳ)⁻¹)` in place of
     `ρ((α I + ℳ)⁻² (α² I + ℳ²))` (which does not affect the subsequent main bound Eq. (16)).
   - `l2_opNorm_asssR_sq_eq_spectralRadius_repair` proves the exact repaired identity
     `‖ℛ_α‖₂² = ρ((α I + ℳ)⁻² (α² I + ℳ²))` for every positive semidefinite matrix `M`.
   - `l2_opNorm_asssR_sq_ne_cubed_inv_fin_two` disproves the printed cubed-inverse expression on
     the non-diagonal `2 × 2` SPD matrix `M = ![![4, 1], ![1, 4]]` with `ν = 1`, `ω = 1`, `α = 1`
     (`13 / 18 ≠ 5 / 32`), and `l2_opNorm_asssR_sq_ne_cubed_inv_fin_one` records the exact scalar
     evaluation on `M = 2 • 1` (`Fin 1`) with `ν = 1`, `ω = 1`, `α = 1` (`5 / 9` vs. `5 / 27`).

2. **Asymptotic Wathen bounds vs. finite-grid eigenvalues (`ASSS-Rev.tex:665-669`)**:
   - In Section 5, lines `665-669` state that the smallest and largest eigenvalues of
     the diagonally preconditioned uniform Dirichlet `Q_1` mass matrix `N = D⁻¹ M` equal the
     asymptotic Wathen bounds `1 / 4` and `9 / 4`, and consequently write `α* = (3 / 4) ϑ`. As
     established in `UniformQ1.lean`, `1 / 4`, `9 / 4`, and `(3 / 4) ϑ` are the sharp `m → ∞`
     mesh-refinement limits (`tendsto_q1PrecondMass_extremal_and_optAlpha`), whereas on any finite
     `m × m` interior grid the extremal eigenvalues are `(1 ∓ (1 / 2) cos(π / (m + 1)))²` and
     `α* = ϑ (1 - (1 / 4) cos²(π / (m + 1)))`.
   - `q1PrecondMass_twoByTwo_counterexample` evaluates the non-diagonal `4 × 4` uniform Dirichlet
     `Q_1` mass matrix `Matrix.q1Mass2D 2 (1 / 3)` (`m = 2`, `h = 1 / 3`), where `λ_min = (9 / 16)
     ϑ`, `λ_max = (25 / 16) ϑ`, `1 / 4, 9 / 4 ∉ spectrum ℝ (D⁻¹ M)`, and `α* = 5 / 108 ≠ 1 / 27 =
     (3 / 4) ϑ`.
   - `q1PrecondMass_oneByOne_counterexample` records the `m = 1`, `h = 1 / 2` grid (`N = 1`,
     `α* = 1 / 9 ≠ 1 / 12`), and `q1PrecondMass_endpoints_not_mem_and_optAlpha_gt` establishes
     that `1 / 4, 9 / 4 ∉ spectrum ℝ (D⁻¹ M)` and `(3 / 4) ϑ < α*` on every finite grid `1 ≤ m`,
     `0 < h`.

## Main declarations

- `Papers.arxiv_2011_06818.l2_opNorm_asssR_sq_eq_spectralRadius_repair`,
  `l2_opNorm_asssR_sq_ne_cubed_inv_fin_two`, `l2_opNorm_asssR_sq_ne_cubed_inv_fin_one`.
- `q1PrecondMass_twoByTwo_counterexample`, `q1PrecondMass_oneByOne_counterexample`,
  `q1PrecondMass_endpoints_not_mem_and_optAlpha_gt`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`):
  - `ASSS-Rev.tex:472` (Section 2, proof of Theorem 1):
    `l2_opNorm_asssR_sq_eq_spectralRadius_repair`, `l2_opNorm_asssR_sq_ne_cubed_inv_fin_two`,
    `l2_opNorm_asssR_sq_ne_cubed_inv_fin_one`.
  - `ASSS-Rev.tex:665-669` (Section 5, uniform Dirichlet `Q_1` mass spectrum and `α*`):
    `q1PrecondMass_twoByTwo_counterexample`, `q1PrecondMass_oneByOne_counterexample`,
    `q1PrecondMass_endpoints_not_mem_and_optAlpha_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section Counterexamples

open Filter Matrix Topology
open scoped Kronecker Matrix Matrix.Norms.L2Operator ENNReal NNReal

/-! ### Auxiliary Complex Spectrum Lemmas -/

section Helpers

private lemma spectrum_smul_one_complex {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (c : ℂ) : spectrum ℂ (c • (1 : Matrix J J ℂ)) = {c} := by
  ext x
  simp only [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rw [← sub_smul]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    refine isUnit_iff_exists_inv.mpr ⟨(x - c)⁻¹ • 1, ?_⟩
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul, Matrix.one_mul]
  · rintro rfl hunit
    rw [sub_self, zero_smul] at hunit
    exact not_isUnit_zero hunit

private lemma spectralRadius_smul_one_ofReal {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {c : ℝ} (hc : 0 ≤ c) :
    spectralRadius ℂ ((c • (1 : Matrix J J ℝ)).map Complex.ofReal) = ENNReal.ofReal c := by
  have hmap : (c • (1 : Matrix J J ℝ)).map Complex.ofReal = (c : ℂ) • (1 : Matrix J J ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, spectralRadius_eq_of_unital, spectrum_smul_one_complex (c : ℂ)]
  simp [ENNReal.ofReal_eq_coe_nnreal hc, Real.nnNorm_of_nonneg hc]

private lemma isUnit_diagonal_iff {J : Type*} [Fintype J] [DecidableEq J] (u : J → ℂ) :
    IsUnit (diagonal u) ↔ ∀ j : J, u j ≠ 0 := by
  constructor
  · rintro ⟨v, hv⟩ j h0
    have h1 : (v : Matrix J J ℂ) * (v⁻¹ : (Matrix J J ℂ)ˣ) = 1 := Units.mul_inv v
    rw [hv] at h1
    have hmul := congr_fun (congr_fun h1 j) j
    simp [Matrix.diagonal_mul, h0] at hmul
  · intro hne
    refine isUnit_iff_exists_inv.mpr ⟨diagonal fun j ↦ (u j)⁻¹, ?_⟩
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hne i)]
    · simp [hij]

private lemma spectrum_map_ofReal_conj_diagonal {J : Type*} [Fintype J] [DecidableEq J]
    {X V W : Matrix J J ℝ} (hVW : V * W = 1) (hWV : W * V = 1) (f : J → ℝ)
    (hX : X = V * diagonal f * W) :
    spectrum ℂ (X.map Complex.ofReal) = Set.range (fun j : J ↦ (f j : ℂ)) := by
  let Vc : Matrix J J ℂ := V.map Complex.ofReal
  let Wc : Matrix J J ℂ := W.map Complex.ofReal
  have hVcWc : Vc * Wc = 1 := by
    change RingHom.mapMatrix Complex.ofRealHom V * RingHom.mapMatrix Complex.ofRealHom W = 1
    rw [← map_mul, hVW, map_one]
  have hWcVc : Wc * Vc = 1 := by
    change RingHom.mapMatrix Complex.ofRealHom W * RingHom.mapMatrix Complex.ofRealHom V = 1
    rw [← map_mul, hWV, map_one]
  let e : Matrix J J ℂ ≃ₐ[ℂ] Matrix J J ℂ :=
    { toFun := fun Y ↦ Vc * Y * Wc
      invFun := fun Y ↦ Wc * Y * Vc
      left_inv := fun Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [hWcVc, Matrix.mul_one, ← Matrix.mul_assoc, hWcVc, Matrix.one_mul]
      right_inv := fun Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [hVcWc, Matrix.mul_one, ← Matrix.mul_assoc, hVcWc, Matrix.one_mul]
      map_mul' := fun Y Z ↦ by
        calc Vc * (Y * Z) * Wc
            = Vc * Y * (Wc * Vc) * Z * Wc := by
              rw [hWcVc, Matrix.mul_one, Matrix.mul_assoc Vc Y Z]
          _ = (Vc * Y * Wc) * (Vc * Z * Wc) := by simp only [Matrix.mul_assoc]
      map_add' := fun Y Z ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hVcWc] }
  have hdiagC : (diagonal f).map Complex.ofReal = diagonal fun j : J ↦ (f j : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmapX : X.map Complex.ofReal = e (diagonal fun j : J ↦ (f j : ℂ)) := by
    change RingHom.mapMatrix Complex.ofRealHom X = Vc * _ * Wc
    rw [hX, map_mul, map_mul]
    exact congrArg (fun Y ↦ Vc * Y * Wc) hdiagC
  rw [hmapX, AlgEquiv.spectrum_eq e]
  ext x
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, smul_one_eq_diagonal,
    show (diagonal fun _ : J ↦ x) - diagonal (fun j ↦ (f j : ℂ)) =
      diagonal fun j ↦ x - (f j : ℂ) by ext i j; by_cases hij : i = j <;> simp [hij],
    isUnit_diagonal_iff]
  push Not
  simp only [Set.mem_range]
  exact exists_congr fun j ↦ ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ by simp [h]⟩

private lemma nnnorm_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr]

end Helpers

/-! ### 1. Squared Operator Norm `‖ℛ_α‖₂²` vs. Spurious Trailing `(α I + ℳ)⁻¹` Factor -/

section DiscrepancyAsssR

/-- Sharp spectral radius identity for `‖ℛ_α‖₂²`: for every finite index type `I`, every positive
semidefinite `M`, and `0 < ν`, `0 < α`, omitting the spurious trailing `(α I + ℳ)⁻¹` factor
yields the exact identity `‖ℛ_α‖₂² = ρ((α I + ℳ)⁻² (α² I + ℳ²))`. -/
theorem l2_opNorm_asssR_sq_eq_spectralRadius_repair {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    ENNReal.ofReal (‖asssR M ν ω α‖ ^ 2) =
      spectralRadius ℂ
        ((((α • 1 + matM M)⁻¹ ^ 2 * (α ^ 2 • 1 + matM M ^ 2))).map Complex.ofReal) := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · have hR0 : asssR M ν ω α = 0 := Subsingleton.elim _ _
    have hB0 : (((α • 1 + matM M)⁻¹ ^ 2 * (α ^ 2 • 1 + matM M ^ 2))).map Complex.ofReal = 0 :=
      Subsingleton.elim _ _
    rw [hR0, hB0, norm_zero, sq, mul_zero, ENNReal.ofReal_zero,
      spectrum.SpectralRadius.of_subsingleton]
  · rw [l2_opNorm_asssR_eq hM hν hα ω]
    let hH := hM.isHermitian
    let U : unitaryGroup I ℝ := hH.eigenvectorUnitary
    let d : I → ℝ := hH.eigenvalues
    let g : I → ℝ := fun i ↦ (asssSpecFactor α (d i)) ^ 2
    have hUU : (U : Matrix I I ℝ) * star (U : Matrix I I ℝ) = 1 := Unitary.mul_star_self_of_mem U.2
    have hUstarU : star (U : Matrix I I ℝ) * (U : Matrix I I ℝ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    have hspec : M = (U : Matrix I I ℝ) * diagonal d * star (U : Matrix I I ℝ) := by
      simpa [U, d, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hconj_diag : ∀ f₁ f₂ : I → ℝ,
        ((U : Matrix I I ℝ) * diagonal f₁ * star (U : Matrix I I ℝ)) *
          ((U : Matrix I I ℝ) * diagonal f₂ * star (U : Matrix I I ℝ)) =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ f₁ i * f₂ i) * star (U : Matrix I I ℝ) := by
      intro f₁ f₂
      calc ((U : Matrix I I ℝ) * diagonal f₁ * star (U : Matrix I I ℝ)) *
            ((U : Matrix I I ℝ) * diagonal f₂ * star (U : Matrix I I ℝ))
        _ = (U : Matrix I I ℝ) * diagonal f₁ * (star (U : Matrix I I ℝ) * (U : Matrix I I ℝ)) *
              diagonal f₂ * star (U : Matrix I I ℝ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix I I ℝ) * (diagonal f₁ * diagonal f₂) * star (U : Matrix I I ℝ) := by
            rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U : Matrix I I ℝ) * diagonal (fun i ↦ f₁ i * f₂ i) * star (U : Matrix I I ℝ) := by
            rw [diagonal_mul_diagonal]
    have hsmul_diag : ∀ c : ℝ,
        c • (1 : Matrix I I ℝ) =
          (U : Matrix I I ℝ) * diagonal (fun _ ↦ c) * star (U : Matrix I I ℝ) := fun c ↦ by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have halphaM_unit : IsUnit (α • (1 : Matrix I I ℝ) + M) :=
      ((PosDef.one : (1 : Matrix I I ℝ).PosDef).smul hα).add_posSemidef hM |>.isUnit
    have halphaM_diag : α • (1 : Matrix I I ℝ) + M =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ α + d i) * star (U : Matrix I I ℝ) := by
      rw [hsmul_diag α, hspec, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
    have halphaM_inv_diag : (α • (1 : Matrix I I ℝ) + M)⁻¹ =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ (α + d i)⁻¹) * star (U : Matrix I I ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [halphaM_diag, hconj_diag]
      have hd1 : diagonal (fun i ↦ (α + d i) * (α + d i)⁻¹) = (1 : Matrix I I ℝ) := by
        rw [← diagonal_one]; congr 1; funext i
        exact mul_inv_cancel₀ (by linarith [hM.eigenvalues_nonneg i])
      rw [hd1, Matrix.mul_one, hUU]
    have hsq_diag : α ^ 2 • (1 : Matrix I I ℝ) + M ^ 2 =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ α ^ 2 + d i ^ 2) * star (U : Matrix I I ℝ) := by
      have hM2 : M ^ 2 =
          (U : Matrix I I ℝ) * diagonal (fun i ↦ d i ^ 2) * star (U : Matrix I I ℝ) := by
        rw [sq, hspec, hconj_diag]; simp_rw [sq]
      rw [hsmul_diag (α ^ 2), hM2, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
    have hblock_I : (α • (1 : Matrix I I ℝ) + M)⁻¹ ^ 2 * (α ^ 2 • 1 + M ^ 2) =
        (U : Matrix I I ℝ) * diagonal g * star (U : Matrix I I ℝ) := by
      rw [sq, halphaM_inv_diag, hsq_diag, hconj_diag, hconj_diag]
      congr 1
      have hfn : (fun i ↦ (α + d i)⁻¹ * (α + d i)⁻¹ * (α ^ 2 + d i ^ 2)) = g := by
        funext i
        dsimp only [g]
        rw [asssSpecFactor_def, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [(by linarith [hM.eigenvalues_nonneg i] : 0 < α + d i).ne']
      rw [hfn]
    have hmat_inv : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)⁻¹ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + M)⁻¹ := by
      have hk1 : α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + M) := by
        rw [matM_def, kronecker_add, kronecker_smul, one_kronecker_one]
      rw [hk1]
      refine Matrix.inv_eq_right_inv ?_
      rw [← mul_kronecker_mul, Matrix.one_mul,
        mul_nonsing_inv _ ((α • 1 + M).isUnit_iff_isUnit_det.mp halphaM_unit), one_kronecker_one]
    have hmat_sq : α ^ 2 • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M ^ 2 =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α ^ 2 • (1 : Matrix I I ℝ) + M ^ 2) := by
      rw [show matM M ^ 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (M ^ 2) by
        rw [sq, sq, matM_def, ← mul_kronecker_mul, Matrix.one_mul],
        kronecker_add, kronecker_smul, one_kronecker_one]
    let V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (U : Matrix I I ℝ)
    let W : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ star (U : Matrix I I ℝ)
    have hVW : V * W = 1 := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hUU, one_kronecker_one]
    have hWV : W * V = 1 := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hUstarU, one_kronecker_one]
    have hB_diag : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)⁻¹ ^ 2 *
          (α ^ 2 • 1 + matM M ^ 2) =
        V * diagonal (fun p : Fin 4 × I ↦ g p.2) * W := by
      rw [hmat_inv, sq, ← mul_kronecker_mul, Matrix.one_mul, hmat_sq, ← mul_kronecker_mul,
        Matrix.one_mul, ← sq, hblock_I]
      have hdiagK : (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ diagonal g =
          diagonal (fun p : Fin 4 × I ↦ g p.2) := by
        rw [← diagonal_one, diagonal_kronecker_diagonal]; congr 1; ext p; simp
      rw [← hdiagK, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    have hspecB := spectrum_map_ofReal_conj_diagonal hVW hWV (fun p : Fin 4 × I ↦ g p.2) hB_diag
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ asssSpecFactor α (d i))
      Finset.univ_nonempty
    have hz_eq : asssZeta M α = asssSpecFactor α (d i₀) := by
      rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]
      exact le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi₀ j (Finset.mem_univ j)))
        (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
    rw [hz_eq, spectralRadius_eq_of_unital, hspecB, iSup_range]
    have hle_all : ∀ p : Fin 4 × I, (‖(g p.2 : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (g i₀) := fun p ↦ by
      have hg_le : g p.2 ≤ g i₀ := (sq_le_sq₀
        (asssSpecFactor_pos hα (hM.eigenvalues_nonneg p.2)).le
        (asssSpecFactor_pos hα (hM.eigenvalues_nonneg i₀)).le).mpr (hi₀ p.2 (Finset.mem_univ p.2))
      rw [nnnorm_ofReal_eq (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hg_le
    have hge_i0 : ENNReal.ofReal (g i₀) ≤
        ⨆ p : Fin 4 × I, (‖(g p.2 : ℂ)‖₊ : ℝ≥0∞) := by
      refine le_iSup_of_le (0, i₀) ?_
      rw [nnnorm_ofReal_eq (sq_nonneg _)]
    exact le_antisymm hge_i0 (iSup_le hle_all)

/-- Non-diagonal `2 × 2` SPD counterexample to the intermediate cubed-inverse spectral radius
expression: on `M = ![![4, 1], ![1, 4]]` (eigenvalues `3` and `5`) with `ν = 1`, `ω = 1`, `α = 1`,
`‖ℛ_α‖₂² ≥ 13 / 18` whereas `ρ((I + ℳ)⁻² (I + ℳ²) (I + ℳ)⁻¹) ≤ 5 / 32`. -/
theorem l2_opNorm_asssR_sq_ne_cubed_inv_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 4]]
    M.PosDef ∧ M 0 1 ≠ 0 ∧
      ENNReal.ofReal (‖asssR M 1 1 1‖ ^ 2) ≠
        spectralRadius ℂ ((((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
          ((1 : ℝ) • 1 + matM M)⁻¹).map Complex.ofReal) := by
  intro M
  have hM : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M], fun x hx ↦ ?_⟩
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx01 with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]
    simp only [M, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hM01 : M 0 1 ≠ 0 := by simp [M]
  have h5_mem : (5 : ℝ) ∈ spectrum ℝ M := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_exists_inv']
    rintro ⟨w, hw⟩
    have hker : ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) *ᵥ (![1, 1] : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hu : (![1, 1] : Fin 2 → ℝ) = 0 := by
      calc (![1, 1] : Fin 2 → ℝ)
          = 1 *ᵥ ![1, 1] := (one_mulVec _).symm
        _ = (w * ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M)) *ᵥ ![1, 1] := by rw [hw]
        _ = w *ᵥ (((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) *ᵥ ![1, 1]) := by
            rw [← mulVec_mulVec]
        _ = 0 := by rw [hker, mulVec_zero]
    have h0 := congrFun hu 0
    simp at h0
  have hnorm_ge : ENNReal.ofReal (13 / 18) ≤ ENNReal.ofReal (‖asssR M 1 1 1‖ ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [l2_opNorm_asssR_eq hM.posSemidef one_pos one_pos 1]
    have hbdd : BddAbove ((asssSpecFactor 1) '' spectrum ℝ M) := by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues, ← Set.range_comp]
      exact (Set.finite_range _).bddAbove
    have hzeta_ge : asssSpecFactor 1 5 ≤ asssZeta M 1 := by
      rw [asssZeta_def]; exact le_csSup hbdd ⟨5, h5_mem, rfl⟩
    have hpos5 : 0 ≤ asssSpecFactor 1 5 :=
      (asssSpecFactor_pos one_pos (by norm_num : (0 : ℝ) ≤ 5)).le
    have hsq5 : (asssSpecFactor 1 5) ^ 2 = 13 / 18 := by
      rw [asssSpecFactor_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq_le := (sq_le_sq₀ hpos5 (hpos5.trans hzeta_ge)).mpr hzeta_ge
    linarith
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![1 / 2, 1 / 2]]
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv2 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M)⁻¹ =
      Matrix.of ![![5 / 24, -1 / 24], ![-1 / 24, 5 / 24]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    ((1 : ℝ) • 1 + M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + M ^ 2) * ((1 : ℝ) • 1 + M)⁻¹
  let g₂ : Fin 2 → ℝ := ![5 / 32, 13 / 108]
  have hB₂_diag : B₂ = P * diagonal g₂ * Pinv := by
    dsimp only [B₂]
    rw [hinv2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, P, Pinv, g₂, sq, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hunit2 : IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M) :=
    ((PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul one_pos).add_posSemidef
      hM.posSemidef |>.isUnit
  have hmat_inv : ((1 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ) + matM M)⁻¹ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M)⁻¹ := by
    rw [show (1 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ) + matM M =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M) by
      rw [matM_def, kronecker_add, kronecker_smul, one_kronecker_one]]
    refine Matrix.inv_eq_right_inv ?_
    rw [← mul_kronecker_mul, Matrix.one_mul,
      mul_nonsing_inv _ (((1 : ℝ) • 1 + M).isUnit_iff_isUnit_det.mp hunit2), one_kronecker_one]
  have hmat_sq : (1 : ℝ) ^ 2 • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ) + matM M ^ 2 =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M ^ 2) := by
    rw [show matM M ^ 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (M ^ 2) by
      rw [sq, sq, matM_def, ← mul_kronecker_mul, Matrix.one_mul],
      kronecker_add, kronecker_smul, one_kronecker_one]
  let V : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ P
  let W : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Pinv
  have hVW : V * W = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hPPinv, one_kronecker_one]
  have hWV : W * V = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hPinvP, one_kronecker_one]
  have hX_diag : ((1 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ) + matM M)⁻¹ ^ 2 *
        ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) * ((1 : ℝ) • 1 + matM M)⁻¹ =
      V * diagonal (fun p : Fin 4 × Fin 2 ↦ g₂ p.2) * W := by
    rw [hmat_inv, sq, ← mul_kronecker_mul, Matrix.one_mul, hmat_sq, ← mul_kronecker_mul,
      Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul, ← sq,
      show ((1 : ℝ) • 1 + M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + M ^ 2) * ((1 : ℝ) • 1 + M)⁻¹ = B₂
        from rfl,
      hB₂_diag]
    have hdiagK : (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ diagonal g₂ =
        diagonal (fun p : Fin 4 × Fin 2 ↦ g₂ p.2) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal]; congr 1; ext p; simp
    rw [← hdiagK, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hspecX := spectrum_map_ofReal_conj_diagonal hVW hWV (fun p : Fin 4 × Fin 2 ↦ g₂ p.2) hX_diag
  have hrho_le : spectralRadius ℂ ((((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
      ((1 : ℝ) • 1 + matM M)⁻¹).map Complex.ofReal) ≤ ENNReal.ofReal (5 / 32) := by
    rw [spectralRadius_eq_of_unital, hspecX, iSup_range]
    refine iSup_le fun p ↦ ?_
    rcases p with ⟨_, j⟩
    fin_cases j
    · change (‖((5 / 32 : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 32)
      rw [nnnorm_ofReal_eq (by norm_num)]
    · change (‖((13 / 108 : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 32)
      rw [nnnorm_ofReal_eq (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hlt : ENNReal.ofReal (5 / 32) < ENNReal.ofReal (13 / 18) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 13 / 18)).mpr (by norm_num)
  exact ⟨hM, hM01, ((hrho_le.trans_lt hlt).trans_le hnorm_ge).ne'⟩

/-- Exact scalar evaluation on `M = 2 • 1` (`Fin 1`) with `ν = 1`, `ω = 1`, `α = 1`:
`‖ℛ_α‖₂² = 5 / 9`, whereas the cubed-inverse expression with the trailing `(α I + ℳ)⁻¹` factor
evaluates to `5 / 27`. -/
theorem l2_opNorm_asssR_sq_ne_cubed_inv_fin_one :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    M.PosDef ∧
      ENNReal.ofReal (‖asssR M 1 1 1‖ ^ 2) = ENNReal.ofReal (5 / 9) ∧
      spectralRadius ℂ ((((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
        ((1 : ℝ) • 1 + matM M)⁻¹).map Complex.ofReal) = ENNReal.ofReal (5 / 27) ∧
      ENNReal.ofReal (‖asssR M 1 1 1‖ ^ 2) ≠
        spectralRadius ℂ ((((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
          ((1 : ℝ) • 1 + matM M)⁻¹).map Complex.ofReal) := by
  intro M
  have hM : M.PosDef := (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul two_pos
  have hmatM : matM M = (2 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a; fin_cases b
    by_cases hij : i = j <;> simp [M, hij]
  have hspecM : spectrum ℝ M = {2} := by
    ext x
    simp only [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, M]
    rw [← sub_smul]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      refine isUnit_iff_exists_inv.mpr ⟨(x - 2)⁻¹ • 1, ?_⟩
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul, Matrix.one_mul]
    · rintro rfl hunit
      rw [sub_self, zero_smul] at hunit
      exact not_isUnit_zero hunit
  have hnorm_sq : ENNReal.ofReal (‖asssR M 1 1 1‖ ^ 2) = ENNReal.ofReal (5 / 9) := by
    rw [l2_opNorm_asssR_eq hM.posSemidef one_pos one_pos 1, asssZeta_def, hspecM,
      Set.image_singleton, csSup_singleton, asssSpecFactor_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hadd : (1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) + matM M = (3 : ℝ) • 1 := by
    rw [hmatM, ← add_smul]; norm_num
  have hinv : ((1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) + matM M)⁻¹ =
      (1 / 3 : ℝ) • 1 := by
    rw [hadd]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, Matrix.one_mul]
    norm_num
  have hmatM_sq : matM M ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
    rw [hmatM, sq, smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hmid : (1 : ℝ) ^ 2 • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) + matM M ^ 2 =
      (5 : ℝ) • 1 := by
    rw [hmatM_sq, one_pow, ← add_smul]
    norm_num
  have hprod : ((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
      ((1 : ℝ) • 1 + matM M)⁻¹ = (5 / 27 : ℝ) • 1 := by
    rw [hinv, hmid, sq, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul]
    norm_num
  have hrho : spectralRadius ℂ ((((1 : ℝ) • 1 + matM M)⁻¹ ^ 2 * ((1 : ℝ) ^ 2 • 1 + matM M ^ 2) *
      ((1 : ℝ) • 1 + matM M)⁻¹).map Complex.ofReal) = ENNReal.ofReal (5 / 27) := by
    rw [hprod]
    exact spectralRadius_smul_one_ofReal (by norm_num)
  refine ⟨hM, hnorm_sq, hrho, ?_⟩
  rw [hnorm_sq, hrho]
  intro heq
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num)).mp heq
  norm_num at this

end DiscrepancyAsssR

/-! ### 2. Asymptotic Wathen Bounds vs. Finite-Grid Uniform `Q_1` Eigenvalues and `α*` -/

section DiscrepancyQ1Spectrum

/-- Non-diagonal `4 × 4` uniform Dirichlet `Q_1` mass matrix counterexample (`m = 2`, `h = 1 / 3`):
`M = Matrix.q1Mass2D 2 (1 / 3)` is positive definite and non-diagonal with `ϑ = 4 / 81`, exact
extremal eigenvalues `(9 / 16) ϑ` and `(25 / 16) ϑ` strictly inside `(1 / 4, 9 / 4) · ϑ`, neither
`1 / 4` nor `9 / 4` in `spectrum ℝ (D⁻¹ M)`, and `α* = 5 / 108 ≠ 1 / 27 = (3 / 4) ϑ`. -/
theorem q1PrecondMass_twoByTwo_counterexample :
    let M := Matrix.q1Mass2D 2 (1 / 3)
    M.PosDef ∧ M ≠ M.diagPart ∧
      q1MassDiagScalar (1 / 3) = 4 / 81 ∧
      (Matrix.isSymm_q1Mass2D 2 (1 / 3)).minEigenvalue = (9 / 16) * q1MassDiagScalar (1 / 3) ∧
      (Matrix.isSymm_q1Mass2D 2 (1 / 3)).minEigenvalue ≠ (1 / 4) * q1MassDiagScalar (1 / 3) ∧
      (Matrix.isSymm_q1Mass2D 2 (1 / 3)).maxEigenvalue = (25 / 16) * q1MassDiagScalar (1 / 3) ∧
      (Matrix.isSymm_q1Mass2D 2 (1 / 3)).maxEigenvalue ≠ (9 / 4) * q1MassDiagScalar (1 / 3) ∧
      ((1 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M) ∧
        (9 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M)) ∧
      asssOptAlpha M (Matrix.isSymm_q1Mass2D 2 (1 / 3)) = 5 / 108 ∧
      (3 / 4 : ℝ) * q1MassDiagScalar (1 / 3) = 1 / 27 ∧
      asssOptAlpha M (Matrix.isSymm_q1Mass2D 2 (1 / 3)) ≠
        (3 / 4 : ℝ) * q1MassDiagScalar (1 / 3) := by
  intro M
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hM : M.PosDef := Matrix.posDef_q1Mass2D 2 hh
  have hne_diag : M ≠ M.diagPart := by
    intro heq
    have hval := congr_fun (congr_fun heq ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (1 : Fin 2))
    simp [M, Matrix.q1Mass2D_apply, Matrix.p1Mass1D_apply, Matrix.massTridiag_apply] at hval
  have hϑ : q1MassDiagScalar (1 / 3) = 4 / 81 := by rw [q1MassDiagScalar_def]; norm_num
  have hcos : Real.cos (Real.pi / ((2 : ℕ) + 1 : ℝ)) = 1 / 2 := by
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, Real.cos_pi_div_three]
  have hmin : (Matrix.isSymm_q1Mass2D 2 (1 / 3)).minEigenvalue =
      (9 / 16) * q1MassDiagScalar (1 / 3) := by
    rw [minEigenvalue_q1Mass2D 2 (by omega) hh.le, hcos]; ring
  have hmin_ne : (Matrix.isSymm_q1Mass2D 2 (1 / 3)).minEigenvalue ≠
      (1 / 4) * q1MassDiagScalar (1 / 3) := by
    rw [hmin, hϑ]; norm_num
  have hmax : (Matrix.isSymm_q1Mass2D 2 (1 / 3)).maxEigenvalue =
      (25 / 16) * q1MassDiagScalar (1 / 3) := by
    rw [maxEigenvalue_q1Mass2D 2 (by omega) hh.le, hcos]; ring
  have hmax_ne : (Matrix.isSymm_q1Mass2D 2 (1 / 3)).maxEigenvalue ≠
      (9 / 4) * q1MassDiagScalar (1 / 3) := by
    rw [hmax, hϑ]; norm_num
  have hnot14 : (1 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M) :=
    fun hmem ↦ lt_irrefl (1 / 4 : ℝ) (q1PrecondMass_eigenvalue_mem_Ioo 2 (by omega) hh.ne' hmem).1
  have hnot94 : (9 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M) :=
    fun hmem ↦ lt_irrefl (9 / 4 : ℝ) (q1PrecondMass_eigenvalue_mem_Ioo 2 (by omega) hh.ne' hmem).2
  have hα : asssOptAlpha M (Matrix.isSymm_q1Mass2D 2 (1 / 3)) = 5 / 108 := by
    rw [asssOptAlpha_q1Mass2D_eq 2 (by omega) hh, hϑ, hcos]; norm_num
  have h34 : (3 / 4 : ℝ) * q1MassDiagScalar (1 / 3) = 1 / 27 := by rw [hϑ]; norm_num
  refine ⟨hM, hne_diag, hϑ, hmin, hmin_ne, hmax, hmax_ne, ⟨hnot14, hnot94⟩, hα, h34, ?_⟩
  rw [hα, h34]
  norm_num

/-- Coarse-grid `1 × 1` uniform Dirichlet `Q_1` mass matrix evaluation (`m = 1`, `h = 1 / 2`):
`M = D = (1 / 9) • 1` and `N = D⁻¹ M = 1`, so `1 / 4, 9 / 4 ∉ spectrum ℝ (D⁻¹ M)` and
`α* = 1 / 9 ≠ 1 / 12 = (3 / 4) ϑ`. -/
theorem q1PrecondMass_oneByOne_counterexample :
    let M := Matrix.q1Mass2D 1 (1 / 2)
    M.PosDef ∧
      q1MassDiagScalar (1 / 2) = 1 / 9 ∧
      M.diagPart = (1 / 9 : ℝ) • 1 ∧
      M.diagPart⁻¹ * M = 1 ∧
      (1 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M) ∧
      (9 / 4 : ℝ) ∉ spectrum ℝ (M.diagPart⁻¹ * M) ∧
      asssOptAlpha M (Matrix.isSymm_q1Mass2D 1 (1 / 2)) = 1 / 9 ∧
      (3 / 4 : ℝ) * q1MassDiagScalar (1 / 2) = 1 / 12 ∧
      asssOptAlpha M (Matrix.isSymm_q1Mass2D 1 (1 / 2)) ≠
        (3 / 4 : ℝ) * q1MassDiagScalar (1 / 2) := by
  intro M
  have hh_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hM : M.PosDef := Matrix.posDef_q1Mass2D 1 hh_pos
  have hϑ : q1MassDiagScalar (1 / 2) = 1 / 9 := by rw [q1MassDiagScalar_def]; norm_num
  have hdiag : M.diagPart = (1 / 9 : ℝ) • 1 := by rw [diagPart_q1Mass2D, hϑ]
  have hM_eq : M = (1 / 9 : ℝ) • 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [M, Matrix.q1Mass2D_apply, Matrix.p1Mass1D_apply, Matrix.massTridiag_apply]
    norm_num
  have hN : M.diagPart⁻¹ * M = 1 := by
    rw [inv_diagPart_mul_q1Mass2D 1 hh_pos.ne']
    change (q1MassDiagScalar (1 / 2))⁻¹ • M = 1
    rw [hϑ, hM_eq, smul_smul]
    norm_num
  have hnot : ∀ lam : ℝ, lam ≠ 1 → lam ∉ spectrum ℝ (M.diagPart⁻¹ * M) := fun lam hne hmem ↦ by
    rw [hN, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      show lam • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) - 1 = (lam - 1) • 1 by
        rw [sub_smul, one_smul]] at hmem
    apply hmem
    refine isUnit_iff_exists_inv.mpr ⟨(lam - 1)⁻¹ • 1, ?_⟩
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul, Matrix.one_mul]
  have hα : asssOptAlpha M (Matrix.isSymm_q1Mass2D 1 (1 / 2)) = 1 / 9 := by
    rw [asssOptAlpha_q1Mass2D_eq 1 (le_refl 1) hh_pos, hϑ]
    norm_num
  have h34 : (3 / 4 : ℝ) * q1MassDiagScalar (1 / 2) = 1 / 12 := by rw [hϑ]; norm_num
  refine ⟨hM, hϑ, hdiag, hN, hnot (1 / 4) (by norm_num), hnot (9 / 4) (by norm_num), hα, h34, ?_⟩
  rw [hα, h34]
  norm_num

/-- All-grids strict separation from the asymptotic Wathen endpoints: for every finite uniform
Dirichlet `Q_1` grid (`1 ≤ m`, `0 < h`), neither `1 / 4` nor `9 / 4` belongs to
`spectrum ℝ (D⁻¹ M)` and `(3 / 4) ϑ < α*` holds strictly. -/
theorem q1PrecondMass_endpoints_not_mem_and_optAlpha_gt (m : ℕ) (hm : 1 ≤ m) {h : ℝ}
    (hh : 0 < h) :
    (1 / 4 : ℝ) ∉ spectrum ℝ ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h) ∧
      (9 / 4 : ℝ) ∉ spectrum ℝ ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h) ∧
      (3 / 4 : ℝ) * q1MassDiagScalar h <
        asssOptAlpha (Matrix.q1Mass2D m h) (Matrix.isSymm_q1Mass2D m h) :=
  ⟨fun hmem ↦ lt_irrefl (1 / 4 : ℝ) (q1PrecondMass_eigenvalue_mem_Ioo m hm hh.ne' hmem).1,
   fun hmem ↦ lt_irrefl (9 / 4 : ℝ) (q1PrecondMass_eigenvalue_mem_Ioo m hm hh.ne' hmem).2,
   three_fourths_q1MassDiagScalar_lt_asssOptAlpha_q1Mass2D m hm hh⟩

end DiscrepancyQ1Spectrum

end Counterexamples

end Papers.arxiv_2011_06818
