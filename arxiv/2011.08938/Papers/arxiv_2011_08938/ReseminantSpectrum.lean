module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
   Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08938.ReseminantEigenvalues

/-!
# Root Inequalities and Full Adjacency Spectrum of `\tilde{R}_n` (`arxiv-2011.08938`)

Formalization of the concluding Section 4 results on `\tilde{R}_n` from Chris Florez, Jonathan
Higgins, Kyle Huang, Thomas Michael Keller, and Dawei Shen, *The Adjacency Spectra of Some Families
of Minimally Connected Prime Graphs* (`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Sum and product bounds on `θ₂` and `θ₃`** (Lemma 4.9):
   `-1 ≤ θ₂ + θ₃ ≤ -(n + 1) / (n + 3)` and
   `-(2 + 3 * n) * (n + 3) / ((n + 1) * (n + 4)) ≤ θ₂ * θ₃ ≤ -(2 + 3 * n) / (n + 2)`.
2. **Full ordered spectrum of `\tilde{R}_n` and erratum disproof** (Theorem 4.10):
   exact spectrum of `\tilde{R}_0` (`= Spec(C_5)`), strict ordering
   `θ₁ > θ₂ > \varphi⁻¹ > -1 > -\varphi > θ₃` and exact multiplicities `1, 1, 1, n, 1, 1` for
   `0 < n`, transfer to general `IsSameVertexReseminant` graphs, and disproof of the printed `-1`
   multiplicity `n - 5` for `0 < n`.

## Main declarations

- **Sum and product bounds**: `adjEigenvalues_zero_eq_largest_root_tildeRCubicPoly`,
  `bounds_theta_two_three_tildeRGraph`, `bounds_theta_two_three_tildeRGraph_pos`.
- **Full spectrum & erratum disproof**: `spectrum_tildeRGraph_zero`,
  `exists_roots_tildeRCubicPoly`, `spectrum_tildeRGraph_pos`,
  `spectrum_of_isSameVertexReseminant_pos`,
  `eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five`,
  `tildeRGraph_printed_spec_mult_sum_ne`, `tildeRGraph_one_spectrum_witness`.

## Source correspondence

- Section 4:
  `adjEigenvalues_zero_eq_largest_root_tildeRCubicPoly`, `bounds_theta_two_three_tildeRGraph`,
  `bounds_theta_two_three_tildeRGraph_pos`.
- Section 4 (Full spectrum theorem for `\tilde{R}_n`): `spectrum_tildeRGraph_zero`,
  `exists_roots_tildeRCubicPoly`, `spectrum_tildeRGraph_pos`,
  `spectrum_of_isSameVertexReseminant_pos`.

## Formalization Notes

- In `arXiv:2011.08938` (Section 4, final spectrum theorem display for `\tilde{R}_n` with
  `n > 0`), the multiplicity of `-1` in `Spec(\tilde{R}_n)` is printed as `n - 5` (and in the
  proofs of  and the spectrum theorem as `(x+1)^{n-5}` and
  `\ge n - 5`), confusing `|V(\tilde{R}_n)| = n + 5` with `n`. Since `|V(\tilde{R}_n)| = n + 5`
  and `rank(I + A(\tilde{R}_n)) = 5`, the true multiplicity of `-1` is `n`
  (`eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five`,
  `tildeRGraph_printed_spec_mult_sum_ne`, `spectrum_tildeRGraph_pos`).
-/

public section

open SimpleGraph Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_2011_08938

private lemma inv_goldenRatio_sq' :
    (Real.goldenRatio⁻¹ : ℝ) ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  calc
    Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ 2
        = (Real.goldenRatio * Real.goldenRatio⁻¹) ^ 2 := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hne, one_pow]
    _ = Real.goldenRatio ^ 2 - Real.goldenRatio := by rw [Real.goldenRatio_sq]; ring
    _ = Real.goldenRatio ^ 2 * (1 - Real.goldenRatio⁻¹) := by
        rw [mul_sub, mul_one, sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma one_lt_goldenRatio : (1 : ℝ) < Real.goldenRatio := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

private lemma tildeRCubicPoly_eq_add_C' (n : ℕ) (R : Type*) [CommRing R] :
    tildeRCubicPoly n R =
      Polynomial.X ^ 3 +
        (Polynomial.C (-((n : R) + 1)) * Polynomial.X ^ 2 +
          Polynomial.C (-((n : R) + 3)) * Polynomial.X + Polynomial.C (3 * (n : R) + 2)) := by
  rw [tildeRCubicPoly_def]
  simp only [map_neg, map_add, map_mul, map_one, map_ofNat, Polynomial.C_eq_natCast]
  ring

private lemma tildeRCubicPoly_eq_quad_mul_add (n : ℕ) (R : Type*) [CommRing R] :
    tildeRCubicPoly n R =
      (Polynomial.X ^ 2 + Polynomial.X - 1) * (Polynomial.X - ((n : R[X]) + 2)) +
        2 * (n : R[X]) := by
  rw [tildeRCubicPoly_def]
  ring

private lemma quad_eq_linear_goldenRatio :
    (Polynomial.X ^ 2 + Polynomial.X - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
        (Polynomial.X - Polynomial.C (-Real.goldenRatio)) := by
  have h1 : Real.goldenRatio⁻¹ - Real.goldenRatio = -1 := by
    have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ hne
    calc
      Real.goldenRatio * (Real.goldenRatio⁻¹ - Real.goldenRatio - -1)
          = Real.goldenRatio * Real.goldenRatio⁻¹ - Real.goldenRatio ^ 2 + Real.goldenRatio := by
            ring
      _ = 1 - (Real.goldenRatio + 1) + Real.goldenRatio := by
            rw [mul_inv_cancel₀ hne, Real.goldenRatio_sq]
      _ = Real.goldenRatio * 0 := by ring
  have h2 : -(Real.goldenRatio⁻¹ * Real.goldenRatio) = -1 := by
    rw [inv_mul_cancel₀ Real.goldenRatio_ne_zero]
  have hexp :
      (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
          (Polynomial.X - Polynomial.C (-Real.goldenRatio)) =
        Polynomial.X ^ 2 - Polynomial.C (Real.goldenRatio⁻¹ - Real.goldenRatio) * Polynomial.X +
          Polynomial.C (-(Real.goldenRatio⁻¹ * Real.goldenRatio)) := by
    generalize (Real.goldenRatio⁻¹ : ℝ) = a
    generalize (Real.goldenRatio : ℝ) = b
    simp only [map_neg, map_sub, map_mul]
    ring
  rw [hexp, h1, h2]
  simp only [map_neg, map_one]
  ring

/-! ### 4. Inequalities for `\theta_2` and `\theta_3` (Lemma 4.9) -/

section TildeRThetaBounds

/-- The largest root `θ₁` in any real linear factorization
`tildeRCubicPoly n ℝ = (X - C θ₁) * (X - C θ₂) * (X - C θ₃)` with `θ₂ ≤ θ₁` and `θ₃ ≤ θ₁`
equals the greatest adjacency eigenvalue `(tildeRGraph n).adjEigenvalues ⟨0, _⟩`. -/
theorem adjEigenvalues_zero_eq_largest_root_tildeRCubicPoly (n : ℕ) {θ₁ θ₂ θ₃ : ℝ}
    (h12 : θ₂ ≤ θ₁) (h13 : θ₃ ≤ θ₁)
    (hfac : tildeRCubicPoly n ℝ =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)) :
    θ₁ = (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ := by
  have hchar : ((tildeRGraph n).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n *
        ((Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
          (Polynomial.X - Polynomial.C (-Real.goldenRatio))) := by
    rw [charpoly_adjMatrix_tildeRGraph n ℝ, hfac, quad_eq_linear_goldenRatio]
    simp only [map_neg, map_one, sub_neg_eq_add]
  have hev0 := (tildeRGraph n).eval_charpoly_adjMatrix_adjEigenvalues ⟨0, by simp⟩
  rw [hchar] at hev0
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff'] at hev0
  have hbounds := adjEigenvalues_zero_tildeRGraph_bounds n
  have hgt_one : (1 : ℝ) < (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hge : (4 / 3 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hneg_lt : -Real.goldenRatio < 1 := by linarith [Real.goldenRatio_pos]
  have hle_θ₁ : (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ ≤ θ₁ := by
    rcases hev0 with ((((hθ₁ | hθ₂) | hθ₃) | ⟨hn1, _⟩) | (hinv | hneg))
    · rw [sub_eq_zero.mp hθ₁]
    · rw [sub_eq_zero.mp hθ₂]; exact h12
    · rw [sub_eq_zero.mp hθ₃]; exact h13
    · linarith [sub_eq_zero.mp hn1]
    · linarith [sub_eq_zero.mp hinv]
    · linarith [sub_eq_zero.mp hneg]
  have hθ₁_mem : θ₁ ∈ (tildeRGraph n).spectrumMultiset := by
    rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero, hchar]
    simp
  rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hθ₁_mem
  obtain ⟨i, _, hi⟩ := hθ₁_mem
  have hθ₁_le : θ₁ ≤ (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ := by
    rw [← hi]
    exact (tildeRGraph n).adjEigenvalues_antitone (Fin.zero_le i)
  exact le_antisymm hθ₁_le hle_θ₁

/-- The remaining two roots `θ₂` and `θ₃` of `tildeRCubicPoly n ℝ` (where `θ₁ ≥ θ₂, θ₃` is the
largest root) satisfy `-1 ≤ θ₂ + θ₃ ≤ -(n + 1) / (n + 3)` and
`-(2 + 3 * n) * (n + 3) / ((n + 1) * (n + 4)) ≤ θ₂ * θ₃ ≤ -(2 + 3 * n) / (n + 2)`. -/
theorem bounds_theta_two_three_tildeRGraph (n : ℕ) {θ₁ θ₂ θ₃ : ℝ}
    (h12 : θ₂ ≤ θ₁) (h13 : θ₃ ≤ θ₁)
    (hfac : tildeRCubicPoly n ℝ =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)) :
    -1 ≤ θ₂ + θ₃ ∧ θ₂ + θ₃ ≤ -((n : ℝ) + 1) / ((n : ℝ) + 3) ∧
      -((2 + 3 * (n : ℝ)) * ((n : ℝ) + 3)) / (((n : ℝ) + 1) * ((n : ℝ) + 4)) ≤ θ₂ * θ₃ ∧
      θ₂ * θ₃ ≤ -(2 + 3 * (n : ℝ)) / ((n : ℝ) + 2) := by
  have hθ₁_eq : θ₁ = (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ :=
    adjEigenvalues_zero_eq_largest_root_tildeRCubicPoly n h12 h13 hfac
  have hθ₁_bounds := adjEigenvalues_zero_tildeRGraph_bounds n
  rw [← hθ₁_eq] at hθ₁_bounds
  have hcoeff2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hfac
  have hcoeff0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hfac
  have hcub2 : (tildeRCubicPoly n ℝ).coeff 2 = -((n : ℝ) + 1) := by
    rw [tildeRCubicPoly_eq_add_C']
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hcub0 : (tildeRCubicPoly n ℝ).coeff 0 = 3 * (n : ℝ) + 2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, tildeRCubicPoly_eval]
    ring
  have hlin2 :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).coeff 2 = -(θ₁ + θ₂ + θ₃) := by
    have hexp :
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) =
          Polynomial.X ^ 3 + Polynomial.C (-(θ₁ + θ₂ + θ₃)) * Polynomial.X ^ 2 +
            Polynomial.C (θ₁ * θ₂ + θ₁ * θ₃ + θ₂ * θ₃) * Polynomial.X -
            Polynomial.C (θ₁ * θ₂ * θ₃) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hlin0 :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).coeff 0 = -(θ₁ * θ₂ * θ₃) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  rw [hcub2, hlin2] at hcoeff2
  rw [hcub0, hlin0] at hcoeff0
  have hsum : θ₂ + θ₃ = (n : ℝ) + 1 - θ₁ := by linarith
  have hlo_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3) := by positivity
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le hlo_pos hθ₁_bounds.1
  have hprod : θ₂ * θ₃ = -(2 + 3 * (n : ℝ)) / θ₁ := by
    refine eq_div_of_mul_eq hθ₁_pos.ne' ?_
    linarith
  have hsum_hi : (n : ℝ) + 1 - θ₁ ≤ -((n : ℝ) + 1) / ((n : ℝ) + 3) := by
    have h1 := hθ₁_bounds.1
    rw [div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod_lo :
      -((2 + 3 * (n : ℝ)) * ((n : ℝ) + 3)) / (((n : ℝ) + 1) * ((n : ℝ) + 4)) ≤
        -(2 + 3 * (n : ℝ)) / θ₁ := by
    have hinv := inv_anti₀ hlo_pos hθ₁_bounds.1
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 + 3 * (n : ℝ))
    have hneg := neg_le_neg hmul
    have hrewrite1 :
        -((2 + 3 * (n : ℝ)) * (((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3))⁻¹) =
          -((2 + 3 * (n : ℝ)) * ((n : ℝ) + 3)) / (((n : ℝ) + 1) * ((n : ℝ) + 4)) := by
      field_simp
    have hrewrite2 : -(2 + 3 * (n : ℝ)) / θ₁ = -((2 + 3 * (n : ℝ)) * θ₁⁻¹) := by
      ring
    linarith [hneg, hrewrite1, hrewrite2]
  have hprod_hi : -(2 + 3 * (n : ℝ)) / θ₁ ≤ -(2 + 3 * (n : ℝ)) / ((n : ℝ) + 2) := by
    have hinv := inv_anti₀ hθ₁_pos hθ₁_bounds.2
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 + 3 * (n : ℝ))
    have hneg := neg_le_neg hmul
    have h1 : -(2 + 3 * (n : ℝ)) / θ₁ = -((2 + 3 * (n : ℝ)) * θ₁⁻¹) := by ring
    have h2 : -(2 + 3 * (n : ℝ)) / ((n : ℝ) + 2) =
        -((2 + 3 * (n : ℝ)) * ((n : ℝ) + 2)⁻¹) := by ring
    linarith [hneg, h1, h2]
  rw [hsum, hprod]
  exact ⟨by linarith [hθ₁_bounds.2], hsum_hi, hprod_lo, hprod_hi⟩

end TildeRThetaBounds

/-! ### 5. Full Spectrum of `\tilde{R}_n` and Printed-Multiplicity Erratum (Theorem 4.10) -/

section TildeRSpectrum

/-- At `n = 0` (`\tilde{R}_0 = C_5`), the cubic roots are `θ₁ = 2`, `θ₂ = \varphi⁻¹`,
`θ₃ = -\varphi`, the spectrum multiset equals `{2, \varphi⁻¹, \varphi⁻¹, -\varphi, -\varphi}`,
and the multiplicities are `1, 2, 2`. -/
theorem spectrum_tildeRGraph_zero :
    let G := tildeRGraph 0
    tildeRCubicPoly 0 ℝ =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
          (Polynomial.X - Polynomial.C (-Real.goldenRatio)) ∧
      G.spectrumMultiset = (cycleGraph 5).spectrumMultiset ∧
      G.spectrumMultiset =
        {2, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -Real.goldenRatio, -Real.goldenRatio} ∧
      G.eigenvalueMultiplicity 2 = 1 ∧
      G.eigenvalueMultiplicity Real.goldenRatio⁻¹ = 2 ∧
      G.eigenvalueMultiplicity (-Real.goldenRatio) = 2 ∧
      G.adjEigenvalues ⟨0, by decide⟩ = 2 ∧
      G.adjEigenvalues ⟨1, by decide⟩ = Real.goldenRatio⁻¹ ∧
      G.adjEigenvalues ⟨2, by decide⟩ = Real.goldenRatio⁻¹ ∧
      G.adjEigenvalues ⟨3, by decide⟩ = -Real.goldenRatio ∧
      G.adjEigenvalues ⟨4, by decide⟩ = -Real.goldenRatio := by
  intro G
  have hcub :
      tildeRCubicPoly 0 ℝ =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
          (Polynomial.X - Polynomial.C (-Real.goldenRatio)) := by
    rw [tildeRCubicPoly_eq_quad_mul_add, quad_eq_linear_goldenRatio]
    simp only [CharP.cast_eq_zero, zero_add, mul_zero, add_zero, map_ofNat]
    ring
  have hchar : (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) *
        (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) ^ 2 *
        (Polynomial.X - Polynomial.C (-Real.goldenRatio)) ^ 2 := by
    rw [charpoly_adjMatrix_tildeRGraph 0 ℝ, hcub, quad_eq_linear_goldenRatio]
    ring
  have h2_ne : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hinv_ne : Polynomial.X - Polynomial.C Real.goldenRatio⁻¹ ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hneg_ne : Polynomial.X - Polynomial.C (-Real.goldenRatio) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hspec : G.spectrumMultiset =
      {2, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -Real.goldenRatio, -Real.goldenRatio} := by
    rw [spectrumMultiset_def, hchar,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h2_ne (pow_ne_zero 2 hinv_ne))
        (pow_ne_zero 2 hneg_ne)),
      Polynomial.roots_mul (mul_ne_zero h2_ne (pow_ne_zero 2 hinv_ne)),
      Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.nsmul_singleton]
    change {2} + ({Real.goldenRatio⁻¹, Real.goldenRatio⁻¹} : Multiset ℝ) +
        {-Real.goldenRatio, -Real.goldenRatio} =
      {2, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -Real.goldenRatio, -Real.goldenRatio}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hinv_lt1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hinv_pos : (0 : ℝ) < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hneg_lt_neg1 : -Real.goldenRatio < -1 := by linarith [one_lt_goldenRatio]
  let f : Fin (Fintype.card (Fin 5)) → ℝ := fun i ↦
    if i.1 = 0 then 2
    else if i.1 = 1 then Real.goldenRatio⁻¹
    else if i.1 = 2 then Real.goldenRatio⁻¹
    else if i.1 = 3 then -Real.goldenRatio
    else -Real.goldenRatio
  have hf_anti : Antitone f := by
    intro a b hab
    have hle : a.1 ≤ b.1 := hab
    dsimp only [f]
    split_ifs <;> first | omega | linarith
  have hlist_eq :
      List.ofFn f =
        [2, Real.goldenRatio⁻¹, Real.goldenRatio⁻¹, -Real.goldenRatio, -Real.goldenRatio] := by
    refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
    rw [List.length_ofFn, Fintype.card_fin] at hk1
    rw [List.getElem_ofFn]
    interval_cases k <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; dsimp only [f];
        split_ifs <;> first | contradiction | omega | rfl)
  have hroots_eq : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val := by
    rw [← spectrumMultiset_def, hspec, Fin.univ_val_map, hlist_eq]
    rfl
  have heig : G.adjEigenvalues = f := by
    have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots_eq, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
      List.mergeSort_of_pairwise (by
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hf_anti.sortedGE_ofFn)] at hsort
    rw [G.adjEigenvalues_def]
    exact List.ofFn_inj.mp hsort.symm
  refine ⟨hcub, ?_, hspec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hiso : G ≃g cycleGraph 5 := ⟨Equiv.refl (Fin 5), Iff.rfl⟩
    exact hiso.spectrumMultiset_eq
  · rw [eigenvalueMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [eigenvalueMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [eigenvalueMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [heig]; dsimp only [f]; rw [ite_eq_left rfl]
  · rw [heig]; dsimp only [f]; rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]

/-- For `0 < n`, `tildeRCubicPoly n ℝ` splits into three distinct linear factors with roots
satisfying `θ₁ > θ₂ > Real.goldenRatio⁻¹ > -1 > -Real.goldenRatio > θ₃`. -/
theorem exists_roots_tildeRCubicPoly {n : ℕ} (hn : 0 < n) :
    ∃ θ₁ θ₂ θ₃ : ℝ,
      θ₁ > θ₂ ∧ θ₂ > Real.goldenRatio⁻¹ ∧ Real.goldenRatio⁻¹ > -1 ∧
        (-1 : ℝ) > -Real.goldenRatio ∧ -Real.goldenRatio > θ₃ ∧
      tildeRCubicPoly n ℝ =
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : ℝ → ℝ := fun x ↦ (tildeRCubicPoly n ℝ).eval x
  have hf_cont : Continuous f := (tildeRCubicPoly n ℝ).continuous
  have hinv_root : (Real.goldenRatio⁻¹ : ℝ) ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
    linarith [inv_goldenRatio_sq']
  have hneg_root : (-Real.goldenRatio : ℝ) ^ 2 + (-Real.goldenRatio) - 1 = 0 := by
    linarith [Real.goldenRatio_sq]
  have hf_neg3 : f (-3) = -(3 * (n : ℝ) + 25) := by simp [f]; ring
  have hf_negPhi : f (-Real.goldenRatio) = 2 * (n : ℝ) := by
    dsimp [f]
    rw [tildeRCubicPoly_eq_quad_mul_add]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_natCast]
    rw [hneg_root, zero_mul, zero_add]
  have hf_invPhi : f Real.goldenRatio⁻¹ = 2 * (n : ℝ) := by
    dsimp [f]
    rw [tildeRCubicPoly_eq_quad_mul_add]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_natCast]
    rw [hinv_root, zero_mul, zero_add]
  have hf_two : f 2 = -3 * (n : ℝ) := by simp [f]; ring
  have hf_n2 : f ((n : ℝ) + 2) = 2 * (n : ℝ) := by
    dsimp [f]
    rw [tildeRCubicPoly_eq_quad_mul_add]
    simp
  have hlt_neg3_negPhi : (-3 : ℝ) < -Real.goldenRatio := by linarith [Real.goldenRatio_lt_two]
  have hlt_invPhi_two : Real.goldenRatio⁻¹ < 2 := by
    linarith [inv_lt_one_of_one_lt₀ one_lt_goldenRatio]
  have hlt_two_n2 : (2 : ℝ) < (n : ℝ) + 2 := by linarith
  have hmem3 : (0 : ℝ) ∈ Set.Ioo (f (-3)) (f (-Real.goldenRatio)) := by
    rw [hf_neg3, hf_negPhi]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨θ₃, hθ₃_mem, hθ₃_eq⟩ :=
    intermediate_value_Ioo hlt_neg3_negPhi.le hf_cont.continuousOn hmem3
  have hmem2 : (0 : ℝ) ∈ Set.Ioo (f 2) (f Real.goldenRatio⁻¹) := by
    rw [hf_two, hf_invPhi]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ :=
    intermediate_value_Ioo' hlt_invPhi_two.le hf_cont.continuousOn hmem2
  have hmem1 : (0 : ℝ) ∈ Set.Ioo (f 2) (f ((n : ℝ) + 2)) := by
    rw [hf_two, hf_n2]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
    intermediate_value_Ioo hlt_two_n2.le hf_cont.continuousOn hmem1
  have hinv_gt_neg1 : Real.goldenRatio⁻¹ > -1 := by
    linarith [inv_pos.mpr Real.goldenRatio_pos]
  have hneg1_gt_negPhi : (-1 : ℝ) > -Real.goldenRatio := by linarith [one_lt_goldenRatio]
  have h1gt2 : θ₁ > θ₂ := lt_trans hθ₂_mem.2 hθ₁_mem.1
  have h2gtinv : θ₂ > Real.goldenRatio⁻¹ := hθ₂_mem.1
  have hneggt3 : -Real.goldenRatio > θ₃ := hθ₃_mem.2
  have hne12 : θ₂ - θ₁ ≠ 0 := by linarith
  have hne13 : θ₃ - θ₁ ≠ 0 := by linarith
  have hne23 : θ₃ - θ₂ ≠ 0 := by linarith
  dsimp only [f] at hθ₁_eq hθ₂_eq hθ₃_eq
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hθ₁_eq)
  have hq₁_root : q₁.IsRoot θ₂ := by
    have hev := congrArg (Polynomial.eval θ₂) hq₁
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hθ₂_eq] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hne12
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_root
  have hq₂_root : q₂.IsRoot θ₃ := by
    have hev := congrArg (Polynomial.eval θ₃) (hq₁.trans (congrArg _ hq₂))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    rw [hθ₃_eq] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hne13)).resolve_left hne23
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_root
  have hfac : tildeRCubicPoly n ℝ =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]
    ring
  have hlin_monic :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).Monic :=
    ((Polynomial.monic_X_sub_C θ₁).mul (Polynomial.monic_X_sub_C θ₂)).mul
      (Polynomial.monic_X_sub_C θ₃)
  have hq₃_ne : q₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact tildeRCubicPoly_ne_zero n ℝ hfac
  have hlin_deg :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).natDegree = 3 := by
    rw [((Polynomial.monic_X_sub_C θ₁).mul (Polynomial.monic_X_sub_C θ₂)).natDegree_mul'
        (Polynomial.X_sub_C_ne_zero θ₃),
      (Polynomial.monic_X_sub_C θ₁).natDegree_mul' (Polynomial.X_sub_C_ne_zero θ₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hq₃_deg : q₃.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hfac
    rw [tildeRCubicPoly_natDegree, hlin_monic.natDegree_mul' hq₃_ne, hlin_deg] at hdeg
    omega
  have hq₃_lc : q₃.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [(tildeRCubicPoly_monic n ℝ).leadingCoeff, Polynomial.leadingCoeff_mul,
      hlin_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq₃_one : q₃ = 1 := by
    rw [Polynomial.leadingCoeff, hq₃_deg] at hq₃_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq₃_deg, hq₃_lc, map_one]
  rw [hq₃_one, mul_one] at hfac
  exact ⟨θ₁, θ₂, θ₃, h1gt2, h2gtinv, hinv_gt_neg1, hneg1_gt_negPhi, hneggt3, hfac⟩

/-- **Full ordered adjacency spectrum of `\tilde{R}_n` (`0 < n`)**: the cubic roots satisfy
`θ₁ > θ₂ > \varphi⁻¹ > -1 > -\varphi > θ₃`, the spectrum multiset is
`{θ₁, θ₂, \varphi⁻¹, -\varphi, θ₃}` together with `n` copies of `-1`, the six distinct eigenvalues
have multiplicities `1, 1, 1, n, 1, 1`, and `G.adjEigenvalues` lists them in decreasing order. -/
theorem spectrum_tildeRGraph_pos {n : ℕ} (hn : 0 < n) :
    let G := tildeRGraph n
    ∃ θ₁ θ₂ θ₃ : ℝ,
      θ₁ > θ₂ ∧ θ₂ > Real.goldenRatio⁻¹ ∧ Real.goldenRatio⁻¹ > -1 ∧
        (-1 : ℝ) > -Real.goldenRatio ∧ -Real.goldenRatio > θ₃ ∧
      tildeRCubicPoly n ℝ =
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) ∧
      G.spectrumMultiset =
        {θ₁, θ₂, Real.goldenRatio⁻¹, -Real.goldenRatio, θ₃} + Multiset.replicate n (-1) ∧
      G.eigenvalueMultiplicity θ₁ = 1 ∧
      G.eigenvalueMultiplicity θ₂ = 1 ∧
      G.eigenvalueMultiplicity Real.goldenRatio⁻¹ = 1 ∧
      G.eigenvalueMultiplicity (-1) = n ∧
      G.eigenvalueMultiplicity (-Real.goldenRatio) = 1 ∧
      G.eigenvalueMultiplicity θ₃ = 1 ∧
      G.adjEigenvalues ⟨0, by simp⟩ = θ₁ ∧
      G.adjEigenvalues ⟨1, by simp⟩ = θ₂ ∧
      G.adjEigenvalues ⟨2, by simp⟩ = Real.goldenRatio⁻¹ ∧
      (∀ i : Fin (Fintype.card (Fin (n + 5))),
        3 ≤ i.1 → i.1 < n + 3 → G.adjEigenvalues i = -1) ∧
      G.adjEigenvalues ⟨n + 3, by simp⟩ = -Real.goldenRatio ∧
      G.adjEigenvalues ⟨n + 4, by simp⟩ = θ₃ := by
  intro G
  obtain ⟨θ₁, θ₂, θ₃, h12, h2inv, hinv1, h1neg, hneg3, hfac⟩ := exists_roots_tildeRCubicPoly hn
  have hchar : (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C Real.goldenRatio⁻¹) *
        (Polynomial.X - Polynomial.C (-Real.goldenRatio)) *
        (Polynomial.X - Polynomial.C θ₃) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n := by
    rw [charpoly_adjMatrix_tildeRGraph n ℝ, hfac, quad_eq_linear_goldenRatio]
    simp only [map_neg, map_one, sub_neg_eq_add]
    ring
  have hspec : G.spectrumMultiset =
      {θ₁, θ₂, Real.goldenRatio⁻¹, -Real.goldenRatio, θ₃} + Multiset.replicate n (-1) := by
    have hne1 : Polynomial.X - Polynomial.C θ₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : Polynomial.X - Polynomial.C θ₂ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hneinv : Polynomial.X - Polynomial.C Real.goldenRatio⁻¹ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hneneg : Polynomial.X - Polynomial.C (-Real.goldenRatio) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hne3 : Polynomial.X - Polynomial.C θ₃ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hnep : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n ≠ 0 :=
      (Polynomial.monic_X_sub_C (-1 : ℝ) |>.pow n).ne_zero
    rw [spectrumMultiset_def, hchar,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hne1 hne2) hneinv) hneneg) hne3) hnep),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hne1 hne2) hneinv) hneneg) hne3),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hneinv) hneneg),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hneinv),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  let f : Fin (Fintype.card (Fin (n + 5))) → ℝ := fun i ↦
    if i.1 = 0 then θ₁
    else if i.1 = 1 then θ₂
    else if i.1 = 2 then Real.goldenRatio⁻¹
    else if i.1 < n + 3 then -1
    else if i.1 = n + 3 then -Real.goldenRatio
    else θ₃
  have hf_anti : Antitone f := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [f]
    split_ifs <;> first | omega | linarith
  have hcardN : Fintype.card (Fin (n + 5)) = n + 5 := Fintype.card_fin (n + 5)
  have hlist_eq :
      List.ofFn f =
        [θ₁, θ₂, Real.goldenRatio⁻¹] ++ List.replicate n (-1) ++
          [-Real.goldenRatio, θ₃] := by
    refine List.ext_getElem (by simp [hcardN]) fun k hk1 hk2 ↦ ?_
    rw [List.length_ofFn, hcardN] at hk1
    rw [List.getElem_ofFn]
    dsimp only [f]
    rcases Nat.lt_trichotomy k 2 with hk_lt2 | rfl | hk_gt2
    · interval_cases k <;> simp
    · simp
    · by_cases hk_mid : k < n + 3
      · have hidx1 : k < ([θ₁, θ₂, Real.goldenRatio⁻¹] ++ List.replicate n (-1)).length := by
          simp; omega
        have hidx2 : ([θ₁, θ₂, Real.goldenRatio⁻¹] : List ℝ).length ≤ k := by simp; omega
        simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, hk_mid,
          ↓reduceIte]
        rw [List.getElem_append_left hidx1, List.getElem_append_right hidx2,
          List.getElem_replicate]
      · have hidx : ([θ₁, θ₂, Real.goldenRatio⁻¹] ++ List.replicate n (-1)).length ≤ k := by
          simp; omega
        by_cases hk_n3 : k = n + 3
        · subst hk_n3
          simp only [show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega,
            lt_self_iff_false, ↓reduceIte]
          rw [List.getElem_append_right hidx]
          simp
        · have hk_n4 : k = n + 4 := by omega
          subst hk_n4
          simp only [show n + 4 ≠ 0 by omega, show n + 4 ≠ 1 by omega, show n + 4 ≠ 2 by omega,
            show ¬ n + 4 < n + 3 by omega, show n + 4 ≠ n + 3 by omega, ↓reduceIte]
          rw [List.getElem_append_right hidx]
          simp
  have hroots_eq : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val := by
    rw [← spectrumMultiset_def, hspec, Fin.univ_val_map, hlist_eq]
    change ({θ₁, θ₂, Real.goldenRatio⁻¹, -Real.goldenRatio, θ₃} +
        Multiset.replicate n (-1) : Multiset ℝ) =
      ({θ₁, θ₂, Real.goldenRatio⁻¹} + Multiset.replicate n (-1) +
        {-Real.goldenRatio, θ₃} : Multiset ℝ)
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have heig : G.adjEigenvalues = f := by
    have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots_eq, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
      List.mergeSort_of_pairwise (by
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hf_anti.sortedGE_ofFn)] at hsort
    rw [G.adjEigenvalues_def]
    exact List.ofFn_inj.mp hsort.symm
  have hm_θ₁ : G.eigenvalueMultiplicity θ₁ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hm_θ₂ : G.eigenvalueMultiplicity θ₂ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hm_inv : G.eigenvalueMultiplicity Real.goldenRatio⁻¹ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hm_neg1 : G.eigenvalueMultiplicity (-1) = n := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
    simp
  have hm_neg : G.eigenvalueMultiplicity (-Real.goldenRatio) = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hm_θ₃ : G.eigenvalueMultiplicity θ₃ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ite_true]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  refine ⟨θ₁, θ₂, θ₃, h12, h2inv, hinv1, h1neg, hneg3, hfac, hspec,
    hm_θ₁, hm_θ₂, hm_inv, hm_neg1, hm_neg, hm_θ₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heig]; dsimp only [f]; rw [ite_eq_left rfl]
  · rw [heig]; dsimp only [f]; rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  · intro i hi1 hi2
    rw [heig]; dsimp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hi2]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  · rw [heig]; dsimp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For `0 < n`, the eigenvalues `θ₂ = (tildeRGraph n).adjEigenvalues 1` and
`θ₃ = (tildeRGraph n).adjEigenvalues (n + 4)` satisfy
`-1 ≤ θ₂ + θ₃ ≤ -(n + 1) / (n + 3)` and
`-(2 + 3 * n) * (n + 3) / ((n + 1) * (n + 4)) ≤ θ₂ * θ₃ ≤ -(2 + 3 * n) / (n + 2)`. -/
theorem bounds_theta_two_three_tildeRGraph_pos {n : ℕ} (hn : 0 < n) :
    let G := tildeRGraph n
    let θ₂ := G.adjEigenvalues ⟨1, by simp⟩
    let θ₃ := G.adjEigenvalues ⟨n + 4, by simp⟩;
    -1 ≤ θ₂ + θ₃ ∧ θ₂ + θ₃ ≤ -((n : ℝ) + 1) / ((n : ℝ) + 3) ∧
      -((2 + 3 * (n : ℝ)) * ((n : ℝ) + 3)) / (((n : ℝ) + 1) * ((n : ℝ) + 4)) ≤ θ₂ * θ₃ ∧
      θ₂ * θ₃ ≤ -(2 + 3 * (n : ℝ)) / ((n : ℝ) + 2) := by
  intro G θ₂ θ₃
  obtain ⟨_, θ₂', θ₃', h12, h2inv, hinv1, h1neg, hneg3, hfac, _, _, _, _, _, _, _,
    _, h1, _, _, _, hlast⟩ := spectrum_tildeRGraph_pos hn
  have h1' : θ₂ = θ₂' := h1
  have h3' : θ₃ = θ₃' := hlast
  rw [h1', h3']
  exact bounds_theta_two_three_tildeRGraph n h12.le (by linarith) hfac

/-- Transfer of the full ordered adjacency spectrum of `\tilde{R}_n` (`0 < n`) to any graph `G`
in `\tilde{\mathcal{R}}` on `n + 5` vertices. -/
theorem spectrum_of_isSameVertexReseminant_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSameVertexReseminant G)
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card V = n + 5) :
    ∃ θ₁ θ₂ θ₃ : ℝ,
      θ₁ > θ₂ ∧ θ₂ > Real.goldenRatio⁻¹ ∧ Real.goldenRatio⁻¹ > -1 ∧
        (-1 : ℝ) > -Real.goldenRatio ∧ -Real.goldenRatio > θ₃ ∧
      G.spectrumMultiset =
        {θ₁, θ₂, Real.goldenRatio⁻¹, -Real.goldenRatio, θ₃} + Multiset.replicate n (-1) ∧
      G.eigenvalueMultiplicity θ₁ = 1 ∧
      G.eigenvalueMultiplicity θ₂ = 1 ∧
      G.eigenvalueMultiplicity Real.goldenRatio⁻¹ = 1 ∧
      G.eigenvalueMultiplicity (-1) = n ∧
      G.eigenvalueMultiplicity (-Real.goldenRatio) = 1 ∧
      G.eigenvalueMultiplicity θ₃ = 1 := by
  obtain ⟨e⟩ := nonempty_iso_tildeRGraph_of_isSameVertexReseminant hG n hcard
  obtain ⟨θ₁, θ₂, θ₃, h12, h2inv, hinv1, h1neg, hneg3, _, hspec,
    hm1, hm2, hminv, hmneg1, hmneg, hm3, _⟩ := spectrum_tildeRGraph_pos hn
  refine ⟨θ₁, θ₂, θ₃, h12, h2inv, hinv1, h1neg, hneg3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Iso.spectrumMultiset_eq e, hspec]
  · rw [Iso.eigenvalueMultiplicity_eq e, hm1]
  · rw [Iso.eigenvalueMultiplicity_eq e, hm2]
  · rw [Iso.eigenvalueMultiplicity_eq e, hminv]
  · rw [Iso.eigenvalueMultiplicity_eq e, hmneg1]
  · rw [Iso.eigenvalueMultiplicity_eq e, hmneg]
  · rw [Iso.eigenvalueMultiplicity_eq e, hm3]

/-- **Erratum disproof**: for every `n > 0`, the printed multiplicity `n - 5` of `-1` in
`Spec(\tilde{R}_n)` disagrees with the true multiplicity `n` of `-1` in `tildeRGraph n`. -/
theorem eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five (n : ℕ) (hn : 0 < n) :
    (tildeRGraph n).eigenvalueMultiplicity (-1) ≠ n - 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hm_neg1, _⟩ := spectrum_tildeRGraph_pos hn
  rw [hm_neg1]
  omega

/-- **Erratum disproof**: for every `n > 0`, the sum of the printed multiplicities
`1 + 1 + 1 + (n - 5) + 1 + 1` in `Spec(\tilde{R}_n)` fails to equal `|V(\tilde{R}_n)| = n + 5`. -/
theorem tildeRGraph_printed_spec_mult_sum_ne (n : ℕ) (hn : 0 < n) :
    1 + 1 + 1 + (n - 5) + 1 + 1 ≠ Fintype.card (Fin (n + 5)) := by
  rw [Fintype.card_fin]
  omega

/-- Concrete `n = 1` witness for `\tilde{R}_1` (`6` vertices): `8` edges, determinant `-5`, and
`-1` multiplicity `1` (whereas `1 - 5 = 0` in `ℕ`). -/
theorem tildeRGraph_one_spectrum_witness :
    (tildeRGraph 1).edgeFinset.card = 8 ∧
      ((tildeRGraph 1).adjMatrix ℤ).det = -5 ∧
      (tildeRGraph 1).eigenvalueMultiplicity (-1) = 1 ∧
      (tildeRGraph 1).eigenvalueMultiplicity (-1) ≠ 1 - 5 := by
  refine ⟨card_edgeFinset_tildeRGraph 1, ?_, ?_,
    eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five 1 one_pos⟩
  · rw [det_adjMatrix_tildeRGraph]
    norm_num
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hm_neg1, _⟩ :=
      spectrum_tildeRGraph_pos (n := 1) one_pos
    exact hm_neg1

end TildeRSpectrum

end Papers.arxiv_2011_08938
