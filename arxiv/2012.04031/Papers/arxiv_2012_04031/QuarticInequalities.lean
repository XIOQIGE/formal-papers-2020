module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Papers.arxiv_2012_04031.HyperbolicCone

import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Appendix A: Quartic Root-Localization Inequalities and Hermite–Sylvester Criterion

Formalizes Appendix A of *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices*
(`arXiv:2012.04031`) under standard Lean axioms, together with explicit counterexamples to the
sign conventions in the published Appendix A lemmas:

- `stdQuartic` and `stdQuarticDisc`: the standardized monic quartic $a_0 + a_1 X - X^3 + X^4$ and
  its true discriminant $4 a_1^3 - 27 a_1^4 - 6 a_1^2 a_0 - 27 a_0^2 + 192 a_1 a_0^2 + 256 a_0^3$.
- `lmma_good_inequalities_iff`: repaired characterization of `HasGoodRoots (stdQuartic a₀ a₁)`,
  plus `counterexample_good_inequalities_fwd` and `counterexample_good_inequalities_bwd`.
- `hermiteMatrix`, `hermite_sylvester_deg4`, and `posSemidef_iff_charpoly_coeffs_alt`: the
  degree-$4$ Hermite–Sylvester real-rootedness criterion and alternating characteristic-polynomial
  sign characterization for $4 \times 4$ real symmetric matrices.
- `hermiteCoeff0`–`hermiteCoeff3`, `charpoly_hermiteMatrix_coeffs`,
  `lmma_almost_inequalities_iff`, and `lmma_almost_inequalities_iff_of_ne_zero`: repaired
  characterization of `IsAlmostNonnegativeRooted (stdQuartic a₀ a₁)`, plus counterexamples
  `counterexample_almost_inequalities_fwd`, `counterexample_almost_inequalities_bwd`, and
  `counterexample_almost_inequalities_zero`.

## Formalization Notes

See `README.md#formalization-notes` for details on the $a_1 \mapsto -a_1$ sign convention in
Appendix A (`lmma:good_inequalities` and `lmma:almost_inequalities`) and the $a_0 = 0$ boundary
case.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset

/-! ### 1. Standardized Quartic and Repaired Good-Roots Lemma (`lmma:good_inequalities`) -/

/-- The standardized monic quartic $a_0 + a_1 X - X^3 + X^4$ with $a_2 = 0$ and $a_3 = -1$. -/
noncomputable def stdQuartic (a₀ a₁ : ℝ) : ℝ[X] :=
  C a₀ + C a₁ * X - X ^ 3 + X ^ 4

theorem stdQuartic_def (a₀ a₁ : ℝ) :
    stdQuartic a₀ a₁ = C a₀ + C a₁ * X - X ^ 3 + X ^ 4 :=
  (rfl)

theorem stdQuartic_eq_quarticPoly (a₀ a₁ : ℝ) :
    stdQuartic a₀ a₁ = Polynomial.quarticPoly 1 (-1) 0 a₁ a₀ := by
  simp only [stdQuartic, Polynomial.quarticPoly_def, C_1, C_neg, C_0, one_mul, neg_mul, zero_mul]
  ring

@[simp] theorem stdQuartic_coeff_zero (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).coeff 0 = a₀ := by
  rw [stdQuartic_eq_quarticPoly, Polynomial.coeff_quarticPoly_zero]
@[simp] theorem stdQuartic_coeff_one (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).coeff 1 = a₁ := by
  rw [stdQuartic_eq_quarticPoly, Polynomial.coeff_quarticPoly_one]
@[simp] theorem stdQuartic_coeff_two (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).coeff 2 = 0 := by
  rw [stdQuartic_eq_quarticPoly, Polynomial.coeff_quarticPoly_two]
@[simp] theorem stdQuartic_coeff_three (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).coeff 3 = -1 := by
  rw [stdQuartic_eq_quarticPoly, Polynomial.coeff_quarticPoly_three]
@[simp] theorem stdQuartic_coeff_four (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).coeff 4 = 1 := by
  rw [stdQuartic_eq_quarticPoly, Polynomial.coeff_quarticPoly_four]
@[simp] theorem stdQuartic_natDegree (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).natDegree = 4 := by
  rw [stdQuartic_eq_quarticPoly]
  exact Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
@[simp] theorem stdQuartic_monic (a₀ a₁ : ℝ) : (stdQuartic a₀ a₁).Monic := by
  rw [stdQuartic_eq_quarticPoly]; exact Polynomial.monic_quarticPoly_one _ _ _ _

/-- The true polynomial discriminant of $a_0 + a_1 X - X^3 + X^4$. -/
def stdQuarticDisc (a₀ a₁ : ℝ) : ℝ :=
  4 * a₁ ^ 3 - 27 * a₁ ^ 4 - 6 * a₁ ^ 2 * a₀ - 27 * a₀ ^ 2 + 192 * a₁ * a₀ ^ 2 + 256 * a₀ ^ 3

theorem stdQuarticDisc_def (a₀ a₁ : ℝ) :
    stdQuarticDisc a₀ a₁ =
      4 * a₁ ^ 3 - 27 * a₁ ^ 4 - 6 * a₁ ^ 2 * a₀ - 27 * a₀ ^ 2 +
        192 * a₁ * a₀ ^ 2 + 256 * a₀ ^ 3 :=
  (rfl)

/-- `stdQuarticDisc a₀ a₁` equals `Polynomial.quarticPolyDisc (stdQuartic a₀ a₁)`. -/
theorem quarticPolyDisc_stdQuartic (a₀ a₁ : ℝ) :
    (stdQuartic a₀ a₁).quarticPolyDisc = stdQuarticDisc a₀ a₁ := by
  rw [Polynomial.quarticPolyDisc_def, Polynomial.quarticDisc_def, stdQuarticDisc_def]
  simp only [stdQuartic_coeff_four, stdQuartic_coeff_three, stdQuartic_coeff_two,
    stdQuartic_coeff_one, stdQuartic_coeff_zero]
  ring1

private theorem map_realQuadratic_eq (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)).map Complex.ofRealHom =
      (X - C z) * (X - C (starRingEnd ℂ z)) := by
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Complex.ofRealHom_eq_coe]
  have hsum : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := by
    apply Complex.ext <;> simp [two_mul]
  rw [hsum, (Complex.mul_conj z).symm]; simp only [C_add, C_mul]; ring

private theorem eval_map_ofReal_conj (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((p.map Complex.ofRealHom).eval z) := by
  have hev : ∀ w : ℂ, (p.map Complex.ofRealHom).eval w = Polynomial.aeval w p := fun w ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  rw [hev, hev]; exact Polynomial.aeval_conj p z

private theorem exists_nonreal_root_of_not_splits {p : ℝ[X]} (hp : p.Monic)
    (hp4 : p.natDegree = 4) (hns : ¬ p.Splits) :
    ∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  let pC : ℂ[X] := p.map Complex.ofRealHom
  have hpC_deg : pC.natDegree = 4 := by rw [Polynomial.natDegree_map, hp4]
  obtain ⟨z₀, z₁, z₂, z₃, _, hpC_fac⟩ :=
    Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hpC_deg (IsAlgClosed.splits pC)
  have hc4 : pC.coeff 4 = 1 := by
    rw [Polynomial.coeff_map, ← hp4, ← leadingCoeff, hp, map_one]
  rw [hc4, C_1, one_mul] at hpC_fac
  by_contra! hall
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz ↦
    Complex.ext rfl (by simpa using hz.symm)
  have hmem : ∀ w : ℂ, w = z₀ ∨ w = z₁ ∨ w = z₂ ∨ w = z₃ → pC.IsRoot w := fun w hw ↦ by
    rw [IsRoot, hpC_fac]; rcases hw with rfl | rfl | rfl | rfl <;> simp
  have hp_fac : p = (X - C z₀.re) * (X - C z₁.re) * (X - C z₂.re) * (X - C z₃.re) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    change pC = _; rw [hpC_fac]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe,
      hreal z₀ (hall z₀ (hmem z₀ (Or.inl rfl))),
      hreal z₁ (hall z₁ (hmem z₁ (Or.inr (Or.inl rfl)))),
      hreal z₂ (hall z₂ (hmem z₂ (Or.inr (Or.inr (Or.inl rfl))))),
      hreal z₃ (hall z₃ (hmem z₃ (Or.inr (Or.inr (Or.inr rfl)))))]
  exact hns (hp_fac ▸
    (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _))

private theorem real_quadratic_factor_of_nonreal_root {p : ℝ[X]} (hp : p.Monic)
    (hp4 : p.natDegree = 4) {z : ℂ} (hz_root : (p.map Complex.ofRealHom).IsRoot z)
    (hz_im : z.im ≠ 0) :
    ∃ g : ℝ[X], g.Monic ∧ g.natDegree = 2 ∧
      p = (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)) * g := by
  let q₁ : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
  have hq₁_map : q₁.map Complex.ofRealHom = (X - C z) * (X - C (starRingEnd ℂ z)) :=
    map_realQuadratic_eq z
  have hq₁_deg : q₁.natDegree = 2 := by
    rw [← Polynomial.natDegree_map Complex.ofRealHom, hq₁_map,
      Polynomial.natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hq₁_monic : q₁.Monic := by
    have hmC : (q₁.map Complex.ofRealHom).Monic := by
      rw [hq₁_map]; exact (monic_X_sub_C z).mul (monic_X_sub_C _)
    rw [Monic, ← Complex.ofReal_injective.eq_iff, ← Complex.ofRealHom_eq_coe,
      ← Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective, Complex.ofReal_one]
    exact hmC
  have hstar_root : (p.map Complex.ofRealHom).IsRoot (starRingEnd ℂ z) := by
    rw [IsRoot, eval_map_ofReal_conj, hz_root.eq_zero, map_zero]
  have hne_conj : starRingEnd ℂ z ≠ z := fun h ↦ by
    have him : -z.im = z.im := by simpa [Complex.conj_im] using congr_arg Complex.im h
    exact hz_im (by linarith)
  have hdvdC : q₁.map Complex.ofRealHom ∣ p.map Complex.ofRealHom := by
    rw [hq₁_map]
    exact IsCoprime.mul_dvd (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr hne_conj.symm)))
      (dvd_iff_isRoot.mpr hz_root) (dvd_iff_isRoot.mpr hstar_root)
  have hmod : p %ₘ q₁ = 0 := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [Polynomial.map_modByMonic _ hq₁_monic, Polynomial.map_zero]
    exact (modByMonic_eq_zero_iff_dvd (hq₁_monic.map Complex.ofRealHom)).mpr hdvdC
  have hmul_eq : p = q₁ * (p /ₘ q₁) := by
    have hdiv := Polynomial.modByMonic_add_div p q₁
    rw [hmod, zero_add] at hdiv; exact hdiv.symm
  have hg_monic : (p /ₘ q₁).Monic := by
    have hl := congr_arg Polynomial.leadingCoeff hmul_eq
    rw [Polynomial.leadingCoeff_mul, hp, hq₁_monic, one_mul] at hl; exact hl.symm
  refine ⟨p /ₘ q₁, hg_monic, ?_, hmul_eq⟩
  have hdeg := Polynomial.natDegree_divByMonic p hq₁_monic; omega

/-- **Discriminant characterization of good-rooted quartics (`lmma:good_inequalities`,
repaired)**: $a_0 + a_1 X - X^3 + X^4$ has good roots if and only if $a_0 < 0$ and its
discriminant $4 a_1^3 - 27 a_1^4 - 6 a_1^2 a_0 - 27 a_0^2 + 192 a_1 a_0^2 + 256 a_0^3 \ge 0$. -/
theorem lmma_good_inequalities_iff (a₀ a₁ : ℝ) :
    HasGoodRoots (stdQuartic a₀ a₁) ↔ a₀ < 0 ∧ 0 ≤ stdQuarticDisc a₀ a₁ := by
  constructor
  · intro h
    rw [hasGoodRoots_def] at h
    rcases h with ⟨_, _, hsp, ha₀, _, _⟩
    simp only [stdQuartic_coeff_zero] at ha₀
    refine ⟨ha₀, ?_⟩
    obtain ⟨r₁, r₂, r₃, r₄, _, hp_eq⟩ :=
      Polynomial.exists_eq_C_mul_prod_four_roots_of_splits (stdQuartic_natDegree a₀ a₁) hsp
    simp only [stdQuartic_coeff_four, C_1, one_mul] at hp_eq
    rw [← quarticPolyDisc_stdQuartic, hp_eq, Polynomial.quarticPolyDisc_prod_X_sub_C]
    exact sq_nonneg _
  · rintro ⟨ha₀, hdisc⟩
    rw [hasGoodRoots_def]
    refine ⟨stdQuartic_monic a₀ a₁, stdQuartic_natDegree a₀ a₁, ?_, by simpa using ha₀,
      by simp, by simp⟩
    by_contra hns
    obtain ⟨z, hz_root, hz_im⟩ := exists_nonreal_root_of_not_splits
      (stdQuartic_monic a₀ a₁) (stdQuartic_natDegree a₀ a₁) hns
    obtain ⟨g, hg_monic, hg_deg, hp_fac⟩ := real_quadratic_factor_of_nonreal_root
      (stdQuartic_monic a₀ a₁) (stdQuartic_natDegree a₀ a₁) hz_root hz_im
    let b : ℝ := g.coeff 1
    let c : ℝ := g.coeff 0
    have hg_eq : g = X ^ 2 + C b * X + C c := by
      have hq := Polynomial.eq_quarticPoly_of_natDegree_le_four (by omega : g.natDegree ≤ 4)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 4),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 3),
        show g.coeff 2 = 1 by rw [← hg_deg]; exact hg_monic] at hq
      simpa [Polynomial.quarticPoly_def, b, c] using hq
    have ha₀_eq : a₀ = Complex.normSq z * c := by
      simpa [hg_eq] using congr_arg (fun q : ℝ[X] ↦ q.coeff 0) hp_fac
    have hnorm_pos : 0 < Complex.normSq z :=
      Complex.normSq_pos.mpr fun h0 ↦ hz_im (by simp [h0])
    have hc_neg : c < 0 := by nlinarith
    have hΔ_pos : 0 < b ^ 2 - 4 * c := by nlinarith [sq_nonneg b]
    let α : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    let β : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hαβ_ne : α ≠ β := by
      have hsr := Real.sqrt_pos.mpr hΔ_pos; dsimp [α, β]; linarith
    have hg_roots : g = (X - C α) * (X - C β) := by
      have hsq := Real.sq_sqrt hΔ_pos.le
      have hsum : -(α + β) = b := by dsimp [α, β]; ring
      have hprod : α * β = c := by
        calc α * β = (b ^ 2 - Real.sqrt (b ^ 2 - 4 * c) ^ 2) / 4 := by dsimp [α, β]; ring
          _ = (b ^ 2 - (b ^ 2 - 4 * c)) / 4 := by rw [hsq]
          _ = c := by ring
      rw [hg_eq, ← hsum, ← hprod]; simp only [C_neg, C_add, C_mul]; ring
    have hpC_fac4 : (stdQuartic a₀ a₁).map Complex.ofRealHom =
        (X - C z) * (X - C (starRingEnd ℂ z)) * (X - C (α : ℂ)) * (X - C (β : ℂ)) := by
      have h1 := congr_arg (Polynomial.map Complex.ofRealHom) hp_fac
      rw [hg_roots, Polynomial.map_mul, map_realQuadratic_eq] at h1
      simpa [mul_assoc] using h1
    have hdiscC : ((stdQuarticDisc a₀ a₁ : ℝ) : ℂ) =
        ((stdQuartic a₀ a₁).map Complex.ofRealHom).quarticPolyDisc := by
      rw [← quarticPolyDisc_stdQuartic, Polynomial.quarticPolyDisc_map]; rfl
    rw [hpC_fac4, Polynomial.quarticPolyDisc_prod_X_sub_C] at hdiscC
    have hconj_diff : (z - starRingEnd ℂ z) ^ 2 = -(((2 * z.im) ^ 2 : ℝ) : ℂ) := by
      have hzd : z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [two_mul]
      rw [hzd, mul_pow, Complex.I_sq]; push_cast; ring
    have hnorm_sub : ∀ r : ℝ, (z - (r : ℂ)) * (starRingEnd ℂ z - (r : ℂ)) =
        ((Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) := fun r ↦ by
      rw [show starRingEnd ℂ z - (r : ℂ) = starRingEnd ℂ (z - (r : ℂ)) by simp, Complex.mul_conj]
    have hreal_disc : stdQuarticDisc a₀ a₁ =
        -((2 * z.im) ^ 2 * Complex.normSq (z - (α : ℂ)) ^ 2 *
          Complex.normSq (z - (β : ℂ)) ^ 2 * (α - β) ^ 2) := by
      apply Complex.ofReal_injective; rw [hdiscC]
      have hrearr : ((z - starRingEnd ℂ z) * (z - (α : ℂ)) * (z - (β : ℂ)) *
          (starRingEnd ℂ z - (α : ℂ)) * (starRingEnd ℂ z - (β : ℂ)) * ((α : ℂ) - (β : ℂ))) ^ 2 =
          (z - starRingEnd ℂ z) ^ 2 * ((z - (α : ℂ)) * (starRingEnd ℂ z - (α : ℂ))) ^ 2 *
            ((z - (β : ℂ)) * (starRingEnd ℂ z - (β : ℂ))) ^ 2 * ((α : ℂ) - (β : ℂ)) ^ 2 := by
        ring
      rw [hrearr, hconj_diff, hnorm_sub α, hnorm_sub β]; push_cast; ring
    have hpos_prod : 0 < (2 * z.im) ^ 2 * Complex.normSq (z - (α : ℂ)) ^ 2 *
        Complex.normSq (z - (β : ℂ)) ^ 2 * (α - β) ^ 2 := by
      have h1 : 0 < (2 * z.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hz_im)
      have hsub_ne : ∀ r : ℝ, z - (r : ℂ) ≠ 0 := fun r h0 ↦
        hz_im (by simpa using congr_arg Complex.im h0)
      have h2 : 0 < Complex.normSq (z - (α : ℂ)) ^ 2 :=
        sq_pos_of_ne_zero (Complex.normSq_pos.mpr (hsub_ne α)).ne'
      have h3 : 0 < Complex.normSq (z - (β : ℂ)) ^ 2 :=
        sq_pos_of_ne_zero (Complex.normSq_pos.mpr (hsub_ne β)).ne'
      have h4 : 0 < (α - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hαβ_ne)
      positivity
    linarith

/-- Forward counterexample to the paper's flipped discriminant in Lemma `lmma:good_inequalities`:
$p = -\frac{1}{16} + \frac{1}{4} X - X^3 + X^4 = (X - \frac{1}{2})^3(X + \frac{1}{2})$ has good
roots, yet evaluating the paper's flipped discriminant ($a_1 \mapsto -a_1$) gives
$-\frac{1}{2} < 0$. -/
theorem counterexample_good_inequalities_fwd :
    HasGoodRoots (stdQuartic (-(1 / 16)) (1 / 4)) ∧
      stdQuarticDisc (-(1 / 16)) (-(1 / 4)) < 0 := by
  refine ⟨?_, by rw [stdQuarticDisc_def]; norm_num⟩
  rw [lmma_good_inequalities_iff, stdQuarticDisc_def]; norm_num

/-- Backward counterexample to the paper's flipped discriminant in Lemma `lmma:good_inequalities`:
$a_0 = -\frac{1}{16} < 0$ and $a_1 = -\frac{1}{4}$ satisfy the paper's flipped discriminant
inequality, yet $-\frac{1}{16} - \frac{1}{4} X - X^3 + X^4$ does not have good roots. -/
theorem counterexample_good_inequalities_bwd :
    (-(1 / 16 : ℝ)) < 0 ∧ 0 ≤ stdQuarticDisc (-(1 / 16)) (-(-(1 / 4))) ∧
      ¬ HasGoodRoots (stdQuartic (-(1 / 16)) (-(1 / 4))) := by
  refine ⟨by norm_num, by rw [stdQuarticDisc_def]; norm_num, fun h ↦ ?_⟩
  have hdisc := ((lmma_good_inequalities_iff _ _).mp h).2
  rw [stdQuarticDisc_def] at hdisc; norm_num at hdisc

/-! ### 2. Degree-4 Hermite–Sylvester Criterion -/

/-- The $4 \times 4$ Hermite–Hankel matrix $M_{ij} = m_{i+j}$ of power sums of the roots of
$X^4 - e_1 X^3 + e_2 X^2 - e_3 X + e_4$, expressed via Newton's identities. -/
def hermiteMatrix (e₁ e₂ e₃ e₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m₁ : ℝ := e₁
  let m₂ : ℝ := e₁ ^ 2 - 2 * e₂
  let m₃ : ℝ := e₁ * m₂ - e₂ * m₁ + 3 * e₃
  let m₄ : ℝ := e₁ * m₃ - e₂ * m₂ + e₃ * m₁ - 4 * e₄
  let m₅ : ℝ := e₁ * m₄ - e₂ * m₃ + e₃ * m₂ - e₄ * m₁
  let m₆ : ℝ := e₁ * m₅ - e₂ * m₄ + e₃ * m₃ - e₄ * m₂
  Matrix.of fun i j ↦ match i.1 + j.1 with
    | 0 => 4 | 1 => m₁ | 2 => m₂ | 3 => m₃ | 4 => m₄ | 5 => m₅ | _ => m₆

theorem hermiteMatrix_isHermitian (e₁ e₂ e₃ e₄ : ℝ) :
    (hermiteMatrix e₁ e₂ e₃ e₄).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
  intro i j; simp [hermiteMatrix, Nat.add_comm]

private theorem hermiteMatrix_quadForm_of_esymm {e₁ e₂ e₃ e₄ : ℝ} {z₀ z₁ z₂ z₃ : ℂ}
    (he₁ : (e₁ : ℂ) = z₀ + z₁ + z₂ + z₃)
    (he₂ : (e₂ : ℂ) = z₀ * z₁ + z₀ * z₂ + z₀ * z₃ + z₁ * z₂ + z₁ * z₃ + z₂ * z₃)
    (he₃ : (e₃ : ℂ) = z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃)
    (he₄ : (e₄ : ℂ) = z₀ * z₁ * z₂ * z₃) (w : Fin 4 → ℝ) :
    ((w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w : ℝ) : ℂ) =
      let L : ℂ[X] := C (w 0 : ℂ) + C (w 1 : ℂ) * X + C (w 2 : ℂ) * X ^ 2 + C (w 3 : ℂ) * X ^ 3
      L.eval z₀ ^ 2 + L.eval z₁ ^ 2 + L.eval z₂ ^ 2 + L.eval z₃ ^ 2 := by
  dsimp only
  simp only [dotProduct, mulVec, Fin.sum_univ_four, hermiteMatrix, Matrix.of_apply,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
    eval_add, eval_C, eval_mul, eval_X, eval_pow]
  push_cast; rw [he₁, he₂, he₃, he₄]; ring

/-- **Degree-$4$ Hermite–Sylvester criterion**: $X^4 - e_1 X^3 + e_2 X^2 - e_3 X + e_4$
splits over $\mathbb{R}$ if and only if its $4 \times 4$ Hermite matrix is positive semidefinite.
-/
theorem hermite_sylvester_deg4 (e₁ e₂ e₃ e₄ : ℝ) :
    (X ^ 4 - C e₁ * X ^ 3 + C e₂ * X ^ 2 - C e₃ * X + C e₄).Splits ↔
      (hermiteMatrix e₁ e₂ e₃ e₄).PosSemidef := by
  let q : ℝ[X] := X ^ 4 - C e₁ * X ^ 3 + C e₂ * X ^ 2 - C e₃ * X + C e₄
  have hq_eq : q = Polynomial.quarticPoly 1 (-e₁) e₂ (-e₃) e₄ := by
    simp only [q, Polynomial.quarticPoly_def, C_1, C_neg, one_mul, neg_mul]; ring
  have hq_monic : q.Monic := by rw [hq_eq]; exact Polynomial.monic_quarticPoly_one _ _ _ _
  have hq_deg : q.natDegree = 4 := by
    rw [hq_eq]; exact Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  constructor
  · intro hsp
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hermiteMatrix_isHermitian e₁ e₂ e₃ e₄, fun w ↦ ?_⟩
    obtain ⟨r₀, r₁, r₂, r₃, _, hfac⟩ :=
      Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hq_deg hsp
    have hc4 : q.coeff 4 = 1 := by rw [hq_eq, Polynomial.coeff_quarticPoly_four]
    rw [hc4, C_1, one_mul, Polynomial.prod_four_X_sub_C_eq, hq_eq, Polynomial.quarticPoly_eq_iff]
      at hfac
    rcases hfac with ⟨_, h1, h2, h3, h4⟩
    have hquad := hermiteMatrix_quadForm_of_esymm (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (e₄ := e₄)
      (z₀ := r₀) (z₁ := r₁) (z₂ := r₂) (z₃ := r₃)
      (by exact_mod_cast (by linarith : e₁ = r₀ + r₁ + r₂ + r₃)) (by exact_mod_cast h2)
      (by exact_mod_cast (by
        linarith : e₃ = r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃))
      (by exact_mod_cast h4) w
    dsimp only at hquad
    let Lr : ℝ[X] := C (w 0) + C (w 1) * X + C (w 2) * X ^ 2 + C (w 3) * X ^ 3
    have hreal : (w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w : ℝ) =
        Lr.eval r₀ ^ 2 + Lr.eval r₁ ^ 2 + Lr.eval r₂ ^ 2 + Lr.eval r₃ ^ 2 := by
      apply Complex.ofReal_injective; rw [hquad]
      simp [Lr, eval_add, eval_C, eval_mul, eval_X, eval_pow]
    rw [star_trivial, hreal]; positivity
  · intro hpsd
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    by_contra hnot_sp
    let qC : ℂ[X] := q.map Complex.ofRealHom
    obtain ⟨z, hz_root, hz_im⟩ := exists_nonreal_root_of_not_splits hq_monic hq_deg hnot_sp
    let zc : ℂ := starRingEnd ℂ z
    obtain ⟨q₂, hq₂_monic, hq₂_deg, hq_fac2⟩ :=
      real_quadratic_factor_of_nonreal_root hq_monic hq_deg hz_root hz_im
    let q₂C : ℂ[X] := q₂.map Complex.ofRealHom
    have hq₂C_deg : q₂C.natDegree = 2 := by rw [Polynomial.natDegree_map, hq₂_deg]
    obtain ⟨w₂, w₃, hq₂C_fac⟩ := Multiset.card_eq_two.mp
      (by rw [← (IsAlgClosed.splits q₂C).natDegree_eq_card_roots, hq₂C_deg])
    have hq₂C_eq : q₂C = (X - C w₂) * (X - C w₃) := by
      have hp := (IsAlgClosed.splits q₂C).eq_prod_roots
      rw [leadingCoeff, hq₂C_deg, show q₂C.coeff 2 = 1 by
        rw [Polynomial.coeff_map, ← hq₂_deg, ← leadingCoeff, hq₂_monic, map_one],
        hq₂C_fac] at hp
      simpa [Multiset.insert_eq_cons, mul_assoc] using hp
    have hqC_four : qC = (X - C z) * (X - C zc) * (X - C w₂) * (X - C w₃) := by
      have h1 := congr_arg (Polynomial.map Complex.ofRealHom) hq_fac2
      rw [Polynomial.map_mul, map_realQuadratic_eq] at h1
      change qC = (X - C z) * (X - C zc) * q₂C at h1
      rw [hq₂C_eq] at h1; simpa [mul_assoc] using h1
    have he_roots : (e₁ : ℂ) = z + zc + w₂ + w₃ ∧
        (e₂ : ℂ) = z * zc + z * w₂ + z * w₃ + zc * w₂ + zc * w₃ + w₂ * w₃ ∧
        (e₃ : ℂ) = z * zc * w₂ + z * zc * w₃ + z * w₂ * w₃ + zc * w₂ * w₃ ∧
        (e₄ : ℂ) = z * zc * w₂ * w₃ := by
      have hqC_poly : qC =
          Polynomial.quarticPoly 1 (-(e₁ : ℂ)) (e₂ : ℂ) (-(e₃ : ℂ)) (e₄ : ℂ) := by
        simpa [qC, Polynomial.quarticPoly_def, Complex.ofRealHom_eq_coe] using
          congr_arg (Polynomial.map Complex.ofRealHom) hq_eq
      rw [Polynomial.prod_four_X_sub_C_eq, hqC_poly, Polynomial.quarticPoly_eq_iff] at hqC_four
      rcases hqC_four with ⟨_, h1, h2, h3, h4⟩
      exact ⟨by linear_combination -h1, h2, by linear_combination -h3, h4⟩
    by_cases hα : q₂C.eval z ≠ 0
    · let ζ : ℂ := Complex.I / q₂C.eval z
      let A : ℝ := ζ.im / z.im
      let B : ℝ := ζ.re - z.re * A
      have hlin_z : ((A : ℂ) * z + (B : ℂ)) = ζ := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, A, B]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, A, B]; field_simp [hz_im]
      let L : ℝ[X] := (C A * X + C B) * q₂
      have hL_deg : L.natDegree ≤ 3 := by
        refine natDegree_mul_le.trans ?_
        have h1 : (C A * X + C B).natDegree ≤ 1 := (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
        omega
      let w : Fin 4 → ℝ := fun i ↦ L.coeff i.1
      have hL_eq : L = C (w 0) + C (w 1) * X + C (w 2) * X ^ 2 + C (w 3) * X ^ 3 := by
        have hq := Polynomial.eq_quarticPoly_of_natDegree_le_four (by omega : L.natDegree ≤ 4)
        rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 4)] at hq
        simp only [Polynomial.quarticPoly_def, C_0, zero_mul, zero_add] at hq
        rw [hq]; dsimp [w]; ring
      let LC : ℂ[X] := C (w 0 : ℂ) + C (w 1 : ℂ) * X + C (w 2 : ℂ) * X ^ 2 + C (w 3 : ℂ) * X ^ 3
      have hLC_eq : LC = (C (A : ℂ) * X + C (B : ℂ)) * q₂C := by
        have h1 := congr_arg (Polynomial.map Complex.ofRealHom) hL_eq
        simp only [L, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, Complex.ofRealHom_eq_coe] at h1
        exact h1.symm
      have hLz : LC.eval z = Complex.I := by
        rw [hLC_eq, eval_mul, eval_add, eval_mul, eval_C, eval_C, eval_X, hlin_z]
        exact div_mul_cancel₀ _ hα
      have hLstar : LC.eval zc = -Complex.I := by
        have hconj : starRingEnd ℂ (LC.eval z) = LC.eval zc := by
          simp [LC, zc, eval_add, eval_C, eval_mul, eval_X, eval_pow]
        rw [← hconj, hLz]; simp
      have hLw₂ : LC.eval w₂ = 0 := by rw [hLC_eq, hq₂C_eq]; simp
      have hLw₃ : LC.eval w₃ = 0 := by rw [hLC_eq, hq₂C_eq]; simp
      have hquad := hermiteMatrix_quadForm_of_esymm he_roots.1 he_roots.2.1 he_roots.2.2.1
        he_roots.2.2.2 w
      dsimp only at hquad
      change ((w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w : ℝ) : ℂ) =
        LC.eval z ^ 2 + LC.eval zc ^ 2 + LC.eval w₂ ^ 2 + LC.eval w₃ ^ 2 at hquad
      rw [hLz, hLstar, hLw₂, hLw₃, neg_sq, Complex.I_sq] at hquad
      have hneg : w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w = -2 := by
        apply Complex.ofReal_injective; rw [hquad]; push_cast; ring
      have hnn := hpsd.2 w; rw [star_trivial] at hnn; linarith
    · push Not at hα
      let w : Fin 4 → ℝ := ![(-z.re), 1, 0, 0]
      let LC : ℂ[X] := C (w 0 : ℂ) + C (w 1 : ℂ) * X + C (w 2 : ℂ) * X ^ 2 + C (w 3 : ℂ) * X ^ 3
      have hLC_eq : LC = X - C (z.re : ℂ) := by
        simp only [LC, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, C_neg, C_1, C_0,
          one_mul, zero_mul, add_zero]; ring
      have hz_w : z = w₂ ∨ z = w₃ := by
        have h0 : q₂C.eval z = 0 := hα
        rw [hq₂C_eq, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
          sub_eq_zero, sub_eq_zero] at h0; exact h0
      have hquad := hermiteMatrix_quadForm_of_esymm he_roots.1 he_roots.2.1 he_roots.2.2.1
        he_roots.2.2.2 w
      dsimp only at hquad
      change ((w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w : ℝ) : ℂ) =
        LC.eval z ^ 2 + LC.eval zc ^ 2 + LC.eval w₂ ^ 2 + LC.eval w₃ ^ 2 at hquad
      have hLz2 : LC.eval z ^ 2 = -((z.im ^ 2 : ℝ) : ℂ) := by
        rw [hLC_eq, eval_sub, eval_X, eval_C]
        have hd : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
        rw [hd, mul_pow, Complex.I_sq]; push_cast; ring
      have hLsz2 : LC.eval zc ^ 2 = -((z.im ^ 2 : ℝ) : ℂ) := by
        rw [hLC_eq, eval_sub, eval_X, eval_C]
        have hd : zc - (z.re : ℂ) = -(z.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [zc]
        rw [hd, mul_pow, neg_sq, Complex.I_sq]; push_cast; ring
      have hw₂₃ : LC.eval w₂ ^ 2 + LC.eval w₃ ^ 2 = -((2 * z.im ^ 2 : ℝ) : ℂ) := by
        have hstar_w : zc = w₂ ∨ zc = w₃ := by
          have h0 : q₂C.eval zc = 0 := by
            rw [show q₂C.eval zc = starRingEnd ℂ (q₂C.eval z) from eval_map_ofReal_conj q₂ z,
              hα, map_zero]
          rw [hq₂C_eq, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
            sub_eq_zero, sub_eq_zero] at h0; exact h0
        have hne_z : z ≠ zc := fun h ↦ by
          have him : z.im = -z.im := by simpa [zc, Complex.conj_im] using congr_arg Complex.im h
          exact hz_im (by linarith)
        rcases hz_w with rfl | rfl <;> rcases hstar_w with h | h
        · exact absurd h.symm hne_z
        · rw [← h, hLz2, hLsz2]; push_cast; ring
        · rw [← h, hLsz2, hLz2]; push_cast; ring
        · exact absurd h.symm hne_z
      rw [hLz2, hLsz2, add_assoc, hw₂₃] at hquad
      have hneg : w ⬝ᵥ hermiteMatrix e₁ e₂ e₃ e₄ *ᵥ w = -(4 * z.im ^ 2) := by
        apply Complex.ofReal_injective; rw [hquad]; push_cast; ring
      have hnn := hpsd.2 w; rw [star_trivial] at hnn
      have him_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz_im; linarith

/-- A $4 \times 4$ real Hermitian matrix is positive semidefinite if and only if the coefficients
of its characteristic polynomial alternate in sign: $c_0 \ge 0$, $c_1 \le 0$, $c_2 \ge 0$,
$c_3 \le 0$. -/
theorem posSemidef_iff_charpoly_coeffs_alt {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    M.PosSemidef ↔
      0 ≤ M.charpoly.coeff 0 ∧ M.charpoly.coeff 1 ≤ 0 ∧
        0 ≤ M.charpoly.coeff 2 ∧ M.charpoly.coeff 3 ≤ 0 := by
  have hc0 : M.charpoly.coeff 0 = M.eigenEsymm hM 4 := by
    rw [show (0 : ℕ) = 4 - 4 from rfl,
      Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm M hM (by decide)]; norm_num
  have hc1 : M.charpoly.coeff 1 = -M.eigenEsymm hM 3 := by
    rw [show (1 : ℕ) = 4 - 3 from rfl,
      Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm M hM (by decide)]; norm_num
  have hc2 : M.charpoly.coeff 2 = M.eigenEsymm hM 2 := by
    rw [show (2 : ℕ) = 4 - 2 from rfl,
      Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm M hM (by decide)]; norm_num
  have hc3 : M.charpoly.coeff 3 = -M.eigenEsymm hM 1 := by
    rw [show (3 : ℕ) = 4 - 1 from rfl,
      Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm M hM (by decide)]; norm_num
  have hes : ∀ l : ℕ,
      M.eigenEsymm hM l = MvPolynomial.eval hM.eigenvalues (MvPolynomial.esymm (Fin 4) ℝ l) :=
    fun l ↦ by rw [Matrix.eigenEsymm_eq_sum_powersetCard, eval_esymm_eq_sum]
  rw [hc0, hc1, hc2, hc3, hes 4, hes 3, hes 2, hes 1, hM.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hnn
    have hnonneg : ∀ l : ℕ,
        0 ≤ MvPolynomial.eval hM.eigenvalues (MvPolynomial.esymm (Fin 4) ℝ l) := fun l ↦ by
      rw [eval_esymm_eq_sum]
      exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hnn i
    exact ⟨hnonneg 4, neg_nonpos.mpr (hnonneg 3), hnonneg 2, neg_nonpos.mpr (hnonneg 1)⟩
  · rintro ⟨h4, h3, h2, h1⟩
    have hcone : hM.eigenvalues ∈ hyperbolicConeEsymm 4 4 := by
      rw [mem_hyperbolicConeEsymm_iff]; intro l hl; interval_cases l
      · simp
      · linarith
      · exact h2
      · linarith
      · exact h4
    have hcard := card_neg_le_of_mem_hyperbolicConeEsymm (le_rfl : 4 ≤ 4) hcone
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact fun i ↦ not_lt.mp (hcard (Finset.mem_univ i))

/-! ### 3. Repaired Almost-Nonnegative Roots Lemma (`lmma:almost_inequalities`) -/

/-- Degree-$0$ coefficient of the characteristic polynomial of the $4 \times 4$ Hermite matrix of
$X^4 - X^3 + k X^2 - \frac{a_1}{4} X - \frac{a_0}{16}$. -/
noncomputable def hermiteCoeff0 (a₀ a₁ k : ℝ) : ℝ :=
  -(27 / 256) * a₁ ^ 4 + (9 / 32) * a₁ ^ 3 * k - (1 / 16) * a₁ ^ 3 -
    (9 / 16) * a₁ ^ 2 * a₀ * k + (3 / 128) * a₁ ^ 2 * a₀ - (1 / 4) * a₁ ^ 2 * k ^ 3 +
    (1 / 16) * a₁ ^ 2 * k ^ 2 - (3 / 16) * a₁ * a₀ ^ 2 + (5 / 4) * a₁ * a₀ * k ^ 2 -
    (9 / 32) * a₁ * a₀ * k - (1 / 16) * a₀ ^ 3 - (1 / 2) * a₀ ^ 2 * k ^ 2 +
    (9 / 16) * a₀ ^ 2 * k - (27 / 256) * a₀ ^ 2 - a₀ * k ^ 4 + (1 / 4) * a₀ * k ^ 3

theorem hermiteCoeff0_def (a₀ a₁ k : ℝ) :
    hermiteCoeff0 a₀ a₁ k =
      -(27 / 256) * a₁ ^ 4 + (9 / 32) * a₁ ^ 3 * k - (1 / 16) * a₁ ^ 3 -
        (9 / 16) * a₁ ^ 2 * a₀ * k + (3 / 128) * a₁ ^ 2 * a₀ - (1 / 4) * a₁ ^ 2 * k ^ 3 +
        (1 / 16) * a₁ ^ 2 * k ^ 2 - (3 / 16) * a₁ * a₀ ^ 2 + (5 / 4) * a₁ * a₀ * k ^ 2 -
        (9 / 32) * a₁ * a₀ * k - (1 / 16) * a₀ ^ 3 - (1 / 2) * a₀ ^ 2 * k ^ 2 +
        (9 / 16) * a₀ ^ 2 * k - (27 / 256) * a₀ ^ 2 - a₀ * k ^ 4 + (1 / 4) * a₀ * k ^ 3 :=
  (rfl)

/-- Degree-$1$ coefficient of the characteristic polynomial of the $4 \times 4$ Hermite matrix of
$X^4 - X^3 + k X^2 - \frac{a_1}{4} X - \frac{a_0}{16}$. -/
noncomputable def hermiteCoeff1 (a₀ a₁ k : ℝ) : ℝ :=
  (27 / 256) * a₁ ^ 4 - (9 / 32) * a₁ ^ 3 * k - (1 / 8) * a₁ ^ 3 +
    (45 / 128) * a₁ ^ 2 * a₀ * k - (9 / 128) * a₁ ^ 2 * a₀ + (1 / 4) * a₁ ^ 2 * k ^ 3 +
    (45 / 16) * a₁ ^ 2 * k ^ 2 + a₁ ^ 2 * k + (37 / 8) * a₁ ^ 2 + (9 / 128) * a₁ * a₀ ^ 2 -
    (11 / 16) * a₁ * a₀ * k ^ 2 + (43 / 32) * a₁ * a₀ * k + (53 / 32) * a₁ * a₀ -
    9 * a₁ * k ^ 3 - (27 / 2) * a₁ * k + 3 * a₁ + (1 / 64) * a₀ ^ 3 +
    (3 / 16) * a₀ ^ 2 * k ^ 2 + (23 / 128) * a₀ ^ 2 * k + (77 / 256) * a₀ ^ 2 +
    (1 / 2) * a₀ * k ^ 4 + (27 / 8) * a₀ * k ^ 3 - 3 * a₀ * k ^ 2 + (3 / 8) * a₀ * k -
    (3 / 8) * a₀ + 8 * k ^ 5 - 2 * k ^ 4 + 16 * k ^ 3 - 4 * k ^ 2

theorem hermiteCoeff1_def (a₀ a₁ k : ℝ) :
    hermiteCoeff1 a₀ a₁ k =
      (27 / 256) * a₁ ^ 4 - (9 / 32) * a₁ ^ 3 * k - (1 / 8) * a₁ ^ 3 +
        (45 / 128) * a₁ ^ 2 * a₀ * k - (9 / 128) * a₁ ^ 2 * a₀ + (1 / 4) * a₁ ^ 2 * k ^ 3 +
        (45 / 16) * a₁ ^ 2 * k ^ 2 + a₁ ^ 2 * k + (37 / 8) * a₁ ^ 2 + (9 / 128) * a₁ * a₀ ^ 2 -
        (11 / 16) * a₁ * a₀ * k ^ 2 + (43 / 32) * a₁ * a₀ * k + (53 / 32) * a₁ * a₀ -
        9 * a₁ * k ^ 3 - (27 / 2) * a₁ * k + 3 * a₁ + (1 / 64) * a₀ ^ 3 +
        (3 / 16) * a₀ ^ 2 * k ^ 2 + (23 / 128) * a₀ ^ 2 * k + (77 / 256) * a₀ ^ 2 +
        (1 / 2) * a₀ * k ^ 4 + (27 / 8) * a₀ * k ^ 3 - 3 * a₀ * k ^ 2 + (3 / 8) * a₀ * k -
        (3 / 8) * a₀ + 8 * k ^ 5 - 2 * k ^ 4 + 16 * k ^ 3 - 4 * k ^ 2 :=
  (rfl)

/-- Degree-$2$ coefficient of the characteristic polynomial of the $4 \times 4$ Hermite matrix of
$X^4 - X^3 + k X^2 - \frac{a_1}{4} X - \frac{a_0}{16}$. -/
noncomputable def hermiteCoeff2 (a₀ a₁ k : ℝ) : ℝ :=
  (3 / 16) * a₁ ^ 3 + (3 / 64) * a₁ ^ 2 * a₀ - (19 / 16) * a₁ ^ 2 * k ^ 2 - a₁ ^ 2 * k -
    (17 / 16) * a₁ ^ 2 - (11 / 32) * a₁ * a₀ * k - (17 / 32) * a₁ * a₀ + (9 / 2) * a₁ * k ^ 3 +
    a₁ * k ^ 2 - 3 * a₁ * k + (15 / 2) * a₁ - (3 / 32) * a₀ ^ 2 * k - (17 / 256) * a₀ ^ 2 -
    (5 / 4) * a₀ * k ^ 3 + (9 / 8) * a₀ * k ^ 2 - (11 / 8) * a₀ * k + (21 / 8) * a₀ -
    4 * k ^ 5 + k ^ 4 - 16 * k ^ 3 + 33 * k ^ 2 - 38 * k + 9

theorem hermiteCoeff2_def (a₀ a₁ k : ℝ) :
    hermiteCoeff2 a₀ a₁ k =
      (3 / 16) * a₁ ^ 3 + (3 / 64) * a₁ ^ 2 * a₀ - (19 / 16) * a₁ ^ 2 * k ^ 2 - a₁ ^ 2 * k -
        (17 / 16) * a₁ ^ 2 - (11 / 32) * a₁ * a₀ * k - (17 / 32) * a₁ * a₀ +
        (9 / 2) * a₁ * k ^ 3 + a₁ * k ^ 2 - 3 * a₁ * k + (15 / 2) * a₁ -
        (3 / 32) * a₀ ^ 2 * k - (17 / 256) * a₀ ^ 2 - (5 / 4) * a₀ * k ^ 3 +
        (9 / 8) * a₀ * k ^ 2 - (11 / 8) * a₀ * k + (21 / 8) * a₀ - 4 * k ^ 5 + k ^ 4 -
        16 * k ^ 3 + 33 * k ^ 2 - 38 * k + 9 :=
  (rfl)

/-- Degree-$3$ coefficient of the characteristic polynomial of the $4 \times 4$ Hermite matrix of
$X^4 - X^3 + k X^2 - \frac{a_1}{4} X - \frac{a_0}{16}$. -/
noncomputable def hermiteCoeff3 (a₀ a₁ k : ℝ) : ℝ :=
  -(3 / 16) * a₁ ^ 2 + 3 * a₁ * k - (5 / 2) * a₁ + (3 / 8) * a₀ * k - (5 / 8) * a₀ +
    2 * k ^ 3 - 11 * k ^ 2 + 12 * k - 7

theorem hermiteCoeff3_def (a₀ a₁ k : ℝ) :
    hermiteCoeff3 a₀ a₁ k =
      -(3 / 16) * a₁ ^ 2 + 3 * a₁ * k - (5 / 2) * a₁ + (3 / 8) * a₀ * k - (5 / 8) * a₀ +
        2 * k ^ 3 - 11 * k ^ 2 + 12 * k - 7 :=
  (rfl)

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
    show (0 : Fin 3).succ = (1 : Fin 4) by decide, show (1 : Fin 3).succ = (2 : Fin 4) by decide,
    show (2 : Fin 3).succ = (3 : Fin 4) by decide,
    show (1 : Fin 4).succAbove 0 = 0 by decide, show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide, show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide, show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide, show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide]
  ring

/-- The four coefficients of the characteristic polynomial of
`hermiteMatrix 1 k (a₁ / 4) (-a₀ / 16)` equal `hermiteCoeff0` through `hermiteCoeff3`. -/
theorem charpoly_hermiteMatrix_coeffs (a₀ a₁ k : ℝ) :
    let M := hermiteMatrix 1 k (a₁ / 4) (-a₀ / 16)
    M.charpoly.coeff 0 = hermiteCoeff0 a₀ a₁ k ∧
      M.charpoly.coeff 1 = hermiteCoeff1 a₀ a₁ k ∧
      M.charpoly.coeff 2 = hermiteCoeff2 a₀ a₁ k ∧
      M.charpoly.coeff 3 = hermiteCoeff3 a₀ a₁ k := by
  intro M
  let P : ℝ[X] := C (hermiteCoeff0 a₀ a₁ k) + C (hermiteCoeff1 a₀ a₁ k) * X +
    C (hermiteCoeff2 a₀ a₁ k) * X ^ 2 + C (hermiteCoeff3 a₀ a₁ k) * X ^ 3 + X ^ 4
  have hchar : M.charpoly = P := by
    apply Polynomial.funext; intro t
    have hev : M.charpoly.eval t = (M.charmatrix.map (Polynomial.evalRingHom t)).det := by
      rw [Matrix.charpoly]; exact RingHom.map_det (Polynomial.evalRingHom t) M.charmatrix
    have hmat : (M.charmatrix.map (Polynomial.evalRingHom t)) =
        t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - M := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hev, hmat, det_fin_four]
    simp only [P, M, hermiteMatrix, hermiteCoeff0, hermiteCoeff1, hermiteCoeff2, hermiteCoeff3,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, mul_one, mul_zero,
      eval_add, eval_C, eval_mul, eval_X, eval_pow]
    ring
  rw [hchar]; simp [P]

private theorem almostNonnegAuxPoly_stdQuartic (a₀ a₁ k : ℝ) :
    almostNonnegAuxPoly (stdQuartic a₀ a₁) k =
      X ^ 4 - C 1 * X ^ 3 + C k * X ^ 2 - C (a₁ / 4) * X + C (-a₀ / 16) := by
  rw [almostNonnegAuxPoly_def]
  simp only [stdQuartic_coeff_zero, stdQuartic_coeff_one, stdQuartic_coeff_three,
    neg_div, C_neg, C_1, one_mul]; ring

private theorem almostNonneg_roots_and_hermite {a₀ a₁ : ℝ}
    (h : IsAlmostNonnegativeRooted (stdQuartic a₀ a₁)) :
    ∃ k r₀ r₁ r₂ r₃ : ℝ, 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧
      -a₀ / 16 = r₀ * r₁ * r₂ * r₃ ∧
      a₁ / 4 = r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃ ∧
      k = r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ ∧
      0 ≤ hermiteCoeff0 a₀ a₁ k ∧ hermiteCoeff1 a₀ a₁ k ≤ 0 ∧
      0 ≤ hermiteCoeff2 a₀ a₁ k ∧ hermiteCoeff3 a₀ a₁ k ≤ 0 := by
  obtain ⟨_, _, k, hsp, hroots_nn⟩ := (isAlmostNonnegativeRooted_def _).mp h
  have haux := almostNonnegAuxPoly_stdQuartic a₀ a₁ k
  have haux_q : almostNonnegAuxPoly (stdQuartic a₀ a₁) k =
      Polynomial.quarticPoly 1 (-1) k (-(a₁ / 4)) (-a₀ / 16) := by
    rw [haux]; simp only [Polynomial.quarticPoly_def, C_1, C_neg, one_mul, neg_mul]; ring
  have hdeg : (almostNonnegAuxPoly (stdQuartic a₀ a₁) k).natDegree = 4 := by
    rw [haux_q]; exact Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  obtain ⟨r₀, r₁, r₂, r₃, hroots_eq, hfac⟩ :=
    Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hdeg hsp
  have hc4 : (almostNonnegAuxPoly (stdQuartic a₀ a₁) k).coeff 4 = 1 := by
    rw [haux_q, Polynomial.coeff_quarticPoly_four]
  rw [hc4, C_1, one_mul, Polynomial.prod_four_X_sub_C_eq, haux_q, Polynomial.quarticPoly_eq_iff]
    at hfac
  rcases hfac with ⟨_, _, hc2, hc1, hc0⟩
  have hm : ∀ r ∈ (almostNonnegAuxPoly (stdQuartic a₀ a₁) k).roots, 0 ≤ r := hroots_nn
  rw [hroots_eq] at hm
  have hpsd := (hermite_sylvester_deg4 1 k (a₁ / 4) (-a₀ / 16)).mp (haux ▸ hsp)
  have hch := (posSemidef_iff_charpoly_coeffs_alt
    (hermiteMatrix_isHermitian 1 k (a₁ / 4) (-a₀ / 16))).mp hpsd
  obtain ⟨e0, e1, e2, e3⟩ := charpoly_hermiteMatrix_coeffs a₀ a₁ k
  rw [e0, e1, e2, e3] at hch
  refine ⟨k, r₀, r₁, r₂, r₃, hm r₀ (by simp), hm r₁ (by simp), hm r₂ (by simp), hm r₃ (by simp),
    hc0, by linarith, hc2, hch⟩

/-- **Hermite-matrix characterization of almost-nonnegative rooted quartics
(`lmma:almost_inequalities`, general case)**: $a_0 + a_1 X - X^3 + X^4$ is almost-nonnegative
rooted if and only if $a_0 \le 0$, $a_1 \ge 0$, and there exists $k \ge 0$ satisfying the four
Hermite characteristic-polynomial inequalities. -/
theorem lmma_almost_inequalities_iff (a₀ a₁ : ℝ) :
    IsAlmostNonnegativeRooted (stdQuartic a₀ a₁) ↔
      a₀ ≤ 0 ∧ 0 ≤ a₁ ∧ ∃ k : ℝ, 0 ≤ k ∧
        0 ≤ hermiteCoeff0 a₀ a₁ k ∧ hermiteCoeff1 a₀ a₁ k ≤ 0 ∧
        0 ≤ hermiteCoeff2 a₀ a₁ k ∧ hermiteCoeff3 a₀ a₁ k ≤ 0 := by
  constructor
  · intro h
    obtain ⟨k, r₀, r₁, r₂, r₃, hr₀, hr₁, hr₂, hr₃, he0, he1, he2, hc0, hc1, hc2, hc3⟩ :=
      almostNonneg_roots_and_hermite h
    have hp0 : 0 ≤ r₀ * r₁ * r₂ * r₃ := by positivity
    have hp1 : 0 ≤ r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃ := by positivity
    have hp2 : 0 ≤ r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by positivity
    exact ⟨by linarith, by linarith, k, by linarith, hc0, hc1, hc2, hc3⟩
  · rintro ⟨ha₀, ha₁, k, hk, hc0, hc1, hc2, hc3⟩
    rw [isAlmostNonnegativeRooted_def]
    refine ⟨stdQuartic_monic a₀ a₁, stdQuartic_natDegree a₀ a₁, k, ?_, ?_⟩
    · obtain ⟨e0, e1, e2, e3⟩ := charpoly_hermiteMatrix_coeffs a₀ a₁ k
      have hpsd := (posSemidef_iff_charpoly_coeffs_alt
        (hermiteMatrix_isHermitian 1 k (a₁ / 4) (-a₀ / 16))).mpr
        ⟨e0.symm ▸ hc0, e1.symm ▸ hc1, e2.symm ▸ hc2, e3.symm ▸ hc3⟩
      rw [almostNonnegAuxPoly_stdQuartic]
      exact (hermite_sylvester_deg4 1 k (a₁ / 4) (-a₀ / 16)).mpr hpsd
    · intro r hr; by_contra! hr_neg
      have hev : (almostNonnegAuxPoly (stdQuartic a₀ a₁) k).eval r = 0 :=
        Polynomial.isRoot_of_mem_roots hr
      rw [almostNonnegAuxPoly_stdQuartic] at hev
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hev
      have h1 : 0 < r ^ 4 := by nlinarith [sq_pos_of_ne_zero hr_neg.ne]
      have h2 : 0 < -(1 * r ^ 3) := by nlinarith [sq_pos_of_ne_zero hr_neg.ne]
      have h3 : 0 ≤ k * r ^ 2 := mul_nonneg hk (sq_nonneg r)
      have h4 : 0 ≤ -(a₁ / 4 * r) := by nlinarith
      linarith

/-- **Repaired Lemma `lmma:almost_inequalities`** when $a_0 \ne 0$: $a_0 + a_1 X - X^3 + X^4$ is
almost-nonnegative rooted if and only if $a_0 < 0$, $a_1 > 0$, and there exists $k > 0$ satisfying
the four Hermite characteristic-polynomial inequalities. -/
theorem lmma_almost_inequalities_iff_of_ne_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a₁ : ℝ) :
    IsAlmostNonnegativeRooted (stdQuartic a₀ a₁) ↔
      a₀ < 0 ∧ 0 < a₁ ∧ ∃ k : ℝ, 0 < k ∧
        0 ≤ hermiteCoeff0 a₀ a₁ k ∧ hermiteCoeff1 a₀ a₁ k ≤ 0 ∧
        0 ≤ hermiteCoeff2 a₀ a₁ k ∧ hermiteCoeff3 a₀ a₁ k ≤ 0 := by
  constructor
  · intro h
    obtain ⟨k, r₀, r₁, r₂, r₃, hr₀, hr₁, hr₂, hr₃, he0, he1, he2, hc0, hc1, hc2, hc3⟩ :=
      almostNonneg_roots_and_hermite h
    have hp0 : 0 ≤ r₀ * r₁ * r₂ * r₃ := by positivity
    have ha₀_lt : a₀ < 0 := lt_of_le_of_ne (by linarith) ha₀
    have hprod_pos : 0 < r₀ * r₁ * r₂ * r₃ := by linarith
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀ fun h0 ↦ by
      rw [← h0, zero_mul, zero_mul, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦ by
      rw [← h0, mul_zero, zero_mul, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h0 ↦ by
      rw [← h0, mul_zero, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hr₃_pos : 0 < r₃ := lt_of_le_of_ne hr₃ fun h0 ↦ by
      rw [← h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hp1 : 0 < r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃ := by positivity
    have hp2 : 0 < r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by positivity
    exact ⟨ha₀_lt, by linarith, k, by linarith, hc0, hc1, hc2, hc3⟩
  · rintro ⟨ha₀_lt, ha₁_lt, k, hk_lt, hc0, hc1, hc2, hc3⟩
    exact (lmma_almost_inequalities_iff a₀ a₁).mpr
      ⟨ha₀_lt.le, ha₁_lt.le, k, hk_lt.le, hc0, hc1, hc2, hc3⟩

/-- Forward counterexample to the paper's sign condition $a_1 < 0$ in Lemma
`lmma:almost_inequalities`: $p = -\frac{1}{16} + \frac{1}{4} X - X^3 + X^4$ is
almost-nonnegative rooted (with $k = \frac{3}{8}$, where $q(x) = (x - \frac{1}{4})^4$), yet
$a_1 = \frac{1}{4} > 0$. -/
theorem counterexample_almost_inequalities_fwd :
    IsAlmostNonnegativeRooted (stdQuartic (-(1 / 16)) (1 / 4)) ∧ ¬ ((1 / 4 : ℝ) < 0) := by
  refine ⟨?_, by norm_num⟩
  refine (lmma_almost_inequalities_iff _ _).mpr ⟨by norm_num, by norm_num, 3 / 8, by norm_num, ?_⟩
  simp only [hermiteCoeff0_def, hermiteCoeff1_def, hermiteCoeff2_def, hermiteCoeff3_def]; norm_num

/-- Backward counterexample to the paper's sign condition $a_1 < 0$ and flipped coefficients in
Lemma `lmma:almost_inequalities`: $a_0 = -\frac{1}{16} < 0$, $a_1 = -\frac{1}{4} < 0$, and
$k = \frac{3}{8} > 0$ satisfy the paper's flipped inequalities, yet
$-\frac{1}{16} - \frac{1}{4} X - X^3 + X^4$ is not almost-nonnegative rooted. -/
theorem counterexample_almost_inequalities_bwd :
    (-(1 / 16 : ℝ)) < 0 ∧ (-(1 / 4 : ℝ)) < 0 ∧
      (0 < (3 / 8 : ℝ) ∧ 0 ≤ hermiteCoeff0 (-(1 / 16)) (-(-(1 / 4))) (3 / 8) ∧
        hermiteCoeff1 (-(1 / 16)) (-(-(1 / 4))) (3 / 8) ≤ 0 ∧
        0 ≤ hermiteCoeff2 (-(1 / 16)) (-(-(1 / 4))) (3 / 8) ∧
        hermiteCoeff3 (-(1 / 16)) (-(-(1 / 4))) (3 / 8) ≤ 0) ∧
      ¬ IsAlmostNonnegativeRooted (stdQuartic (-(1 / 16)) (-(1 / 4))) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, ?_⟩, fun h ↦ ?_⟩
  · simp only [hermiteCoeff0_def, hermiteCoeff1_def, hermiteCoeff2_def, hermiteCoeff3_def]
    norm_num
  · obtain ⟨_, ha₁, _⟩ := (lmma_almost_inequalities_iff _ _).mp h; norm_num at ha₁

/-- Boundary counterexample at $a_0 = 0$: $p = -X^3 + X^4$ is almost-nonnegative rooted (with
$k = 0$, $q(x) = x^3(x - 1)$), violating the strict inequality $a_0 < 0$ stated in Lemma
`lmma:almost_inequalities`. -/
theorem counterexample_almost_inequalities_zero :
    IsAlmostNonnegativeRooted (stdQuartic 0 0) ∧ ¬ ((0 : ℝ) < 0) := by
  refine ⟨?_, lt_irrefl 0⟩
  refine (lmma_almost_inequalities_iff 0 0).mpr ⟨le_rfl, le_rfl, 0, le_rfl, ?_⟩
  simp only [hermiteCoeff0_def, hermiteCoeff1_def, hermiteCoeff2_def, hermiteCoeff3_def]; norm_num

end Papers.arxiv_2012_04031
