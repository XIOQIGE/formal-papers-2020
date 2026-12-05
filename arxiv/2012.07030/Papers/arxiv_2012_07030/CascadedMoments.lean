module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
   Systems with Direct Links", arXiv:2012.07030 (v1), https://arxiv.org/abs/2012.07030. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07030.ChannelMoments

import PaperLib.Probability.Distributions.ProperComplexBilinear

/-!
# Conditional RIS-to-BS and Cascaded Rician Channel Moments (Appendix A)

This module formalizes the conditional RIS-to-BS NLoS moments and the unconditional cascaded
user–RIS–BS Rician second, fourth, and two-user cross-interference moments used in the proof of
Theorem 1 and Appendix A of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang,
*"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
Systems with Direct Links"* (`arXiv:2012.07030v1`).

## Main declarations

- `integral_risBs_inner_norm_sq`, `integral_risBs_norm_pow_four`, `integral_risBs_norm_sq`
- `integral_cascaded_norm_sq`, `integral_cascaded_norm_pow_four`,
  `integral_cascaded_interference`

## Source correspondence

- Appendix A, Eq. (17) (cascaded second moment): `integral_cascaded_norm_sq`.
- Appendix A, Eqs. (18) and (22) (cascaded fourth moment): `integral_cascaded_norm_pow_four`.
- Appendix A, Eq. (23) (cascaded two-user interference moment): `integral_cascaded_interference`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2012_07030

/-! ### 1. Conditional RIS-to-BS NLoS Moments -/

section ConditionalRisBsMoments

variable {M N : ℕ}

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private def outerVec (a : Fin M → ℂ) (w : Fin N → ℂ) (p : Fin M × Fin N) : ℂ :=
  a p.1 * star (w p.2)

private lemma star_dotProduct_outerVec_left (a : Fin M → ℂ) (w : Fin N → ℂ)
    (ωH : Fin M × Fin N → ℂ) :
    star (outerVec a w) ⬝ᵥ ωH = hermInner a ((Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w) := by
  simp only [dotProduct, outerVec, hermInner_apply, Matrix.mulVec, Matrix.of_apply,
    Fintype.sum_prod_type, Pi.star_apply, star_mul, star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma star_dotProduct_outerVec_outerVec (a₁ a₂ : Fin M → ℂ) (w₁ w₂ : Fin N → ℂ) :
    star (outerVec a₁ w₁) ⬝ᵥ outerVec a₂ w₂ = hermInner a₁ a₂ * hermInner w₂ w₁ := by
  simp only [dotProduct, outerVec, hermInner_apply, Fintype.sum_prod_type, Pi.star_apply,
    star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma sum_norm_sq_outerVec (a : Fin M → ℂ) (w : Fin N → ℂ) :
    (∑ p : Fin M × Fin N, ‖outerVec a w p‖ ^ 2) = vecNormSq a * vecNormSq w := by
  simp only [outerVec, vecNormSq_apply, Fintype.sum_prod_type, norm_mul, norm_star, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- Conditional RIS-to-BS NLoS inner-product expectation: for fixed vectors
$\mathbf{b}_1, \mathbf{b}_2 \in \mathbb{C}^M$ and $\mathbf{w}_1, \mathbf{w}_2 \in \mathbb{C}^N$,
$\mathbb{E}_{\tilde{\mathbf{H}}_2}[|(\mathbf{b}_1 + \tilde{\mathbf{H}}_2 \mathbf{w}_1)^H
(\mathbf{b}_2 + \tilde{\mathbf{H}}_2 \mathbf{w}_2)|^2]$ expands in terms of
$\mathbf{b}_1, \mathbf{b}_2, \mathbf{w}_1, \mathbf{w}_2$. -/
theorem integral_risBs_inner_norm_sq (b₁ b₂ : Fin M → ℂ) (w₁ w₂ : Fin N → ℂ) :
    ∫ ωH : Fin M × Fin N → ℂ,
        ‖hermInner (b₁ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₁)
          (b₂ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₂)‖ ^ 2 ∂(risBsNlosMeasure M N) =
      ‖hermInner b₁ b₂‖ ^ 2 +
        2 * (M : ℝ) * (star (hermInner b₁ b₂) * hermInner w₁ w₂).re +
        vecNormSq b₁ * vecNormSq w₂ + vecNormSq b₂ * vecNormSq w₁ +
        (M : ℝ) ^ 2 * ‖hermInner w₁ w₂‖ ^ 2 + (M : ℝ) * vecNormSq w₁ * vecNormSq w₂ := by
  let u₁ : Fin M × Fin N → ℂ := outerVec b₁ w₂
  let v₁ : Fin M × Fin N → ℂ := outerVec b₂ w₁
  let u₂ (m : Fin M) : Fin M × Fin N → ℂ := outerVec (Pi.single m 1) w₁
  let v₂ (m : Fin M) : Fin M × Fin N → ℂ := outerVec (Pi.single m 1) w₂
  have hrew (ωH : Fin M × Fin N → ℂ) :
      hermInner (b₁ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₁)
          (b₂ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₂) =
        hermInner b₁ b₂ + star u₁ ⬝ᵥ ωH + star (star v₁ ⬝ᵥ ωH) +
          ∑ m : Fin M, star (star (u₂ m) ⬝ᵥ ωH) * (star (v₂ m) ⬝ᵥ ωH) := by
    rw [hermInner_add_left, hermInner_add_right, hermInner_add_right]
    have h1 : hermInner b₁ ((Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₂) = star u₁ ⬝ᵥ ωH :=
      (star_dotProduct_outerVec_left b₁ w₂ ωH).symm
    have h2 : hermInner ((Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₁) b₂ = star (star v₁ ⬝ᵥ ωH) := by
      rw [← star_hermInner b₂, star_dotProduct_outerVec_left]
    have h3 : hermInner ((Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₁)
          ((Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₂) =
        ∑ m : Fin M, star (star (u₂ m) ⬝ᵥ ωH) * (star (v₂ m) ⬝ᵥ ωH) := by
      rw [hermInner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_dotProduct_outerVec_left, star_dotProduct_outerVec_left, hermInner_single_one,
        hermInner_single_one]
    rw [h1, h2, h3]; ring
  simp_rw [hrew]
  rw [risBsNlosMeasure_def, integral_norm_sq_bilinear_properComplexGaussian]
  have hnorm1 : (∑ p : Fin M × Fin N, ‖u₁ p‖ ^ 2) = vecNormSq b₁ * vecNormSq w₂ :=
    sum_norm_sq_outerVec b₁ w₂
  have hnorm2 : (∑ p : Fin M × Fin N, ‖v₁ p‖ ^ 2) = vecNormSq b₂ * vecNormSq w₁ :=
    sum_norm_sq_outerVec b₂ w₁
  have hvu (m : Fin M) : star (v₂ m) ⬝ᵥ u₂ m = hermInner w₁ w₂ := by
    rw [star_dotProduct_outerVec_outerVec, hermInner_single_one, Pi.single_eq_same, one_mul]
  have hsum1 : ∑ m : Fin M, star (v₂ m) ⬝ᵥ u₂ m = (M : ℂ) * hermInner w₁ w₂ := by
    simp_rw [hvu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 (m₁ m₂ : Fin M) :
      (star (u₂ m₁) ⬝ᵥ v₂ m₁ * star (v₂ m₂) ⬝ᵥ u₂ m₂ +
        star (u₂ m₁) ⬝ᵥ u₂ m₂ * star (v₂ m₂) ⬝ᵥ v₂ m₁).re =
      ‖hermInner w₁ w₂‖ ^ 2 + if m₁ = m₂ then vecNormSq w₁ * vecNormSq w₂ else 0 := by
    rw [star_dotProduct_outerVec_outerVec, star_dotProduct_outerVec_outerVec,
      star_dotProduct_outerVec_outerVec, star_dotProduct_outerVec_outerVec,
      hermInner_single_one, hermInner_single_one, hermInner_single_one, hermInner_single_one,
      Pi.single_eq_same, one_mul, Pi.single_eq_same, one_mul, ← star_hermInner w₁ w₂,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      hermInner_self_eq_vecNormSq, hermInner_self_eq_vecNormSq]
    by_cases hm : m₁ = m₂
    · subst hm
      rw [Pi.single_eq_same, one_mul, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re]
      simp only [↓reduceIte]
    · rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul, add_zero, Complex.ofReal_re]
      simp only [hm, ↓reduceIte, add_zero]
  simp_rw [hnorm1, hnorm2, hsum1, hsum2]
  have hreM : (star (hermInner b₁ b₂) * ((M : ℂ) * hermInner w₁ w₂)).re =
      (M : ℝ) * (star (hermInner b₁ b₂) * hermInner w₁ w₂).re := by
    rw [← mul_assoc, mul_comm (star _), mul_assoc, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul]
  rw [hreM]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Conditional RIS-to-BS NLoS fourth moment: for fixed $\mathbf{b} \in \mathbb{C}^M$ and
$\mathbf{w} \in \mathbb{C}^N$,
$\mathbb{E}_{\tilde{\mathbf{H}}_2}[\lVert \mathbf{b} + \tilde{\mathbf{H}}_2 \mathbf{w}
\rVert^4] = \lVert \mathbf{b} \rVert^4 + 2(M + 1)\lVert \mathbf{b} \rVert^2
\lVert \mathbf{w} \rVert^2 + M(M + 1)\lVert \mathbf{w} \rVert^4$. -/
theorem integral_risBs_norm_pow_four (b : Fin M → ℂ) (w : Fin N → ℂ) :
    ∫ ωH : Fin M × Fin N → ℂ,
        vecNormSq (b + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w) ^ 2 ∂(risBsNlosMeasure M N) =
      vecNormSq b ^ 2 + 2 * ((M : ℝ) + 1) * vecNormSq b * vecNormSq w +
        (M : ℝ) * ((M : ℝ) + 1) * vecNormSq w ^ 2 := by
  have hnorm (x : Fin M → ℂ) : vecNormSq x ^ 2 = ‖hermInner x x‖ ^ 2 := by
    rw [hermInner_self_eq_vecNormSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_risBs_inner_norm_sq, hermInner_self_eq_vecNormSq, hermInner_self_eq_vecNormSq,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    star_ofReal_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Conditional RIS-to-BS NLoS second moment: for fixed $\mathbf{b} \in \mathbb{C}^M$ and
$\mathbf{w} \in \mathbb{C}^N$,
$\mathbb{E}_{\tilde{\mathbf{H}}_2}[\lVert \mathbf{b} + \tilde{\mathbf{H}}_2 \mathbf{w}
\rVert^2] = \lVert \mathbf{b} \rVert^2 + M \lVert \mathbf{w} \rVert^2$. -/
theorem integral_risBs_norm_sq (b : Fin M → ℂ) (w : Fin N → ℂ) :
    ∫ ωH : Fin M × Fin N → ℂ,
        vecNormSq (b + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w) ∂(risBsNlosMeasure M N) =
      vecNormSq b + (M : ℝ) * vecNormSq w := by
  rw [risBsNlosMeasure_def]
  have hterm (m : Fin M) : HasAllLp (fun ωH : Fin M × Fin N → ℂ ↦
      ‖(b + (Matrix.of fun m' n' ↦ ωH (m', n')) *ᵥ w) m‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1) := by
    have hcoord (ωH : Fin M × Fin N → ℂ) :
        (b + (Matrix.of fun m' n' ↦ ωH (m', n')) *ᵥ w) m =
          b m + star (outerVec (Pi.single m 1) w) ⬝ᵥ ωH := by
      rw [Pi.add_apply, star_dotProduct_outerVec_left, hermInner_single_one]
    simp_rw [hcoord]
    exact (((hasAllLp_const (b m)).add
      (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).norm).pow 2
  simp_rw [vecNormSq_apply]
  rw [integral_finsetSum _ fun m _ ↦ (hterm m).integrable]
  have hm (m : Fin M) : ∫ ωH : Fin M × Fin N → ℂ,
      ‖(b + (Matrix.of fun m' n' ↦ ωH (m', n')) *ᵥ w) m‖ ^ 2
      ∂(properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1) =
      ‖b m‖ ^ 2 + vecNormSq w := by
    have hrew (ωH : Fin M × Fin N → ℂ) :
        (b + (Matrix.of fun m' n' ↦ ωH (m', n')) *ᵥ w) m =
          b m + star (outerVec (Pi.single m 1) w) ⬝ᵥ ωH := by
      rw [Pi.add_apply, star_dotProduct_outerVec_left, hermInner_single_one]
    simp_rw [hrew]
    rw [integral_norm_sq_shifted_star_dotProduct_properComplexGaussian,
      sum_norm_sq_outerVec, vecNormSq_single_one, one_mul]
  simp_rw [hm, Finset.sum_add_distrib, ← vecNormSq_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end ConditionalRisBsMoments

/-! ### 2. Unconditional Cascaded Rician Channel Moments -/

section CascadedRicianMoments

variable {M N K : ℕ}

/-- **Appendix A, Eq. (17) (Cascaded Channel Second Moment)**
(lines 393–408):
$\mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\} =
c_k (M\delta\varepsilon_k |f_k(\mathbf{\Phi})|^2 + (\delta + \varepsilon_k + 1) M N)$. -/
theorem integral_cascaded_norm_sq {β δ : ℝ} {α ε : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k : Fin K}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hεk : 0 ≤ ε k)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ ω₁ k)
        ∂(cascadedNlosMeasure M N K) =
      cascadedScale β (α k) δ (ε k) *
        ((M : ℝ) * δ * ε k * ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 +
          (δ + ε k + 1) * (M : ℝ) * (N : ℝ)) := by
  have hck : 0 ≤ cascadedScale β (α k) δ (ε k) := cascadedScale_nonneg hβ hαk hδ hεk
  have hint := (hasAllLp_vecNormSq
    (hasAllLp_sampleCascadedVec_coord β δ α ε (rankOneLosMatrix aM aNt) hbar Φ k)).integrable
  rw [cascadedNlosMeasure_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  let a : Fin N → ℂ := Φᴴ *ᵥ aNt
  have ha : (∑ n : Fin N, ‖a n‖ ^ 2) = (N : ℝ) := by
    rw [← vecNormSq_apply]; dsimp only [a]
    rw [vecNormSq_conjTranspose_unitary_mulVec hΦ₂, haNt]
  have hinner (ωh : Fin K × Fin N → ℂ) :
      ∫ ωH : Fin M × Fin N → ℂ,
          vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k)
          ∂(risBsNlosMeasure M N) =
        cascadedScale β (α k) δ (ε k) *
          ((M : ℝ) * δ * ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ +
              hermInner a (fun n ↦ ωh (k, n))‖ ^ 2 +
            (M : ℝ) * vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n))) := by
    let hk : Fin N → ℂ := (Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n)
    let w : Fin N → ℂ := Φ *ᵥ hk
    let b : Fin M → ℂ := (Real.sqrt δ : ℂ) • (rankOneLosMatrix aM aNt *ᵥ w)
    have hrew (ωH : Fin M × Fin N → ℂ) :
        vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k) =
          cascadedScale β (α k) δ (ε k) *
            vecNormSq (b + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w) := by
      rw [sampleCascadedVec_def, cascadedChannelVec_eq_sqrt_cascadedScale_smul hβ hαk hδ hεk,
        vecNormSq_real_smul, Real.sq_sqrt hck, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp_rw [hrew]; rw [integral_const_mul, integral_risBs_norm_sq]
    have hb : vecNormSq b = (M : ℝ) * δ *
        ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ +
          hermInner a (fun n ↦ ωh (k, n))‖ ^ 2 := by
      dsimp only [b, w, hk, a]
      rw [vecNormSq_real_smul, Real.sq_sqrt hδ, vecNormSq_rankOneLosMatrix_mulVec, haM,
        hermInner_mulVec_right, hermInner_add_right, hermInner_smul_right,
        ← losBeamGain_eq_hermInner_conjTranspose]
      ring
    rw [hb, vecNormSq_unitary_mulVec hΦ₁ hk]
  simp_rw [hinner]; rw [integral_const_mul, userRisNlosMeasure_def]
  have ha_lp : HasAllLp (fun z : Fin N → ℂ ↦ hermInner a z)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by
    simp_rw [hermInner_def]; exact hasAllLp_star_dotProduct_properComplexGaussian 0 a 1
  have h1 := (((hasAllLp_const ((Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ)).add
    ha_lp).norm).pow 2
  have h2 : HasAllLp (fun z : Fin N → ℂ ↦ vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
    hasAllLp_vecNormSq fun n ↦ (hasAllLp_const _).add
      (hasAllLp_coord_properComplexGaussian (0 : Fin N → ℂ) 1 n)
  have hf := (((hasAllLp_const ((M : ℝ) * δ)).mul h1).add
    ((hasAllLp_const (M : ℝ)).mul h2)).integrable.aestronglyMeasurable
  rw [integral_slice_properComplexGaussian k
      (f := fun z : Fin N → ℂ ↦
        (M : ℝ) * δ * ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ + hermInner a z‖ ^ 2 +
          (M : ℝ) * vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z)) hf,
    integral_add ((hasAllLp_const _).mul h1).integrable ((hasAllLp_const _).mul h2).integrable,
    integral_const_mul, integral_const_mul]
  simp_rw [hermInner_def, vecNormSq_apply]
  have h2eq : (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖((Real.sqrt (ε k) : ℂ) • hbar k + z) n‖ ^ 2) =
      fun z ↦ ∑ n : Fin N, ‖((Real.sqrt (ε k) : ℂ) • hbar k + ((1 : ℝ) : ℂ) • z) n‖ ^ 2 := by
    ext z; simp [Complex.ofReal_one]
  rw [integral_norm_sq_shifted_star_dotProduct_properComplexGaussian, h2eq,
    integral_sum_norm_sq_add_real_smul_properComplexGaussian, ha, ← vecNormSq_apply,
    vecNormSq_real_smul, Real.sq_sqrt hεk, hhbark, Fintype.card_fin, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hεk]
  ring

/-- **Appendix A, Eqs. (18) and (22) (Cascaded Channel Fourth Moment)** (lines 415–440). -/
theorem integral_cascaded_norm_pow_four {β δ : ℝ} {α ε : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k : Fin K}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hεk : 0 ≤ ε k)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ ω₁ k) ^ 2
        ∂(cascadedNlosMeasure M N K) =
      (M : ℝ) ^ 2 * cascadedScale β (α k) δ (ε k) ^ 2 * δ ^ 2 * ε k ^ 2 *
          ‖losBeamGain aNt (hbar k) Φ‖ ^ 4 +
        2 * cascadedScale β (α k) δ (ε k) ^ 2 * (M : ℝ) * δ * ε k *
          ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 *
          (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * ε k + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * ε k + (N : ℝ) + 2) +
        cascadedScale β (α k) δ (ε k) ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + ε k ^ 2 + 2 * δ * ε k + 2 * δ + 2 * ε k + 1) +
        cascadedScale β (α k) δ (ε k) ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 *
          (ε k ^ 2 + 2 * δ * ε k + 2 * δ + 2 * ε k + 1) +
        cascadedScale β (α k) δ (ε k) ^ 2 * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
          (2 * δ + 2 * ε k + 1) := by
  have hck : 0 ≤ cascadedScale β (α k) δ (ε k) := cascadedScale_nonneg hβ hαk hδ hεk
  have hint := ((hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε
    (rankOneLosMatrix aM aNt) hbar Φ k)).pow 2).integrable
  rw [cascadedNlosMeasure_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  let a : Fin N → ℂ := Φᴴ *ᵥ aNt
  have ha : (∑ n : Fin N, ‖a n‖ ^ 2) = (N : ℝ) := by
    rw [← vecNormSq_apply]; dsimp only [a]
    rw [vecNormSq_conjTranspose_unitary_mulVec hΦ₂, haNt]
  have hfk : hermInner a (hbar k) = losBeamGain aNt (hbar k) Φ :=
    (losBeamGain_eq_hermInner_conjTranspose aNt (hbar k) Φ).symm
  have hinner (ωh : Fin K × Fin N → ℂ) :
      ∫ ωH : Fin M × Fin N → ℂ,
          vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k) ^ 2
          ∂(risBsNlosMeasure M N) =
        cascadedScale β (α k) δ (ε k) ^ 2 *
          (((M : ℝ) ^ 2 * δ ^ 2 *
              ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ +
                hermInner a (fun n ↦ ωh (k, n))‖ ^ 4 +
            2 * (M : ℝ) * ((M : ℝ) + 1) * δ *
              (‖hermInner a ((Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n))‖ ^ 2 *
                vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n)))) +
            (M : ℝ) * ((M : ℝ) + 1) *
              vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n)) ^ 2) := by
    let hk : Fin N → ℂ := (Real.sqrt (ε k) : ℂ) • hbar k + fun n ↦ ωh (k, n)
    let w : Fin N → ℂ := Φ *ᵥ hk
    let b : Fin M → ℂ := (Real.sqrt δ : ℂ) • (rankOneLosMatrix aM aNt *ᵥ w)
    have hrew (ωH : Fin M × Fin N → ℂ) :
        vecNormSq (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k) ^ 2 =
          cascadedScale β (α k) δ (ε k) ^ 2 *
            vecNormSq (b + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w) ^ 2 := by
      rw [sampleCascadedVec_def, cascadedChannelVec_eq_sqrt_cascadedScale_smul hβ hαk hδ hεk,
        vecNormSq_real_smul, Real.sq_sqrt hck, Matrix.add_mulVec, Matrix.smul_mulVec, mul_pow]
    simp_rw [hrew]; rw [integral_const_mul, integral_risBs_norm_pow_four]
    have hb : vecNormSq b = (M : ℝ) * δ * ‖hermInner a hk‖ ^ 2 := by
      dsimp only [b, w, a]
      rw [vecNormSq_real_smul, Real.sq_sqrt hδ, vecNormSq_rankOneLosMatrix_mulVec, haM,
        hermInner_mulVec_right]
      ring
    have hah : hermInner a hk =
        (Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ + hermInner a (fun n ↦ ωh (k, n)) := by
      dsimp only [hk]; rw [hermInner_add_right, hermInner_smul_right, hfk]
    rw [hb, vecNormSq_unitary_mulVec hΦ₁ hk]
    have hpow4 : ((M : ℝ) * δ * ‖hermInner a hk‖ ^ 2) ^ 2 =
        (M : ℝ) ^ 2 * δ ^ 2 *
          ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ +
            hermInner a (fun n ↦ ωh (k, n))‖ ^ 4 := by rw [hah]; ring
    rw [hpow4]; dsimp only [hk]; ring
  simp_rw [hinner]; rw [integral_const_mul, userRisNlosMeasure_def]
  have ha_lp : HasAllLp (fun z : Fin N → ℂ ↦ hermInner a z)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by
    simp_rw [hermInner_def]; exact hasAllLp_star_dotProduct_properComplexGaussian 0 a 1
  have hT1 := (((hasAllLp_const ((Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ)).add
    ha_lp).norm).pow 4
  have hvec : HasAllLp (fun z : Fin N → ℂ ↦ vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
    hasAllLp_vecNormSq fun n ↦ (hasAllLp_const _).add
      (hasAllLp_coord_properComplexGaussian (0 : Fin N → ℂ) 1 n)
  have hT2 : HasAllLp (fun z : Fin N → ℂ ↦
      ‖hermInner a ((Real.sqrt (ε k) : ℂ) • hbar k + z)‖ ^ 2 *
        vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
    (((hasAllLp_hermInner (fun n ↦ hasAllLp_const (a n)) fun n ↦ (hasAllLp_const _).add
      (hasAllLp_coord_properComplexGaussian (0 : Fin N → ℂ) 1 n)).norm).pow 2).mul hvec
  have hT3 := hvec.pow 2
  have hf := ((((hasAllLp_const ((M : ℝ) ^ 2 * δ ^ 2)).mul hT1).add
    ((hasAllLp_const (2 * (M : ℝ) * ((M : ℝ) + 1) * δ)).mul hT2)).add
    ((hasAllLp_const ((M : ℝ) * ((M : ℝ) + 1))).mul hT3)).integrable.aestronglyMeasurable
  rw [integral_slice_properComplexGaussian k
      (f := fun z : Fin N → ℂ ↦
        ((M : ℝ) ^ 2 * δ ^ 2 *
            ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ + hermInner a z‖ ^ 4 +
          2 * (M : ℝ) * ((M : ℝ) + 1) * δ *
            (‖hermInner a ((Real.sqrt (ε k) : ℂ) • hbar k + z)‖ ^ 2 *
              vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z))) +
          (M : ℝ) * ((M : ℝ) + 1) * vecNormSq ((Real.sqrt (ε k) : ℂ) • hbar k + z) ^ 2) hf,
    integral_add (((hasAllLp_const _).mul hT1).add ((hasAllLp_const _).mul hT2)).integrable
      ((hasAllLp_const _).mul hT3).integrable,
    integral_add ((hasAllLp_const _).mul hT1).integrable ((hasAllLp_const _).mul hT2).integrable,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [hermInner_def, vecNormSq_apply]
  have h3eq :
      (fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖((Real.sqrt (ε k) : ℂ) • hbar k + z) n‖ ^ 2) ^ 2) =
      fun z ↦ (∑ n : Fin N, ‖((Real.sqrt (ε k) : ℂ) • hbar k + ((1 : ℝ) : ℂ) • z) n‖ ^ 2) ^ 2 := by
    ext z; simp [Complex.ofReal_one]
  rw [integral_norm_pow_four_shifted_star_dotProduct_properComplexGaussian,
    integral_norm_sq_shifted_star_dotProduct_mul_sum_properComplexGaussian, h3eq,
    integral_sum_norm_sq_add_real_smul_sq_properComplexGaussian]
  have hsb : star a ⬝ᵥ ((Real.sqrt (ε k) : ℂ) • hbar k) =
      (Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ := by
    rw [← hermInner_def, hermInner_smul_right, hfk]
  have hbnorm : (∑ i : Fin N, ‖((Real.sqrt (ε k) : ℂ) • hbar k) i‖ ^ 2) = (N : ℝ) * ε k := by
    rw [← vecNormSq_apply, vecNormSq_real_smul, Real.sq_sqrt hεk, hhbark]; ring
  rw [hsb, hbnorm, ha, Fintype.card_fin]
  have hnorm_sc : ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ‖ ^ 2 =
      ε k * ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hεk]
  have hnorm4_sc : ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ‖ ^ 4 =
      ε k ^ 2 * ‖losBeamGain aNt (hbar k) Φ‖ ^ 4 := by
    calc ‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ‖ ^ 4
        = (‖(Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ‖ ^ 2) ^ 2 := by ring
      _ = (ε k * ‖losBeamGain aNt (hbar k) Φ‖ ^ 2) ^ 2 := by rw [hnorm_sc]
      _ = ε k ^ 2 * ‖losBeamGain aNt (hbar k) Φ‖ ^ 4 := by ring
  rw [hnorm4_sc, hnorm_sc]; ring

private lemma hermInner_userSliceVec (u c : Fin N → ℂ) (k : Fin K) (ωh : Fin K × Fin N → ℂ) :
    hermInner u (c + fun n ↦ ωh (k, n)) = hermInner u c + star (embedSlice k u) ⬝ᵥ ωh := by
  rw [hermInner_add_right, star_dotProduct_embedSlice_left]

private lemma integral_userRis_norm_sq_inner_mul {k i : Fin K} (hik : i ≠ k)
    (u₁ u₂ c₁ c₂ : Fin N → ℂ) :
    ∫ ωh : Fin K × Fin N → ℂ,
        ‖hermInner u₁ (c₁ + fun n ↦ ωh (k, n))‖ ^ 2 *
          ‖hermInner u₂ (c₂ + fun n ↦ ωh (i, n))‖ ^ 2 ∂(userRisNlosMeasure K N) =
      (‖hermInner u₁ c₁‖ ^ 2 + vecNormSq u₁) * (‖hermInner u₂ c₂‖ ^ 2 + vecNormSq u₂) := by
  simp_rw [hermInner_userSliceVec]
  rw [userRisNlosMeasure_def, integral_norm_sq_add_star_dotProduct_mul_of_ortho _ _
      (embedSlice k u₁) (embedSlice i u₂)
      (by rw [star_dotProduct_embedSlice_embedSlice, ite_eq_right hik]),
    sum_norm_sq_embedSlice, sum_norm_sq_embedSlice]

private lemma integral_userRis_norm_sq_inner_mul_vecNormSq {k i : Fin K} (hik : i ≠ k)
    (u c₁ c₂ : Fin N → ℂ) :
    ∫ ωh : Fin K × Fin N → ℂ,
        ‖hermInner u (c₁ + fun n ↦ ωh (k, n))‖ ^ 2 *
          vecNormSq (c₂ + fun n ↦ ωh (i, n)) ∂(userRisNlosMeasure K N) =
      (‖hermInner u c₁‖ ^ 2 + vecNormSq u) * (vecNormSq c₂ + (N : ℝ)) := by
  rw [userRisNlosMeasure_def]
  have hrew (ωh : Fin K × Fin N → ℂ) :
      ‖hermInner u (c₁ + fun n ↦ ωh (k, n))‖ ^ 2 * vecNormSq (c₂ + fun n ↦ ωh (i, n)) =
        ∑ n : Fin N, ‖hermInner u (c₁ + fun n' ↦ ωh (k, n'))‖ ^ 2 *
          ‖hermInner (Pi.single n 1) (c₂ + fun n' ↦ ωh (i, n'))‖ ^ 2 := by
    rw [vecNormSq_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hermInner_single_one]
  have hterm (n : Fin N) : HasAllLp (fun ωh : Fin K × Fin N → ℂ ↦
      ‖hermInner u (c₁ + fun n' ↦ ωh (k, n'))‖ ^ 2 *
        ‖hermInner (Pi.single n 1) (c₂ + fun n' ↦ ωh (i, n'))‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) := by
    simp_rw [hermInner_userSliceVec]
    exact ((((hasAllLp_const _).add
      (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).norm).pow 2).mul
      ((((hasAllLp_const _).add
        (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).norm).pow 2)
  simp_rw [hrew, integral_finsetSum _ fun n _ ↦ (hterm n).integrable, ← userRisNlosMeasure_def,
    integral_userRis_norm_sq_inner_mul hik, hermInner_single_one, vecNormSq_single_one,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← vecNormSq_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma integral_userRis_vecNormSq_mul_vecNormSq {k i : Fin K} (hik : i ≠ k)
    (c₁ c₂ : Fin N → ℂ) :
    ∫ ωh : Fin K × Fin N → ℂ,
        vecNormSq (c₁ + fun n ↦ ωh (k, n)) * vecNormSq (c₂ + fun n ↦ ωh (i, n))
        ∂(userRisNlosMeasure K N) =
      (vecNormSq c₁ + (N : ℝ)) * (vecNormSq c₂ + (N : ℝ)) := by
  rw [userRisNlosMeasure_def]
  have hrew (ωh : Fin K × Fin N → ℂ) :
      vecNormSq (c₁ + fun n ↦ ωh (k, n)) * vecNormSq (c₂ + fun n ↦ ωh (i, n)) =
        ∑ n : Fin N, ‖hermInner (Pi.single n 1) (c₁ + fun n' ↦ ωh (k, n'))‖ ^ 2 *
          vecNormSq (c₂ + fun n' ↦ ωh (i, n')) := by
    rw [vecNormSq_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hermInner_single_one]
  have hterm (n : Fin N) : HasAllLp (fun ωh : Fin K × Fin N → ℂ ↦
      ‖hermInner (Pi.single n 1) (c₁ + fun n' ↦ ωh (k, n'))‖ ^ 2 *
        vecNormSq (c₂ + fun n' ↦ ωh (i, n')))
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) := by
    simp_rw [hermInner_userSliceVec]
    exact ((((hasAllLp_const _).add
      (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).norm).pow 2).mul
      (hasAllLp_vecNormSq fun n' ↦ (hasAllLp_const (c₂ n')).add
        (hasAllLp_coord_properComplexGaussian (0 : Fin K × Fin N → ℂ) 1 (i, n')))
  simp_rw [hrew, integral_finsetSum _ fun n _ ↦ (hterm n).integrable, ← userRisNlosMeasure_def,
    integral_userRis_norm_sq_inner_mul_vecNormSq hik, hermInner_single_one, vecNormSq_single_one,
    ← Finset.sum_mul, Finset.sum_add_distrib, ← vecNormSq_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma integral_userRis_inner_norm_sq {k i : Fin K} (hik : i ≠ k) (c₁ c₂ : Fin N → ℂ) :
    ∫ ωh : Fin K × Fin N → ℂ,
        ‖hermInner (c₁ + fun n ↦ ωh (k, n)) (c₂ + fun n ↦ ωh (i, n))‖ ^ 2
        ∂(userRisNlosMeasure K N) =
      ‖hermInner c₁ c₂‖ ^ 2 + vecNormSq c₁ + vecNormSq c₂ + (N : ℝ) := by
  have h := integral_direct_interference (M := N) (γ := fun _ : Fin K ↦ 1) hik
    zero_le_one zero_le_one c₁ c₂
  have hsd (j : Fin K) (ωh : Fin K × Fin N → ℂ) :
      sampleDirectVec (fun _ : Fin K ↦ (1 : ℝ)) ωh j = fun n ↦ ωh (j, n) := by
    ext n; simp [sampleDirectVec_def]
  simp only [hsd, one_mul, directNlosMeasure_def] at h
  rw [userRisNlosMeasure_def, h]
  ring

private lemma integral_re_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) :
    (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

private lemma integral_userRis_cross_re {k i : Fin K} (hik : i ≠ k) (u c₁ c₂ : Fin N → ℂ) :
    ∫ ωh : Fin K × Fin N → ℂ,
        (star (hermInner u (c₁ + fun n ↦ ωh (k, n))) *
          hermInner u (c₂ + fun n ↦ ωh (i, n)) *
          hermInner (c₂ + fun n ↦ ωh (i, n)) (c₁ + fun n ↦ ωh (k, n))).re
        ∂(userRisNlosMeasure K N) =
      (star (hermInner u c₁) * hermInner u c₂ * hermInner c₂ c₁).re +
        ‖hermInner u c₁‖ ^ 2 + ‖hermInner u c₂‖ ^ 2 + vecNormSq u := by
  rw [userRisNlosMeasure_def]
  let term (n : Fin N) (ωh : Fin K × Fin N → ℂ) : ℂ :=
    (star (hermInner u c₁ + star (embedSlice k u) ⬝ᵥ ωh) *
        (c₁ n + star (embedSlice k (Pi.single n 1)) ⬝ᵥ ωh)) *
      (star (c₂ n + star (embedSlice i (Pi.single n 1)) ⬝ᵥ ωh) *
        (hermInner u c₂ + star (embedSlice i u) ⬝ᵥ ωh))
  have hrew (ωh : Fin K × Fin N → ℂ) :
      star (hermInner u (c₁ + fun n ↦ ωh (k, n))) *
          hermInner u (c₂ + fun n ↦ ωh (i, n)) *
          hermInner (c₂ + fun n ↦ ωh (i, n)) (c₁ + fun n ↦ ωh (k, n)) =
        ∑ n : Fin N, term n ωh := by
    rw [hermInner_userSliceVec u c₁, hermInner_userSliceVec u c₂,
      hermInner_apply (c₂ + _) (c₁ + _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : (c₁ + fun n' ↦ ωh (k, n')) n =
        c₁ n + star (embedSlice k (Pi.single n 1)) ⬝ᵥ ωh := by
      rw [Pi.add_apply, star_dotProduct_embedSlice_left, hermInner_single_one]
    have h2 : (c₂ + fun n' ↦ ωh (i, n')) n =
        c₂ n + star (embedSlice i (Pi.single n 1)) ⬝ᵥ ωh := by
      rw [Pi.add_apply, star_dotProduct_embedSlice_left, hermInner_single_one]
    dsimp only [term]; rw [h1, h2]; ring
  have hterm (n : Fin N) : HasAllLp (term n)
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) :=
    (((hasAllLp_const _).add (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).star.mul
      ((hasAllLp_const _).add (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1))).mul
      (((hasAllLp_const _).add (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)).star.mul
        ((hasAllLp_const _).add (hasAllLp_star_dotProduct_properComplexGaussian 0 _ 1)))
  simp_rw [hrew]
  rw [integral_re_eq (hasAllLp_finset_sum _ fun n _ ↦ hterm n).integrable,
    integral_finsetSum _ fun n _ ↦ (hterm n).integrable]
  have hval (n : Fin N) : ∫ ωh, term n ωh
      ∂(properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) =
      star (hermInner u c₁) * hermInner u c₂ * (star (c₂ n) * c₁ n) +
        star (hermInner u c₁) * (star (u n) * c₁ n) +
        hermInner u c₂ * (star (c₂ n) * u n) + star (u n) * u n := by
    dsimp only [term]
    rw [integral_shifted_star_dotProduct_four_of_ortho _ _ _ _
      (embedSlice k u) (embedSlice k (Pi.single n 1))
      (embedSlice i (Pi.single n 1)) (embedSlice i u)
      (by rw [star_dotProduct_embedSlice_embedSlice, ite_eq_right hik])
      (by rw [star_dotProduct_embedSlice_embedSlice, ite_eq_right (Ne.symm hik)])]
    simp only [star_dotProduct_embedSlice_embedSlice, ↓reduceIte, hermInner_single_one,
      ← star_hermInner (Pi.single n 1) u]
    ring
  simp_rw [hval, Finset.sum_add_distrib, ← Finset.mul_sum, ← hermInner_apply,
    hermInner_self_eq_vecNormSq]
  have hnorm1 : star (hermInner u c₁) * hermInner u c₁ = ((‖hermInner u c₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hnorm2 : hermInner u c₂ * hermInner c₂ u = ((‖hermInner u c₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_hermInner u c₂, mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hnorm1, hnorm2]
  simp only [Complex.add_re, Complex.ofReal_re]

/-- **Appendix A, Eq. (23) (Cascaded Channel Two-User Interference Moment)**: for $i \neq k$,
$\mathbb{E}\{|\mathbf{g}_k^H \mathbf{g}_i|^2\}$ equals the closed-form polynomial
in $M, N, c_k, c_i, \delta, \varepsilon_k, \varepsilon_i, f_k, f_i, \bar{\mathbf{h}}_k^H
\bar{\mathbf{h}}_i$. -/
theorem integral_cascaded_interference {β δ : ℝ} {α ε : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k i : Fin K} (hik : i ≠ k)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hαi : 0 ≤ α i)
    (hεk : 0 ≤ ε k) (hεi : 0 ≤ ε i)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hhbari : vecNormSq (hbar i) = (N : ℝ))
    (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ),
        ‖hermInner (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ ω₁ k)
          (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ ω₁ i)‖ ^ 2
        ∂(cascadedNlosMeasure M N K) =
      cascadedScale β (α k) δ (ε k) * cascadedScale β (α i) δ (ε i) *
        ((M : ℝ) ^ 2 * δ ^ 2 * ε k * ε i *
            ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 * ‖losBeamGain aNt (hbar i) Φ‖ ^ 2 +
          (M : ℝ) * δ * ε k * ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 *
            (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * ε i + (N : ℝ) + 2 * (M : ℝ)) +
          (M : ℝ) * δ * ε i * ‖losBeamGain aNt (hbar i) Φ‖ ^ 2 *
            (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * ε k + (N : ℝ) + 2 * (M : ℝ)) +
          (M : ℝ) * (N : ℝ) ^ 2 *
            ((M : ℝ) * δ ^ 2 + δ * (ε i + ε k + 2) + (ε k + 1) * (ε i + 1)) +
          (M : ℝ) ^ 2 * (N : ℝ) * (2 * δ + ε i + ε k + 1) +
          (M : ℝ) ^ 2 * ε k * ε i * ‖hermInner (hbar k) (hbar i)‖ ^ 2 +
          2 * (M : ℝ) ^ 2 * δ * ε k * ε i *
            (star (losBeamGain aNt (hbar k) Φ) * losBeamGain aNt (hbar i) Φ *
              star (hermInner (hbar k) (hbar i))).re) := by
  have hck := cascadedScale_nonneg hβ hαk hδ hεk
  have hci := cascadedScale_nonneg hβ hαi hδ hεi
  have hint := (((hasAllLp_hermInner
    (hasAllLp_sampleCascadedVec_coord β δ α ε (rankOneLosMatrix aM aNt) hbar Φ k)
    (hasAllLp_sampleCascadedVec_coord β δ α ε (rankOneLosMatrix aM aNt) hbar Φ i)).norm).pow
    2).integrable
  rw [cascadedNlosMeasure_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  let a : Fin N → ℂ := Φᴴ *ᵥ aNt
  let c₁ : Fin N → ℂ := (Real.sqrt (ε k) : ℂ) • hbar k
  let c₂ : Fin N → ℂ := (Real.sqrt (ε i) : ℂ) • hbar i
  have ha : vecNormSq a = (N : ℝ) := by
    dsimp only [a]; rw [vecNormSq_conjTranspose_unitary_mulVec hΦ₂, haNt]
  have hc₁ : vecNormSq c₁ = (N : ℝ) * ε k := by
    dsimp only [c₁]; rw [vecNormSq_real_smul, Real.sq_sqrt hεk, hhbark]; ring
  have hc₂ : vecNormSq c₂ = (N : ℝ) * ε i := by
    dsimp only [c₂]; rw [vecNormSq_real_smul, Real.sq_sqrt hεi, hhbari]; ring
  have hac₁ : hermInner a c₁ = (Real.sqrt (ε k) : ℂ) * losBeamGain aNt (hbar k) Φ := by
    dsimp only [a, c₁]; rw [hermInner_smul_right, ← losBeamGain_eq_hermInner_conjTranspose]
  have hac₂ : hermInner a c₂ = (Real.sqrt (ε i) : ℂ) * losBeamGain aNt (hbar i) Φ := by
    dsimp only [a, c₂]; rw [hermInner_smul_right, ← losBeamGain_eq_hermInner_conjTranspose]
  have hnac₁ : ‖hermInner a c₁‖ ^ 2 = ε k * ‖losBeamGain aNt (hbar k) Φ‖ ^ 2 := by
    rw [hac₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hεk]
  have hnac₂ : ‖hermInner a c₂‖ ^ 2 = ε i * ‖losBeamGain aNt (hbar i) Φ‖ ^ 2 := by
    rw [hac₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hεi]
  have hnc₁c₂ : ‖hermInner c₁ c₂‖ ^ 2 = ε k * ε i * ‖hermInner (hbar k) (hbar i)‖ ^ 2 := by
    dsimp only [c₁, c₂]
    rw [hermInner_smul_left, hermInner_smul_right, star_ofReal_eq, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hεk,
      Real.sq_sqrt hεi]
    ring
  have hrec₁c₂ : (star (hermInner a c₁) * hermInner a c₂ * hermInner c₂ c₁).re =
      ε k * ε i * (star (losBeamGain aNt (hbar k) Φ) * losBeamGain aNt (hbar i) Φ *
        star (hermInner (hbar k) (hbar i))).re := by
    rw [hac₁, hac₂]
    have hc₂c₁ : hermInner c₂ c₁ =
        (Real.sqrt (ε i) : ℂ) * (Real.sqrt (ε k) : ℂ) * star (hermInner (hbar k) (hbar i)) := by
      dsimp only [c₁, c₂]
      rw [hermInner_smul_left, hermInner_smul_right, star_ofReal_eq, ← star_hermInner (hbar k)]
      ring
    rw [hc₂c₁, star_mul, star_ofReal_eq]
    have hpull : (star (losBeamGain aNt (hbar k) Φ) * (Real.sqrt (ε k) : ℂ) *
        ((Real.sqrt (ε i) : ℂ) * losBeamGain aNt (hbar i) Φ) *
        ((Real.sqrt (ε i) : ℂ) * (Real.sqrt (ε k) : ℂ) * star (hermInner (hbar k) (hbar i)))) =
        (((Real.sqrt (ε k) ^ 2 * Real.sqrt (ε i) ^ 2 : ℝ) : ℂ) *
          (star (losBeamGain aNt (hbar k) Φ) * losBeamGain aNt (hbar i) Φ *
            star (hermInner (hbar k) (hbar i)))) := by push_cast; ring
    rw [hpull, Real.sq_sqrt hεk, Real.sq_sqrt hεi, Complex.re_ofReal_mul]
  have hinner (ωh : Fin K × Fin N → ℂ) :
      ∫ ωH : Fin M × Fin N → ℂ,
          ‖hermInner (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k)
            (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) i)‖ ^ 2
          ∂(risBsNlosMeasure M N) =
        cascadedScale β (α k) δ (ε k) * cascadedScale β (α i) δ (ε i) *
          ((((((M : ℝ) ^ 2 * δ ^ 2 *
              (‖hermInner a (c₁ + fun n ↦ ωh (k, n))‖ ^ 2 *
                ‖hermInner a (c₂ + fun n ↦ ωh (i, n))‖ ^ 2) +
            2 * (M : ℝ) ^ 2 * δ *
              (star (hermInner a (c₁ + fun n ↦ ωh (k, n))) *
                hermInner a (c₂ + fun n ↦ ωh (i, n)) *
                hermInner (c₂ + fun n ↦ ωh (i, n)) (c₁ + fun n ↦ ωh (k, n))).re) +
            (M : ℝ) * δ *
              (‖hermInner a (c₁ + fun n ↦ ωh (k, n))‖ ^ 2 *
                vecNormSq (c₂ + fun n ↦ ωh (i, n)))) +
            (M : ℝ) * δ *
              (‖hermInner a (c₂ + fun n ↦ ωh (i, n))‖ ^ 2 *
                vecNormSq (c₁ + fun n ↦ ωh (k, n)))) +
            (M : ℝ) ^ 2 *
              ‖hermInner (c₁ + fun n ↦ ωh (k, n)) (c₂ + fun n ↦ ωh (i, n))‖ ^ 2) +
            (M : ℝ) *
              (vecNormSq (c₁ + fun n ↦ ωh (k, n)) * vecNormSq (c₂ + fun n ↦ ωh (i, n)))) := by
    let hk : Fin N → ℂ := c₁ + fun n ↦ ωh (k, n)
    let hi : Fin N → ℂ := c₂ + fun n ↦ ωh (i, n)
    let w₁ : Fin N → ℂ := Φ *ᵥ hk
    let w₂ : Fin N → ℂ := Φ *ᵥ hi
    let b₁ : Fin M → ℂ := (Real.sqrt δ : ℂ) • (rankOneLosMatrix aM aNt *ᵥ w₁)
    let b₂ : Fin M → ℂ := (Real.sqrt δ : ℂ) • (rankOneLosMatrix aM aNt *ᵥ w₂)
    have hrew (ωH : Fin M × Fin N → ℂ) :
        ‖hermInner (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) k)
          (sampleCascadedVec β δ α ε (rankOneLosMatrix aM aNt) hbar Φ (ωH, ωh) i)‖ ^ 2 =
        cascadedScale β (α k) δ (ε k) * cascadedScale β (α i) δ (ε i) *
          ‖hermInner (b₁ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₁)
            (b₂ + (Matrix.of fun m n ↦ ωH (m, n)) *ᵥ w₂)‖ ^ 2 := by
      rw [sampleCascadedVec_def, sampleCascadedVec_def,
        cascadedChannelVec_eq_sqrt_cascadedScale_smul hβ hαk hδ hεk,
        cascadedChannelVec_eq_sqrt_cascadedScale_smul hβ hαi hδ hεi,
        hermInner_smul_left, hermInner_smul_right, star_ofReal_eq, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt hck, Real.sq_sqrt hci, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec]
      ring
    simp_rw [hrew]; rw [integral_const_mul, integral_risBs_inner_norm_sq]
    have hb₁ : vecNormSq b₁ = (M : ℝ) * δ * ‖hermInner a hk‖ ^ 2 := by
      dsimp only [b₁, w₁, a]
      rw [vecNormSq_real_smul, Real.sq_sqrt hδ, vecNormSq_rankOneLosMatrix_mulVec, haM,
        hermInner_mulVec_right]
      ring
    have hb₂ : vecNormSq b₂ = (M : ℝ) * δ * ‖hermInner a hi‖ ^ 2 := by
      dsimp only [b₂, w₂, a]
      rw [vecNormSq_real_smul, Real.sq_sqrt hδ, vecNormSq_rankOneLosMatrix_mulVec, haM,
        hermInner_mulVec_right]
      ring
    have hb₁b₂ : hermInner b₁ b₂ =
        (((M : ℝ) * δ : ℝ) : ℂ) * (star (hermInner a hk) * hermInner a hi) := by
      dsimp only [b₁, b₂, w₁, w₂, a]
      rw [hermInner_smul_left, hermInner_smul_right, star_ofReal_eq,
        rankOneLosMatrix_mulVec, rankOneLosMatrix_mulVec,
        hermInner_smul_left, hermInner_smul_right, hermInner_self_eq_vecNormSq, haM,
        hermInner_mulVec_right, hermInner_mulVec_right]
      have hsq : (Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ) = (δ : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt hδ
      calc (Real.sqrt δ : ℂ) * ((Real.sqrt δ : ℂ) *
            (star (hermInner (Φᴴ *ᵥ aNt) hk) * (hermInner (Φᴴ *ᵥ aNt) hi * (M : ℂ))))
          = ((Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ)) * (M : ℂ) *
              (star (hermInner (Φᴴ *ᵥ aNt) hk) * hermInner (Φᴴ *ᵥ aNt) hi) := by ring
        _ = (((M : ℝ) * δ : ℝ) : ℂ) *
              (star (hermInner (Φᴴ *ᵥ aNt) hk) * hermInner (Φᴴ *ᵥ aNt) hi) := by
            rw [hsq]; push_cast; ring
    have hnb₁b₂ : ‖hermInner b₁ b₂‖ ^ 2 =
        (M : ℝ) ^ 2 * δ ^ 2 * (‖hermInner a hk‖ ^ 2 * ‖hermInner a hi‖ ^ 2) := by
      rw [hb₁b₂, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
      ring
    have hw₁w₂ : hermInner w₁ w₂ = hermInner hk hi := hermInner_unitary_mulVec hΦ₁ hk hi
    have hre_b₁b₂ : (star (hermInner b₁ b₂) * hermInner w₁ w₂).re =
        (M : ℝ) * δ * (star (hermInner a hk) * hermInner a hi * hermInner hi hk).re := by
      have hconj : (star (hermInner b₁ b₂) * hermInner w₁ w₂).re =
          (hermInner b₁ b₂ * star (hermInner w₁ w₂)).re := by
        rw [← Complex.conj_re (star (hermInner b₁ b₂) * hermInner w₁ w₂), map_mul,
          ← Complex.star_def, star_star, Complex.star_def]
      rw [hconj, hb₁b₂, hw₁w₂, star_hermInner hk hi, mul_assoc, Complex.re_ofReal_mul]
    rw [hnb₁b₂, hre_b₁b₂, hb₁, hb₂, hw₁w₂,
      vecNormSq_unitary_mulVec hΦ₁ hk, vecNormSq_unitary_mulVec hΦ₁ hi]
    dsimp only [hk, hi]; ring
  simp_rw [hinner]; rw [integral_const_mul]
  have hhk (n : Fin N) : HasAllLp (fun ωh : Fin K × Fin N → ℂ ↦ (c₁ + fun n' ↦ ωh (k, n')) n)
      (userRisNlosMeasure K N) := by
    rw [userRisNlosMeasure_def]
    exact (hasAllLp_const (c₁ n)).add (hasAllLp_coord_properComplexGaussian 0 1 (k, n))
  have hhi (n : Fin N) : HasAllLp (fun ωh : Fin K × Fin N → ℂ ↦ (c₂ + fun n' ↦ ωh (i, n')) n)
      (userRisNlosMeasure K N) := by
    rw [userRisNlosMeasure_def]
    exact (hasAllLp_const (c₂ n)).add (hasAllLp_coord_properComplexGaussian 0 1 (i, n))
  have hAk := hasAllLp_hermInner (fun n ↦ hasAllLp_const (a n)) hhk
  have hAi := hasAllLp_hermInner (fun n ↦ hasAllLp_const (a n)) hhi
  have hVk := hasAllLp_vecNormSq hhk
  have hVi := hasAllLp_vecNormSq hhi
  have hT1 := (hasAllLp_const ((M : ℝ) ^ 2 * δ ^ 2)).mul ((hAk.norm.pow 2).mul (hAi.norm.pow 2))
  have hT2 := (hasAllLp_const (2 * (M : ℝ) ^ 2 * δ)).mul
    ((hAk.star.mul hAi).mul (hasAllLp_hermInner hhi hhk)).re
  have hT3 := (hasAllLp_const ((M : ℝ) * δ)).mul ((hAk.norm.pow 2).mul hVi)
  have hT4 := (hasAllLp_const ((M : ℝ) * δ)).mul ((hAi.norm.pow 2).mul hVk)
  have hT5 := (hasAllLp_const ((M : ℝ) ^ 2)).mul ((hasAllLp_hermInner hhk hhi).norm.pow 2)
  have hT6 := (hasAllLp_const (M : ℝ)).mul (hVk.mul hVi)
  rw [integral_add ((((hT1.add hT2).add hT3).add hT4).add hT5).integrable hT6.integrable,
    integral_add (((hT1.add hT2).add hT3).add hT4).integrable hT5.integrable,
    integral_add ((hT1.add hT2).add hT3).integrable hT4.integrable,
    integral_add (hT1.add hT2).integrable hT3.integrable,
    integral_add hT1.integrable hT2.integrable,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_userRis_norm_sq_inner_mul hik,
    integral_userRis_cross_re hik,
    integral_userRis_norm_sq_inner_mul_vecNormSq hik,
    integral_userRis_norm_sq_inner_mul_vecNormSq (Ne.symm hik),
    integral_userRis_inner_norm_sq hik,
    integral_userRis_vecNormSq_mul_vecNormSq hik,
    hnac₁, hnac₂, ha, hc₁, hc₂, hnc₁c₂, hrec₁c₂]
  ring

end CascadedRicianMoments

end Papers.arxiv_2012_07030
