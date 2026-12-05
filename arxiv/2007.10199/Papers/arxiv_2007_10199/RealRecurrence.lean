module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_10199.RealPCanonicalForm
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

/-!
# Real Trigonometric Linear Recurrence Theory and Existence of Real $\mathcal{P}$-Canonical Forms

This module completes the real trigonometric linear recurrence theory of Section 4 of Mohammed
Mouçouf, *$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`), under
standard Lean axioms:

* Characterization of $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}$ as the
  real linear recurrence sequences annihilated by $X^m P(X)$ with $P \in \mathbb{R}[X]$ monic,
  squarefree, and having nonzero constant term
  (`mem_nonGeomSubspace_sup_realTrigSubspace_iff_exists_poly`).
* Characterization of $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}[\Gamma]$ as
  the real linear recurrence sequences annihilated by a monic polynomial in $\mathbb{R}[X]$
  (`mem_realRecSubspace_iff_exists_poly`).
* Direct-sum decomposition and explicit $\mathbb{R}$-basis `realRecBasis` indexed by
  $\mathbb{N} \oplus (\mathbb{S} \times \mathbb{N})$
  (`disjoint_nonGeomSubspace_realTrigGammaSubspace`,
  `isCompl_nonGeomSubspace_realTrigGammaSubspace`, `realRecBasis`).
* Existence, uniqueness, and combined Drazin-evaluation formulas for every real square matrix
  $A \in M_q(\mathbb{R})$ relative to $(\mathbb{S}, (\Gamma^i)_{i \ge 0})$ and
  $(\mathbb{S}, \mathcal{T})$ (`exists_real_gammaPow_repr`, `real_gammaPow_repr_unique`,
  `exists_real_gammaPow_repr_and_drazinPowerSeq_sub_deltaZero`, `exists_real_binomSeq_repr`,
  `exists_real_binomSeq_repr_and_drazinPowerSeq_sub_deltaZero`).
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Subspace definitions -/

section Subspaces

/-- The $\mathbb{R}$-subspace $\mathbb{R}_{\mathbb{S}}[\Gamma]$ spanned by all products
$\alpha \cdot \Gamma^i$ for $\alpha \in \mathbb{S}$ and $i \in \mathbb{N}$. -/
noncomputable def realTrigGammaSubspace : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ (Set.range fun p : RealTrigIdx × ℕ ↦ realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2)

theorem realTrigGammaSubspace_def :
    realTrigGammaSubspace =
      Submodule.span ℝ (Set.range fun p : RealTrigIdx × ℕ ↦ realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2) :=
  by rfl

/-- The $\mathbb{R}$-subspace
$\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}[\Gamma]$ of all real linear
recurrence sequences. -/
noncomputable def realRecSubspace : Submodule ℝ (ℕ → ℝ) :=
  nonGeomSubspace ℝ ⊔ realTrigGammaSubspace

theorem realRecSubspace_def :
    realRecSubspace = nonGeomSubspace ℝ ⊔ realTrigGammaSubspace := by rfl

end Subspaces

/-! ### Complex-to-real projection and real annihilator helpers -/

section RealComplexHelpers

private lemma aeval_shiftOp_map_ofReal (P : ℝ[X]) (u : ℕ → ℝ) (k : ℕ) :
    Polynomial.aeval (shiftOp ℂ) (P.map (algebraMap ℝ ℂ)) (fun m ↦ (u m : ℂ)) k =
      ((Polynomial.aeval (shiftOp ℝ) P u k : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' generalizing k with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Pi.add_apply, hp, hq,
      Complex.ofReal_add]
  | monomial d c =>
    rw [Polynomial.map_monomial, Complex.coe_algebraMap]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul,
      Complex.ofReal_mul]

private lemma re_mem_nonGeomSubspace {w : ℕ → ℂ} (hw : w ∈ nonGeomSubspace ℂ) :
    (fun k ↦ (w k).re) ∈ nonGeomSubspace ℝ := by
  obtain ⟨τ, hτ⟩ := mem_nonGeomSubspace_iff_eventually_zero.mp hw
  exact mem_nonGeomSubspace_iff_eventually_zero.mpr ⟨τ, fun k hk ↦ by simp [hτ k hk]⟩

private lemma re_mul_geomSeq_mem_realTrigSubspace (c : ℂ) (z : ℂˣ) :
    (fun k ↦ (c * geomSeq (z : ℂ) k).re) ∈ realTrigSubspace := by
  rw [realTrigSubspace_def]
  rcases complex_units_trichotomy z with ⟨a, ha⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · have heq : (fun k ↦ (c * geomSeq (z : ℂ) k).re) = c.re • realTrigSeq (Sum.inl a) := by
      ext k
      simp only [geomSeq_apply, ha, Pi.smul_apply, realTrigSeq_inl, smul_eq_mul,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · have heq : (fun k ↦ (c * geomSeq (z : ℂ) k).re) =
        c.re • realTrigSeq (Sum.inr (Sum.inl p)) + (-c.im) • realTrigSeq (Sum.inr (Sum.inr p)) := by
      ext k
      simp only [geomSeq_apply, hp, realPolarComplex_pow, Pi.add_apply, Pi.smul_apply,
        realTrigSeq_inr_inl, realTrigSeq_inr_inr, realCosGeomSeq_apply, realSinGeomSeq_apply,
        smul_eq_mul]
      simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl p), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr p), rfl⟩))
  · have heq : (fun k ↦ (c * geomSeq (z : ℂ) k).re) =
        c.re • realTrigSeq (Sum.inr (Sum.inl p)) + c.im • realTrigSeq (Sum.inr (Sum.inr p)) := by
      ext k
      simp only [geomSeq_apply, hp, star_realPolarComplex_pow, Pi.add_apply, Pi.smul_apply,
        realTrigSeq_inr_inl, realTrigSeq_inr_inr, realCosGeomSeq_apply, realSinGeomSeq_apply,
        smul_eq_mul]
      simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl p), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr p), rfl⟩))

private lemma re_mem_realTrigSubspace {w : ℕ → ℂ} (hw : w ∈ geomSubspace ℂ) :
    (fun k ↦ (w k).re) ∈ realTrigSubspace := by
  have hgen : ∀ c : ℂ, (fun k ↦ (c * w k).re) ∈ realTrigSubspace := by
    rw [geomSubspace_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ hmem c
      obtain ⟨z, hz, rfl⟩ := mem_nonzeroGeomSet_iff.mp hmem
      exact re_mul_geomSeq_mem_realTrigSubspace c (Units.mk0 z hz)
    · intro c
      have h0 : (fun k ↦ (c * (0 : ℕ → ℂ) k).re) = 0 := by ext k; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy c
      have heq : (fun k ↦ (c * (x + y) k).re) =
          (fun k ↦ (c * x k).re) + (fun k ↦ (c * y k).re) := by
        ext k; simp [mul_add]
      rw [heq]
      exact Submodule.add_mem _ (hx c) (hy c)
    · intro a x _ hx c
      have heq : (fun k ↦ (c * (a • x) k).re) = (fun k ↦ ((c * a) * x k).re) := by
        ext k; simp [mul_assoc]
      rw [heq]
      exact hx (c * a)
  simpa using hgen 1

private lemma mul_gammaPow_mem_realTrigGammaSubspace {f : ℕ → ℝ} (hf : f ∈ realTrigSubspace)
    (i : ℕ) : f * (gammaSeq ℝ) ^ i ∈ realTrigGammaSubspace := by
  rw [realTrigSubspace_def] at hf
  rw [realTrigGammaSubspace_def]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, rfl⟩
    exact Submodule.subset_span ⟨(α, i), rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

private lemma re_mem_realTrigGammaSubspace {w : ℕ → ℂ} (hw : w ∈ geomBinomSubspace ℂ) :
    (fun k ↦ (w k).re) ∈ realTrigGammaSubspace := by
  have hgen : ∀ c : ℂ, (fun k ↦ (c * w k).re) ∈ realTrigGammaSubspace := by
    rw [geomBinomSubspace_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨⟨i, z⟩, rfl⟩ c
      have heq : (fun k ↦ (c * geomBinomBasisFun ℂ (i, z) k).re) =
          (fun k ↦ (c * geomSeq (z : ℂ) k).re) * binomSeq ℝ i := by
        ext k
        simp only [geomBinomBasisFun_apply, binomSeq_apply, Pi.mul_apply, geomSeq_apply]
        rw [show c * ((Nat.choose k i : ℂ) * (z : ℂ) ^ k) =
            (c * (z : ℂ) ^ k) * ((Nat.choose k i : ℝ) : ℂ) by push_cast; ring]
        simp [Complex.mul_re]
      rw [heq, binomSeq_eq_sum_stirlingFirst_gammaSeq_pow ℝ i, Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _
        (mul_gammaPow_mem_realTrigGammaSubspace (re_mul_geomSeq_mem_realTrigSubspace c z) j)
    · intro c
      have h0 : (fun k ↦ (c * (0 : ℕ → ℂ) k).re) = 0 := by ext k; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy c
      have heq : (fun k ↦ (c * (x + y) k).re) =
          (fun k ↦ (c * x k).re) + (fun k ↦ (c * y k).re) := by
        ext k; simp [mul_add]
      rw [heq]
      exact Submodule.add_mem _ (hx c) (hy c)
    · intro a x _ hx c
      have heq : (fun k ↦ (c * (a • x) k).re) = (fun k ↦ ((c * a) * x k).re) := by
        ext k; simp [mul_assoc]
      rw [heq]
      exact hx (c * a)
  simpa using hgen 1

private noncomputable def realPolarQuad (p : UpperPolarParam) : ℝ[X] :=
  (X - C (p.1.1 * Real.cos p.1.2)) ^ 2 + C ((p.1.1 * Real.sin p.1.2) ^ 2)

private lemma realPolarQuad_map_complex (p : UpperPolarParam) :
    (realPolarQuad p).map (algebraMap ℝ ℂ) =
      (X - C (realPolarComplex p.1.1 p.1.2)) *
        (X - C (starRingEnd ℂ (realPolarComplex p.1.1 p.1.2))) := by
  have hlam : realPolarComplex p.1.1 p.1.2 =
      ((p.1.1 * Real.cos p.1.2 : ℝ) : ℂ) + ((p.1.1 * Real.sin p.1.2 : ℝ) : ℂ) * Complex.I := by
    rw [realPolarComplex_def]; push_cast; ring
  have hconj : starRingEnd ℂ (realPolarComplex p.1.1 p.1.2) =
      ((p.1.1 * Real.cos p.1.2 : ℝ) : ℂ) - ((p.1.1 * Real.sin p.1.2 : ℝ) : ℂ) * Complex.I := by
    rw [hlam, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, hlam, realPolarQuad]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  simp only [map_add, map_sub, map_mul]
  have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc
    (X - C ((p.1.1 * Real.cos p.1.2 : ℝ) : ℂ)) ^ 2 + C (((p.1.1 * Real.sin p.1.2) ^ 2 : ℝ) : ℂ)
      = (X - C ((p.1.1 * Real.cos p.1.2 : ℝ) : ℂ)) ^ 2 -
          (C ((p.1.1 * Real.sin p.1.2 : ℝ) : ℂ)) ^ 2 * (C Complex.I) ^ 2 := by
        rw [hI2]; push_cast; simp [map_pow]
    _ = _ := by ring

private lemma realPolarQuad_monic (p : UpperPolarParam) : (realPolarQuad p).Monic := by
  have hC : ((realPolarQuad p).map (algebraMap ℝ ℂ)).Monic := by
    rw [realPolarQuad_map_complex]
    exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  exact Polynomial.monic_map_iff.mp hC

private lemma realPolarQuad_coeff_zero_ne_zero (p : UpperPolarParam) :
    (realPolarQuad p).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, realPolarQuad]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub, neg_sq]
  have hval : (p.1.1 * Real.cos p.1.2) ^ 2 + (p.1.1 * Real.sin p.1.2) ^ 2 = p.1.1 ^ 2 := by
    calc (p.1.1 * Real.cos p.1.2) ^ 2 + (p.1.1 * Real.sin p.1.2) ^ 2
        = p.1.1 ^ 2 * (Real.cos p.1.2 ^ 2 + Real.sin p.1.2 ^ 2) := by ring
      _ = p.1.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hval]
  exact pow_ne_zero 2 p.2.1.ne'

private lemma aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow (z : ℂ) (i : ℕ) :
    Polynomial.aeval (shiftOp ℂ) ((X - C z) ^ (i + 1)) (geomSeq z * (gammaSeq ℂ) ^ i) = 0 := by
  rw [gammaSeq_pow_eq_sum_stirlingSecond_binomSeq ℂ i, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [mul_smul_comm, map_smul, mul_comm (geomSeq z), map_pow, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq z (Finset.mem_range.mp hj), smul_zero]

private lemma aeval_shiftOp_realTrig_mul_gammaPow (α : RealTrigIdx) (i : ℕ) :
    ∃ P : ℝ[X], P.Monic ∧
      Polynomial.aeval (shiftOp ℝ) P (realTrigSeq α * (gammaSeq ℝ) ^ i) = 0 := by
  rcases α with a | p | p
  · refine ⟨(X - C (a : ℝ)) ^ (i + 1), (Polynomial.monic_X_sub_C _).pow _, ?_⟩
    ext k
    apply Complex.ofReal_injective
    rw [← aeval_shiftOp_map_ofReal, Pi.zero_apply, Complex.ofReal_zero]
    have hmap : ((X - C (a : ℝ)) ^ (i + 1)).map (algebraMap ℝ ℂ) = (X - C (a : ℂ)) ^ (i + 1) := by
      simp
    have hseq : (fun m ↦ ((realTrigSeq (Sum.inl a) * (gammaSeq ℝ) ^ i) m : ℂ)) =
        geomSeq (a : ℂ) * (gammaSeq ℂ) ^ i := by
      ext m; simp [geomSeq_apply, gammaSeq_apply]
    rw [hmap, hseq, aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow]; rfl
  · refine ⟨(realPolarQuad p) ^ (i + 1), (realPolarQuad_monic p).pow _, ?_⟩
    ext k
    apply Complex.ofReal_injective
    rw [← aeval_shiftOp_map_ofReal, Pi.zero_apply, Complex.ofReal_zero]
    set lam := realPolarComplex p.1.1 p.1.2
    have hmap : ((realPolarQuad p) ^ (i + 1)).map (algebraMap ℝ ℂ) =
        (X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1) := by
      rw [Polynomial.map_pow, realPolarQuad_map_complex, mul_pow]
    have hseq : (fun m ↦ ((realTrigSeq (Sum.inr (Sum.inl p)) * (gammaSeq ℝ) ^ i) m : ℂ)) =
        (1 / 2 : ℂ) • (geomSeq lam * (gammaSeq ℂ) ^ i +
          geomSeq (starRingEnd ℂ lam) * (gammaSeq ℂ) ^ i) := by
      ext m
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.add_apply, realTrigSeq_inr_inl,
        gammaSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
        realCosGeomSeq_eq_half_add_conj, smul_eq_mul, lam]
      ring
    rw [hmap, hseq, map_smul, map_add]
    have h1 : Polynomial.aeval (shiftOp ℂ)
        ((X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1))
        (geomSeq lam * (gammaSeq ℂ) ^ i) = 0 := by
      rw [mul_comm ((X - C lam) ^ (i + 1)), map_mul (Polynomial.aeval (shiftOp ℂ)),
        mul_apply_eq_comp, aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow, map_zero]
    have h2 : Polynomial.aeval (shiftOp ℂ)
        ((X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1))
        (geomSeq (starRingEnd ℂ lam) * (gammaSeq ℂ) ^ i) = 0 := by
      rw [map_mul (Polynomial.aeval (shiftOp ℂ)), mul_apply_eq_comp,
        aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow, map_zero]
    rw [h1, h2, add_zero, smul_zero]; rfl
  · refine ⟨(realPolarQuad p) ^ (i + 1), (realPolarQuad_monic p).pow _, ?_⟩
    ext k
    apply Complex.ofReal_injective
    rw [← aeval_shiftOp_map_ofReal, Pi.zero_apply, Complex.ofReal_zero]
    set lam := realPolarComplex p.1.1 p.1.2
    have hmap : ((realPolarQuad p) ^ (i + 1)).map (algebraMap ℝ ℂ) =
        (X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1) := by
      rw [Polynomial.map_pow, realPolarQuad_map_complex, mul_pow]
    have hseq : (fun m ↦ ((realTrigSeq (Sum.inr (Sum.inr p)) * (gammaSeq ℝ) ^ i) m : ℂ)) =
        ((2 * Complex.I)⁻¹) • (geomSeq lam * (gammaSeq ℂ) ^ i -
          geomSeq (starRingEnd ℂ lam) * (gammaSeq ℂ) ^ i) := by
      ext m
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.sub_apply, realTrigSeq_inr_inr,
        gammaSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
        realSinGeomSeq_eq_sub_conj, smul_eq_mul, lam]
      ring
    rw [hmap, hseq, map_smul, map_sub]
    have h1 : Polynomial.aeval (shiftOp ℂ)
        ((X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1))
        (geomSeq lam * (gammaSeq ℂ) ^ i) = 0 := by
      rw [mul_comm ((X - C lam) ^ (i + 1)), map_mul (Polynomial.aeval (shiftOp ℂ)),
        mul_apply_eq_comp, aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow, map_zero]
    have h2 : Polynomial.aeval (shiftOp ℂ)
        ((X - C lam) ^ (i + 1) * (X - C (starRingEnd ℂ lam)) ^ (i + 1))
        (geomSeq (starRingEnd ℂ lam) * (gammaSeq ℂ) ^ i) = 0 := by
      rw [map_mul (Polynomial.aeval (shiftOp ℂ)), mul_apply_eq_comp,
        aeval_shiftOp_X_sub_C_pow_geomSeq_mul_gammaPow, map_zero]
    rw [h1, h2, sub_self, smul_zero]; rfl

end RealComplexHelpers

/-! ### Real linear recurrence characterizations and basis (Section 3) -/

section RealRecurrenceTheory

/-- Characterization of $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}$: a real
sequence belongs to $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}$ if and only if
it is annihilated in the shift operator by $X^m P(X)$ for some $m \in \mathbb{N}$ and monic
squarefree polynomial $P \in \mathbb{R}[X]$ with nonzero constant term. -/
theorem mem_nonGeomSubspace_sup_realTrigSubspace_iff_exists_poly (u : ℕ → ℝ) :
    u ∈ nonGeomSubspace ℝ ⊔ realTrigSubspace ↔
      ∃ (m : ℕ) (P : ℝ[X]), P.Monic ∧ Squarefree P ∧ P.coeff 0 ≠ 0 ∧
        Polynomial.aeval (shiftOp ℝ) (X ^ m * P) u = 0 := by
  classical
  constructor
  · intro hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨m, hm⟩ := (mem_nonGeomSubspace_iff_exists_shiftOp_pow v).mp hv
    rw [realTrigSubspace_def] at hw
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hw
    have hg : ∀ j, ∃ α : RealTrigIdx, (g j : ℕ → ℝ) = realTrigSeq α := fun j ↦
      let ⟨α, hα⟩ := (g j).2; ⟨α, hα.symm⟩
    choose idx hidx using hg
    let s : Finset RealTrigIdx := Finset.univ.image idx
    let sR : Finset ℝˣ := s.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let sP : Finset UpperPolarParam :=
      s.preimage (fun p ↦ Sum.inr (Sum.inl p)) (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) ∪
      s.preimage (fun p ↦ Sum.inr (Sum.inr p)) (fun _ _ _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
    let P : ℝ[X] := (∏ a ∈ sR, (X - C (a : ℝ))) * ∏ p ∈ sP, realPolarQuad p
    have hPm : P.Monic :=
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).mul
        (Polynomial.monic_prod_of_monic _ _ fun p _ ↦ realPolarQuad_monic p)
    have hPc0 : P.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_)
        (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
      · simp
      · rw [← Polynomial.coeff_zero_eq_eval_zero]; exact realPolarQuad_coeff_zero_ne_zero p
    let tR : Finset ℂ := sR.image fun a : ℝˣ ↦ (a : ℂ)
    let tP : Finset ℂ := sP.image fun p : UpperPolarParam ↦ realPolarComplex p.1.1 p.1.2
    let tM : Finset ℂ :=
      sP.image fun p : UpperPolarParam ↦ starRingEnd ℂ (realPolarComplex p.1.1 p.1.2)
    have hdisjRP : Disjoint tR tP := Finset.disjoint_left.mpr fun z hzR hzP ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzR
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hzP
      have him := congrArg Complex.im hp
      simp only [Complex.ofReal_im, realPolarComplex_im] at him
      linarith [mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 p.2.2.2)]
    have hdisjRM : Disjoint tR tM := Finset.disjoint_left.mpr fun z hzR hzM ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzR
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hzM
      have him := congrArg Complex.im hp
      simp only [Complex.ofReal_im, Complex.conj_im, realPolarComplex_im] at him
      linarith [mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 p.2.2.2)]
    have hdisjPM : Disjoint tP tM := Finset.disjoint_left.mpr fun z hzP hzM ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzP
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hzM
      have him := congrArg Complex.im hq
      simp only [Complex.conj_im, realPolarComplex_im] at him
      linarith [mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 p.2.2.2),
        mul_pos q.2.1 (Real.sin_pos_of_pos_of_lt_pi q.2.2.1 q.2.2.2)]
    have hPmap : P.map (algebraMap ℝ ℂ) = ∏ z ∈ (tR ∪ tP ∪ tM), (X - C z) := by
      have hinjR : Function.Injective (fun a : ℝˣ ↦ (a : ℂ)) := fun a b h ↦
        Units.ext (Complex.ofReal_injective h)
      have hinjP : Function.Injective (fun p : UpperPolarParam ↦ realPolarComplex p.1.1 p.1.2) :=
        fun p q h ↦ Subtype.ext <|
          (existsUnique_polar_of_im_pos (im_realPolarComplex_pos q.2.1 q.2.2.1 q.2.2.2)).unique
            ⟨p.2.1, p.2.2.1, p.2.2.2, h⟩ ⟨q.2.1, q.2.2.1, q.2.2.2, rfl⟩
      have hinjM : Function.Injective
          (fun p : UpperPolarParam ↦ starRingEnd ℂ (realPolarComplex p.1.1 p.1.2)) :=
        fun p q h ↦ hinjP (star_inj.mp h)
      rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisjRM, hdisjPM⟩),
        Finset.prod_union hdisjRP, Finset.prod_image (fun _ _ _ _ h ↦ hinjR h),
        Finset.prod_image (fun _ _ _ _ h ↦ hinjP h), Finset.prod_image (fun _ _ _ _ h ↦ hinjM h),
        mul_assoc, ← Finset.prod_mul_distrib]
      dsimp only [P]
      rw [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun a _ ↦ by simp
      · refine Finset.prod_congr rfl fun p _ ↦ realPolarQuad_map_complex p
    have hPsq : Squarefree P := by
      have hsqC : Squarefree (P.map (algebraMap ℝ ℂ)) := by
        rw [hPmap]
        refine Finset.squarefree_prod_of_pairwise_isCoprime (fun z₁ _ z₂ _ hne ↦ ?_)
          (fun z _ ↦ (Polynomial.irreducible_X_sub_C z).squarefree)
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).isRelPrime
      intro d hdvd
      have hdvdC : d.map (algebraMap ℝ ℂ) * d.map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) := by
        rw [← Polynomial.map_mul]; exact Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
      have hunitC := hsqC _ hdvdC
      have hdeg : d.natDegree = 0 := by
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hunitC
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] at h1
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [zero_mul, zero_dvd_iff] at hdvd
        exact hPm.ne_zero hdvd
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hd0, hdeg]; rfl)
    have hPw : Polynomial.aeval (shiftOp ℝ) P w = 0 := by
      rw [← hfg, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, hidx j]
      have hmem_s : idx j ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      suffices h0 : Polynomial.aeval (shiftOp ℝ) P (realTrigSeq (idx j)) = 0 by rw [h0, smul_zero]
      ext k
      apply Complex.ofReal_injective
      rw [← aeval_shiftOp_map_ofReal, hPmap, Pi.zero_apply, Complex.ofReal_zero]
      have hdiv_ann : ∀ z ∈ tR ∪ tP ∪ tM,
          Polynomial.aeval (shiftOp ℂ) (∏ w ∈ tR ∪ tP ∪ tM, (X - C w)) (geomSeq z) = 0 :=
        fun z hz ↦ by
          obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun w : ℂ ↦ X - C w) hz
          rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, shiftOp_sub_smul_geomSeq, map_zero]
      rcases hα : idx j with a | p | p
      · have hz : (a : ℂ) ∈ tR ∪ tP ∪ tM :=
          Finset.mem_union_left _ <| Finset.mem_union_left _ <|
            Finset.mem_image.mpr ⟨a, Finset.mem_preimage.mpr (hα ▸ hmem_s), rfl⟩
        have hseq : (fun m ↦ (realTrigSeq (Sum.inl a) m : ℂ)) = geomSeq (a : ℂ) := by
          ext m; simp [geomSeq_apply]
        rw [hseq, hdiv_ann _ hz]; rfl
      · have hp : p ∈ sP := Finset.mem_union_left _ (Finset.mem_preimage.mpr (hα ▸ hmem_s))
        have hz1 : realPolarComplex p.1.1 p.1.2 ∈ tR ∪ tP ∪ tM :=
          Finset.mem_union_left _ <| Finset.mem_union_right _ <|
            Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hz2 : starRingEnd ℂ (realPolarComplex p.1.1 p.1.2) ∈ tR ∪ tP ∪ tM :=
          Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hseq : (fun m ↦ (realTrigSeq (Sum.inr (Sum.inl p)) m : ℂ)) =
            (1 / 2 : ℂ) • (geomSeq (realPolarComplex p.1.1 p.1.2) +
              geomSeq (starRingEnd ℂ (realPolarComplex p.1.1 p.1.2))) := by
          ext m
          simp only [realTrigSeq_inr_inl, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            realCosGeomSeq_eq_half_add_conj]
        rw [hseq, map_smul, map_add, hdiv_ann _ hz1, hdiv_ann _ hz2, add_zero, smul_zero]; rfl
      · have hp : p ∈ sP := Finset.mem_union_right _ (Finset.mem_preimage.mpr (hα ▸ hmem_s))
        have hz1 : realPolarComplex p.1.1 p.1.2 ∈ tR ∪ tP ∪ tM :=
          Finset.mem_union_left _ <| Finset.mem_union_right _ <|
            Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hz2 : starRingEnd ℂ (realPolarComplex p.1.1 p.1.2) ∈ tR ∪ tP ∪ tM :=
          Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hseq : (fun m ↦ (realTrigSeq (Sum.inr (Sum.inr p)) m : ℂ)) =
            ((2 * Complex.I)⁻¹) • (geomSeq (realPolarComplex p.1.1 p.1.2) -
              geomSeq (starRingEnd ℂ (realPolarComplex p.1.1 p.1.2))) := by
          ext m
          simp only [realTrigSeq_inr_inr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            realSinGeomSeq_eq_sub_conj]
        rw [hseq, map_smul, map_sub, hdiv_ann _ hz1, hdiv_ann _ hz2, sub_self, smul_zero]; rfl
    refine ⟨m, P, hPm, hPsq, hPc0, ?_⟩
    have hv0 : Polynomial.aeval (shiftOp ℝ) (X ^ m * P) v = 0 := by
      rw [mul_comm, map_mul, mul_apply_eq_comp, map_pow, Polynomial.aeval_X, hm, map_zero]
    have hw0 : Polynomial.aeval (shiftOp ℝ) (X ^ m * P) w = 0 := by
      rw [map_mul, mul_apply_eq_comp, hPw, map_zero]
    rw [map_add, hv0, hw0, add_zero]
  · rintro ⟨m, P, hPm, hPsq, hPc0, hu⟩
    let uC : ℕ → ℂ := fun k ↦ (u k : ℂ)
    let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
    have hPC_mon : PC.Monic := hPm.map (algebraMap ℝ ℂ)
    have hPC_sq : Squarefree PC :=
      ((PerfectField.separable_iff_squarefree.mpr hPsq).map (f := algebraMap ℝ ℂ)).squarefree
    have hPC_c0 : PC.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_map]; exact (_root_.map_ne_zero _).mpr hPc0
    have hPC_u : Polynomial.aeval (shiftOp ℂ) (X ^ m * PC) uC = 0 := by
      ext k
      have hmap : (X ^ m * P).map (algebraMap ℝ ℂ) = X ^ m * PC := by simp [PC]
      rw [← hmap, aeval_shiftOp_map_ofReal, hu]; rfl
    have huC : uC ∈ nonGeomSubspace ℂ ⊔ geomSubspace ℂ := by
      rw [nonGeomSubspace_sup_geomSubspace]
      exact (mem_totalBaseSubspace_iff_exists_poly uC).mpr
        ⟨m, PC, hPC_mon, hPC_sq, IsAlgClosed.splits PC, hPC_c0, hPC_u⟩
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp huC
    have hu_eq : u = (fun k ↦ (v k).re) + (fun k ↦ (w k).re) := by
      ext k
      have hk := congrFun hvw k
      simpa [uC] using congrArg Complex.re hk.symm
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (re_mem_nonGeomSubspace hv))
      (Submodule.mem_sup_right (re_mem_realTrigSubspace hw))

/-- Characterization of $\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}[\Gamma]$:
a real sequence belongs to `realRecSubspace` if and only if it is annihilated in the shift operator
by some monic real polynomial $P \in \mathbb{R}[X]$. -/
theorem mem_realRecSubspace_iff_exists_poly (u : ℕ → ℝ) :
    u ∈ realRecSubspace ↔ ∃ P : ℝ[X], P.Monic ∧ Polynomial.aeval (shiftOp ℝ) P u = 0 := by
  constructor
  · intro hu
    have hadd : ∀ {x y : ℕ → ℝ},
        (∃ P : ℝ[X], P.Monic ∧ Polynomial.aeval (shiftOp ℝ) P x = 0) →
        (∃ Q : ℝ[X], Q.Monic ∧ Polynomial.aeval (shiftOp ℝ) Q y = 0) →
        ∃ R : ℝ[X], R.Monic ∧ Polynomial.aeval (shiftOp ℝ) R (x + y) = 0 := by
      rintro x y ⟨P, hPm, hPx⟩ ⟨Q, hQm, hQy⟩
      refine ⟨P * Q, hPm.mul hQm, ?_⟩
      rw [map_add]
      have hx : Polynomial.aeval (shiftOp ℝ) (P * Q) x = 0 := by
        rw [mul_comm, map_mul, mul_apply_eq_comp, hPx, map_zero]
      have hy : Polynomial.aeval (shiftOp ℝ) (P * Q) y = 0 := by
        rw [map_mul, mul_apply_eq_comp, hQy, map_zero]
      rw [hx, hy, add_zero]
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (realRecSubspace_def ▸ hu)
    have hv_ann : ∃ P : ℝ[X], P.Monic ∧ Polynomial.aeval (shiftOp ℝ) P v = 0 := by
      obtain ⟨m, hm⟩ := (mem_nonGeomSubspace_iff_exists_shiftOp_pow v).mp hv
      exact ⟨X ^ m, Polynomial.monic_X_pow m, by simpa using hm⟩
    have hw_ann : ∃ Q : ℝ[X], Q.Monic ∧ Polynomial.aeval (shiftOp ℝ) Q w = 0 := by
      rw [realTrigGammaSubspace_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨⟨α, i⟩, rfl⟩; exact aeval_shiftOp_realTrig_mul_gammaPow α i
      · exact ⟨1, Polynomial.monic_one, by simp⟩
      · intro _ _ _ _ hx hy; exact hadd hx hy
      · rintro r x _ ⟨P, hPm, hPx⟩
        exact ⟨P, hPm, by rw [map_smul, hPx, smul_zero]⟩
    exact hadd hv_ann hw_ann
  · rintro ⟨P, hPm, hPu⟩
    let uC : ℕ → ℂ := fun k ↦ (u k : ℂ)
    let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
    have huC : uC ∈ recSubspace ℂ :=
      (mem_recSubspace_iff_exists_monic_splits uC).mpr
        ⟨PC, hPm.map _, IsAlgClosed.splits PC, by
          ext k; rw [aeval_shiftOp_map_ofReal, hPu]; rfl⟩
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp (recSubspace_def ℂ ▸ huC)
    have hu_eq : u = (fun k ↦ (v k).re) + (fun k ↦ (w k).re) := by
      ext k
      have hk := congrFun hvw k
      simpa [uC] using congrArg Complex.re hk.symm
    rw [hu_eq, realRecSubspace_def]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (re_mem_nonGeomSubspace hv))
      (Submodule.mem_sup_right (re_mem_realTrigGammaSubspace hw))

/-- The subspaces $\mathbb{R}_{\mathcal{S}^\circ}$ and $\mathbb{R}_{\mathbb{S}}[\Gamma]$ are
disjoint in $\mathcal{C}_{\mathbb{R}}$. -/
theorem disjoint_nonGeomSubspace_realTrigGammaSubspace :
    Disjoint (nonGeomSubspace ℝ) realTrigGammaSubspace := by
  have hdisj := (linearIndependent_sum.mp linearIndependent_deltaSeq_sum_realTrig_gammaPow).2.2
  rw [nonGeomSubspace_def, realTrigGammaSubspace_def]
  convert hdisj using 2
  · ext s; simp [mem_deltaSeqSet_iff]
  · rfl

/-- Internal direct-sum decomposition
$\mathbb{R}_{\mathcal{S}^\circ} \oplus \mathbb{R}_{\mathbb{S}}[\Gamma]$ inside
`realRecSubspace`. -/
theorem isCompl_nonGeomSubspace_realTrigGammaSubspace :
    IsCompl ((nonGeomSubspace ℝ).comap realRecSubspace.subtype)
      (realTrigGammaSubspace.comap realRecSubspace.subtype) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    exact Subtype.ext <|
      Submodule.disjoint_def.mp disjoint_nonGeomSubspace_realTrigGammaSubspace x.1 hx1 hx2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx2 : x.1 ∈ nonGeomSubspace ℝ ⊔ realTrigGammaSubspace := realRecSubspace_def ▸ x.2
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hx2
    have hv' : v ∈ realRecSubspace := by rw [realRecSubspace_def]; exact Submodule.mem_sup_left hv
    have hw' : w ∈ realRecSubspace := by rw [realRecSubspace_def]; exact Submodule.mem_sup_right hw
    have hx : x = ⟨v, hv'⟩ + ⟨w, hw'⟩ := Subtype.ext hvw.symm
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hw)

/-- The $\mathbb{R}$-basis
$\mathcal{S}^\circ \sqcup (\mathbb{S} \times \{\Gamma^i\}_{i \in \mathbb{N}})$ of
`realRecSubspace`. -/
noncomputable def realRecBasis : Module.Basis (ℕ ⊕ (RealTrigIdx × ℕ)) ℝ realRecSubspace :=
  (Module.Basis.span linearIndependent_deltaSeq_sum_realTrig_gammaPow).map <|
    LinearEquiv.ofEq _ realRecSubspace <| by
      rw [realRecSubspace_def, nonGeomSubspace_def, realTrigGammaSubspace_def,
        ← Submodule.span_union]
      congr 1; ext s
      simp only [Set.mem_range, Sum.exists, Set.mem_union, mem_deltaSeqSet_iff, Sum.elim_inl,
        Sum.elim_inr]

@[simp]
theorem realRecBasis_inl (i : ℕ) : (realRecBasis (Sum.inl i) : ℕ → ℝ) = deltaSeq ℝ i := by
  simp only [realRecBasis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

@[simp]
theorem realRecBasis_inr (p : RealTrigIdx × ℕ) :
    (realRecBasis (Sum.inr p) : ℕ → ℝ) = realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2 := by
  simp only [realRecBasis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

end RealRecurrenceTheory

/-! ### Existence, uniqueness, and Propositions 3.14–3.15 for all real square matrices -/

section RealMatrixExistenceUniqueness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Existence of the real $(\mathbb{S}, (\Gamma^i)_{i \ge 0})$-canonical form**: every real
square matrix $A \in M_q(\mathbb{R})$ admits a decomposition
$\pmb{A} = V + \sum_{i=0}^m \sum_{\alpha \in s} \alpha \Gamma^i C_{i,\alpha}$ with
$V \in \mathbf{M}_q(\mathbb{R}_{\mathcal{S}^\circ})$ and real coefficient matrices
$C_{i,\alpha} \in M_q(\mathbb{R})$. -/
theorem exists_real_gammaPow_repr (A : Matrix n n ℝ) :
    ∃ (m : ℕ) (s : Finset RealTrigIdx) (V : ℕ → Matrix n n ℝ)
        (C : ℕ → RealTrigIdx → Matrix n n ℝ),
      IsMatrixNonGeomSeq V ∧
      matrixPowerSeq A = fun k ↦ V k +
        ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) • C i α := by
  classical
  have hentry : ∀ r c : n, (fun k ↦ (A ^ k) r c) ∈ realRecSubspace := fun r c ↦ by
    refine (mem_realRecSubspace_iff_exists_poly _).mpr ⟨minpoly ℝ A,
      minpoly.monic (Matrix.isIntegral A), ?_⟩
    ext k
    rw [aeval_shiftOp_matrixPowerSeq_apply, minpoly.aeval ℝ A, mul_zero]; rfl
  let coord : n → n → (ℕ ⊕ (RealTrigIdx × ℕ)) →₀ ℝ :=
    fun r c ↦ realRecBasis.repr ⟨fun k ↦ (A ^ k) r c, hentry r c⟩
  let suppL : n → n → Finset ℕ :=
    fun r c ↦ (coord r c).support.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let suppR : n → n → Finset (RealTrigIdx × ℕ) :=
    fun r c ↦ (coord r c).support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  let allR : Finset (RealTrigIdx × ℕ) := Finset.univ.biUnion fun p : n × n ↦ suppR p.1 p.2
  let s : Finset RealTrigIdx := allR.image Prod.fst
  let m : ℕ := allR.sup Prod.snd
  let V : ℕ → Matrix n n ℝ := fun k ↦ Matrix.of fun r c ↦
    ∑ j ∈ suppL r c, coord r c (Sum.inl j) * deltaSeq ℝ j k
  let C : ℕ → RealTrigIdx → Matrix n n ℝ := fun i α ↦ Matrix.of fun r c ↦
    coord r c (Sum.inr (α, i))
  refine ⟨m, s, V, C, ?_, ?_⟩
  · rw [isMatrixNonGeomSeq_iff]
    intro r c
    have hVrc : (fun k ↦ V k r c) = ∑ j ∈ suppL r c, coord r c (Sum.inl j) • deltaSeq ℝ j := by
      ext k; simp [V]
    rw [hVrc]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (deltaSeq_mem_nonGeomSubspace ℝ j)
  · ext k r c
    have hrepr := congrFun (congrArg Subtype.val
      (realRecBasis.linearCombination_repr ⟨fun m ↦ (A ^ m) r c, hentry r c⟩)) k
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrepr
    simp only [SetLike.val_smul] at hrepr
    have hrepr' : (∑ x ∈ (coord r c).support, coord r c x • (realRecBasis x : ℕ → ℝ)) k =
        (A ^ k) r c := hrepr
    have hpart : (∑ x ∈ (coord r c).support, coord r c x • (realRecBasis x : ℕ → ℝ)) k =
        (∑ j ∈ suppL r c, coord r c (Sum.inl j) * deltaSeq ℝ j k) +
          ∑ p ∈ suppR r c,
            coord r c (Sum.inr p) * (realTrigSeq p.1 k * ((gammaSeq ℝ) ^ p.2) k) := by
      rw [Finset.sum_apply,
        ← Finset.sum_filter_add_sum_filter_not (coord r c).support (fun x ↦ Sum.isLeft x = true)]
      congr 1
      · symm
        refine Finset.sum_nbij (Sum.inl : ℕ → ℕ ⊕ (RealTrigIdx × ℕ))
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hj, rfl⟩)
          (fun _ _ _ _ h ↦ Sum.inl.inj h)
          (fun x hx ↦ by
            obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
            rcases x with j | p
            · exact ⟨j, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hx1), rfl⟩
            · simp at hx2)
          (fun j _ ↦ by simp)
      · symm
        refine Finset.sum_nbij (Sum.inr : RealTrigIdx × ℕ → ℕ ⊕ (RealTrigIdx × ℕ))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hp, by simp⟩)
          (fun _ _ _ _ h ↦ Sum.inr.inj h)
          (fun x hx ↦ by
            obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
            rcases x with j | p
            · simp at hx2
            · exact ⟨p, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hx1), rfl⟩)
          (fun p _ ↦ by simp)
    have hsub : suppR r c ⊆ s ×ˢ Finset.range (m + 1) := fun p hp ↦ by
      have hall : p ∈ allR := Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, hp⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨p, hall, rfl⟩,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hall))⟩
    have hsumR : ∑ p ∈ suppR r c,
          coord r c (Sum.inr p) * (realTrigSeq p.1 k * ((gammaSeq ℝ) ^ p.2) k) =
        ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) * coord r c (Sum.inr (α, i)) := by
      rw [Finset.sum_subset hsub (fun p _ hnp ↦ by
        have h0 : coord r c (Sum.inr p) = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hnp (Finset.mem_preimage.mpr h)
        rw [h0, zero_mul])]
      rw [Finset.sum_product_right]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    simp only [matrixPowerSeq_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, V, C, Matrix.of_apply]
    rw [← hrepr', hpart, hsumR]

/-- **Uniqueness of the real $(\mathbb{S}, (\Gamma^i)_{i \ge 0})$-canonical form**: any two real
$(\mathbb{S}, (\Gamma^i)_{i \ge 0})$-representations of $\pmb{A}$ have the same non-geometric part
$V$ and the same coefficient matrices $C_{i,\alpha}$ (with coefficients outside either support
vanishing). -/
theorem real_gammaPow_repr_unique (A : Matrix n n ℝ)
    {m₁ m₂ : ℕ} {s₁ s₂ : Finset RealTrigIdx}
    {V₁ V₂ : ℕ → Matrix n n ℝ} (hV₁ : IsMatrixNonGeomSeq V₁) (hV₂ : IsMatrixNonGeomSeq V₂)
    {C₁ C₂ : ℕ → RealTrigIdx → Matrix n n ℝ}
    (h₁ : matrixPowerSeq A = fun k ↦ V₁ k +
      ∑ i ∈ Finset.range (m₁ + 1), ∑ α ∈ s₁,
        (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) • C₁ i α)
    (h₂ : matrixPowerSeq A = fun k ↦ V₂ k +
      ∑ i ∈ Finset.range (m₂ + 1), ∑ α ∈ s₂,
        (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) • C₂ i α) :
    V₁ = V₂ ∧
      (∀ i α, i ≤ m₁ → α ∈ s₁ → i ≤ m₂ → α ∈ s₂ → C₁ i α = C₂ i α) ∧
      (∀ i α, i ≤ m₁ → α ∈ s₁ → ¬(i ≤ m₂ ∧ α ∈ s₂) → C₁ i α = 0) ∧
      (∀ i α, i ≤ m₂ → α ∈ s₂ → ¬(i ≤ m₁ ∧ α ∈ s₁) → C₂ i α = 0) := by
  classical
  have h12 := h₁.symm.trans h₂
  have hV_eq : V₁ = V₂ := by
    ext k r c
    let uV : ℕ → ℝ := fun t ↦ V₁ t r c - V₂ t r c
    let G₁ : ℕ → ℝ := ∑ i ∈ Finset.range (m₁ + 1), ∑ α ∈ s₁,
      C₁ i α r c • (realTrigSeq α * (gammaSeq ℝ) ^ i)
    let G₂ : ℕ → ℝ := ∑ i ∈ Finset.range (m₂ + 1), ∑ α ∈ s₂,
      C₂ i α r c • (realTrigSeq α * (gammaSeq ℝ) ^ i)
    have huV_mem : uV ∈ nonGeomSubspace ℝ := by
      rw [isMatrixNonGeomSeq_iff] at hV₁ hV₂
      exact Submodule.sub_mem _ (hV₁ r c) (hV₂ r c)
    have hG_mem : G₂ - G₁ ∈ realTrigGammaSubspace := by
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun α _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, i), rfl⟩)
      · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun α _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, i), rfl⟩)
    have huV_eq : uV = G₂ - G₁ := by
      ext t
      have ht := congrFun (congrFun (congrFun h12 t) r) c
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at ht
      simp only [uV, G₁, G₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul]
      have hG1 : ∑ i ∈ Finset.range (m₁ + 1), ∑ α ∈ s₁,
            C₁ i α r c * (realTrigSeq α t * ((gammaSeq ℝ) ^ i) t) =
          ∑ i ∈ Finset.range (m₁ + 1), ∑ α ∈ s₁,
            (realTrigSeq α t * ((gammaSeq ℝ) ^ i) t) * C₁ i α r c :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      have hG2 : ∑ i ∈ Finset.range (m₂ + 1), ∑ α ∈ s₂,
            C₂ i α r c * (realTrigSeq α t * ((gammaSeq ℝ) ^ i) t) =
          ∑ i ∈ Finset.range (m₂ + 1), ∑ α ∈ s₂,
            (realTrigSeq α t * ((gammaSeq ℝ) ^ i) t) * C₂ i α r c :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      rw [hG1, hG2]; linarith
    have huV0 : uV = 0 :=
      Submodule.disjoint_def.mp disjoint_nonGeomSubspace_realTrigGammaSubspace uV
        huV_mem (huV_eq ▸ hG_mem)
    exact sub_eq_zero.mp (congrFun huV0 k)
  have hD_eq : ∀ (i : ℕ) (α : RealTrigIdx) (r c : n),
      (if i ≤ m₁ ∧ α ∈ s₁ then C₁ i α r c else 0) =
        (if i ≤ m₂ ∧ α ∈ s₂ then C₂ i α r c else 0) := by
    intro i α r c
    let M := max m₁ m₂
    let s := s₁ ∪ s₂
    let D₁ : RealTrigIdx × ℕ → ℝ := fun p ↦ if p.2 ≤ m₁ ∧ p.1 ∈ s₁ then C₁ p.2 p.1 r c else 0
    let D₂ : RealTrigIdx × ℕ → ℝ := fun p ↦ if p.2 ≤ m₂ ∧ p.1 ∈ s₂ then C₂ p.2 p.1 r c else 0
    have hli : LinearIndependent ℝ
        (fun p : RealTrigIdx × ℕ ↦ realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2) :=
      (linearIndependent_sum.mp linearIndependent_deltaSeq_sum_realTrig_gammaPow).2.1
    have hsum0 : ∑ p ∈ s ×ˢ Finset.range (M + 1),
        (D₁ p - D₂ p) • (realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2) = 0 := by
      ext t
      have ht := congrFun (congrFun (congrFun h12 t) r) c
      rw [hV_eq] at ht
      have hGeq : (∑ j ∈ Finset.range (m₁ + 1), ∑ β ∈ s₁,
            (realTrigSeq β t * ((gammaSeq ℝ) ^ j) t) * C₁ j β r c) =
          ∑ j ∈ Finset.range (m₂ + 1), ∑ β ∈ s₂,
            (realTrigSeq β t * ((gammaSeq ℝ) ^ j) t) * C₂ j β r c := by
        simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          add_right_inj] using ht
      have h1_ext : ∑ p ∈ s ×ˢ Finset.range (M + 1),
            D₁ p * (realTrigSeq p.1 t * ((gammaSeq ℝ) ^ p.2) t) =
          ∑ j ∈ Finset.range (m₁ + 1), ∑ β ∈ s₁,
            (realTrigSeq β t * ((gammaSeq ℝ) ^ j) t) * C₁ j β r c := by
        rw [Finset.sum_product_right]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m₁ + 1 ≤ M + 1)) fun j _ hnj ↦ by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          have hj : ¬ j ≤ m₁ := by rw [Finset.mem_range] at hnj; omega
          simp [D₁, hj]]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.sum_subset Finset.subset_union_left fun β _ hnβ ↦ by simp [D₁, hnβ]]
        exact Finset.sum_congr rfl fun β hβ ↦ by simp [D₁, hjm, hβ, mul_comm]
      have h2_ext : ∑ p ∈ s ×ˢ Finset.range (M + 1),
            D₂ p * (realTrigSeq p.1 t * ((gammaSeq ℝ) ^ p.2) t) =
          ∑ j ∈ Finset.range (m₂ + 1), ∑ β ∈ s₂,
            (realTrigSeq β t * ((gammaSeq ℝ) ^ j) t) * C₂ j β r c := by
        rw [Finset.sum_product_right]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m₂ + 1 ≤ M + 1)) fun j _ hnj ↦ by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          have hj : ¬ j ≤ m₂ := by rw [Finset.mem_range] at hnj; omega
          simp [D₂, hj]]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.sum_subset Finset.subset_union_right fun β _ hnβ ↦ by simp [D₂, hnβ]]
        exact Finset.sum_congr rfl fun β hβ ↦ by simp [D₂, hjm, hβ, mul_comm]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.zero_apply,
        sub_mul, Finset.sum_sub_distrib]
      rw [h1_ext, h2_ext, hGeq, sub_self]
    by_cases hmem : (α, i) ∈ s ×ˢ Finset.range (M + 1)
    · exact sub_eq_zero.mp
        ((linearIndependent_iff'.mp hli) (s ×ˢ Finset.range (M + 1)) (fun p ↦ D₁ p - D₂ p)
          hsum0 (α, i) hmem)
    · have hnot1 : ¬ (i ≤ m₁ ∧ α ∈ s₁) := fun ⟨hi, hα⟩ ↦
        hmem (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hα,
          Finset.mem_range.mpr (by omega)⟩)
      have hnot2 : ¬ (i ≤ m₂ ∧ α ∈ s₂) := fun ⟨hi, hα⟩ ↦
        hmem (Finset.mem_product.mpr ⟨Finset.mem_union_right _ hα,
          Finset.mem_range.mpr (by omega)⟩)
      simp [hnot1, hnot2]
  refine ⟨hV_eq, ?_, ?_, ?_⟩
  · intro i α hi1 hα1 hi2 hα2
    ext r c; simpa [hi1, hα1, hi2, hα2] using hD_eq i α r c
  · intro i α hi1 hα1 hnot2
    ext r c; simpa [hi1, hα1, hnot2] using hD_eq i α r c
  · intro i α hi2 hα2 hnot1
    ext r c; simpa [hi2, hα2, hnot1] using (hD_eq i α r c).symm

/-- **Existence and Drazin evaluation relative to $(\mathbb{S}, (\Gamma^i)_{i \ge 0})$**
(Theorem 4.6): every real square matrix $A \in M_q(\mathbb{R})$ has a real
$(\mathbb{S}, (\Gamma^i)_{i \ge 0})$-canonical form, and plugging $-k$ for $k$ in its geometric
part yields $\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem exists_real_gammaPow_repr_and_drazinPowerSeq_sub_deltaZero (A : Matrix n n ℝ) :
    ∃ (m : ℕ) (s : Finset RealTrigIdx) (V : ℕ → Matrix n n ℝ)
        (C : ℕ → RealTrigIdx → Matrix n n ℝ),
      IsMatrixNonGeomSeq V ∧
      (matrixPowerSeq A = fun k ↦ V k +
        ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) • C i α) ∧
      (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realDualTrigSeq α k * (-(k : ℝ)) ^ i) • C i α) =
        drazinPowerSeq A - fun k ↦ deltaSeq ℝ 0 k • drazinSpectralIdempotent A := by
  obtain ⟨m, s, V, C, hV, hrepr⟩ := exists_real_gammaPow_repr A
  exact ⟨m, s, V, C, hV, hrepr, real_drazinPowerSeq_sub_deltaZero_of_gammaPow_repr A hV C hrepr⟩

/-- **Existence of the real $(\mathbb{S}, \mathcal{T})$-canonical form**: every real square matrix
$A \in M_q(\mathbb{R})$ admits a decomposition
$\pmb{A} = V + \sum_{j=0}^m \sum_{\alpha \in s} \alpha \Lambda_j C_{j,\alpha}$ with
$V \in \mathbf{M}_q(\mathbb{R}_{\mathcal{S}^\circ})$ and real coefficient matrices
$C_{j,\alpha} \in M_q(\mathbb{R})$. -/
theorem exists_real_binomSeq_repr (A : Matrix n n ℝ) :
    ∃ (m : ℕ) (s : Finset RealTrigIdx) (V : ℕ → Matrix n n ℝ)
        (C : ℕ → RealTrigIdx → Matrix n n ℝ),
      IsMatrixNonGeomSeq V ∧
      matrixPowerSeq A = fun k ↦ V k +
        ∑ j ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realTrigSeq α k * binomSeq ℝ j k) • C j α := by
  obtain ⟨m, s, V, C, hV, hrepr⟩ := exists_real_gammaPow_repr A
  let T (i j : ℕ) : ℝ := ((j.factorial * Nat.stirlingSecond i j : ℕ) : ℝ)
  let C' : ℕ → RealTrigIdx → Matrix n n ℝ := fun j α ↦
    ∑ i ∈ Finset.Ico j (m + 1), T i j • C i α
  refine ⟨m, s, V, C', hV, ?_⟩
  ext k r c
  have hk := congrFun (congrFun (congrFun hrepr k) r) c
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hk ⊢
  rw [hk]; congr 1
  have hgam : ∀ i ∈ Finset.range (m + 1),
      (∑ α ∈ s, (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) * C i α r c) =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ i then ∑ α ∈ s,
          (realTrigSeq α k * binomSeq ℝ j k) * (T i j * C i α r c) else 0 :=
    fun i hi ↦ by
      rw [gammaSeq_pow_eq_sum_stirlingSecond_binomSeq ℝ i, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
        (fun j _ hnj ↦ by
          have hji : ¬ j ≤ i := by rw [Finset.mem_range] at hnj; omega
          simp [hji])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hji, ↓reduceIte]
      exact Finset.sum_congr rfl fun α _ ↦ by dsimp [T]; ring
  rw [Finset.sum_congr rfl hgam, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun i ↦ j ≤ i) = Finset.Ico j (m + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [C']; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **Existence and Drazin evaluation relative to $(\mathbb{S}, \mathcal{T})$** (Proposition 4.7):
every real square matrix $A \in M_q(\mathbb{R})$ has a real
$(\mathbb{S}, \mathcal{T})$-canonical form, and plugging $-k$ for $k$ in its geometric part yields
$\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem exists_real_binomSeq_repr_and_drazinPowerSeq_sub_deltaZero (A : Matrix n n ℝ) :
    ∃ (m : ℕ) (s : Finset RealTrigIdx) (V : ℕ → Matrix n n ℝ)
        (C : ℕ → RealTrigIdx → Matrix n n ℝ),
      IsMatrixNonGeomSeq V ∧
      (matrixPowerSeq A = fun k ↦ V k +
        ∑ j ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realTrigSeq α k * binomSeq ℝ j k) • C j α) ∧
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (m + 1), ∑ α ∈ s,
          (realDualTrigSeq α k * dualBinomSeq ℝ j k) • C j α) =
        drazinPowerSeq A - fun k ↦ deltaSeq ℝ 0 k • drazinSpectralIdempotent A := by
  obtain ⟨m, s, V, C, hV, hrepr⟩ := exists_real_binomSeq_repr A
  exact ⟨m, s, V, C, hV, hrepr, real_drazinPowerSeq_sub_deltaZero_of_binomSeq_repr A hV C hrepr⟩

end RealMatrixExistenceUniqueness

end Papers.arxiv_2007_10199

end
