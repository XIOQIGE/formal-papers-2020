module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.FourierModes

/-!
# Classification of Low Degenerate Fourier Modes (`arXiv:2004.09260v3`)

This module formalizes Lemma 5.3(f) (`wobbly28.tex`, Section 5.3) of Antoine Gournay,
*Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. `3 ∈ 𝒦 ↔ s₁ = 0 ↔ T.IsRectangle`.
2. `4 ∈ 𝒦 ↔ s₂ = s₁²`, which forces `T.IsIsoscelesTrapezoid` (including rectangles).
3. `5 ∈ 𝒦 ↔ s₃ = 2 s₁ s₂ - s₁³`, which forces `T` up to rotation and reflection to be either an
   isosceles trapezoid (including rectangles) or a cyclic quadrilateral whose four unit feet are
   zeros of `G_χ(θ) = 2 cos(2θ) - 2 cos(θ + χ) + cos(2χ)` for some `χ ∈ (0, π/4]`.
4. Equal diagonals whenever `2 ≤ k ≤ 4` and `k ∈ 𝒦`.

## Main declarations

* `Papers.arxiv_2004_09260.familyG`
* `Papers.arxiv_2004_09260.RigidTable.three_mem_degenerateModes_iff`
* `Papers.arxiv_2004_09260.RigidTable.four_mem_degenerateModes_iff`
* `Papers.arxiv_2004_09260.RigidTable.five_mem_degenerateModes_iff`
* `Papers.arxiv_2004_09260.RigidTable.diag_eq_of_degenerateMode_le_four`
-/

public section

namespace Papers.arxiv_2004_09260

/-- Lemma 5.3(f) (`3 ∈ 𝒦`): `3 ∈ 𝒦 ↔ s₁ = 0 ↔ T.IsRectangle`. -/
theorem RigidTable.three_mem_degenerateModes_iff (T : RigidTable) :
    ((3 : ℤ) ∈ T.degenerateModes ↔ T.symS1 = 0) ∧ (T.symS1 = 0 ↔ T.IsRectangle) := by
  have h1 : (3 : ℤ) ∈ T.degenerateModes ↔ T.symS1 = 0 := by
    have h := T.mem_degenerateModes_iff_modByMonic 3
    norm_num at h
    rw [h, T.modByMonic_X_pow_four_coeff3]
  refine ⟨h1, ⟨?_, ?_⟩⟩
  · intro hs1
    have hinj : Function.Injective T.unitFoot := fun E₁ E₂ h ↦ T.foot_injective (by
      rw [T.foot_eq_radius_smul_unitFoot E₁, T.foot_eq_radius_smul_unitFoot E₂, h])
    have hunit_pair : ∀ {u₁ u₂ v₁ v₂ : ℂ}, ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        u₁ + u₂ = v₁ + v₂ → u₁ + u₂ ≠ 0 → (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
      intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hsum hne
      have hconj : star u₁ + star u₂ = star v₁ + star v₂ := by
        rw [← star_add, hsum, star_add]
      have hprod : u₁ * u₂ = v₁ * v₂ := by
        have h1 : (u₁ + u₂) * (star u₁ + star u₂) = (u₁ + u₂) * ((u₁ + u₂) * (u₁ * u₂)⁻¹) := by
          have hu1 : u₁ * star u₁ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₁, one_pow,
              Complex.ofReal_one]
          have hu2 : u₂ * star u₂ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₂, one_pow,
              Complex.ofReal_one]
          have hne1 : u₁ ≠ 0 := by intro h; simp [h] at hu₁
          have hne2 : u₂ ≠ 0 := by intro h; simp [h] at hu₂
          congr 1
          field_simp [hne1, hne2]
          linear_combination u₂ * hu1 + u₁ * hu2
        have h2 : (v₁ + v₂) * (star v₁ + star v₂) = (v₁ + v₂) * ((v₁ + v₂) * (v₁ * v₂)⁻¹) := by
          have hv1 : v₁ * star v₁ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv₁, one_pow,
              Complex.ofReal_one]
          have hv2 : v₂ * star v₂ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv₂, one_pow,
              Complex.ofReal_one]
          have hne1 : v₁ ≠ 0 := by intro h; simp [h] at hv₁
          have hne2 : v₂ ≠ 0 := by intro h; simp [h] at hv₂
          congr 1
          field_simp [hne1, hne2]
          linear_combination v₂ * hv1 + v₁ * hv2
        rw [hsum, hconj] at h1
        have hinv : (u₁ * u₂)⁻¹ = (v₁ * v₂)⁻¹ :=
          mul_left_cancel₀ (mul_ne_zero (hsum ▸ hne) (hsum ▸ hne)) (by
            linear_combination h1.symm.trans h2)
        exact inv_injective hinv
      have hfac : (u₁ - v₁) * (u₁ - v₂) = 0 := by
        linear_combination u₁ * hsum - hprod
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact ⟨sub_eq_zero.mp h1, by linear_combination hsum - sub_eq_zero.mp h1⟩
      · right; exact ⟨sub_eq_zero.mp h2, by linear_combination hsum - sub_eq_zero.mp h2⟩
    have hAB_sum : T.unitFoot .A + T.unitFoot .B = (-T.unitFoot .C) + (-T.unitFoot .D) := by
      simp only [RigidTable.symS1_eq] at hs1; linear_combination hs1
    by_cases hAB0 : T.unitFoot .A + T.unitFoot .B = 0
    · exfalso
      have hB : T.unitFoot .B = -T.unitFoot .A := eq_neg_of_add_eq_zero_right hAB0
      have hD : T.unitFoot .D = -T.unitFoot .C := by
        rw [hAB0] at hAB_sum; linear_combination hAB_sum
      have hinter : (T.τ + T.μ) • T.unitFoot .A + (2 - T.τ - T.μ) • T.unitFoot .C = 0 := by
        have h := T.sum_cWeight_mul_unitFoot
        have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
        rw [huniv] at h
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          or_self, not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A,
          RigidTable.cWeight_B, RigidTable.cWeight_C, RigidTable.cWeight_D, hB, hD] at h
        simp only [Complex.real_smul]
        push_cast at h ⊢
        linear_combination h
      have h1 : ‖(T.τ + T.μ) • T.unitFoot .A‖ = ‖-((2 - T.τ - T.μ) • T.unitFoot .C)‖ := by
        rw [eq_neg_of_add_eq_zero_left hinter]
      rw [norm_neg, norm_smul, norm_smul, T.norm_unitFoot, T.norm_unitFoot, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith [T.hτ.1, T.hμ.1]),
        Real.norm_of_nonneg (by linarith [T.hτ.2, T.hμ.2])] at h1
      have hsum1 : T.τ + T.μ = 1 := by linarith
      have hAC0 : T.unitFoot .A + T.unitFoot .C = 0 := by
        simpa [hsum1, show 2 - T.τ - T.μ = 1 by linarith] using hinter
      have hBC : T.unitFoot .B = T.unitFoot .C := by rw [hB]; linear_combination -hAC0
      exact hinj.ne (by decide) hBC
    · rcases hunit_pair (T.norm_unitFoot .A) (T.norm_unitFoot .B)
        (by rw [norm_neg]; exact T.norm_unitFoot .C)
        (by rw [norm_neg]; exact T.norm_unitFoot .D) hAB_sum hAB0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · rw [T.foot_eq_radius_smul_unitFoot .C, T.foot_eq_radius_smul_unitFoot .A,
            show T.unitFoot .C = -T.unitFoot .A by linear_combination h1, smul_neg]
        · rw [T.foot_eq_radius_smul_unitFoot .D, T.foot_eq_radius_smul_unitFoot .B,
            show T.unitFoot .D = -T.unitFoot .B by linear_combination h2, smul_neg]
      · exfalso
        have hD : T.unitFoot .D = -T.unitFoot .A := by linear_combination h1
        have hC : T.unitFoot .C = -T.unitFoot .B := by linear_combination h2
        have hinter : (T.τ + 1 - T.μ) • T.unitFoot .A + (T.τ - 1 - T.μ) • T.unitFoot .B = 0 := by
          have h := T.sum_cWeight_mul_unitFoot
          have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
          rw [huniv] at h
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            or_self, not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A,
            RigidTable.cWeight_B, RigidTable.cWeight_C, RigidTable.cWeight_D, hC, hD] at h
          simp only [Complex.real_smul]
          push_cast at h ⊢
          linear_combination h
        have hnorm : |T.τ + 1 - T.μ| = |T.τ - 1 - T.μ| := by
          have h := congrArg norm (eq_neg_of_add_eq_zero_left hinter)
          rw [norm_neg, norm_smul, norm_smul, T.norm_unitFoot, T.norm_unitFoot, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs] at h
          exact h
        have hpos1 : 0 < T.τ + 1 - T.μ := by linarith [T.hτ.1, T.hμ.2]
        have hneg2 : T.τ - 1 - T.μ < 0 := by linarith [T.hτ.2, T.hμ.1]
        rw [abs_of_pos hpos1, abs_of_neg hneg2] at hnorm
        have htm : T.τ = T.μ := by linarith
        have hAB : T.unitFoot .A = T.unitFoot .B := by
          rw [htm] at hinter
          have : (1 : ℝ) • T.unitFoot .A + (-1 : ℝ) • T.unitFoot .B = 0 := by
            simpa [show T.μ + 1 - T.μ = 1 by ring, show T.μ - 1 - T.μ = -1 by ring] using hinter
          simpa [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] using this
        exact hinj.ne (by decide) hAB
  · intro hR
    obtain ⟨hC, hD⟩ := hR.unitFoot_C_D
    simp [RigidTable.symS1_eq, hC, hD]

/-- Reflection symmetry helper: if rotating `T`'s feet by `ω` (`‖ω‖ = 1`) produces a monic quartic
with real coefficients and constant term `ω⁴ s₄ = 1`, then `T` is an isosceles trapezoid
(including rectangles). -/
private theorem isIsoscelesTrapezoid_of_real_poly (T : RigidTable)
    {ω : ℂ} (hω : ‖ω‖ = 1)
    (hs1 : (ω * T.symS1).im = 0) (hs2 : (ω ^ 2 * T.symS2).im = 0)
    (hs3 : (ω ^ 3 * T.symS3).im = 0) (hs4 : ω ^ 4 * T.symS4 = 1) :
    T.IsIsoscelesTrapezoid := by
  let f : TableLeg → ℂ := fun E ↦ ω * T.unitFoot E
  have hf_norm : ∀ E, ‖f E‖ = 1 := fun E ↦ by simp [f, hω]
  have hf_inj : Function.Injective f := by
    intro E₁ E₂ h
    have hω0 : ω ≠ 0 := by intro h0; simp [h0] at hω
    have hu : T.unitFoot E₁ = T.unitFoot E₂ := mul_left_cancel₀ hω0 h
    exact T.foot_injective (by
      rw [T.foot_eq_radius_smul_unitFoot E₁, T.foot_eq_radius_smul_unitFoot E₂, hu])
  let P : Polynomial ℂ := ∏ E : TableLeg, (Polynomial.X - Polynomial.C (f E))
  have hP_eq : P = Polynomial.X ^ 4 - Polynomial.C (ω * T.symS1) * Polynomial.X ^ 3 +
      Polynomial.C (ω ^ 2 * T.symS2) * Polynomial.X ^ 2 -
      Polynomial.C (ω ^ 3 * T.symS3) * Polynomial.X + Polynomial.C (1 : ℂ) := by
    have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
    rw [← hs4]
    simp only [P, huniv, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.prod_singleton, f, RigidTable.symS1_eq,
      RigidTable.symS2_eq, RigidTable.symS3_eq, RigidTable.symS4_eq, map_add, map_mul, map_pow]
    ring
  have hP_real : ∀ z : ℂ, P.eval (star z) = star (P.eval z) := by
    intro z
    rw [hP_eq]
    have hc : ∀ c : ℂ, c.im = 0 → star c = c := fun c hc ↦
      Complex.ext (by simp) (by simp [hc])
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, star_add, star_sub, star_mul', star_pow, star_one,
      hc _ hs1, hc _ hs2, hc _ hs3]
  have hconj_mem : ∀ E : TableLeg, ∃ E' : TableLeg, f E' = star (f E) := by
    intro E
    have h0 : P.eval (star (f E)) = 0 := by
      rw [hP_real]
      have : P.eval (f E) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ E) (by simp)
      rw [this, star_zero]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨E', _, hE'⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hE'
    exact ⟨E', hE'.symm⟩
  have hrefl : ∀ {E₁ E₂ : TableLeg}, f E₁ = star (f E₂) →
      T.unitFoot E₁ = star ω ^ 2 * star (T.unitFoot E₂) := by
    intro E₁ E₂ h
    have h1 : ω * T.unitFoot E₁ = star ω * star (T.unitFoot E₂) := by
      simpa [f, star_mul', mul_comm] using h
    have h2 := congrArg (fun z : ℂ ↦ star ω * z) h1
    have hωs : star ω * ω = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
        Complex.ofReal_one]
    calc
      T.unitFoot E₁ = (star ω * ω) * T.unitFoot E₁ := by rw [hωs, one_mul]
      _ = star ω * (ω * T.unitFoot E₁) := by ring
      _ = star ω * (star ω * star (T.unitFoot E₂)) := h2
      _ = star ω ^ 2 * star (T.unitFoot E₂) := by ring
  have hfixed_pm : ∀ {E : TableLeg}, f E = star (f E) → f E = 1 ∨ f E = -1 := by
    intro E h
    have him : (f E).im = 0 := by
      have := congrArg Complex.im h; simp at this; linarith
    have hre2 : (f E).re ^ 2 = 1 := by
      have := complex_norm_sq_eq (f E)
      rw [hf_norm E, one_pow, him, zero_pow two_ne_zero, add_zero] at this
      exact this.symm
    rcases sq_eq_one_iff.mp hre2 with h1 | hm1
    · left; exact Complex.ext h1 him
    · right; exact Complex.ext hm1 (by simpa using him)
  have hprod : f .A * f .B * f .C * f .D = 1 := by
    have : ω ^ 4 * T.symS4 = f .A * f .B * f .C * f .D := by
      simp only [f, RigidTable.symS4_eq]; ring
    rw [← this]; exact hs4
  obtain ⟨sA, hsA⟩ := hconj_mem .A
  obtain ⟨sB, hsB⟩ := hconj_mem .B
  obtain ⟨sC, hsC⟩ := hconj_mem .C
  cases sA
  · exfalso
    have hApm := hfixed_pm hsA
    have hconj_prod : ∀ {u v : ℂ}, ‖u‖ = 1 → u = star v → u * v = 1 := by
      intro u v hu huv
      rw [huv, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show ‖v‖ = 1 by simpa [huv, Complex.star_def, Complex.norm_conj] using hu,
        one_pow, Complex.ofReal_one]
    cases sB
    · exact hf_inj.ne (show TableLeg.B ≠ TableLeg.A by decide)
        (by rw [← star_star (f .B), ← hsB, ← hsA])
    · have hAB_neg : f .A * f .B = -1 := by
        rcases hApm with hA1 | hAm1 <;> rcases hfixed_pm hsB with hB1 | hBm1
        · exact absurd (hA1.trans hB1.symm) (hf_inj.ne (by decide))
        · rw [hA1, hBm1]; norm_num
        · rw [hAm1, hB1]; norm_num
        · exact absurd (hAm1.trans hBm1.symm) (hf_inj.ne (by decide))
      have hCD_neg : f .C * f .D = -1 := by
        calc
          f .C * f .D = -((f .A * f .B) * (f .C * f .D)) := by rw [hAB_neg]; ring
          _ = -(f .A * f .B * f .C * f .D) := by ring
          _ = -1 := by rw [hprod]
      cases sC
      · exact hf_inj.ne (show TableLeg.C ≠ TableLeg.A by decide)
          (by rw [← star_star (f .C), ← hsC, ← hsA])
      · exact hf_inj.ne (show TableLeg.C ≠ TableLeg.B by decide)
          (by rw [← star_star (f .C), ← hsC, ← hsB])
      · rcases hfixed_pm hsC with hC1 | hCm1 <;> rcases hApm with hA1 | hAm1
        · exact hf_inj.ne (by decide) (hC1.trans hA1.symm)
        · rcases hfixed_pm hsB with hB1 | hBm1
          · exact hf_inj.ne (by decide) (hC1.trans hB1.symm)
          · exact hf_inj.ne (by decide) (hAm1.trans hBm1.symm)
        · rcases hfixed_pm hsB with hB1 | hBm1
          · exact hf_inj.ne (by decide) (hA1.trans hB1.symm)
          · exact hf_inj.ne (by decide) (hCm1.trans hBm1.symm)
        · exact hf_inj.ne (by decide) (hCm1.trans hAm1.symm)
      · have hCD1 : f .C * f .D = 1 := by
          rw [mul_comm]; exact hconj_prod (hf_norm .D) hsC
        rw [hCD1] at hCD_neg; norm_num at hCD_neg
    · have hBC1 : f .B * f .C = 1 := by
        rw [mul_comm]; exact hconj_prod (hf_norm .C) hsB
      have hAD1 : f .A * f .D = 1 := by
        calc
          f .A * f .D = (f .A * f .D) * (f .B * f .C) := by rw [hBC1, mul_one]
          _ = f .A * f .B * f .C * f .D := by ring
          _ = 1 := hprod
      rcases hApm with hA1 | hAm1
      · rw [hA1, one_mul] at hAD1; exact hf_inj.ne (by decide) (hA1.trans hAD1.symm)
      · rw [hAm1, neg_one_mul] at hAD1
        exact hf_inj.ne (by decide) (hAm1.trans (neg_eq_iff_eq_neg.mp hAD1).symm)
    · have hBD1 : f .B * f .D = 1 := by
        rw [mul_comm]; exact hconj_prod (hf_norm .D) hsB
      have hAC1 : f .A * f .C = 1 := by
        calc
          f .A * f .C = (f .A * f .C) * (f .B * f .D) := by rw [hBD1, mul_one]
          _ = f .A * f .B * f .C * f .D := by ring
          _ = 1 := hprod
      rcases hApm with hA1 | hAm1
      · rw [hA1, one_mul] at hAC1; exact hf_inj.ne (by decide) (hA1.trans hAC1.symm)
      · rw [hAm1, neg_one_mul] at hAC1
        exact hf_inj.ne (by decide) (hAm1.trans (neg_eq_iff_eq_neg.mp hAC1).symm)
  · have hAB1 : f .A * f .B = 1 := by
      rw [hsA, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .A, one_pow,
        Complex.ofReal_one]
    have hCD1 : f .C * f .D = 1 := by
      calc
        f .C * f .D = (f .A * f .B) * (f .C * f .D) := by rw [hAB1, one_mul]
        _ = f .A * f .B * f .C * f .D := by ring
        _ = 1 := hprod
    have hDC : f .D = star (f .C) := by
      have hC1 : f .C * star (f .C) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .C, one_pow,
          Complex.ofReal_one]
      have hCne : f .C ≠ 0 := by intro h0; simp [h0] at hC1
      exact mul_left_cancel₀ hCne (hCD1.trans hC1.symm)
    exact ⟨star ω ^ 2, by simp [hω], Or.inl ⟨hrefl hsA, hrefl hDC⟩⟩
  · exfalso
    have hAC1 : f .A * f .C = 1 := by
      rw [hsA, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .A, one_pow,
        Complex.ofReal_one]
    have hBD1 : f .B * f .D = 1 := by
      calc
        f .B * f .D = (f .A * f .C) * (f .B * f .D) := by rw [hAC1, one_mul]
        _ = f .A * f .B * f .C * f .D := by ring
        _ = 1 := hprod
    have hDB : f .D = star (f .B) := by
      have hB1 : f .B * star (f .B) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .B, one_pow,
          Complex.ofReal_one]
      have hBne : f .B ≠ 0 := by intro h0; simp [h0] at hB1
      exact mul_left_cancel₀ hBne (hBD1.trans hB1.symm)
    have hre1 : (f .A - f .C).re = 0 := by rw [hsA]; simp
    have hre2 : (f .B - f .D).re = 0 := by rw [hDB]; simp
    have hcross0 : (star (f .A - f .C) * (f .B - f .D)).im = 0 := by
      rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hre1, hre2]; ring
    have hcross_eq : (star (f .A - f .C) * (f .B - f .D)).im =
        (star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im := by
      have hω1 : star ω * ω = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
          Complex.ofReal_one]
      have : star (f .A - f .C) * (f .B - f .D) =
          (star ω * ω) * (star (T.unitFoot .A - T.unitFoot .C) *
            (T.unitFoot .B - T.unitFoot .D)) := by
        simp only [f, ← mul_sub, star_mul']; ring
      rw [this, hω1, one_mul]
    rw [hcross_eq] at hcross0
    have hne := T.diag_cross_ne_zero
    rw [T.foot_eq_radius_smul_unitFoot .A, T.foot_eq_radius_smul_unitFoot .C,
      T.foot_eq_radius_smul_unitFoot .B, T.foot_eq_radius_smul_unitFoot .D,
      ← smul_sub, ← smul_sub] at hne
    apply hne
    have hscale : star (T.radius • (T.unitFoot .A - T.unitFoot .C)) *
        (T.radius • (T.unitFoot .B - T.unitFoot .D)) =
        ((T.radius ^ 2 : ℝ) : ℂ) *
          (star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)) := by
      simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_pow]; ring
    rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcross0]
    ring
  · have hAD1 : f .A * f .D = 1 := by
      rw [hsA, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .A, one_pow,
        Complex.ofReal_one]
    have hBC1 : f .B * f .C = 1 := by
      calc
        f .B * f .C = (f .A * f .D) * (f .B * f .C) := by rw [hAD1, one_mul]
        _ = f .A * f .B * f .C * f .D := by ring
        _ = 1 := hprod
    have hCB : f .C = star (f .B) := by
      have hB1 : f .B * star (f .B) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm .B, one_pow,
          Complex.ofReal_one]
      have hBne : f .B ≠ 0 := by intro h0; simp [h0] at hB1
      exact mul_left_cancel₀ hBne (hBC1.trans hB1.symm)
    exact ⟨star ω ^ 2, by simp [hω], Or.inr ⟨hrefl hsA, hrefl hCB⟩⟩

/-- Every unit complex number has a 4th root on the unit circle. -/
private theorem exists_fourth_root_unit (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ 4 = z := by
  refine ⟨rot (Complex.arg z / 4), norm_rot _, ?_⟩
  rw [rot_eq, ← Complex.exp_nat_mul]
  have h1 : ((4 : ℕ) : ℂ) * (((Complex.arg z / 4 : ℝ) : ℂ) * Complex.I) =
      (Complex.arg z : ℂ) * Complex.I := by push_cast; ring
  rw [h1]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

/-- When `ω ^ 4 * T.symS4 = 1` and `ω * T.symS1` is either real or purely imaginary, multiplying
`ω` by `1` or `i` gives a real rotated quartic with constant term `1`, so `T` is an isosceles
trapezoid. -/
private theorem isIsoscelesTrapezoid_of_real_or_imag (T : RigidTable)
    {ω : ℂ} (hω : ‖ω‖ = 1) (hs4 : ω ^ 4 * T.symS4 = 1)
    (hri : (ω * T.symS1).im = 0 ∨ (ω * T.symS1).re = 0) :
    T.IsIsoscelesTrapezoid := by
  obtain ⟨_, hds1, hds2, _⟩ := T.star_symS_eq
  have h_apply : ∀ {u : ℂ}, ‖u‖ = 1 → u ^ 4 * T.symS4 = 1 → (u * T.symS1).im = 0 →
      T.IsIsoscelesTrapezoid := by
    intro u hu hu4 hus1
    have hu_inv : star u = u⁻¹ := (inv_eq_of_mul_eq_one_right (by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
        Complex.ofReal_one])).symm
    have hs4u : T.symS4⁻¹ = u ^ 4 := inv_eq_of_mul_eq_one_left hu4
    have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
    have hus2 : (u ^ 2 * T.symS2).im = 0 := by
      have hst : star (u ^ 2 * T.symS2) = u ^ 2 * T.symS2 := by
        rw [star_mul', star_pow, hu_inv, hds2, div_eq_mul_inv, hs4u]
        field_simp [hu_ne]
      have := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hus3 : (u ^ 3 * T.symS3).im = 0 := by
      have hst : star (u * T.symS1) = u * T.symS1 :=
        Complex.ext (by simp) (by simp only [Complex.star_def, Complex.conj_im, hus1, neg_zero])
      have h31 : u ^ 3 * T.symS3 = star (u * T.symS1) := by
        rw [star_mul', hu_inv, hds1, div_eq_mul_inv, hs4u]
        field_simp [hu_ne]
      rw [h31, hst]; exact hus1
    exact isIsoscelesTrapezoid_of_real_poly T hu hus1 hus2 hus3 hu4
  rcases hri with him | hre
  · exact h_apply hω hs4 him
  · apply h_apply (u := Complex.I * ω) (by simp [hω])
    · rw [mul_pow, show Complex.I ^ 4 = 1 by ring_nf; simp, one_mul]; exact hs4
    · simp [mul_assoc, hre]

/-- Lemma 5.3(f) (`4 ∈ 𝒦`): `4 ∈ 𝒦 ↔ s₂ = s₁²`, and then `T` is an isosceles trapezoid (or
rectangle). -/
theorem RigidTable.four_mem_degenerateModes_iff (T : RigidTable) :
    ((4 : ℤ) ∈ T.degenerateModes ↔ T.symS2 = T.symS1 ^ 2) ∧
      ((4 : ℤ) ∈ T.degenerateModes → T.IsIsoscelesTrapezoid) := by
  have hiff : (4 : ℤ) ∈ T.degenerateModes ↔ T.symS2 = T.symS1 ^ 2 := by
    have h := T.mem_degenerateModes_iff_modByMonic 4
    norm_num at h
    rw [h, T.modByMonic_X_pow_five_coeff3]
  refine ⟨hiff, fun h4 ↦ ?_⟩
  have hs2 := hiff.mp h4
  obtain ⟨hs4n, _, hds2, _⟩ := T.star_symS_eq
  obtain ⟨ω, hω, hω4⟩ := exists_fourth_root_unit T.symS4⁻¹ (by simp [hs4n])
  have hωs4 : ω ^ 4 * T.symS4 = 1 := by
    rw [hω4, inv_mul_cancel₀ (by intro h; rw [h, norm_zero] at hs4n; norm_num at hs4n)]
  have hω_inv : star ω = ω⁻¹ := (inv_eq_of_mul_eq_one_right (by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
      Complex.ofReal_one])).symm
  have hω_ne : ω ≠ 0 := by intro h; simp [h] at hω
  have hreal_sq : ((ω * T.symS1) ^ 2).im = 0 := by
    have hst : star (ω ^ 2 * T.symS2) = ω ^ 2 * T.symS2 := by
      rw [star_mul', star_pow, hω_inv, hds2, div_eq_mul_inv, ← hω4]
      field_simp [hω_ne]
    have heq : (ω * T.symS1) ^ 2 = ω ^ 2 * T.symS2 := by rw [hs2]; ring
    rw [heq]
    have := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hri : (ω * T.symS1).im = 0 ∨ (ω * T.symS1).re = 0 := by
    have hsq : ((ω * T.symS1) ^ 2).im = 2 * (ω * T.symS1).re * (ω * T.symS1).im := by
      rw [sq, Complex.mul_im]; ring
    have hmul : (ω * T.symS1).re * (ω * T.symS1).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hr | hi
    · exact Or.inr hr
    · exact Or.inl hi
  exact isIsoscelesTrapezoid_of_real_or_imag T hω hωs4 hri

/-- The family of trigonometric functions `G_χ(θ) = 2 cos(2θ) - 2 cos(θ + χ) + cos(2χ)`
from Lemma 5.3(f) (`§5.3`). -/
@[expose]
noncomputable def familyG (χ θ : ℝ) : ℝ :=
  2 * Real.cos (2 * θ) - 2 * Real.cos (θ + χ) + Real.cos (2 * χ)

/-- Lemma 5.3(f) (`5 ∈ 𝒦`): `5 ∈ 𝒦 ↔ s₃ = 2 s₁ s₂ - s₁³`, and then up to rotations and
reflections `T` is either an isosceles trapezoid (or rectangle), or its unit feet are the four
zeros of `G_χ(θ) = 2 cos(2θ) - 2 cos(θ + χ) + cos(2χ)` for some `χ ∈ (0, π/4]`. -/
theorem RigidTable.five_mem_degenerateModes_iff (T : RigidTable) :
    ((5 : ℤ) ∈ T.degenerateModes ↔ T.symS3 = 2 * T.symS1 * T.symS2 - T.symS1 ^ 3) ∧
      ((5 : ℤ) ∈ T.degenerateModes →
        T.IsIsoscelesTrapezoid ∨
          ∃ (ω : ℂ) (χ : ℝ), ‖ω‖ = 1 ∧ χ ∈ Set.Ioc (0 : ℝ) (Real.pi / 4) ∧
            ∀ E : TableLeg, ∃ θ : ℝ,
              (ω * T.unitFoot E = rot θ ∨ ω * star (T.unitFoot E) = rot θ) ∧
              familyG χ θ = 0) := by
  have hiff : (5 : ℤ) ∈ T.degenerateModes ↔ T.symS3 = 2 * T.symS1 * T.symS2 - T.symS1 ^ 3 := by
    have h := T.mem_degenerateModes_iff_modByMonic 5
    norm_num at h
    rw [h, T.modByMonic_X_pow_six_coeff3]
  refine ⟨hiff, fun h5 ↦ ?_⟩
  have hs3 := hiff.mp h5
  by_cases hs1_zero : T.symS1 = 0
  · exact Or.inl ((T.three_mem_degenerateModes_iff.2.mp hs1_zero).isIsoscelesTrapezoid)
  · obtain ⟨hs4n, hds1, hds2, _⟩ := T.star_symS_eq
    obtain ⟨ω, hω, hω4⟩ := exists_fourth_root_unit T.symS4⁻¹ (by simp [hs4n])
    have hωs4 : ω ^ 4 * T.symS4 = 1 := by
      rw [hω4, inv_mul_cancel₀ (by intro h; rw [h, norm_zero] at hs4n; norm_num at hs4n)]
    have hω_inv : star ω = ω⁻¹ := (inv_eq_of_mul_eq_one_right (by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
        Complex.ofReal_one])).symm
    have hω_ne : ω ≠ 0 := by intro h; simp [h] at hω
    set u1 : ℂ := ω * T.symS1
    set u2 : ℂ := ω ^ 2 * T.symS2
    set u3 : ℂ := ω ^ 3 * T.symS3
    have hu1_ne : u1 ≠ 0 := mul_ne_zero hω_ne hs1_zero
    have hu3_eq : u3 = star u1 := by
      simp only [u3, u1, star_mul', hω_inv, hds1, div_eq_mul_inv, ← hω4]
      field_simp [hω_ne]
    have hu2_real : u2.im = 0 := by
      have hst : star u2 = u2 := by
        simp only [u2, star_mul', star_pow, hω_inv, hds2, div_eq_mul_inv, ← hω4]
        field_simp [hω_ne]
      have := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hrel : star u1 = u1 * (2 * u2 - u1 ^ 2) := by
      rw [← hu3_eq]
      simp only [u1, u2, u3, hs3]
      ring
    set ρ : ℝ := ‖u1‖
    have hρ_pos : 0 < ρ := norm_pos_iff.mpr hu1_ne
    set χ0 : ℝ := Complex.arg u1
    have hu1_polar : u1 = (ρ : ℂ) * rot χ0 := by
      simp [rot_eq, ρ, χ0]
    have h2u2 : 2 * u2 = u1 ^ 2 + star u1 / u1 := by
      have h : 2 * u2 - u1 ^ 2 = star u1 / u1 :=
        (eq_div_iff hu1_ne).mpr (by rw [mul_comm]; exact hrel.symm)
      linear_combination h
    have him_eq : (ρ ^ 2 - 1) * Real.sin (2 * χ0) = 0 := by
      have h1 : star u1 / u1 = rot (-(2 * χ0)) := by
        rw [hu1_polar, star_mul', ← rot_neg, Complex.star_def, Complex.conj_ofReal]
        have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
        rw [mul_div_mul_left _ _ hρc, div_eq_mul_inv,
          show (rot χ0)⁻¹ = rot (-χ0) from inv_eq_of_mul_eq_one_right (by
            rw [← rot_add, add_neg_cancel, rot_zero]), ← rot_add]
        congr 1; ring
      have h2 : u1 ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) * rot (2 * χ0) := by
        rw [hu1_polar, mul_pow, Complex.ofReal_pow, sq (rot χ0), ← rot_add, ← two_mul]
      rw [h1, h2] at h2u2
      have him := congrArg Complex.im h2u2
      have him' : (2 * u2).im = 0 := by simp [hu2_real]
      rw [him'] at him
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, rot_eq, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
      linarith
    rcases mul_eq_zero.mp him_eq with hρ1 | hsin0
    · have hρ_eq : ρ = 1 := by nlinarith
      have hu1_rot : u1 = rot χ0 := by rw [hu1_polar, hρ_eq, Complex.ofReal_one, one_mul]
      have hu2_cos : u2 = (Real.cos (2 * χ0) : ℂ) := by
        have h1 : star u1 / u1 = rot (-(2 * χ0)) := by
          rw [hu1_rot, ← rot_neg, div_eq_mul_inv,
            show (rot χ0)⁻¹ = rot (-χ0) from inv_eq_of_mul_eq_one_right (by
              rw [← rot_add, add_neg_cancel, rot_zero]), ← rot_add]
          congr 1; ring
        have h2 : u1 ^ 2 = rot (2 * χ0) := by
          rw [hu1_rot, sq, ← rot_add, ← two_mul]
        rw [h1, h2] at h2u2
        apply Complex.ext
        · have hre := congrArg Complex.re h2u2
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
            Complex.add_re, rot_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hre
          simp only [Complex.ofReal_re]; linarith
        · simp only [Complex.ofReal_im, hu2_real]
      by_cases hsin_z : Real.sin (2 * χ0) = 0
      · have hri : u1.im = 0 ∨ u1.re = 0 := by
          rw [hu1_rot, rot_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          have h := Real.sin_two_mul χ0
          rw [hsin_z] at h
          have hmul : Real.sin χ0 * Real.cos χ0 = 0 := by linarith
          exact mul_eq_zero.mp hmul
        exact Or.inl (isIsoscelesTrapezoid_of_real_or_imag T hω hωs4 hri)
      · have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
        let m : ℤ := ⌊χ0 / (Real.pi / 2)⌋
        let α : ℝ := χ0 - (m : ℝ) * (Real.pi / 2)
        have hα0 : 0 ≤ α := by
          have := (le_div_iff₀ hpi2).mp (Int.floor_le (χ0 / (Real.pi / 2)))
          simp only [α, m]; linarith
        have hα_lt : α < Real.pi / 2 := by
          have := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (χ0 / (Real.pi / 2)))
          simp only [α, m]; linarith
        have hα_pos : 0 < α := by
          refine lt_of_le_of_ne hα0 ?_
          intro h0
          apply hsin_z
          have hχ : 2 * χ0 = (m : ℝ) * Real.pi := by simp only [α] at h0; linarith
          rw [hχ, Real.sin_int_mul_pi]
        have hG_of_root : ∀ {z : ℂ} {χr : ℝ}, ‖z‖ = 1 →
            z ^ 4 - rot χr * z ^ 3 + (Real.cos (2 * χr) : ℂ) * z ^ 2 -
              rot (-χr) * z + 1 = 0 →
            ∃ θ : ℝ, z = rot θ ∧ familyG χr θ = 0 := by
          intro z χr hz hroot
          refine ⟨Complex.arg z, ?_, ?_⟩
          · have h := Complex.norm_mul_exp_arg_mul_I z
            rw [hz, Complex.ofReal_one, one_mul] at h
            exact h.symm
          · set θ := Complex.arg z
            have hz_rot : z = rot θ := by
              have h := Complex.norm_mul_exp_arg_mul_I z
              rw [hz, Complex.ofReal_one, one_mul] at h
              exact h.symm
            rw [hz_rot] at hroot
            have hmul := congrArg (fun w : ℂ ↦ rot (-(2 * θ)) * w) hroot
            simp only [mul_zero] at hmul
            have hre := congrArg Complex.re hmul
            have hpow : ∀ n : ℕ, rot θ ^ n = rot (n * θ) := by
              intro n; rw [rot_eq, rot_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
            rw [hpow 4, hpow 3, hpow 2,
              show ((4 : ℕ) : ℝ) = 4 by norm_num,
              show ((3 : ℕ) : ℝ) = 3 by norm_num,
              show ((2 : ℕ) : ℝ) = 2 by norm_num] at hre
            have hsimp : rot (-(2 * θ)) *
                (rot (4 * θ) - rot χr * rot (3 * θ) + (Real.cos (2 * χr) : ℂ) * rot (2 * θ) -
                  rot (-χr) * rot θ + 1) =
                rot (2 * θ) - rot (θ + χr) + (Real.cos (2 * χr) : ℂ) -
                  rot (-(θ + χr)) + rot (-(2 * θ)) := by
              have e1 : rot (-(2 * θ)) * rot (4 * θ) = rot (2 * θ) := by
                rw [← rot_add]; congr 1; ring
              have e2 : rot (-(2 * θ)) * (rot χr * rot (3 * θ)) = rot (θ + χr) := by
                rw [← mul_assoc, ← rot_add, ← rot_add]; congr 1; ring
              have e3 : rot (-(2 * θ)) * ((Real.cos (2 * χr) : ℂ) * rot (2 * θ)) =
                  (Real.cos (2 * χr) : ℂ) := by
                rw [mul_left_comm, ← rot_add, neg_add_cancel, rot_zero, mul_one]
              have e4 : rot (-(2 * θ)) * (rot (-χr) * rot θ) = rot (-(θ + χr)) := by
                rw [← mul_assoc, ← rot_add, ← rot_add]; congr 1; ring
              linear_combination e1 - e2 + e3 - e4
            rw [hsimp] at hre
            simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re, rot_eq,
              Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hre
            rw [familyG]; linarith
        have hroot_ω : ∀ E : TableLeg,
            (ω * T.unitFoot E) ^ 4 - rot χ0 * (ω * T.unitFoot E) ^ 3 +
              (Real.cos (2 * χ0) : ℂ) * (ω * T.unitFoot E) ^ 2 -
              rot (-χ0) * (ω * T.unitFoot E) + 1 = 0 := by
          intro E
          have h0 := T.footPoly_eval_unitFoot E
          rw [T.footPoly_eq] at h0
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
          have hm := congrArg (fun z : ℂ ↦ ω ^ 4 * z) h0
          simp only [mul_zero] at hm
          have h3 : u3 = rot (-χ0) := by rw [hu3_eq, hu1_rot, rot_neg]
          have heq : ω ^ 4 * (T.unitFoot E ^ 4 - T.symS1 * T.unitFoot E ^ 3 +
              T.symS2 * T.unitFoot E ^ 2 - T.symS3 * T.unitFoot E + T.symS4) =
              (ω * T.unitFoot E) ^ 4 - u1 * (ω * T.unitFoot E) ^ 3 +
              u2 * (ω * T.unitFoot E) ^ 2 - u3 * (ω * T.unitFoot E) + (ω ^ 4 * T.symS4) := by
            simp only [u1, u2, u3]; ring
          rw [heq, hu1_rot, hu2_cos, h3, hωs4] at hm
          exact hm
        right
        let rm : ℂ := rot (-((m : ℝ) * (Real.pi / 2)))
        have hrm_norm : ‖rm‖ = 1 := norm_rot _
        have hrm4 : rm ^ 4 = 1 := by
          simp only [rm, rot_eq]
          rw [← Complex.exp_nat_mul]
          have : ((4 : ℕ) : ℂ) * ((-((m : ℝ) * (Real.pi / 2)) : ℝ) * Complex.I) =
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
        have hrm_rot : rm * rot χ0 = rot α := by
          simp only [rm]; rw [← rot_add]; congr 1; simp only [α]; ring
        have hrm_cos : Real.cos (2 * χ0) = (-1 : ℝ) ^ m * Real.cos (2 * α) := by
          have h2 : 2 * χ0 = 2 * α + (m : ℝ) * Real.pi := by simp only [α]; ring
          rw [h2, Real.cos_add_int_mul_pi]
        have hrm2 : rm ^ 2 = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
          simp only [rm]
          rw [sq, ← rot_add]
          have harg : -((m : ℝ) * (Real.pi / 2)) + -((m : ℝ) * (Real.pi / 2)) =
              ((-m : ℤ) : ℝ) * Real.pi := by push_cast; ring
          rw [harg, rot_eq]
          apply Complex.ext
          · simp only [Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Real.cos_int_mul_pi,
              zpow_neg]
            have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_zpow]; norm_num
            exact inv_eq_of_mul_eq_one_right h1
          · simp only [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Real.sin_int_mul_pi]
        have hroot_α : ∀ E : TableLeg,
            (rm * ω * T.unitFoot E) ^ 4 - rot α * (rm * ω * T.unitFoot E) ^ 3 +
              (Real.cos (2 * α) : ℂ) * (rm * ω * T.unitFoot E) ^ 2 -
              rot (-α) * (rm * ω * T.unitFoot E) + 1 = 0 := by
          intro E
          have h := congrArg (fun z : ℂ ↦ rm ^ 4 * z) (hroot_ω E)
          simp only [mul_zero] at h
          have hrm_neg : rm ^ 3 * rot (-χ0) = rot (-α) := by
            have hrm_inv : rm ^ 3 = rm⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
            have hinv_rot : rm⁻¹ = rot ((m : ℝ) * (Real.pi / 2)) := by
              simp only [rm]
              exact inv_eq_of_mul_eq_one_right (by rw [← rot_add, neg_add_cancel, rot_zero])
            rw [hrm_inv, hinv_rot, ← rot_add]; congr 1; simp only [α]; ring
          have hrm2_cos : rm ^ 2 * (Real.cos (2 * χ0) : ℂ) = (Real.cos (2 * α) : ℂ) := by
            rw [hrm2, hrm_cos, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
            have : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
              rw [← mul_zpow]; norm_num
            rw [this, Complex.ofReal_one, one_mul]
          have heq : rm ^ 4 * ((ω * T.unitFoot E) ^ 4 - rot χ0 * (ω * T.unitFoot E) ^ 3 +
              (Real.cos (2 * χ0) : ℂ) * (ω * T.unitFoot E) ^ 2 -
              rot (-χ0) * (ω * T.unitFoot E) + 1) =
              (rm * ω * T.unitFoot E) ^ 4 - (rm * rot χ0) * (rm * ω * T.unitFoot E) ^ 3 +
              (rm ^ 2 * (Real.cos (2 * χ0) : ℂ)) * (rm * ω * T.unitFoot E) ^ 2 -
              (rm ^ 3 * rot (-χ0)) * (rm * ω * T.unitFoot E) + rm ^ 4 := by ring
          rw [heq, hrm_rot, hrm2_cos, hrm_neg, hrm4] at h
          exact h
        by_cases hα_le : α ≤ Real.pi / 4
        · refine ⟨rm * ω, α, by simp [hrm_norm, hω], ⟨hα_pos, hα_le⟩, fun E ↦ ?_⟩
          obtain ⟨θ, hθ, hG⟩ := hG_of_root (by simp [hrm_norm, hω]) (hroot_α E)
          exact ⟨θ, Or.inl (by simpa [mul_assoc] using hθ), hG⟩
        · set χ := Real.pi / 2 - α
          have hχ_mem : χ ∈ Set.Ioc (0 : ℝ) (Real.pi / 4) :=
            ⟨by simp only [χ]; linarith, by simp only [χ]; linarith⟩
          let ω' : ℂ := Complex.I * star (rm * ω)
          have hω'_norm : ‖ω'‖ = 1 := by simp [ω', hrm_norm, hω]
          refine ⟨ω', χ, hω'_norm, hχ_mem, fun E ↦ ?_⟩
          have hconj := congrArg star (hroot_α E)
          simp only [star_zero, star_add, star_sub, star_mul', star_pow, star_one, ← rot_neg,
            neg_neg, Complex.star_def, Complex.conj_ofReal] at hconj
          set w : ℂ := ω' * star (T.unitFoot E)
          have hw_eq : w = Complex.I * star (rm * ω * T.unitFoot E) := by
            simp only [w, ω', star_mul']; ring
          have hI_rot : Complex.I * rot (-α) = rot χ := by
            have hI : Complex.I = rot (Real.pi / 2) := by
              apply Complex.ext <;> simp [rot_eq]
            rw [hI, ← rot_add]; congr 1
          have hI_neg : Complex.I ^ 3 * rot α = rot (-χ) := by
            have hI3 : Complex.I ^ 3 = rot (-(Real.pi / 2)) := by
              rw [rot_neg, show rot (Real.pi / 2) = Complex.I by
                apply Complex.ext <;> simp [rot_eq]]
              simp [pow_succ]
            rw [hI3, ← rot_add]; congr 1; simp only [χ]; ring
          have hcos_χ : Real.cos (2 * χ) = -Real.cos (2 * α) := by
            rw [show 2 * χ = Real.pi - 2 * α by simp only [χ]; ring, Real.cos_pi_sub]
          have hroot_w : w ^ 4 - rot χ * w ^ 3 + (Real.cos (2 * χ) : ℂ) * w ^ 2 -
              rot (-χ) * w + 1 = 0 := by
            rw [hw_eq, ← hI_rot, ← hI_neg, hcos_χ, Complex.ofReal_neg]
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
            have heq : (Complex.I * star (rm * ω * T.unitFoot E)) ^ 4 -
                Complex.I * rot (-α) * (Complex.I * star (rm * ω * T.unitFoot E)) ^ 3 +
                -(Real.cos (2 * α) : ℂ) * (Complex.I * star (rm * ω * T.unitFoot E)) ^ 2 -
                Complex.I ^ 3 * rot α * (Complex.I * star (rm * ω * T.unitFoot E)) + 1 =
                star (rm * ω * T.unitFoot E) ^ 4 -
                rot (-α) * star (rm * ω * T.unitFoot E) ^ 3 +
                (Real.cos (2 * α) : ℂ) * star (rm * ω * T.unitFoot E) ^ 2 -
                rot α * star (rm * ω * T.unitFoot E) + 1 := by
              linear_combination
                (star (rm * ω * T.unitFoot E) ^ 4 - rot (-α) * star (rm * ω * T.unitFoot E) ^ 3 -
                  rot α * star (rm * ω * T.unitFoot E)) * hI4 -
                (Real.cos (2 * α) : ℂ) * star (rm * ω * T.unitFoot E) ^ 2 * hI2
            rw [heq]
            simpa [Complex.star_def, mul_comm] using hconj
          obtain ⟨θ, hθ, hG⟩ := hG_of_root (by simp [w, hω'_norm]) hroot_w
          exact ⟨θ, Or.inr hθ, hG⟩
    · have hri : u1.im = 0 ∨ u1.re = 0 := by
        simp only [hu1_polar, rot_eq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        have h := Real.sin_two_mul χ0
        rw [hsin0] at h
        have hmul : Real.sin χ0 * Real.cos χ0 = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hs | hc
        · exact Or.inl (by simp [hs])
        · exact Or.inr (by simp [hc])
      exact Or.inl (isIsoscelesTrapezoid_of_real_or_imag T hω hωs4 hri)

/-- Lemma 5.3(f) (equal diagonals corollary): if `2 ≤ k ≤ 4` and `k ∈ 𝒦`,
then `T.diag1 = T.diag2`. -/
theorem RigidTable.diag_eq_of_degenerateMode_le_four (T : RigidTable) {k : ℤ}
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hmem : k ∈ T.degenerateModes) :
    T.diag1 = T.diag2 := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd hmem T.modeMultiplier_two_ne_zero
  · exact ((T.three_mem_degenerateModes_iff.2.mp
      (T.three_mem_degenerateModes_iff.1.mp hmem)).isIsoscelesTrapezoid).diag_eq
  · exact (T.four_mem_degenerateModes_iff.2 hmem).diag_eq

theorem familyG_eq (χ θ : ℝ) :
    familyG χ θ = 2 * Real.cos (2 * θ) - 2 * Real.cos (θ + χ) + Real.cos (2 * χ) := rfl

end Papers.arxiv_2004_09260
