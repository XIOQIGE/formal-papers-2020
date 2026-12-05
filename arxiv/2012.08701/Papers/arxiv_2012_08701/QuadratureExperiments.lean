module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory V. Frontin, Gage S. Walters, Freddie
   D. Witherden, Carl W. Lee, David M. Williams, David L. Darmofal, "Foundations of space-time
   finite element methods: polytopes, interpolation, and integration", arXiv:2012.08701,
   https://arxiv.org/abs/2012.08701. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08701.QuadratureRules

/-!
# Numerical Experiments and Convergence Analysis on 4D Elements (`Section 6`)

This module formalizes Section 6 (*Numerical Experiments*, `main.tex` lines 750–899) of
Frontin, Walters, Witherden, Lee, Williams, and Darmofal (`arXiv:2012.08701`):

1. **Solitary-element polynomial integration (`Section 6.1`)**: exact Beta and
   simplex monomial formulas `I_{g_{rstv}} = ∫_κ x₁^r x₂^s x₃^t x₄^v dx` on the unit 4-cube
   `[0, 1]^4`, the unit tetrahedral prism `Δ₃ × [0, 1]`, and the unit pentatope `Δ₄`, together with
   exact polynomial quadrature `J = J_∞` whenever `𝒫 ≤ 𝒬`.
2. **Source erratum in Section 6.1, line 777 (`tetPrism_monomial_erratum_counterexample`)**:
`main.tex` line 777
   prints `s! t! v! / ((r + 1)(s + t + v + 3)!)` for the tetrahedral prism monomial integral,
   swapping the prismatic coordinate `v` (`t`-axis) with `r` (`x`-axis). At `(r, s, t, v) =
   (1, 0, 0, 0)`, the true integral over `Δ₃ × [0, 1]` is `1 / 24`, whereas the printed formula
   yields `1 / 12`.
3. **Multi-element grids and `O(h^{𝒬 + 1})` quadrature convergence (`Section 6.2`)**: element
   counts `m^4`, `3! m^4`, `4! m^4` on `Ω = [0, 1]^4`, characteristic grid length
   `h = (|Ω| / N_elem)^{1/4}`, composite affine-cell quadrature error bound `O(h^{𝒬 + 1})` via
   multivariate Taylor approximation, and `C^∞` regularity of the three transcendental test
   functions `f₁`, `f₂`, `f₃`.
-/

@[expose] public section

namespace Papers.arxiv_2012_08701

open scoped BigOperators
open MeasureTheory

/-! ### 1. Beta / Simplex Monomial Integrals and Solitary-Element Polynomial Exactness -/

section SolitaryElementPolynomials

/-- Evaluation of a 4-variable polynomial `p` on `EuclideanSpace ℝ (Fin 4)` (`main.tex` line
760). -/
def evalPoly4 (p : MvPolynomial (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  MvPolynomial.eval (x : Fin 4 → ℝ) p

@[simp]
theorem evalPoly4_def (p : MvPolynomial (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    evalPoly4 p x = MvPolynomial.eval (x : Fin 4 → ℝ) p := rfl

/-- Exactness of solitary-element polynomial integration (`main.tex` line 809):
any quadrature rule exact on polynomials of total degree `≤ qOrder` over a compact domain `Ω`
reproduces the exact integral `J = J_∞` for every polynomial of total degree `pOrder ≤ qOrder`. -/
theorem quadrature_poly_exact {N : ℕ} {Q : QuadratureRule N}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {qOrder pOrder : ℕ}
    (hQ : Q.IsExactOnPoly Ω qOrder) (hpq : pOrder ≤ qOrder)
    {p : MvPolynomial (Fin 4) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ pOrder) :
    Q.eval (evalPoly4 p) = ∫ x in Ω, evalPoly4 p x :=
  (QuadratureRule.isExactOn_iff Q Ω (evalPoly4 p)).mp
    (hQ p (MvPolynomial.restrictTotalDegree_mono (Fin 4) ℝ hpq hp))

/-- One-dimensional Beta-function interval integral on `[0, a]`:
`∫ x in 0..a, x^m * (a - x)^n = a^(m + n + 1) * (m! * n! / (m + n + 1)!)`. -/
theorem intervalIntegral_pow_mul_sub_pow (m n : ℕ) (a : ℝ) :
    ∫ x in (0 : ℝ)..a, x ^ m * (a - x) ^ n =
      a ^ (m + n + 1) * (((m.factorial * n.factorial : ℕ) : ℝ) / ((m + n + 1).factorial : ℝ)) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add]
    have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) a
      (a := (0 : ℝ)) (b := a)
    rw [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at hsub
    rw [hsub]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [hfac, Nat.cast_add, Nat.cast_one]
    field_simp [hne, hn1]
  | succ m ih =>
    let u : ℝ → ℝ := fun x ↦ x ^ (m + 1)
    let u' : ℝ → ℝ := fun x ↦ ((m + 1 : ℕ) : ℝ) * x ^ m
    let v : ℝ → ℝ := fun x ↦ -((a - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
    let v' : ℝ → ℝ := fun x ↦ (a - x) ^ n
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt u (u' x) x := by
      intro x _
      simpa [u, u'] using (hasDerivAt_pow (m + 1) x)
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt v (v' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ a - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub a
      have h2 := (hasDerivAt_pow (n + 1) (a - x)).comp x h1
      have h3 := (h2.div_const ((n + 1 : ℕ) : ℝ)).neg
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have h3' := h3.congr_of_eventuallyEq (f₁ := v) (Filter.Eventually.of_forall fun _ ↦ rfl)
      convert h3' using 1
      dsimp only [v']
      simp only [Nat.add_sub_cancel]
      field_simp [hn1]
    have hu'_int : IntervalIntegrable u' volume 0 a :=
      (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 a
    have hv'_int : IntervalIntegrable v' volume 0 a :=
      ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 a
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have huv_a : u a * v a = 0 := by simp [u, v]
    have huv_0 : u 0 * v 0 = 0 := by simp [u, v]
    have hcongr : ∫ x in (0 : ℝ)..a, u' x * v x =
        -(((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..a, x ^ m * (a - x) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [u', v]
      ring
    have hstep : ∫ x in (0 : ℝ)..a, x ^ (m + 1) * (a - x) ^ n =
        (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..a, x ^ m * (a - x) ^ (n + 1) := by
      have hl : ∫ x in (0 : ℝ)..a, u x * v' x = ∫ x in (0 : ℝ)..a, x ^ (m + 1) * (a - x) ^ n := rfl
      rw [← hl, hibp, huv_a, huv_0, sub_self, zero_sub, hcongr]
      ring
    rw [hstep, ih (n + 1)]
    have hpow : m + (n + 1) + 1 = m + 1 + n + 1 := by omega
    have hfac_m : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_n : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hden : (((m + 1 + n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [hpow, Nat.cast_mul, hfac_m, hfac_n]
    field_simp [hn1, hden]

private lemma setIntegral_box_eq_iterated {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : IntegrableOn f U)
    {c0 d0 : ℝ} {c1 d1 : ℝ → ℝ} {c2 d2 : ℝ → ℝ → ℝ} {c3 d3 : ℝ → ℝ → ℝ → ℝ}
    (hmem : ∀ z : Fin 4 → ℝ,
      toLp2 z ∈ U ↔
        z 3 ∈ Set.Icc c0 d0 ∧ z 2 ∈ Set.Icc (c1 (z 3)) (d1 (z 3)) ∧
          z 1 ∈ Set.Icc (c2 (z 3) (z 2)) (d2 (z 3) (z 2)) ∧
          z 0 ∈ Set.Icc (c3 (z 3) (z 2) (z 1)) (d3 (z 3) (z 2) (z 1)))
    (hle0 : ∀ z3 z2 z1, z3 ∈ Set.Icc c0 d0 → z2 ∈ Set.Icc (c1 z3) (d1 z3) →
      z1 ∈ Set.Icc (c2 z3 z2) (d2 z3 z2) → c3 z3 z2 z1 ≤ d3 z3 z2 z1)
    (hle1 : ∀ z3 z2, z3 ∈ Set.Icc c0 d0 → z2 ∈ Set.Icc (c1 z3) (d1 z3) → c2 z3 z2 ≤ d2 z3 z2)
    (hle2 : ∀ z3, z3 ∈ Set.Icc c0 d0 → c1 z3 ≤ d1 z3)
    (hle3 : c0 ≤ d0) :
    ∫ u in U, f u =
      ∫ u₄ in c0..d0, ∫ u₃ in (c1 u₄)..(d1 u₄),
        ∫ u₂ in (c2 u₄ u₃)..(d2 u₄ u₃),
          ∫ u₁ in (c3 u₄ u₃ u₂)..(d3 u₄ u₃ u₂), f (toLp2 ![u₁, u₂, u₃, u₄]) := by
  let Γ := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  have hΓ : MeasurePreserving Γ := PiLp.volume_preserving_toLp (Fin 4)
  have hU_pi : MeasurableSet (Γ ⁻¹' U) := hU.preimage Γ.measurable
  have hf_pi : IntegrableOn (fun z ↦ f (Γ z)) (Γ ⁻¹' U) :=
    (hΓ.integrableOn_comp_preimage Γ.measurableEmbedding).2 hf
  rw [← hΓ.setIntegral_preimage_emb Γ.measurableEmbedding f U]
  let g : (Fin 4 → ℝ) → ℝ := (Γ ⁻¹' U).indicator (fun z ↦ f (Γ z))
  have hg : Integrable g (volume : Measure (Fin 4 → ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hU_pi).mpr hf_pi
  rw [← MeasureTheory.integral_indicator hU_pi]
  change ∫ z : Fin 4 → ℝ, g z = _
  let e3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have he3 : MeasurePreserving e3 (volume.prod (volume : Measure (Fin 3 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have h3_int : ∫ z : Fin 4 → ℝ, g z = ∫ p : ℝ × (Fin 3 → ℝ), g (e3 p) ∂volume.prod volume :=
    (he3.integral_comp' g).symm
  rw [h3_int,
    MeasureTheory.integral_prod (fun p : ℝ × (Fin 3 → ℝ) ↦ g (e3 p))
      (he3.integrable_comp_of_integrable hg)]
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have he2 : MeasurePreserving e2 (volume.prod (volume : Measure (Fin 2 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 1).symm
  have he1 : MeasurePreserving e1 (volume.prod (volume : Measure (Fin 1 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 1).symm
  let e0 := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he0 : MeasurePreserving e0 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hg3_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) ↦ g (e3 p)) (volume.prod volume) :=
    he3.integrable_comp_of_integrable hg
  have houter : (fun x₄ : ℝ ↦ ∫ y₃ : Fin 3 → ℝ, g (e3 (x₄, y₃))) =ᵐ[volume]
      (Set.Icc c0 d0).indicator fun x₄ ↦
        ∫ x₃ in (c1 x₄)..(d1 x₄), ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
          ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f (toLp2 ![x₁, x₂, x₃, x₄]) := by
    filter_upwards [hg3_prod.prod_right_ae] with x₄ hg3
    by_cases hx₄ : x₄ ∈ Set.Icc c0 d0
    · have h2_int : ∫ y₃ : Fin 3 → ℝ, g (e3 (x₄, y₃)) =
          ∫ p : ℝ × (Fin 2 → ℝ), g (e3 (x₄, e2 p)) ∂volume.prod volume :=
        (he2.integral_comp' (fun y₃ : Fin 3 → ℝ ↦ g (e3 (x₄, y₃)))).symm
      have hg2_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ g (e3 (x₄, e2 p)))
          (volume.prod volume) :=
        he2.integrable_comp_of_integrable hg3
      rw [Set.indicator_of_mem hx₄, h2_int, MeasureTheory.integral_prod _ hg2_prod]
      have h3 : (fun x₃ : ℝ ↦ ∫ y₂ : Fin 2 → ℝ, g (e3 (x₄, e2 (x₃, y₂)))) =ᵐ[volume]
          (Set.Icc (c1 x₄) (d1 x₄)).indicator fun x₃ ↦
            ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
              ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f (toLp2 ![x₁, x₂, x₃, x₄]) := by
        filter_upwards [hg2_prod.prod_right_ae] with x₃ hg2
        by_cases hx₃ : x₃ ∈ Set.Icc (c1 x₄) (d1 x₄)
        · have h1_int : ∫ y₂ : Fin 2 → ℝ, g (e3 (x₄, e2 (x₃, y₂))) =
              ∫ p : ℝ × (Fin 1 → ℝ), g (e3 (x₄, e2 (x₃, e1 p))) ∂volume.prod volume :=
            (he1.integral_comp' (fun y₂ : Fin 2 → ℝ ↦ g (e3 (x₄, e2 (x₃, y₂))))).symm
          have hg1_prod : Integrable (fun p : ℝ × (Fin 1 → ℝ) ↦ g (e3 (x₄, e2 (x₃, e1 p))))
              (volume.prod volume) :=
            he1.integrable_comp_of_integrable hg2
          rw [Set.indicator_of_mem hx₃, h1_int, MeasureTheory.integral_prod _ hg1_prod]
          have h2 : (fun x₂ : ℝ ↦ ∫ y₁ : Fin 1 → ℝ, g (e3 (x₄, e2 (x₃, e1 (x₂, y₁))))) =ᵐ[volume]
              (Set.Icc (c2 x₄ x₃) (d2 x₄ x₃)).indicator fun x₂ ↦
                ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f (toLp2 ![x₁, x₂, x₃, x₄]) := by
            filter_upwards [hg1_prod.prod_right_ae] with x₂ hg1
            by_cases hx₂ : x₂ ∈ Set.Icc (c2 x₄ x₃) (d2 x₄ x₃)
            · rw [Set.indicator_of_mem hx₂,
                ← he0.integral_comp' (fun y₁ : Fin 1 → ℝ ↦ g (e3 (x₄, e2 (x₃, e1 (x₂, y₁)))))]
              have h1 : (fun x₁ : ℝ ↦ g (e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁))))) =
                  (Set.Icc (c3 x₄ x₃ x₂) (d3 x₄ x₃ x₂)).indicator fun x₁ ↦
                    f (toLp2 ![x₁, x₂, x₃, x₄]) := by
                ext x₁
                have hz : e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁))) = ![x₁, x₂, x₃, x₄] := by
                  ext i; fin_cases i <;> rfl
                change g (e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁)))) = _
                rw [hz]
                by_cases hx₁ : x₁ ∈ Set.Icc (c3 x₄ x₃ x₂) (d3 x₄ x₃ x₂)
                · have hm : Γ ![x₁, x₂, x₃, x₄] ∈ U :=
                    (hmem _).mpr ⟨hx₄, hx₃, hx₂, hx₁⟩
                  rw [Set.indicator_of_mem hx₁]
                  exact Set.indicator_of_mem hm _
                · have hm : Γ ![x₁, x₂, x₃, x₄] ∉ U :=
                    fun h ↦ hx₁ ((hmem _).mp h).2.2.2
                  rw [Set.indicator_of_notMem hx₁]
                  exact Set.indicator_of_notMem hm _
              rw [h1, MeasureTheory.integral_indicator measurableSet_Icc,
                MeasureTheory.integral_Icc_eq_integral_Ioc]
              rw [intervalIntegral.integral_of_le
                (hle0 x₄ x₃ x₂ hx₄ hx₃ hx₂)]
            · rw [Set.indicator_of_notMem hx₂]
              refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
              have hz : e3 (x₄, e2 (x₃, e1 (x₂, y₁))) = ![y₁ 0, x₂, x₃, x₄] := by
                ext i; fin_cases i <;> rfl
              change g (e3 (x₄, e2 (x₃, e1 (x₂, y₁)))) = 0
              rw [hz]
              exact Set.indicator_of_notMem (fun hm ↦ hx₂ ((hmem _).mp hm).2.2.1) _
          rw [MeasureTheory.integral_congr_ae h2,
            MeasureTheory.integral_indicator measurableSet_Icc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le (hle1 x₄ x₃ hx₄ hx₃)]
        · rw [Set.indicator_of_notMem hx₃]
          refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₂ ↦ ?_)
          have hz : e3 (x₄, e2 (x₃, y₂)) = ![y₂ 0, y₂ 1, x₃, x₄] := by
            ext i; fin_cases i <;> rfl
          change g (e3 (x₄, e2 (x₃, y₂))) = 0
          rw [hz]
          exact Set.indicator_of_notMem (fun hm ↦ hx₃ ((hmem _).mp hm).2.1) _
      rw [MeasureTheory.integral_congr_ae h3, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hle2 x₄ hx₄)]
    · rw [Set.indicator_of_notMem hx₄]
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₃ ↦ ?_)
      have hz : e3 (x₄, y₃) = ![y₃ 0, y₃ 1, y₃ 2, x₄] := by
        ext i; fin_cases i <;> rfl
      change g (e3 (x₄, y₃)) = 0
      rw [hz]
      exact Set.indicator_of_notMem (fun hm ↦ hx₄ ((hmem _).mp hm).1) _
  rw [MeasureTheory.integral_congr_ae houter, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle3]

private lemma setIntegral_unit_eq_iterated {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : IntegrableOn f U)
    {c1 d1 : ℝ → ℝ} {c2 d2 : ℝ → ℝ → ℝ} {c3 d3 : ℝ → ℝ → ℝ → ℝ}
    (hmem : ∀ z : Fin 4 → ℝ,
      toLp2 z ∈ U ↔
        z 3 ∈ Set.Icc (0 : ℝ) 1 ∧ z 2 ∈ Set.Icc (c1 (z 3)) (d1 (z 3)) ∧
          z 1 ∈ Set.Icc (c2 (z 3) (z 2)) (d2 (z 3) (z 2)) ∧
          z 0 ∈ Set.Icc (c3 (z 3) (z 2) (z 1)) (d3 (z 3) (z 2) (z 1)))
    (hle0 : ∀ z3 z2 z1, z3 ∈ Set.Icc (0 : ℝ) 1 → z2 ∈ Set.Icc (c1 z3) (d1 z3) →
      z1 ∈ Set.Icc (c2 z3 z2) (d2 z3 z2) → c3 z3 z2 z1 ≤ d3 z3 z2 z1)
    (hle1 : ∀ z3 z2, z3 ∈ Set.Icc (0 : ℝ) 1 → z2 ∈ Set.Icc (c1 z3) (d1 z3) → c2 z3 z2 ≤ d2 z3 z2)
    (hle2 : ∀ z3, z3 ∈ Set.Icc (0 : ℝ) 1 → c1 z3 ≤ d1 z3) :
    ∫ u in U, f u =
      ∫ u₄ in (0 : ℝ)..1, ∫ u₃ in (c1 u₄)..(d1 u₄),
        ∫ u₂ in (c2 u₄ u₃)..(d2 u₄ u₃),
          ∫ u₁ in (c3 u₄ u₃ u₂)..(d3 u₄ u₃ u₂), f (toLp2 ![u₁, u₂, u₃, u₄]) :=
  setIntegral_box_eq_iterated hU hf hmem hle0 hle1 hle2 zero_le_one

/-- Exact monomial integral over the unit 4-cube `unitCube 4 = [0, 1]^4` (`main.tex` line 776):
`∫ x in unitCube 4, x₁^r x₂^s x₃^t x₄^v dx = 1 / ((r + 1)(s + 1)(t + 1)(v + 1))`. -/
theorem setIntegral_unitCube4_monomial (r s t v : ℕ) :
    ∫ x in unitCube 4, monomial4 r s t v x =
      1 / (((r + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ)) := by
  have hcomp : IsCompact (unitCube 4) := by
    rw [← convexHull_unitCubeVerts 4]
    exact (unitCubeVerts 4).finite_toSet.isCompact_convexHull ℝ
  have hint : IntegrableOn (monomial4 r s t v) (unitCube 4) :=
    (continuous_monomial4 r s t v).continuousOn.integrableOn_compact hcomp
  rw [setIntegral_unit_eq_iterated hcomp.isClosed.measurableSet hint
    (c1 := fun _ ↦ 0) (d1 := fun _ ↦ 1)
    (c2 := fun _ _ ↦ 0) (d2 := fun _ _ ↦ 1)
    (c3 := fun _ _ _ ↦ 0) (d3 := fun _ _ _ ↦ 1)
    (fun z ↦ ⟨fun hz ↦ ⟨hz 3, hz 2, hz 1, hz 0⟩,
      fun ⟨h3, h2, h1, h0⟩ i ↦ by fin_cases i <;> assumption⟩)
    (fun _ _ _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)]
  simp only [monomial4_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1d : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, x ^ k = 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, h1d]
  ring

/-- Exact monomial integral over the unit tetrahedral prism `polytopePrism (stdSimplex 3)`
(Section 6.1 corrected, `main.tex` line 777):
`∫ x in Δ₃ × [0, 1], x₁^r x₂^s x₃^t x₄^v dx = r! s! t! / ((r + s + t + 3)! (v + 1))`. -/
theorem setIntegral_unitTetPrism_monomial (r s t v : ℕ) :
    ∫ x in polytopePrism (stdSimplex 3), monomial4 r s t v x =
      (((r.factorial * s.factorial * t.factorial : ℕ) : ℝ)) /
        (((r + s + t + 3).factorial : ℝ) * ((v + 1 : ℕ) : ℝ)) := by
  have hcomp : IsCompact (polytopePrism (stdSimplex 3)) := by
    rw [← degenPoly_four_eight, degenPoly_def]
    exact (degenPolyVerts 4 8).finite_toSet.isCompact_convexHull ℝ
  have hint : IntegrableOn (monomial4 r s t v) (polytopePrism (stdSimplex 3)) :=
    (continuous_monomial4 r s t v).continuousOn.integrableOn_compact hcomp
  rw [setIntegral_unit_eq_iterated hcomp.isClosed.measurableSet hint
    (c1 := fun _ ↦ 0) (d1 := fun _ ↦ 1)
    (c2 := fun _ u₃ ↦ 0) (d2 := fun _ u₃ ↦ 1 - u₃)
    (c3 := fun _ u₃ u₂ ↦ 0) (d3 := fun _ u₃ u₂ ↦ 1 - u₂ - u₃)
    (fun z ↦ by
      rw [mem_polytopePrism_iff, mem_stdSimplex_iff, Fin.sum_univ_three]
      simp only [toLp2_apply, Fin.init]
      constructor
      · rintro ⟨⟨h0, hsum⟩, h3⟩
        have h0_0 : 0 ≤ z 0 := h0 0
        have h0_1 : 0 ≤ z 1 := h0 1
        have h0_2 : 0 ≤ z 2 := h0 2
        change z 0 + z 1 + z 2 ≤ 1 at hsum
        change z 3 ∈ Set.Icc (0 : ℝ) 1 at h3
        exact ⟨h3, ⟨h0_2, by linarith⟩, ⟨h0_1, by linarith⟩, ⟨h0_0, by linarith⟩⟩
      · rintro ⟨h3, h2, h1, h0⟩
        refine ⟨⟨fun i ↦ ?_, ?_⟩, h3⟩
        · fin_cases i
          · exact h0.1
          · exact h1.1
          · exact h2.1
        · change z 0 + z 1 + z 2 ≤ 1
          linarith [h0.2])
    (fun _ _ _ _ _ hu₂ ↦ by linarith [hu₂.1, hu₂.2])
    (fun _ _ _ hu₃ ↦ by linarith [hu₃.1, hu₃.2])
    (fun _ _ ↦ zero_le_one)]
  simp only [monomial4_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hstep1 : ∀ (u₄ u₃ u₂ : ℝ),
      ∫ u₁ in (0 : ℝ)..(1 - u₂ - u₃), u₁ ^ r * u₂ ^ s * u₃ ^ t * u₄ ^ v =
        (u₂ ^ s * (1 - u₃ - u₂) ^ (r + 1)) * (u₃ ^ t * u₄ ^ v / ((r + 1 : ℕ) : ℝ)) := by
    intro u₄ u₃ u₂
    have hfun : (fun u₁ : ℝ ↦ u₁ ^ r * u₂ ^ s * u₃ ^ t * u₄ ^ v) =
        fun u₁ ↦ u₁ ^ r * (u₂ ^ s * u₃ ^ t * u₄ ^ v) := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero r),
      sub_zero]
    have hsub : 1 - u₂ - u₃ = 1 - u₃ - u₂ := by ring
    rw [hsub]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hstep2 : ∀ (u₄ u₃ : ℝ),
      ∫ u₂ in (0 : ℝ)..(1 - u₃),
          (u₂ ^ s * (1 - u₃ - u₂) ^ (r + 1)) * (u₃ ^ t * u₄ ^ v / ((r + 1 : ℕ) : ℝ)) =
        (u₃ ^ t * (1 - u₃) ^ (s + r + 2)) *
          (((s.factorial * (r + 1).factorial : ℕ) : ℝ) /
            (((s + (r + 1) + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ)) * u₄ ^ v) := by
    intro u₄ u₃
    rw [intervalIntegral.integral_mul_const, intervalIntegral_pow_mul_sub_pow s (r + 1) (1 - u₃)]
    ring
  have hstep3 : ∀ u₄ : ℝ,
      ∫ u₃ in (0 : ℝ)..1,
          (u₃ ^ t * (1 - u₃) ^ (s + r + 2)) *
            (((s.factorial * (r + 1).factorial : ℕ) : ℝ) /
              (((s + (r + 1) + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ)) * u₄ ^ v) =
        u₄ ^ v * (((r.factorial * s.factorial * t.factorial : ℕ) : ℝ) /
          ((r + s + t + 3).factorial : ℝ)) := by
    intro u₄
    rw [intervalIntegral.integral_mul_const, intervalIntegral_pow_mul_sub_pow t (s + r + 2) 1,
      one_pow, one_mul]
    have hfac_r : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsr_eq : s + (r + 1) + 1 = s + r + 2 := by omega
    have hfac_sr : (((s + r + 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_tot : t + (s + r + 2) + 1 = r + s + t + 3 := by omega
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have htot_ne : (((r + s + t + 3).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [hsr_eq, hfac_tot, Nat.cast_mul, hfac_r]
    field_simp [hr1, hfac_sr, htot_ne]
  simp_rw [hstep1, hstep2, hstep3, intervalIntegral.integral_mul_const, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero v), sub_zero]
  have hv1 : ((v + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
  have htot_ne : (((r + s + t + 3).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hv1 ⊢
  field_simp [hv1, htot_ne]

/-- Exact monomial integral over the unit pentatope `stdSimplex 4` (`main.tex` line 778):
`∫ x in Δ₄, x₁^r x₂^s x₃^t x₄^v dx = r! s! t! v! / (r + s + t + v + 4)!`. -/
theorem setIntegral_stdSimplex4_monomial (r s t v : ℕ) :
    ∫ x in stdSimplex 4, monomial4 r s t v x =
      (((r.factorial * s.factorial * t.factorial * v.factorial : ℕ) : ℝ)) /
        ((r + s + t + v + 4).factorial : ℝ) := by
  have hcomp : IsCompact (stdSimplex 4) := by
    rw [stdSimplex_def]
    exact (stdSimplexVerts 4).finite_toSet.isCompact_convexHull ℝ
  have hint : IntegrableOn (monomial4 r s t v) (stdSimplex 4) :=
    (continuous_monomial4 r s t v).continuousOn.integrableOn_compact hcomp
  rw [setIntegral_unit_eq_iterated hcomp.isClosed.measurableSet hint
    (c1 := fun _ ↦ 0) (d1 := fun u₄ ↦ 1 - u₄)
    (c2 := fun _ _ ↦ 0) (d2 := fun u₄ u₃ ↦ 1 - u₃ - u₄)
    (c3 := fun _ _ _ ↦ 0) (d3 := fun u₄ u₃ u₂ ↦ 1 - u₂ - u₃ - u₄)
    (fun z ↦ by
      rw [mem_stdSimplex_iff, Fin.sum_univ_four]
      simp only [toLp2_apply]
      constructor
      · rintro ⟨h0, hsum⟩
        exact ⟨⟨h0 3, by linarith [h0 0, h0 1, h0 2, hsum]⟩,
          ⟨h0 2, by linarith [h0 0, h0 1, hsum]⟩,
          ⟨h0 1, by linarith [h0 0, hsum]⟩, ⟨h0 0, by linarith⟩⟩
      · rintro ⟨h3, h2, h1, h0⟩
        refine ⟨fun i ↦ ?_, by linarith [h0.2]⟩
        fin_cases i
        · exact h0.1
        · exact h1.1
        · exact h2.1
        · exact h3.1)
    (fun _ _ _ _ _ hu₂ ↦ by linarith [hu₂.1, hu₂.2])
    (fun _ _ _ hu₃ ↦ by linarith [hu₃.1, hu₃.2])
    (fun _ hu₄ ↦ by linarith [hu₄.1, hu₄.2])]
  simp only [monomial4_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hstep1 : ∀ (u₄ u₃ u₂ : ℝ),
      ∫ u₁ in (0 : ℝ)..(1 - u₂ - u₃ - u₄), u₁ ^ r * u₂ ^ s * u₃ ^ t * u₄ ^ v =
        (u₂ ^ s * (1 - u₃ - u₄ - u₂) ^ (r + 1)) * (u₃ ^ t * u₄ ^ v / ((r + 1 : ℕ) : ℝ)) := by
    intro u₄ u₃ u₂
    have hfun : (fun u₁ : ℝ ↦ u₁ ^ r * u₂ ^ s * u₃ ^ t * u₄ ^ v) =
        fun u₁ ↦ u₁ ^ r * (u₂ ^ s * u₃ ^ t * u₄ ^ v) := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero r),
      sub_zero]
    have hsub : 1 - u₂ - u₃ - u₄ = 1 - u₃ - u₄ - u₂ := by ring
    rw [hsub]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hstep2 : ∀ (u₄ u₃ : ℝ),
      ∫ u₂ in (0 : ℝ)..(1 - u₃ - u₄),
          (u₂ ^ s * (1 - u₃ - u₄ - u₂) ^ (r + 1)) * (u₃ ^ t * u₄ ^ v / ((r + 1 : ℕ) : ℝ)) =
        (u₃ ^ t * (1 - u₄ - u₃) ^ (s + r + 2)) *
          (((s.factorial * (r + 1).factorial : ℕ) : ℝ) /
            (((s + (r + 1) + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ)) * u₄ ^ v) := by
    intro u₄ u₃
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral_pow_mul_sub_pow s (r + 1) (1 - u₃ - u₄)]
    have hsub : 1 - u₃ - u₄ = 1 - u₄ - u₃ := by ring
    rw [hsub]; ring
  have hstep3 : ∀ u₄ : ℝ,
      ∫ u₃ in (0 : ℝ)..(1 - u₄),
          (u₃ ^ t * (1 - u₄ - u₃) ^ (s + r + 2)) *
            (((s.factorial * (r + 1).factorial : ℕ) : ℝ) /
              (((s + (r + 1) + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ)) * u₄ ^ v) =
        (u₄ ^ v * (1 - u₄) ^ (r + s + t + 3)) *
          (((r.factorial * s.factorial * t.factorial : ℕ) : ℝ) /
            ((r + s + t + 3).factorial : ℝ)) := by
    intro u₄
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral_pow_mul_sub_pow t (s + r + 2) (1 - u₄)]
    have hfac_r : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsr_eq : s + (r + 1) + 1 = s + r + 2 := by omega
    have hfac_sr : (((s + r + 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_tot : t + (s + r + 2) + 1 = r + s + t + 3 := by omega
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have htot_ne : (((r + s + t + 3).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [hsr_eq, hfac_tot, Nat.cast_mul, hfac_r]
    field_simp [hr1, hfac_sr, htot_ne]
  simp_rw [hstep1, hstep2, hstep3, intervalIntegral.integral_mul_const,
    intervalIntegral_pow_mul_sub_pow v (r + s + t + 3) 1, one_pow, one_mul]
  have htot : v + (r + s + t + 3) + 1 = r + s + t + v + 4 := by omega
  have h3_ne : (((3 + r + s + t).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [htot, Nat.cast_mul]
  field_simp [h3_ne]

/-- The tetrahedral-prism monomial formula printed in Section 6.1 (`main.tex` line 777):
`s! t! v! / ((r + 1)(s + t + v + 3)!)`, which swaps the prismatic exponent `v` with `r`. -/
noncomputable def tetPrismMonomialPaperFormula (r s t v : ℕ) : ℝ :=
  (((s.factorial * t.factorial * v.factorial : ℕ) : ℝ)) /
    (((r + 1 : ℕ) : ℝ) * ((s + t + v + 3).factorial : ℝ))

/-- **Source erratum counterexample (`main.tex` line 777, Section 6.1)**: on the unit tetrahedral
prism `polytopePrism (stdSimplex 3)` (where the first three coordinates span `stdSimplex 3` and
the fourth coordinate `v` is the prismatic interval `[0, 1]`), for `(r, s, t, v) = (1, 0, 0, 0)`
the exact integral is `1 / 24`, whereas `tetPrismMonomialPaperFormula 1 0 0 0` evaluates to
`1 / 12 ≠ 1 / 24`. -/
theorem tetPrism_monomial_erratum_counterexample :
    ∫ x in polytopePrism (stdSimplex 3), monomial4 1 0 0 0 x = 1 / 24 ∧
      tetPrismMonomialPaperFormula 1 0 0 0 = 1 / 12 ∧
      (∫ x in polytopePrism (stdSimplex 3), monomial4 1 0 0 0 x) ≠
        tetPrismMonomialPaperFormula 1 0 0 0 := by
  rw [setIntegral_unitTetPrism_monomial]
  dsimp [tetPrismMonomialPaperFormula]
  norm_num [Nat.factorial]

end SolitaryElementPolynomials

/-! ### 2. Multi-Element Grids, Characteristic Grid Length `h`, and `O(h^{𝒬+1})` Convergence -/

section MultiElementGridsAndConvergence

/-- Spatial-temporal domain `Ω = [0, 1]^4` used for the multi-element grid experiments
(`main.tex` line 813). -/
def unitDomain4 : Set (EuclideanSpace ℝ (Fin 4)) := unitCube 4

/-- The unit 4-cube domain `Ω = [0, 1]^4` has unit volume `|Ω| = 1`. -/
theorem volume_unitDomain4 : volume.real unitDomain4 = 1 := by
  have h := setIntegral_unitCube4_monomial 0 0 0 0
  have hone : monomial4 0 0 0 0 = fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ) := by
    ext x; simp [monomial4_def]
  rw [hone, setIntegral_one_eq_measureReal] at h
  simpa [unitDomain4] using h

/-- Number of tesseract elements `N_elem = m^4` when each axis of `[0, 1]^4` is subdivided `m`
times (`main.tex` line 813). -/
def tesseractGridElementCount (m : ℕ) : ℕ := m ^ 4

/-- Number of tetrahedral prism elements `N_elem = 3! m^4` obtained by Kuhn–Freudenthal
subdivision of the first three dimensions of each tesseract (`main.tex` line 813). -/
def tetPrismGridElementCount (m : ℕ) : ℕ := Nat.factorial 3 * m ^ 4

/-- Number of pentatope elements `N_elem = 4! m^4` obtained by Kuhn–Freudenthal subdivision of
all four dimensions of each tesseract (`main.tex` line 813). -/
def pentatopeGridElementCount (m : ℕ) : ℕ := Nat.factorial 4 * m ^ 4

/-- Characteristic grid length `h = (|Ω| / N_elem)^{1/4}` (`main.tex` line 837). -/
noncomputable def charGridLength (vol : ℝ) (nElem : ℕ) : ℝ :=
  (vol / (nElem : ℝ)) ^ ((1 : ℝ) / 4)

/-- On `Ω = [0, 1]^4` with `m ≥ 1` subdivisions per axis, the tesseract grid has characteristic
length `h = m⁻¹`. -/
theorem charGridLength_tesseractGrid {m : ℕ} (hm : 1 ≤ m) :
    charGridLength 1 (tesseractGridElementCount m) = (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [charGridLength, tesseractGridElementCount]
  rw [Nat.cast_pow, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hm_pos.le]
  norm_num

/-- On `Ω = [0, 1]^4` with `m ≥ 1`, the prismatic grid (`3! m^4` elements) has characteristic
length `h = 6^{-1/4} m⁻¹`. -/
theorem charGridLength_tetPrismGrid {m : ℕ} (hm : 1 ≤ m) :
    charGridLength 1 (tetPrismGridElementCount m) =
      ((6 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [charGridLength, tetPrismGridElementCount]
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [Nat.cast_mul, hfac, Nat.cast_pow, one_div, mul_inv,
    Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow (by norm_num), Real.inv_rpow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
  norm_num

/-- On `Ω = [0, 1]^4` with `m ≥ 1`, the pentatope grid (`4! m^4` elements) has characteristic
length `h = 24^{-1/4} m⁻¹`. -/
theorem charGridLength_pentatopeGrid {m : ℕ} (hm : 1 ≤ m) :
    charGridLength 1 (pentatopeGridElementCount m) =
      ((24 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [charGridLength, pentatopeGridElementCount]
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [Nat.cast_mul, hfac, Nat.cast_pow, one_div, mul_inv,
    Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow (by norm_num), Real.inv_rpow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
  norm_num

/-- Physical cell `κ ⊆ ℝ⁴` obtained as the image of a compact reference element `Ω_ref` under an
invertible affine transformation `map : EuclideanSpace ℝ (Fin 4) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 4)`
(`main.tex` line 819). -/
@[ext]
structure AffineCell4 (Ω_ref : Set (EuclideanSpace ℝ (Fin 4))) where
  /-- Invertible affine coordinate transformation from `Ω_ref` onto the physical cell. -/
  map : EuclideanSpace ℝ (Fin 4) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 4)

/-- Physical cell domain `κ = map '' Ω_ref`. -/
def AffineCell4.domain {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))} (κ : AffineCell4 Ω_ref) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  κ.map '' Ω_ref

/-- Jacobian determinant `|det(D map)|` of the invertible affine mapping. -/
noncomputable def AffineCell4.jacDet {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (κ : AffineCell4 Ω_ref) : ℝ :=
  |κ.map.linear.toContinuousLinearMap.det|

/-- The Jacobian determinant of an invertible affine map is strictly positive. -/
theorem AffineCell4.jacDet_pos {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (κ : AffineCell4 Ω_ref) : 0 < κ.jacDet := by
  rw [AffineCell4.jacDet, abs_pos]
  have hu : IsUnit (κ.map.linear : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨⟨κ.map.linear, κ.map.linear.symm, by ext x; simp, by ext x; simp⟩, rfl⟩
  exact (LinearMap.isUnit_det _ hu).ne_zero

/-- Change-of-variables integral identity on `κ.domain = map '' Ω_ref` derived from the Jacobian
determinant formula (`Mathlib.MeasureTheory.Function.Jacobian`). -/
theorem AffineCell4.setIntegral_map {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (κ : AffineCell4 Ω_ref) (hΩ_meas : MeasurableSet Ω_ref)
    (g : EuclideanSpace ℝ (Fin 4) → ℝ) :
    ∫ x in κ.domain, g x = κ.jacDet * ∫ ξ in Ω_ref, g (κ.map ξ) := by
  let fA : EuclideanSpace ℝ (Fin 4) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ⟨κ.map.toAffineMap, κ.map.continuous_of_finiteDimensional⟩
  have hf' : ∀ ξ ∈ Ω_ref,
      HasFDerivWithinAt κ.map κ.map.linear.toContinuousLinearMap Ω_ref ξ :=
    fun ξ _ ↦ (ContinuousAffineMap.hasFDerivAt fA (x := ξ)).hasFDerivWithinAt
  rw [AffineCell4.domain,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ_meas hf'
      κ.map.injective.injOn g]
  simp only [smul_eq_mul, MeasureTheory.integral_const_mul]
  rfl

/-- Pushforward quadrature rule `(x_i^{(κ)}, ω_i^{(κ)})` on physical cell `κ`
(`main.tex` line 816). -/
noncomputable def AffineCell4.pushforwardRule {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (κ : AffineCell4 Ω_ref) {N : ℕ} (Q : QuadratureRule N) : QuadratureRule N where
  nodes i := κ.map (Q.nodes i)
  weights i := κ.jacDet * Q.weights i

/-- Physical volume of `κ.domain` equals `jacDet * volume.real Ω_ref`. -/
theorem AffineCell4.volume_domain {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (κ : AffineCell4 Ω_ref) (hΩ_meas : MeasurableSet Ω_ref) :
    volume.real κ.domain = κ.jacDet * volume.real Ω_ref := by
  have h := κ.setIntegral_map hΩ_meas (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_one_eq_measureReal] at h
  exact h

/-- Precomposition of a polynomial in `MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder` with an
affine map on `Fin 4 → ℝ` remains in `MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder`. -/
private lemma exists_mvPoly_comp_affine {qOrder : ℕ}
    (T : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4))
    {P : MvPolynomial (Fin 4) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder) :
    ∃ P' ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder,
      ∀ ξ : EuclideanSpace ℝ (Fin 4),
        MvPolynomial.eval (ξ : Fin 4 → ℝ) P' = MvPolynomial.eval (T ξ : Fin 4 → ℝ) P := by
  let L : Fin 4 → MvPolynomial (Fin 4) ℝ := fun j ↦
    MvPolynomial.C (T 0 j) +
      ∑ i : Fin 4, MvPolynomial.C ((T (EuclideanSpace.single i (1 : ℝ)) - T 0) j) *
        MvPolynomial.X i
  have hL_deg : ∀ j : Fin 4, (L j).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [Fin.sum_univ_four]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    all_goals
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X _).le
  have hL_eval : ∀ (j : Fin 4) (ξ : EuclideanSpace ℝ (Fin 4)),
      MvPolynomial.eval (ξ : Fin 4 → ℝ) (L j) = T ξ j := by
    intro j ξ
    have hξ : ξ = ∑ i : Fin 4, ξ i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_four, EuclideanSpace.single]
    have hlin0 : ∀ p : EuclideanSpace ℝ (Fin 4), T p = T 0 + T.linear p := fun p ↦ by
      simpa [add_comm] using T.map_vadd 0 p
    have hT : T ξ = T 0 + ∑ i : Fin 4, ξ i • (T (EuclideanSpace.single i (1 : ℝ)) - T 0) := by
      rw [hlin0 ξ]
      conv_lhs => rw [hξ]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, hlin0 (EuclideanSpace.single i (1 : ℝ)), add_sub_cancel_left]
    simp only [L, MvPolynomial.eval_add, MvPolynomial.eval_C,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, Fin.sum_univ_four]
    rw [hT]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hP_deg : P.totalDegree ≤ qOrder :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 4) qOrder P).mp hP
  let term : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 4) ℝ := fun d ↦
    MvPolynomial.C (P.coeff d) * ∏ i : Fin 4, L i ^ d i
  have hterm_mem : ∀ d ∈ P.support,
      term d ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder := by
    intro d hd
    have hd_le : d.degree ≤ qOrder := (Finset.le_sup hd).trans hP_deg
    have hd_eq : d.degree = d 0 + d 1 + d 2 + d 3 := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
      simp
    have hprod_eq : (∏ i : Fin 4, L i ^ d i) =
        L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2 * L 3 ^ d 3 := by
      simp [Fin.prod_univ_four, mul_assoc]
    have hdeg_le : (term d).totalDegree ≤ qOrder := by
      calc (MvPolynomial.C (P.coeff d) * ∏ i : Fin 4, L i ^ d i).totalDegree
          ≤ (MvPolynomial.C (P.coeff d)).totalDegree + (∏ i : Fin 4, L i ^ d i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2 * L 3 ^ d 3).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add, hprod_eq]
        _ ≤ (L 0 ^ d 0 * L 1 ^ d 1 * L 2 ^ d 2).totalDegree + (L 3 ^ d 3).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ ((L 0 ^ d 0 * L 1 ^ d 1).totalDegree + (L 2 ^ d 2).totalDegree) +
              (L 3 ^ d 3).totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
        _ ≤ ((L 0 ^ d 0).totalDegree + (L 1 ^ d 1).totalDegree + (L 2 ^ d 2).totalDegree) +
              (L 3 ^ d 3).totalDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _
        _ ≤ d 0 * (L 0).totalDegree + d 1 * (L 1).totalDegree +
              d 2 * (L 2).totalDegree + d 3 * (L 3).totalDegree := by
            refine Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add (MvPolynomial.totalDegree_pow _ _)
                  (MvPolynomial.totalDegree_pow _ _))
                (MvPolynomial.totalDegree_pow _ _))
              (MvPolynomial.totalDegree_pow _ _)
        _ ≤ d 0 * 1 + d 1 * 1 + d 2 * 1 + d 3 * 1 := by
            refine Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_left _ (hL_deg 0))
                  (Nat.mul_le_mul_left _ (hL_deg 1)))
                (Nat.mul_le_mul_left _ (hL_deg 2)))
              (Nat.mul_le_mul_left _ (hL_deg 3))
        _ ≤ qOrder := by omega
    exact (MvPolynomial.mem_restrictTotalDegree (Fin 4) qOrder (term d)).mpr hdeg_le
  refine ⟨∑ d ∈ P.support, term d,
    (MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder).sum_mem hterm_mem, fun ξ ↦ ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp only [term]
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
    MvPolynomial.eval_monomial,
    Finsupp.prod_fintype d (fun n e ↦ (T ξ : Fin 4 → ℝ) n ^ e) (fun _ ↦ pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval_pow, hL_eval i ξ]

private lemma continuous_mvPoly4 (P : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦
          MvPolynomial.eval (x : Fin 4 → ℝ) (MvPolynomial.monomial d c)) =
        fun x ↦ c * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 * x 3 ^ d 3) := by
      ext x
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_fintype d (fun n e ↦ (x : Fin 4 → ℝ) n ^ e) (fun _ ↦ pow_zero _),
        Fin.prod_univ_four]
    rw [heq]
    exact continuous_const.mul (continuous_monomial4 (d 0) (d 1) (d 2) (d 3))
  | add p₁ p₂ ih₁ ih₂ =>
    have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦
          MvPolynomial.eval (x : Fin 4 → ℝ) (p₁ + p₂)) =
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          MvPolynomial.eval (x : Fin 4 → ℝ) p₁ + MvPolynomial.eval (x : Fin 4 → ℝ) p₂ := by
      ext (x : EuclideanSpace ℝ (Fin 4)); exact MvPolynomial.eval_add
    rw [heq]
    exact ih₁.add ih₂

/-- **Single-cell `O(h^{𝒬 + 1})` quadrature error bound**: if `Q` has positive weights, nodes in
`Ω_ref`, and polynomial exactness degree `qOrder` on a compact reference element `Ω_ref`, and
`f : ℝ⁴ → ℝ` is `ContDiff ℝ (qOrder + 1)` with `(qOrder + 1)`-st derivative bounded by `M ≥ 0` on
a convex compact cell `κ.domain` of diameter `≤ h`, then
`|κ.pushforwardRule Q.eval f - ∫ x in κ.domain, f x| ≤
  (2 * volume.real κ.domain * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1)`. -/
theorem single_cell_quadrature_error_le {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (hΩ_comp : IsCompact Ω_ref) (κ : AffineCell4 Ω_ref)
    {N qOrder : ℕ} {Q : QuadratureRule N}
    (hpos : Q.IsPositive) (hsub : Q.IsSubsetOf Ω_ref) (hex : Q.IsExactOnPoly Ω_ref qOrder)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ (qOrder + 1) f)
    (hconv : Convex ℝ κ.domain) {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ κ.domain)
    {M h : ℝ} (hM_nonneg : 0 ≤ M) (hh_nonneg : 0 ≤ h)
    (hM : ∀ y ∈ κ.domain, ‖iteratedFDeriv ℝ (qOrder + 1) f y‖ ≤ M)
    (hdiam : ∀ x ∈ κ.domain, ‖x - x₀‖ ≤ h) :
    |(κ.pushforwardRule Q).eval f - ∫ x in κ.domain, f x| ≤
      (2 * volume.real κ.domain * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1) := by
  let P := mvTaylorPoly 4 qOrder f x₀
  have hP_deg : P ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder :=
    mvTaylorPoly_mem_restrictTotalDegree 4 qOrder f x₀
  obtain ⟨P', hP'_deg, hP'_eval⟩ := exists_mvPoly_comp_affine κ.map.toAffineMap hP_deg
  have hQ_exact : (κ.pushforwardRule Q).eval (fun x ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P) =
      ∫ x in κ.domain, MvPolynomial.eval (x : Fin 4 → ℝ) P := by
    have hq0 := (QuadratureRule.isExactOn_iff Q Ω_ref
      (fun ξ ↦ MvPolynomial.eval (ξ : Fin 4 → ℝ) P')).mp (hex P' hP'_deg)
    simp_rw [hP'_eval, AffineEquiv.coe_toAffineMap] at hq0
    change (∑ i : Fin N, (κ.jacDet * Q.weights i) *
      MvPolynomial.eval (κ.map (Q.nodes i) : Fin 4 → ℝ) P) = _
    have hsum : (∑ i : Fin N, (κ.jacDet * Q.weights i) *
          MvPolynomial.eval (κ.map (Q.nodes i) : Fin 4 → ℝ) P) =
        κ.jacDet * Q.eval (fun ξ ↦ MvPolynomial.eval (κ.map ξ : Fin 4 → ℝ) P) := by
      simp only [QuadratureRule.eval_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hq0, ← κ.setIntegral_map hΩ_comp.isClosed.measurableSet
      (fun x ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P)]
  have herr_pt : ∀ x ∈ κ.domain,
      |f x - MvPolynomial.eval (x : Fin 4 → ℝ) P| ≤
        (M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1) := by
    intro x hx
    refine (abs_sub_eval_mvTaylorPoly_le hf hconv hM hx₀ hx).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdiam x hx) _)
      (div_nonneg hM_nonneg (Nat.cast_nonneg _))
  let E : ℝ := (M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1)
  have hE_nonneg : 0 ≤ E := mul_nonneg (div_nonneg hM_nonneg (Nat.cast_nonneg _))
    (pow_nonneg hh_nonneg _)
  have hQ_1 : Q.eval (fun _ ↦ (1 : ℝ)) = volume.real Ω_ref := by
    have hp0 : (1 : MvPolynomial (Fin 4) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ qOrder :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 4) qOrder _).mpr (by simp)
    have h1 := (QuadratureRule.isExactOn_iff Q Ω_ref
      (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (ξ : Fin 4 → ℝ) (1 : MvPolynomial (Fin 4) ℝ))).mp
      (hex 1 hp0)
    simpa [setIntegral_one_eq_measureReal] using h1
  have hQ_diff : |(κ.pushforwardRule Q).eval f -
      (κ.pushforwardRule Q).eval (fun x ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P)| ≤
      volume.real κ.domain * E := by
    simp only [AffineCell4.pushforwardRule, QuadratureRule.eval_def, ← Finset.sum_sub_distrib,
      ← mul_sub]
    calc |∑ i : Fin N, (κ.jacDet * Q.weights i) *
            (f (κ.map (Q.nodes i)) - MvPolynomial.eval (κ.map (Q.nodes i) : Fin 4 → ℝ) P)|
        ≤ ∑ i : Fin N, |(κ.jacDet * Q.weights i) *
            (f (κ.map (Q.nodes i)) - MvPolynomial.eval (κ.map (Q.nodes i) : Fin 4 → ℝ) P)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, (κ.jacDet * Q.weights i) *
            |f (κ.map (Q.nodes i)) - MvPolynomial.eval (κ.map (Q.nodes i) : Fin 4 → ℝ) P| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos (mul_pos κ.jacDet_pos (hpos i))]
      _ ≤ ∑ i : Fin N, (κ.jacDet * Q.weights i) * E := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (herr_pt _ ⟨Q.nodes i, hsub i, rfl⟩)
            (mul_pos κ.jacDet_pos (hpos i)).le
      _ = κ.jacDet * Q.eval (fun _ ↦ (1 : ℝ)) * E := by
          simp only [QuadratureRule.eval_def, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = volume.real κ.domain * E := by
          rw [hQ_1, κ.volume_domain hΩ_comp.isClosed.measurableSet]
  have hκ_comp : IsCompact κ.domain := hΩ_comp.image κ.map.continuous_of_finiteDimensional
  have hint_f : IntegrableOn f κ.domain := hf.continuous.continuousOn.integrableOn_compact hκ_comp
  have hint_P : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P) κ.domain :=
    (continuous_mvPoly4 P).continuousOn.integrableOn_compact hκ_comp
  have hκ_fin : IsFiniteMeasure (volume.restrict κ.domain) :=
    ⟨by simpa using hκ_comp.measure_lt_top⟩
  have hC_ae : ∀ᵐ x ∂(volume.restrict κ.domain),
      ‖(f x - MvPolynomial.eval (x : Fin 4 → ℝ) P : ℝ)‖ ≤ E :=
    MeasureTheory.ae_restrict_of_forall_mem hκ_comp.isClosed.measurableSet fun x hx ↦ by
      simpa [Real.norm_eq_abs] using herr_pt x hx
  have hI_diff : |(∫ x in κ.domain, f x) - ∫ x in κ.domain, MvPolynomial.eval (x : Fin 4 → ℝ) P| ≤
      volume.real κ.domain * E := by
    rw [← MeasureTheory.integral_sub hint_f hint_P]
    refine (MeasureTheory.norm_integral_le_of_norm_le_const hC_ae).trans ?_
    rw [mul_comm, Measure.real_def, Measure.restrict_apply_univ]
    rfl
  have htri : |(κ.pushforwardRule Q).eval f - ∫ x in κ.domain, f x| ≤
      |(κ.pushforwardRule Q).eval f -
        (κ.pushforwardRule Q).eval (fun x ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P)| +
      |(∫ x in κ.domain, f x) - ∫ x in κ.domain, MvPolynomial.eval (x : Fin 4 → ℝ) P| := by
    rw [hQ_exact]
    have hsplit : (κ.pushforwardRule Q).eval f - ∫ x in κ.domain, f x =
        ((κ.pushforwardRule Q).eval f - ∫ x in κ.domain, MvPolynomial.eval (x : Fin 4 → ℝ) P) -
        ((∫ x in κ.domain, f x) - ∫ x in κ.domain, MvPolynomial.eval (x : Fin 4 → ℝ) P) := by ring
    rw [hsplit]
    exact abs_sub _ _
  calc |(κ.pushforwardRule Q).eval f - ∫ x in κ.domain, f x|
      ≤ volume.real κ.domain * E + volume.real κ.domain * E :=
        htri.trans (add_le_add hQ_diff hI_diff)
    _ = (2 * volume.real κ.domain * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1) := by
        dsimp [E]; ring

/-- **Composite `O(h^{𝒬 + 1})` quadrature error bound on multi-element grids**
(`main.tex` lines 816, 860): summing a degree-`qOrder` rule over a finite mesh `cells` of `Ω`
whose cells have diameter `≤ h` yields global error bounded by
`(2 * volume.real Ω * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1)`. -/
theorem composite_quadrature_error_le {Ω_ref : Set (EuclideanSpace ℝ (Fin 4))}
    (hΩ_comp : IsCompact Ω_ref) {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {ι : Type*} (s : Finset ι) (cells : ι → AffineCell4 Ω_ref)
    (hsub_Ω : ∀ k ∈ s, (cells k).domain ⊆ Ω)
    (hvol : volume.real Ω = ∑ k ∈ s, volume.real (cells k).domain)
    (hint_add : ∀ g : EuclideanSpace ℝ (Fin 4) → ℝ, Continuous g →
      ∫ x in Ω, g x = ∑ k ∈ s, ∫ x in (cells k).domain, g x)
    {N qOrder : ℕ} {Q : QuadratureRule N}
    (hpos : Q.IsPositive) (hsub : Q.IsSubsetOf Ω_ref) (hex : Q.IsExactOnPoly Ω_ref qOrder)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ (qOrder + 1) f)
    (hconv : ∀ k ∈ s, Convex ℝ (cells k).domain)
    (hcell_ne : ∀ k ∈ s, ((cells k).domain).Nonempty)
    {M h : ℝ} (hM_nonneg : 0 ≤ M) (hh_nonneg : 0 ≤ h)
    (hM : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ (qOrder + 1) f y‖ ≤ M)
    (hdiam : ∀ k ∈ s, ∀ x y, x ∈ (cells k).domain → y ∈ (cells k).domain → ‖x - y‖ ≤ h) :
    |(∑ k ∈ s, ((cells k).pushforwardRule Q).eval f) - ∫ x in Ω, f x| ≤
      (2 * volume.real Ω * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1) := by
  rw [hint_add f hf.continuous, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ s, (((cells k).pushforwardRule Q).eval f - ∫ x in (cells k).domain, f x)|
      ≤ ∑ k ∈ s, |((cells k).pushforwardRule Q).eval f - ∫ x in (cells k).domain, f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s,
          (2 * volume.real (cells k).domain * M / ((qOrder + 1).factorial : ℝ)) *
            h ^ (qOrder + 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨x₀, hx₀⟩ := hcell_ne k hk
        exact single_cell_quadrature_error_le hΩ_comp (cells k) hpos hsub hex hf
          (hconv k hk) hx₀ hM_nonneg hh_nonneg
          (fun y hy ↦ hM y (hsub_Ω k hk hy))
          (fun x hx ↦ hdiam k hk x x₀ hx hx₀)
    _ = (2 * (∑ k ∈ s, volume.real (cells k).domain) * M / ((qOrder + 1).factorial : ℝ)) *
          h ^ (qOrder + 1) := by
        simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.mul_sum]
    _ = (2 * volume.real Ω * M / ((qOrder + 1).factorial : ℝ)) * h ^ (qOrder + 1) := by
        rw [← hvol]

/-- First transcendental test function `f₁(x) = exp(x₁² + 2 x₂³ + 3 x₃⁴ + 4 x₄⁵)`
(`main.tex` line 823). -/
noncomputable def transcendentalF1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.exp (x 0 ^ 2 + 2 * x 1 ^ 3 + 3 * x 2 ^ 4 + 4 * x 3 ^ 5)

/-- Second transcendental test function `f₂(x) = sin(x₁² + 2 x₂³ + 3 x₃⁴ + 4 x₄⁵)`
(`main.tex` line 827). -/
noncomputable def transcendentalF2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sin (x 0 ^ 2 + 2 * x 1 ^ 3 + 3 * x 2 ^ 4 + 4 * x 3 ^ 5)

/-- Third (even) transcendental test function `f₃(x) = sin(x₁² + x₂² + x₃² + x₄²)`
(`main.tex` line 831). -/
noncomputable def transcendentalF3 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sin (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

private lemma contDiff_coord4 (k : Fin 4) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

/-- `transcendentalF1` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_transcendentalF1 : ContDiff ℝ ⊤ transcendentalF1 := by
  unfold transcendentalF1
  refine Real.contDiff_exp.comp ?_
  exact ((((contDiff_coord4 0).pow 2).add (contDiff_const.mul ((contDiff_coord4 1).pow 3))).add
    (contDiff_const.mul ((contDiff_coord4 2).pow 4))).add
    (contDiff_const.mul ((contDiff_coord4 3).pow 5))

/-- `transcendentalF2` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_transcendentalF2 : ContDiff ℝ ⊤ transcendentalF2 := by
  unfold transcendentalF2
  refine Real.contDiff_sin.comp ?_
  exact ((((contDiff_coord4 0).pow 2).add (contDiff_const.mul ((contDiff_coord4 1).pow 3))).add
    (contDiff_const.mul ((contDiff_coord4 2).pow 4))).add
    (contDiff_const.mul ((contDiff_coord4 3).pow 5))

/-- `transcendentalF3` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_transcendentalF3 : ContDiff ℝ ⊤ transcendentalF3 := by
  unfold transcendentalF3
  refine Real.contDiff_sin.comp ?_
  exact ((((contDiff_coord4 0).pow 2).add ((contDiff_coord4 1).pow 2)).add
    ((contDiff_coord4 2).pow 2)).add ((contDiff_coord4 3).pow 2)

/-- The `(a₀, a₁, a₂, a₃)`-th physical tesseract cell in the uniform `m^4` tessellation
`𝒯_tesseract` of `Ω = [0, 1]^4` (`main.tex` line 813), mapping `refTesseract = [-1, 1]^4` onto
`∏_{k=0}^3 [a_k / m, (a_k + 1) / m]`. -/
noncomputable def uniformTesseractCell (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    AffineCell4 refTesseract where
  map :=
    have hinv_ne : ((2 * (m : ℝ))⁻¹) ≠ 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) ((2 * (m : ℝ))⁻¹)
      hinv_ne).toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ (toLp2 fun k : Fin 4 ↦
        (2 * (a k : ℝ) + 1) / (2 * (m : ℝ))))

@[simp]
theorem uniformTesseractCell_apply (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m)
    (ξ : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    (uniformTesseractCell m hm a).map ξ k =
      (2 * (a k : ℝ) + 1 + ξ k) / (2 * (m : ℝ)) := by
  simp only [uniformTesseractCell, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toLp2_apply]
  ring

/-- Jacobian determinant of `uniformTesseractCell m hm a` equals `(2 m)^{-4}`. -/
theorem uniformTesseractCell_jacDet (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    (uniformTesseractCell m hm a).jacDet = ((2 * (m : ℝ)) ^ 4)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin : (uniformTesseractCell m hm a).map.linear.toContinuousLinearMap =
      ((2 * (m : ℝ))⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    ext ξ k
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z k)
      ((uniformTesseractCell m hm a).map.map_vadd 0 ξ)
    simp only [vadd_eq_add, add_zero, uniformTesseractCell_apply, PiLp.zero_apply,
      PiLp.add_apply] at hv
    change ((uniformTesseractCell m hm a).map.linear ξ) k = (2 * (m : ℝ))⁻¹ * ξ k
    field_simp [hm_pos.ne'] at hv ⊢
    linarith
  rw [AffineCell4.jacDet, hlin, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id,
    finrank_euclideanSpace_fin, mul_one, inv_pow, abs_of_pos (by positivity)]

/-- Physical cell domain `(uniformTesseractCell m hm a).domain` equals the sub-box
`∏_{k=0}^3 [a_k / m, (a_k + 1) / m]`. -/
theorem uniformTesseractCell_domain_eq (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    (uniformTesseractCell m hm a).domain =
      {x : EuclideanSpace ℝ (Fin 4) |
        ∀ k : Fin 4, x k ∈ Set.Icc ((a k : ℝ) / (m : ℝ)) (((a k : ℕ) + 1 : ℝ) / (m : ℝ))} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  ext x
  simp only [AffineCell4.domain, Set.mem_image, mem_refTesseract_iff, Set.mem_ofPred_eq,
    Set.mem_Icc]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ k
    rw [uniformTesseractCell_apply]
    have hk := hξ k
    rw [le_div_iff₀ h2m_pos, div_le_iff₀ h2m_pos, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
    push_cast
    constructor <;> nlinarith [hk.1, hk.2]
  · intro hx
    refine ⟨toLp2 fun k : Fin 4 ↦ 2 * (m : ℝ) * x k - (2 * (a k : ℝ) + 1), fun k ↦ ?_, ?_⟩
    · have hk := hx k
      rw [div_le_iff₀ hm_pos] at hk
      rw [le_div_iff₀ hm_pos] at hk
      simp only [toLp2_apply]
      constructor <;> nlinarith [hk.1, hk.2]
    · ext k
      rw [uniformTesseractCell_apply]
      simp only [toLp2_apply]
      field_simp [h2m_pos.ne']
      ring

/-- Every cell of the uniform tesseract grid lies inside `unitDomain4 = [0, 1]^4`. -/
theorem uniformTesseractCell_domain_subset_unitDomain4 (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    (uniformTesseractCell m hm a).domain ⊆ unitDomain4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [uniformTesseractCell_domain_eq]
  intro x hx k
  have hk := hx k
  have ha0 : (0 : ℝ) ≤ (a k : ℝ) := Nat.cast_nonneg _
  have ham : ((a k : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (a k).isLt
  refine ⟨le_trans (div_nonneg ha0 hm_pos.le) hk.1, hk.2.trans ?_⟩
  rw [div_le_one hm_pos]
  exact ham

/-- Each cell `(uniformTesseractCell m hm a).domain` is convex. -/
theorem convex_uniformTesseractCell_domain (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    Convex ℝ (uniformTesseractCell m hm a).domain :=
  convex_refTesseract.affine_image (uniformTesseractCell m hm a).map.toAffineMap

/-- Each cell `(uniformTesseractCell m hm a).domain` is nonempty. -/
theorem nonempty_uniformTesseractCell_domain (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    ((uniformTesseractCell m hm a).domain).Nonempty :=
  ⟨(uniformTesseractCell m hm a).map 0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Euclidean diameter bound on each uniform tesseract cell:
`‖x - y‖ ≤ 2 * charGridLength 1 (tesseractGridElementCount m)`. -/
theorem diam_uniformTesseractCell_le (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m)
    {x y : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ (uniformTesseractCell m hm a).domain)
    (hy : y ∈ (uniformTesseractCell m hm a).domain) :
    ‖x - y‖ ≤ 2 * charGridLength 1 (tesseractGridElementCount m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [charGridLength_tesseractGrid hm]
  rw [uniformTesseractCell_domain_eq] at hx hy
  have hcoord : ∀ k : Fin 4, ‖x k - y k‖ ≤ (m : ℝ)⁻¹ := fun k ↦ by
    have hxk := hx k
    have hyk := hy k
    rw [Real.norm_eq_abs, abs_le]
    have hdiff : (((a k : ℕ) + 1 : ℝ) / (m : ℝ)) - ((a k : ℝ) / (m : ℝ)) = (m : ℝ)⁻¹ := by
      field_simp [hm_pos.ne']; ring
    constructor <;> linarith [hxk.1, hxk.2, hyk.1, hyk.2]
  have hsq : ‖x - y‖ ^ 2 ≤ (2 * (m : ℝ)⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hc : ∀ k : Fin 4, ‖(x - y).ofLp k‖ ^ 2 ≤ ((m : ℝ)⁻¹) ^ 2 := fun k ↦ by
      have hk := hcoord k
      simpa only [PiLp.sub_apply] using
        sq_le_sq' (by linarith [norm_nonneg (x k - y k)]) hk
    linarith [hc 0, hc 1, hc 2, hc 3]
  nlinarith [norm_nonneg (x - y), inv_nonneg.mpr hm_pos.le]

/-- Exact volume of each cell in the uniform tesseract grid: `m⁻⁴`. -/
theorem volume_uniformTesseractCell (m : ℕ) (hm : 1 ≤ m) (a : Fin 4 → Fin m) :
    volume.real (uniformTesseractCell m hm a).domain = ((m : ℝ)⁻¹) ^ 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(uniformTesseractCell m hm a).volume_domain measurableSet_refTesseract,
    uniformTesseractCell_jacDet, volume_refTesseract]
  field_simp [hm_pos.ne']
  ring

/-- The volumes of the `m^4` cells in `uniformTesseractCell m hm` sum to
`volume.real unitDomain4`. -/
theorem sum_volume_uniformTesseractGrid (m : ℕ) (hm : 1 ≤ m) :
    volume.real unitDomain4 =
      ∑ a : Fin 4 → Fin m, volume.real (uniformTesseractCell m hm a).domain := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [volume_uniformTesseractCell, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, volume_unitDomain4]
  field_simp [hm_pos.ne']

private lemma intervalIntegral_zero_one_eq_sum_fin (m : ℕ) (hm : 1 ≤ m) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    ∫ t in (0 : ℝ)..1, φ t =
      ∑ i : Fin m, ∫ t in ((i : ℝ) / (m : ℝ))..(((i : ℕ) + 1 : ℝ) / (m : ℝ)), φ t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      (∑ i : Fin m, ∫ t in ((i : ℝ) / (m : ℝ))..(((i : ℕ) + 1 : ℝ) / (m : ℝ)), φ t) =
        ∑ i ∈ Finset.range m,
          ∫ t in ((i : ℝ) / (m : ℝ))..(((i + 1 : ℕ) : ℝ) / (m : ℝ)), φ t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.cast_add]
  rw [hsum_eq]
  have hind : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, ∫ t in ((i : ℝ) / (m : ℝ))..(((i + 1 : ℕ) : ℝ) / (m : ℝ)), φ t =
        ∫ t in (0 : ℝ)..((k : ℝ) / (m : ℝ)), φ t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals
          (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)]
  rw [hind m, div_self hm_pos.ne']

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_fn : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j :=
      funext fun t ↦ (Finset.sum_apply t s f).symm
    rw [intervalIntegral.integral_add (f := f i) (g := fun t ↦ ∑ j ∈ s, f j t)
        (hf i (Finset.mem_insert_self i s))
        (hsum_fn ▸ IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact integral decomposition of any continuous integrand over `unitDomain4 = [0, 1]^4` across
the `m^4` cells of the uniform tesseract tessellation `𝒯_tesseract` (`main.tex` line 816). -/
theorem setIntegral_unitDomain4_eq_sum_uniformTesseractGrid (m : ℕ) (hm : 1 ≤ m)
    (g : EuclideanSpace ℝ (Fin 4) → ℝ) (hg : Continuous g) :
    ∫ x in unitDomain4, g x =
      ∑ a : Fin 4 → Fin m, ∫ x in (uniformTesseractCell m hm a).domain, g x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp_Ω : IsCompact unitDomain4 := by
    rw [unitDomain4, ← convexHull_unitCubeVerts 4]
    exact (unitCubeVerts 4).finite_toSet.isCompact_convexHull ℝ
  have hΩ_it : ∫ x in unitDomain4, g x =
      ∫ u₄ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g (toLp2 ![u₁, u₂, u₃, u₄]) :=
    setIntegral_unit_eq_iterated hcomp_Ω.isClosed.measurableSet
      (hg.continuousOn.integrableOn_compact hcomp_Ω)
      (fun z ↦ ⟨fun hz ↦ ⟨hz 3, hz 2, hz 1, hz 0⟩,
        fun ⟨h3, h2, h1, h0⟩ i ↦ by fin_cases i <;> assumption⟩)
      (fun _ _ _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
  have hcell_it : ∀ a : Fin 4 → Fin m,
      ∫ x in (uniformTesseractCell m hm a).domain, g x =
        ∫ u₄ in ((a 3 : ℝ) / (m : ℝ))..(((a 3 : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₃ in ((a 2 : ℝ) / (m : ℝ))..(((a 2 : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a 1 : ℝ) / (m : ℝ))..(((a 1 : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a 0 : ℝ) / (m : ℝ))..(((a 0 : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro a
    have hcomp_c : IsCompact (uniformTesseractCell m hm a).domain :=
      isCompact_refTesseract.image (uniformTesseractCell m hm a).map.continuous_of_finiteDimensional
    have hdom := uniformTesseractCell_domain_eq m hm a
    refine setIntegral_box_eq_iterated hcomp_c.isClosed.measurableSet
      (hg.continuousOn.integrableOn_compact hcomp_c) (fun z ↦ ?_)
      (fun _ _ _ _ _ _ ↦ div_le_div_of_nonneg_right (by linarith) hm_pos.le)
      (fun _ _ _ _ ↦ div_le_div_of_nonneg_right (by linarith) hm_pos.le)
      (fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hm_pos.le)
      (div_le_div_of_nonneg_right (by linarith) hm_pos.le)
    rw [hdom]
    simp only [Set.mem_ofPred_eq, toLp2_apply]
    exact ⟨fun hz ↦ ⟨hz 3, hz 2, hz 1, hz 0⟩,
      fun ⟨h3, h2, h1, h0⟩ i ↦ by fin_cases i <;> assumption⟩
  have hcont1 : ∀ u₄ u₃ u₂ : ℝ, Continuous fun u₁ : ℝ ↦ g (toLp2 ![u₁, u₂, u₃, u₄]) :=
    fun u₄ u₃ u₂ ↦ hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
  have hcont2' : ∀ u₄ u₃ : ℝ,
      Continuous fun u₂ : ℝ ↦ ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro u₄ u₃
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₂ u₁ : ℝ ↦ g (toLp2 ![u₁, u₂, u₃, u₄]))
      (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_snd
        · exact continuous_fst
        · exact continuous_const
        · exact continuous_const) 0 1
  have hcont3 : ∀ u₄ : ℝ,
      Continuous fun u₃ : ℝ ↦
        ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro u₄
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₃ u₂ : ℝ ↦ ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, u₃, u₄]))
      (by
        have h12 : Continuous fun p : ℝ × ℝ ↦
            ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, p.2, p.1, u₄]) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (p : ℝ × ℝ) (u₁ : ℝ) ↦ g (toLp2 ![u₁, p.2, p.1, u₄]))
            (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_snd
              · exact continuous_snd.comp continuous_fst
              · exact continuous_fst.comp continuous_fst
              · exact continuous_const) 0 1
        exact h12) 0 1
  have hcont4 : Continuous fun u₄ : ℝ ↦
      ∫ u₃ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    have h123 : Continuous fun p : ℝ × ℝ ↦
        ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, p.2, p.1]) := by
      have h12 : Continuous fun q : (ℝ × ℝ) × ℝ ↦
          ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, q.2, q.1.2, q.1.1]) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : (ℝ × ℝ) × ℝ) (u₁ : ℝ) ↦ g (toLp2 ![u₁, q.2, q.1.2, q.1.1]))
          (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
            fin_cases i
            · exact continuous_snd
            · exact continuous_snd.comp continuous_fst
            · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
            · exact continuous_fst.comp (continuous_fst.comp continuous_fst)) 0 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (u₂ : ℝ) ↦ ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, p.2, p.1]))
        h12 0 1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u₄ u₃ : ℝ) ↦
        ∫ u₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, g (toLp2 ![u₁, u₂, u₃, u₄]))
      h123 0 1
  have hpull1 : ∀ (u₄ u₃ : ℝ) (a₁ : Fin m),
      (∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₀ : Fin m, ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
          g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₀ : Fin m, ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
          g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro u₄ u₃ a₁
    refine intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₀ _ ↦
      Continuous.intervalIntegrable ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u₂ u₁ : ℝ) ↦ g (toLp2 ![u₁, u₂, u₃, u₄]))
      (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_snd
        · exact continuous_fst
        · exact continuous_const
        · exact continuous_const) _ _
  have hpull2 : ∀ (u₄ : ℝ) (a₂ : Fin m),
      (∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₁ : Fin m, ∑ a₀ : Fin m,
          ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
              g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₁ : Fin m, ∑ a₀ : Fin m,
        ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
              g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro u₄ a₂
    rw [intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₁ _ ↦
      Continuous.intervalIntegrable ?_ _ _]
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      refine intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₀ _ ↦
        Continuous.intervalIntegrable ?_ _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (u₃ u₂ : ℝ) ↦
          ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
            g (toLp2 ![u₁, u₂, u₃, u₄]))
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) (u₁ : ℝ) ↦ g (toLp2 ![u₁, p.2, p.1, u₄]))
          (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
            fin_cases i
            · exact continuous_snd
            · exact continuous_snd.comp continuous_fst
            · exact continuous_fst.comp continuous_fst
            · exact continuous_const) _ _) _ _
    · refine continuous_finset_sum (α := ℝ) (Finset.univ : Finset (Fin m)) _ fun a₀ _ ↦ ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (u₃ u₂ : ℝ) ↦
          ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
            g (toLp2 ![u₁, u₂, u₃, u₄]))
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) (u₁ : ℝ) ↦ g (toLp2 ![u₁, p.2, p.1, u₄]))
          (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
            fin_cases i
            · exact continuous_snd
            · exact continuous_snd.comp continuous_fst
            · exact continuous_fst.comp continuous_fst
            · exact continuous_const) _ _) _ _
  have hpull3 : ∀ a₃ : Fin m,
      (∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∑ a₁ : Fin m, ∑ a₀ : Fin m,
          ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₂ : Fin m, ∑ a₁ : Fin m, ∑ a₀ : Fin m,
        ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄]) := by
    intro a₃
    have hint0 : ∀ (a₂ a₁ a₀ : Fin m), Continuous fun u₄ : ℝ ↦
        ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
              g (toLp2 ![u₁, u₂, u₃, u₄]) := by
      intro a₂ a₁ a₀
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (u₄ u₃ : ℝ) ↦
          ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
              g (toLp2 ![u₁, u₂, u₃, u₄])) ?_ _ _
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (u₂ : ℝ) ↦
          ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
            g (toLp2 ![u₁, u₂, p.2, p.1])) ?_ _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : (ℝ × ℝ) × ℝ) (u₁ : ℝ) ↦ g (toLp2 ![u₁, q.2, q.1.2, q.1.1]))
        (hg.comp <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_snd
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
          · exact continuous_fst.comp (continuous_fst.comp continuous_fst)) _ _
    rw [intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₂ _ ↦
      Continuous.intervalIntegrable
        (continuous_finset_sum (α := ℝ) (Finset.univ : Finset (Fin m)) _ fun a₁ _ ↦
          continuous_finset_sum (α := ℝ) (Finset.univ : Finset (Fin m)) _ fun a₀ _ ↦
            hint0 a₂ a₁ a₀) _ _]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₁ _ ↦
      Continuous.intervalIntegrable
        (continuous_finset_sum (α := ℝ) (Finset.univ : Finset (Fin m)) _ fun a₀ _ ↦
          hint0 a₂ a₁ a₀) _ _]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    exact intervalIntegral_finset_sum (Finset.univ : Finset (Fin m)) _ _ _ fun a₀ _ ↦
      (hint0 a₂ a₁ a₀).intervalIntegrable _ _
  rw [hΩ_it]
  simp_rw [hcell_it]
  rw [intervalIntegral_zero_one_eq_sum_fin m hm _ hcont4]
  simp_rw [intervalIntegral_zero_one_eq_sum_fin m hm _ (hcont3 _)]
  simp_rw [intervalIntegral_zero_one_eq_sum_fin m hm _ (hcont2' _ _)]
  simp_rw [intervalIntegral_zero_one_eq_sum_fin m hm _ (hcont1 _ _ _)]
  have hstep1 :
      (∑ a₃ : Fin m, ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∑ a₁ : Fin m, ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∑ a₀ : Fin m, ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
              g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₃ : Fin m, ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∑ a₁ : Fin m, ∑ a₀ : Fin m,
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄]) :=
    Finset.sum_congr rfl fun a₃ _ ↦ intervalIntegral.integral_congr fun u₄ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ intervalIntegral.integral_congr fun u₃ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ hpull1 u₄ u₃ a₁
  have hstep2 :
      (∑ a₃ : Fin m, ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∑ a₁ : Fin m, ∑ a₀ : Fin m,
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₃ : Fin m, ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∑ a₁ : Fin m, ∑ a₀ : Fin m,
          ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄]) :=
    Finset.sum_congr rfl fun a₃ _ ↦ intervalIntegral.integral_congr fun u₄ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ hpull2 u₄ a₂
  have hstep3 :
      (∑ a₃ : Fin m, ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∑ a₂ : Fin m, ∑ a₁ : Fin m, ∑ a₀ : Fin m,
          ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄])) =
      ∑ a₃ : Fin m, ∑ a₂ : Fin m, ∑ a₁ : Fin m, ∑ a₀ : Fin m,
        ∫ u₄ in ((a₃ : ℝ) / (m : ℝ))..(((a₃ : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₃ in ((a₂ : ℝ) / (m : ℝ))..(((a₂ : ℕ) + 1 : ℝ) / (m : ℝ)),
            ∫ u₂ in ((a₁ : ℝ) / (m : ℝ))..(((a₁ : ℕ) + 1 : ℝ) / (m : ℝ)),
              ∫ u₁ in ((a₀ : ℝ) / (m : ℝ))..(((a₀ : ℕ) + 1 : ℝ) / (m : ℝ)),
                g (toLp2 ![u₁, u₂, u₃, u₄]) :=
    Finset.sum_congr rfl fun a₃ _ ↦ hpull3 a₃
  rw [hstep1, hstep2, hstep3]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((Fin m × Fin m) × Fin m) × Fin m ≃ (Fin 4 → Fin m) :=
    { toFun := fun p ↦ ![p.2, p.1.2, p.1.1.2, p.1.1.1]
      invFun := fun a ↦ (((a 3, a 2), a 1), a 0)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
  exact Equiv.sum_comp e fun a ↦
    ∫ u₄ in ((a 3 : ℝ) / (m : ℝ))..(((a 3 : ℕ) + 1 : ℝ) / (m : ℝ)),
      ∫ u₃ in ((a 2 : ℝ) / (m : ℝ))..(((a 2 : ℕ) + 1 : ℝ) / (m : ℝ)),
        ∫ u₂ in ((a 1 : ℝ) / (m : ℝ))..(((a 1 : ℕ) + 1 : ℝ) / (m : ℝ)),
          ∫ u₁ in ((a 0 : ℝ) / (m : ℝ))..(((a 0 : ℕ) + 1 : ℝ) / (m : ℝ)),
            g (toLp2 ![u₁, u₂, u₃, u₄])

/-- **Concrete `O(h^{𝒬 + 1})` composite quadrature convergence on the uniform tesseract grid
`𝒯_tesseract` of `Ω = [0, 1]^4`** (`Section 6.2`, `main.tex` lines 813–860): instantiating
`composite_quadrature_error_le` on the `m^4` cells of `uniformTesseractCell m hm` gives global
quadrature error bounded by
`(2 * M / ((qOrder + 1).factorial : ℝ)) *
  (2 * charGridLength 1 (tesseractGridElementCount m)) ^ (qOrder + 1)`. -/
theorem composite_uniformTesseractGrid_quadrature_error_le (m : ℕ) (hm : 1 ≤ m)
    {N qOrder : ℕ} {Q : QuadratureRule N}
    (hpos : Q.IsPositive) (hsub : Q.IsSubsetOf refTesseract)
    (hex : Q.IsExactOnPoly refTesseract qOrder)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ (qOrder + 1) f)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ y ∈ unitDomain4, ‖iteratedFDeriv ℝ (qOrder + 1) f y‖ ≤ M) :
    |(∑ a : Fin 4 → Fin m, ((uniformTesseractCell m hm a).pushforwardRule Q).eval f) -
        ∫ x in unitDomain4, f x| ≤
      (2 * M / ((qOrder + 1).factorial : ℝ)) *
        (2 * charGridLength 1 (tesseractGridElementCount m)) ^ (qOrder + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_nonneg : 0 ≤ 2 * charGridLength 1 (tesseractGridElementCount m) := by
    rw [charGridLength_tesseractGrid hm]; positivity
  have hbound := composite_quadrature_error_le isCompact_refTesseract Finset.univ
    (uniformTesseractCell m hm)
    (fun a _ ↦ uniformTesseractCell_domain_subset_unitDomain4 m hm a)
    (sum_volume_uniformTesseractGrid m hm)
    (fun g hg ↦ setIntegral_unitDomain4_eq_sum_uniformTesseractGrid m hm g hg)
    hpos hsub hex hf
    (fun a _ ↦ convex_uniformTesseractCell_domain m hm a)
    (fun a _ ↦ nonempty_uniformTesseractCell_domain m hm a)
    hM_nonneg hh_nonneg hM
    (fun a _ x y hx hy ↦ diam_uniformTesseractCell_le m hm a hx hy)
  simpa [volume_unitDomain4] using hbound

end MultiElementGridsAndConvergence

end Papers.arxiv_2012_08701
