module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_01471.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Rapidly Convergent Approximation Method (Section 3)

Formalizes Section 3 of `arXiv:2011.01471v1`:

1. Exponential differential operator factorization:
   `rcamScalarOp_eq`, `rcamOp_eq`, linearity (`rcamScalarOp_add`, `rcamScalarOp_const_mul`,
   `rcamScalarOp_sub`), action on exponential monomials (`rcamScalarOp_const_mul_exp`), and
   annihilation of the homogeneous kernel (`rcamScalarOp_homogeneous_eq_zero`).
2. Triple-integral inverse operator (-):
   right-inverse identities (`rcamScalarOp_rcamScalarInv`, `rcamOp_rcamInv`), left-inverse
   integration-by-parts identities (`rcamScalarInv_rcamScalarOp`, `rcamInv_eq_sub_homogeneous`),
   and the equivalent integral equation (`rcam_integral_equation`).
3. Adomian polynomials:
   base evaluations (`adomianPoly_zero`, `adomianPoly_one`), linearity (`adomianPoly_add`,
   `adomianPoly_const_mul`, `adomianPoly_sub`), local congruence (`adomianPoly_congr`),
   monomial extraction (`adomianPoly_pow_self`), and the Cauchy product (`adomianPoly_mul`).
4. Localized boundary-condition analysis at `-\infty` and `+\infty`
   (-): `tendsto_homogeneous_atBot_of_pos`,
   `tendsto_homogeneous_atBot_of_neg`, `tendsto_homogeneous_atTop_of_pos`,
   `tendsto_homogeneous_atTop_of_neg`, and the multi-component Cases I, II, III
   (`rcam_case_I_atBot`, `rcam_case_II_atBot`, `rcam_case_III_atBot`, `rcam_case_I_atTop`,
   `rcam_cases_atTop`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set Topology

/-! ### 1. Exponential Differential Operator Factorization -/

private theorem hasDerivAt_exp_const_mul (a x : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * x)) x := by
  have h1 : HasDerivAt (fun s ↦ a * s) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  simpa [mul_comm] using h1.exp

private theorem exp_mul_exp_cancel {a b : ℝ} (h : a + b = 0) :
    Real.exp a * Real.exp b = 1 := by
  rw [← Real.exp_add, h, Real.exp_zero]

private theorem differentiableAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {m n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hmn : m < n) : DifferentiableAt ℝ (iteratedDeriv m f) x := by
  have h := hf.differentiableWithinAt_iteratedDerivWithin (m := m) (by exact_mod_cast hmn)
    (by simp [uniqueDiffOn_univ])
  simpa [differentiableWithinAt_univ, iteratedDerivWithin_univ] using h

private theorem hasDerivAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have hd : DifferentiableAt ℝ (deriv f) x := by
    simpa [iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_of_contDiffAt (m := 1) (n := 3) hf (by omega)
  rw [show iteratedDeriv 2 f x = deriv (deriv f) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hd.hasDerivAt

private theorem hasDerivAt_iteratedDeriv2_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv 2 f) x :=
    differentiableAt_iteratedDeriv_of_contDiffAt (m := 2) (n := 3) hf (by omega)
  rw [congrFun (iteratedDeriv_succ (n := 2) (f := f)) x]
  exact hd.hasDerivAt

private theorem hasDerivAt_inner_exp_deriv {f : ℝ → ℝ} {lam s : ℝ} (hf : ContDiffAt ℝ 3 f s) :
    HasDerivAt (fun r ↦ Real.exp (lam * r) * deriv f r)
      (Real.exp (lam * s) * (iteratedDeriv 2 f s + lam * deriv f s)) s := by
  convert (hasDerivAt_exp_const_mul lam s).mul (hasDerivAt_deriv_of_contDiffAt hf) using 1
  ring

/-- Exponential differential operator factorization: for any `C^3` scalar function `f` at `x`,
`e^{\lambda x} (e^{-2\lambda x} (e^{\lambda x} f'(x))')' = f'''(x) - \lambda^2 f'(x)`. -/
theorem rcamScalarOp_eq {f : ℝ → ℝ} {lam x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    rcamScalarOp lam f x = iteratedDeriv 3 f x - lam ^ 2 * deriv f x := by
  rw [rcamScalarOp_apply]
  have heq : (fun s ↦ Real.exp (-2 * lam * s) *
      deriv (fun r ↦ Real.exp (lam * r) * deriv f r) s) =ᶠ[𝓝 x]
      (fun s ↦ Real.exp (-lam * s) * (iteratedDeriv 2 f s + lam * deriv f s)) := by
    filter_upwards [hf.eventually (by simp)] with s hs
    rw [(hasDerivAt_inner_exp_deriv hs).deriv, ← mul_assoc, ← Real.exp_add]
    congr 1; ring_nf
  rw [heq.deriv_eq]
  have houter : HasDerivAt
      (fun s ↦ Real.exp (-lam * s) * (iteratedDeriv 2 f s + lam * deriv f s))
      (Real.exp (-lam * x) * (iteratedDeriv 3 f x - lam ^ 2 * deriv f x)) x := by
    have hD1 := hasDerivAt_deriv_of_contDiffAt hf
    have hD2 := hasDerivAt_iteratedDeriv2_of_contDiffAt hf
    convert (hasDerivAt_exp_const_mul (-lam) x).mul (hD2.add (hD1.const_mul lam)) using 1
    simp only [Pi.add_apply]; ring
  rw [houter.deriv, ← mul_assoc, exp_mul_exp_cancel (by ring), one_mul]

/-- Vector exponential differential operator factorization:
`\hat{\mathcal{O}}[\mathcal{X}]_i(x) = X_i'''(x) - \lambda_i^2 X_i'(x)`. -/
theorem rcamOp_eq {m : ℕ} {lam : Fin m → ℝ} {X : Fin m → ℝ → ℝ} {i : Fin m} {x : ℝ}
    (hX : ContDiffAt ℝ 3 (X i) x) :
    rcamOp lam X i x = iteratedDeriv 3 (X i) x - (lam i) ^ 2 * deriv (X i) x := by
  rw [rcamOp_apply]
  exact rcamScalarOp_eq hX

private theorem deriv_const_mul_exp (A μ : ℝ) :
    deriv (fun s ↦ A * Real.exp (μ * s)) = fun s ↦ (A * μ) * Real.exp (μ * s) := by
  ext s
  rw [((hasDerivAt_exp_const_mul μ s).const_mul A).deriv]
  ring

private theorem iteratedDeriv_const_mul_exp (n : ℕ) (A μ : ℝ) :
    iteratedDeriv n (fun s ↦ A * Real.exp (μ * s)) = fun s ↦ A * μ ^ n * Real.exp (μ * s) := by
  induction n generalizing A with
  | zero => ext s; simp
  | succ n ih =>
    rw [iteratedDeriv_succ', deriv_const_mul_exp, ih (A * μ)]
    ext s; ring

/-- Action of the scalar RCAM differential operator on an exponential monomial:
`\hat{O}_\lambda[A e^{\mu x}] = A \mu (\mu^2 - \lambda^2) e^{\mu x}`. -/
theorem rcamScalarOp_const_mul_exp (lam A μ x : ℝ) :
    rcamScalarOp lam (fun s ↦ A * Real.exp (μ * s)) x =
      A * μ * (μ ^ 2 - lam ^ 2) * Real.exp (μ * x) := by
  have hcd : ContDiffAt ℝ 3 (fun s ↦ A * Real.exp (μ * s)) x := by fun_prop
  rw [rcamScalarOp_eq hcd, iteratedDeriv_const_mul_exp, deriv_const_mul_exp]
  ring

/-- Additivity of the scalar RCAM differential operator on `C^3` functions. -/
theorem rcamScalarOp_add {f g : ℝ → ℝ} {lam x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    rcamScalarOp lam (fun s ↦ f s + g s) x = rcamScalarOp lam f x + rcamScalarOp lam g x := by
  rw [rcamScalarOp_eq (hf.add hg), rcamScalarOp_eq hf, rcamScalarOp_eq hg]
  have hadd : (fun s ↦ f s + g s) = f + g := rfl
  rw [hadd, iteratedDeriv_add hf hg,
    deriv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  ring

/-- Homogeneous scaling of the scalar RCAM differential operator on `C^3` functions. -/
theorem rcamScalarOp_const_mul {f : ℝ → ℝ} {lam c x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    rcamScalarOp lam (fun s ↦ c * f s) x = c * rcamScalarOp lam f x := by
  rw [rcamScalarOp_eq (contDiffAt_const.mul hf), rcamScalarOp_eq hf,
    iteratedDeriv_const_mul_field c f, deriv_const_mul_field c]
  ring

/-- Subtractivity of the scalar RCAM differential operator on `C^3` functions. -/
theorem rcamScalarOp_sub {f g : ℝ → ℝ} {lam x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    rcamScalarOp lam (fun s ↦ f s - g s) x = rcamScalarOp lam f x - rcamScalarOp lam g x := by
  have heq : (fun s ↦ f s - g s) = (fun s ↦ f s + (-1 : ℝ) * g s) := by ext s; ring
  rw [heq, rcamScalarOp_add hf (contDiffAt_const.mul hg), rcamScalarOp_const_mul hg]
  ring

/-- Any linear combination `c e^{\lambda x} + d e^{-\lambda x} + e` lies in the kernel of
`rcamScalarOp lam`. -/
theorem rcamScalarOp_homogeneous_eq_zero (lam c d e x : ℝ) :
    rcamScalarOp lam (fun s ↦ c * Real.exp (lam * s) + d * Real.exp (-lam * s) + e) x = 0 := by
  have h1 : ContDiffAt ℝ 3 (fun s ↦ c * Real.exp (lam * s)) x := by fun_prop
  have h2 : ContDiffAt ℝ 3 (fun s ↦ d * Real.exp (-lam * s)) x := by fun_prop
  have h3 : ContDiffAt ℝ 3 (fun s : ℝ ↦ e * Real.exp (0 * s)) x := by fun_prop
  have heq : (fun s ↦ c * Real.exp (lam * s) + d * Real.exp (-lam * s) + e) =
      (fun s ↦ (c * Real.exp (lam * s) + d * Real.exp (-lam * s)) + e * Real.exp (0 * s)) := by
    ext s; simp
  rw [heq, rcamScalarOp_add (h1.add h2) h3, rcamScalarOp_add h1 h2,
    rcamScalarOp_const_mul_exp, rcamScalarOp_const_mul_exp, rcamScalarOp_const_mul_exp]
  ring

/-! ### 2. Triple-Integral Inverse Operator -/

private theorem hasDerivAt_intervalIntegral_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (x₀ s : ℝ) : HasDerivAt (fun t ↦ ∫ u in x₀..t, g u) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable x₀ s)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- Right-inverse property of `rcamScalarInv`: for any continuous `F`,
`\hat{O}_\lambda[\hat{O}_\lambda^{-1}[F]](x) = F(x)`. -/
theorem rcamScalarOp_rcamScalarInv {F : ℝ → ℝ} (hF : Continuous F) (lam x₀ x : ℝ) :
    rcamScalarOp lam (rcamScalarInv lam x₀ F) x = F x := by
  rw [rcamScalarOp_apply]
  set G₃ : ℝ → ℝ := fun x₂ ↦ ∫ x₃ in x₀..x₂, Real.exp (-lam * x₃) * F x₃
  set G₂ : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in x₀..x₁, Real.exp (2 * lam * x₂) * G₃ x₂
  set G₁ : ℝ → ℝ := fun t ↦ ∫ x₁ in x₀..t, Real.exp (-lam * x₁) * G₂ x₁
  have hderiv₃ : ∀ s, HasDerivAt G₃ (Real.exp (-lam * s) * F s) s :=
    hasDerivAt_intervalIntegral_of_continuous (by fun_prop) x₀
  have hG₃_cont : Continuous G₃ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hderiv₃ s).continuousAt
  have hderiv₂ : ∀ s, HasDerivAt G₂ (Real.exp (2 * lam * s) * G₃ s) s :=
    hasDerivAt_intervalIntegral_of_continuous (by fun_prop) x₀
  have hG₂_cont : Continuous G₂ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hderiv₂ s).continuousAt
  have hderiv₁ : ∀ r, HasDerivAt G₁ (Real.exp (-lam * r) * G₂ r) r :=
    hasDerivAt_intervalIntegral_of_continuous (by fun_prop) x₀
  have hinv_eq : rcamScalarInv lam x₀ F = G₁ := funext fun t ↦ rcamScalarInv_apply lam x₀ F t
  have hstep1 : (fun r ↦ Real.exp (lam * r) * deriv (rcamScalarInv lam x₀ F) r) = G₂ := by
    ext r
    rw [hinv_eq, (hderiv₁ r).deriv, ← mul_assoc, exp_mul_exp_cancel (by ring), one_mul]
  have hstep2 : (fun s ↦ Real.exp (-2 * lam * s) *
      deriv (fun r ↦ Real.exp (lam * r) * deriv (rcamScalarInv lam x₀ F) r) s) = G₃ := by
    ext s
    rw [hstep1, (hderiv₂ s).deriv, ← mul_assoc, exp_mul_exp_cancel (by ring), one_mul]
  rw [hstep2, (hderiv₃ x).deriv, ← mul_assoc, exp_mul_exp_cancel (by ring), one_mul]

/-- Vector right-inverse property: for continuous `F i`,
`\hat{\mathcal{O}}[\hat{\mathcal{O}}^{-1}[F]]_i(x) = F_i(x)`. -/
theorem rcamOp_rcamInv {m : ℕ} {F : Fin m → ℝ → ℝ} (lam : Fin m → ℝ) (x₀ : ℝ) {i : Fin m}
    (hF : Continuous (F i)) (x : ℝ) :
    rcamOp lam (rcamInv lam x₀ F) i x = F i x := by
  have heq : rcamInv lam x₀ F i = rcamScalarInv (lam i) x₀ (F i) :=
    funext fun s ↦ rcamInv_apply lam x₀ F i s
  rw [rcamOp_apply, heq]
  exact rcamScalarOp_rcamScalarInv hF (lam i) x₀ x

/-- Left-inverse / integration-by-parts identity: for a `C^3` function `f` and `\lambda \neq 0`,
applying `\hat{O}_\lambda^{-1}` to `f''' - \lambda^2 f'` recovers `f` up to a homogeneous
solution `C e^{\lambda x} + D e^{-\lambda x} + E`. -/
theorem rcamScalarInv_rcamScalarOp {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {lam : ℝ} (hlam : lam ≠ 0) (x₀ : ℝ) :
    ∃ C D E : ℝ, ∀ x : ℝ,
      rcamScalarInv lam x₀ (fun s ↦ iteratedDeriv 3 f s - lam ^ 2 * deriv f s) x =
        f x - C * Real.exp (lam * x) - D * Real.exp (-lam * x) - E := by
  have hcont_d1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hcont_d2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by norm_num)
  have hcont_d3 : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 (by norm_num)
  have hdiff_f : ∀ s, HasDerivAt f (deriv f s) s := fun s ↦
    (hf.differentiable (by norm_num) s).hasDerivAt
  have hdiff_d1 : ∀ s, HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := fun s ↦
    hasDerivAt_deriv_of_contDiffAt hf.contDiffAt
  have hdiff_d2 : ∀ s, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f s) s := fun s ↦
    hasDerivAt_iteratedDeriv2_of_contDiffAt hf.contDiffAt
  set H₁ : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * (iteratedDeriv 2 f s + lam * deriv f s)
  set K₁ : ℝ := H₁ x₀
  have hH₁_deriv : ∀ s, HasDerivAt H₁
      (Real.exp (-lam * s) * (iteratedDeriv 3 f s - lam ^ 2 * deriv f s)) s := fun s ↦ by
    have h := (hasDerivAt_exp_const_mul (-lam) s).mul
      ((hdiff_d2 s).add ((hdiff_d1 s).const_mul lam))
    convert h using 1; simp only [Pi.add_apply]; ring
  have hcont₁ : Continuous (fun s ↦ Real.exp (-lam * s) *
      (iteratedDeriv 3 f s - lam ^ 2 * deriv f s)) := by fun_prop
  have hint₁ : ∀ x₂, ∫ x₃ in x₀..x₂, Real.exp (-lam * x₃) *
      (iteratedDeriv 3 f x₃ - lam ^ 2 * deriv f x₃) = H₁ x₂ - K₁ := fun x₂ ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH₁_deriv s)
      (hcont₁.intervalIntegrable x₀ x₂)
  set H₂ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * deriv f s -
    (K₁ / (2 * lam)) * Real.exp (2 * lam * s)
  set K₂ : ℝ := H₂ x₀
  have hH₂_deriv : ∀ s, HasDerivAt H₂ (Real.exp (2 * lam * s) * (H₁ s - K₁)) s := fun s ↦ by
    have ha := (hasDerivAt_exp_const_mul lam s).mul (hdiff_d1 s)
    have hb := (hasDerivAt_exp_const_mul (2 * lam) s).const_mul (K₁ / (2 * lam))
    convert ha.sub hb using 1
    simp only [H₁]
    have hexp : Real.exp (2 * lam * s) * Real.exp (-lam * s) = Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : K₁ / (2 * lam) * (2 * lam * Real.exp (2 * lam * s)) =
        K₁ * Real.exp (2 * lam * s) := by field_simp [hlam]
    rw [hcancel]
    calc Real.exp (2 * lam * s) *
          (Real.exp (-lam * s) * (iteratedDeriv 2 f s + lam * deriv f s) - K₁)
        = (Real.exp (2 * lam * s) * Real.exp (-lam * s)) *
            (iteratedDeriv 2 f s + lam * deriv f s) - Real.exp (2 * lam * s) * K₁ := by ring
      _ = lam * Real.exp (lam * s) * deriv f s + Real.exp (lam * s) * iteratedDeriv 2 f s -
            K₁ * Real.exp (2 * lam * s) := by rw [hexp]; ring
  have hcont₂ : Continuous (fun s ↦ Real.exp (2 * lam * s) * (H₁ s - K₁)) := by
    simp only [H₁]; fun_prop
  have hint₂ : ∀ x₁, ∫ x₂ in x₀..x₁, Real.exp (2 * lam * x₂) * (H₁ x₂ - K₁) = H₂ x₁ - K₂ :=
    fun x₁ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH₂_deriv s)
      (hcont₂.intervalIntegrable x₀ x₁)
  set H₃ : ℝ → ℝ := fun s ↦ f s - (K₁ / (2 * lam ^ 2)) * Real.exp (lam * s) +
    (K₂ / lam) * Real.exp (-lam * s)
  have hH₃_deriv : ∀ s, HasDerivAt H₃ (Real.exp (-lam * s) * (H₂ s - K₂)) s := fun s ↦ by
    have hb := (hasDerivAt_exp_const_mul lam s).const_mul (K₁ / (2 * lam ^ 2))
    have hc := (hasDerivAt_exp_const_mul (-lam) s).const_mul (K₂ / lam)
    convert ((hdiff_f s).sub hb).add hc using 1
    simp only [H₂]
    have hexp2 : Real.exp (-lam * s) * Real.exp (2 * lam * s) = Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : Real.exp (-lam * s) *
        (Real.exp (lam * s) * deriv f s - K₁ / (2 * lam) * Real.exp (2 * lam * s) - K₂) =
        deriv f s - K₁ / (2 * lam) * Real.exp (lam * s) - K₂ * Real.exp (-lam * s) := by
      calc Real.exp (-lam * s) *
            (Real.exp (lam * s) * deriv f s - K₁ / (2 * lam) * Real.exp (2 * lam * s) - K₂)
          = (Real.exp (-lam * s) * Real.exp (lam * s)) * deriv f s -
              K₁ / (2 * lam) * (Real.exp (-lam * s) * Real.exp (2 * lam * s)) -
              K₂ * Real.exp (-lam * s) := by ring
        _ = deriv f s - K₁ / (2 * lam) * Real.exp (lam * s) - K₂ * Real.exp (-lam * s) := by
            rw [exp_mul_exp_cancel (by ring), hexp2, one_mul]
    rw [hmul]; field_simp [hlam]; ring
  have hcont₃ : Continuous (fun s ↦ Real.exp (-lam * s) * (H₂ s - K₂)) := by
    simp only [H₂]; fun_prop
  refine ⟨K₁ / (2 * lam ^ 2), -K₂ / lam, H₃ x₀, fun x ↦ ?_⟩
  rw [rcamScalarInv_apply]
  simp_rw [hint₁, hint₂]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH₃_deriv s)
    (hcont₃.intervalIntegrable x₀ x)]
  simp only [H₃]; ring

/-- Vector left-inverse / integration-by-parts identity: for a `C^3` vector function `X` and
nonvanishing diagonal entries `\lambda_i \neq 0`,
`\hat{\mathcal{O}}^{-1}[X''' - \mathcal{A}^2 X'] = X - C e^{\mathcal{A} x} - D e^{-\mathcal{A} x}`
`- E`. -/
theorem rcamInv_eq_sub_homogeneous {m : ℕ} {lam : Fin m → ℝ} {X : Fin m → ℝ → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (hX : ∀ i, ContDiff ℝ 3 (X i)) (x₀ : ℝ) :
    ∃ C D E : Fin m → ℝ, ∀ i x,
      rcamInv lam x₀ (fun j s ↦ iteratedDeriv 3 (X j) s - (lam j) ^ 2 * deriv (X j) s) i x =
        X i x - C i * Real.exp (lam i * x) - D i * Real.exp (-lam i * x) - E i := by
  have hcomp : ∀ i : Fin m, ∃ C D E : ℝ, ∀ x : ℝ,
      rcamScalarInv (lam i) x₀
        (fun s ↦ iteratedDeriv 3 (X i) s - (lam i) ^ 2 * deriv (X i) s) x =
        X i x - C * Real.exp (lam i * x) - D * Real.exp (-lam i * x) - E :=
    fun i ↦ rcamScalarInv_rcamScalarOp (hX i) (hlam i) x₀
  choose C D E hCDE using hcomp
  exact ⟨C, D, E, fun i x ↦ by simpa [rcamInv_apply] using hCDE i x⟩

/-- Equivalent integral equation: any `C^3` solution `X` of `X_i''' - \lambda_i^2 X_i' = N_i`
with `\lambda_i \neq 0` satisfies
`X_i(x) = E_i + C_i e^{\lambda_i x} + D_i e^{-\lambda_i x} + \hat{\mathcal{O}}^{-1}[N]_i(x)`. -/
theorem rcam_integral_equation {m : ℕ} {lam : Fin m → ℝ} {X N : Fin m → ℝ → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hode : ∀ i x, iteratedDeriv 3 (X i) x - (lam i) ^ 2 * deriv (X i) x = N i x) (x₀ : ℝ) :
    ∃ C D E : Fin m → ℝ, ∀ i x,
      X i x = E i + C i * Real.exp (lam i * x) + D i * Real.exp (-lam i * x) +
        rcamInv lam x₀ N i x := by
  obtain ⟨C, D, E, hCDE⟩ := rcamInv_eq_sub_homogeneous hlam hX x₀
  have hN : (fun j s ↦ iteratedDeriv 3 (X j) s - (lam j) ^ 2 * deriv (X j) s) = N := by
    ext j s; exact hode j s
  rw [hN] at hCDE
  exact ⟨C, D, E, fun i x ↦ by linarith [hCDE i x]⟩

/-! ### 3. Adomian Polynomials -/

/-- Zeroth Adomian polynomial: `\Delta_0(\Phi) = \Phi(0)`. -/
theorem adomianPoly_zero (Φ : ℝ → ℝ) : adomianPoly 0 Φ = Φ 0 := by
  simp [adomianPoly_apply, iteratedDeriv_zero]

/-- First Adomian polynomial: `\Delta_1(\Phi) = \Phi'(0)`. -/
theorem adomianPoly_one (Φ : ℝ → ℝ) : adomianPoly 1 Φ = deriv Φ 0 := by
  simp [adomianPoly_apply, iteratedDeriv_one]

/-- Additivity of Adomian polynomials on `C^n` functions at `0`. -/
theorem adomianPoly_add {n : ℕ} {Φ₁ Φ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ n Φ₁ 0) (h₂ : ContDiffAt ℝ n Φ₂ 0) :
    adomianPoly n (fun ε ↦ Φ₁ ε + Φ₂ ε) = adomianPoly n Φ₁ + adomianPoly n Φ₂ := by
  have hadd : (fun ε ↦ Φ₁ ε + Φ₂ ε) = Φ₁ + Φ₂ := rfl
  rw [adomianPoly_apply, adomianPoly_apply, adomianPoly_apply, hadd,
    iteratedDeriv_add h₁ h₂, mul_add]

/-- Homogeneous scaling of Adomian polynomials. -/
theorem adomianPoly_const_mul (n : ℕ) (c : ℝ) (Φ : ℝ → ℝ) :
    adomianPoly n (fun ε ↦ c * Φ ε) = c * adomianPoly n Φ := by
  rw [adomianPoly_apply, adomianPoly_apply, iteratedDeriv_const_mul_field]
  ring

/-- Subtractivity of Adomian polynomials on `C^n` functions at `0`. -/
theorem adomianPoly_sub {n : ℕ} {Φ₁ Φ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ n Φ₁ 0) (h₂ : ContDiffAt ℝ n Φ₂ 0) :
    adomianPoly n (fun ε ↦ Φ₁ ε - Φ₂ ε) = adomianPoly n Φ₁ - adomianPoly n Φ₂ := by
  have hsub : (fun ε ↦ Φ₁ ε - Φ₂ ε) = Φ₁ - Φ₂ := rfl
  rw [adomianPoly_apply, adomianPoly_apply, adomianPoly_apply, hsub,
    iteratedDeriv_sub h₁ h₂, mul_sub]

/-- Local congruence of Adomian polynomials: functions agreeing near `0` have identical Adomian
polynomials. -/
theorem adomianPoly_congr {n : ℕ} {Φ₁ Φ₂ : ℝ → ℝ} (h : Φ₁ =ᶠ[𝓝 0] Φ₂) :
    adomianPoly n Φ₁ = adomianPoly n Φ₂ := by
  rw [adomianPoly_apply, adomianPoly_apply, h.iteratedDeriv_eq n]

private theorem iteratedDeriv_pow_self (n k : ℕ) :
    iteratedDeriv n (fun ε : ℝ ↦ ε ^ k) =
      fun ε ↦ (Nat.descFactorial k n : ℝ) * ε ^ (k - n) := by
  induction n generalizing k with
  | zero => ext ε; simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      rw [show deriv (fun ε : ℝ ↦ ε ^ 0) = fun _ ↦ (0 : ℝ) by ext ε; simp]
      ext ε; simp
    | succ k =>
      rw [show deriv (fun ε : ℝ ↦ ε ^ (k + 1)) = fun ε ↦ ((k + 1 : ℕ) : ℝ) * ε ^ k by
        ext ε; simp]
      ext ε
      rw [iteratedDeriv_const_mul_field, ih k, Nat.succ_descFactorial_succ]
      push_cast; ring

/-- Monomial coefficient extraction via Adomian polynomials:
`\Delta_n(\epsilon \mapsto \epsilon^k) = \delta_{n, k}`. -/
theorem adomianPoly_pow_self (n k : ℕ) :
    adomianPoly n (fun ε : ℝ ↦ ε ^ k) = if n = k then 1 else 0 := by
  rw [adomianPoly_apply, iteratedDeriv_pow_self]
  by_cases hnk : n = k
  · subst hnk
    simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp only [hnk, ↓reduceIte]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · rw [zero_pow (by omega : k - n ≠ 0), mul_zero, mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

/-- Cauchy product formula for Adomian polynomials: for `C^n` functions `f, g` at `0`,
`\Delta_n(f g) = \sum_{j = 0}^n \Delta_j(f) \Delta_{n - j}(g)`. -/
theorem adomianPoly_mul {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    adomianPoly n (fun ε ↦ f ε * g ε) =
      ∑ j ∈ Finset.range (n + 1), adomianPoly j f * adomianPoly (n - j) g := by
  have hmul : (fun ε ↦ f ε * g ε) = f * g := rfl
  rw [adomianPoly_apply, hmul, iteratedDeriv_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [adomianPoly_apply, adomianPoly_apply]
  have hfact : (n.choose j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjf : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : (Nat.factorial (n - j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hcoeff : (Nat.factorial n : ℝ)⁻¹ * (n.choose j : ℝ) =
      (Nat.factorial j : ℝ)⁻¹ * (Nat.factorial (n - j) : ℝ)⁻¹ := by
    field_simp [hn, hjf, hnjf]; linarith [hfact]
  calc (Nat.factorial n : ℝ)⁻¹ *
        ((n.choose j : ℝ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0)
      = ((Nat.factorial n : ℝ)⁻¹ * (n.choose j : ℝ)) *
          (iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0) := by ring
    _ = (Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j f 0 *
          ((Nat.factorial (n - j) : ℝ)⁻¹ * iteratedDeriv (n - j) g 0) := by rw [hcoeff]; ring

/-! ### 4. Localized Boundary-Condition Analysis (Cases I, II, III) -/

private theorem tendsto_exp_mul_atBot_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ Real.exp (lam * x)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hlam tendsto_id)

/-- Vanishing at `-\infty` for `\lambda > 0`: if `c e^{\lambda x} + d e^{-\lambda x} + e \to 0`
as `x \to -\infty`, then `d = 0` and `e = 0`. -/
theorem tendsto_homogeneous_atBot_of_pos {lam c d e : ℝ} (hlam : 0 < lam)
    (ht : Tendsto (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) atBot (𝓝 0)) :
    d = 0 ∧ e = 0 := by
  have hexp1 : Tendsto (fun x ↦ Real.exp (lam * x)) atBot (𝓝 0) :=
    tendsto_exp_mul_atBot_of_pos hlam
  have hexp2 : Tendsto (fun x ↦ Real.exp (2 * lam * x)) atBot (𝓝 0) :=
    tendsto_exp_mul_atBot_of_pos (by linarith)
  have hprod0 : Tendsto (fun x ↦ Real.exp (lam * x) *
      (c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e)) atBot (𝓝 0) := by
    simpa using hexp1.mul ht
  have hprod_eq : (fun x ↦ Real.exp (lam * x) *
      (c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e)) =
      (fun x ↦ c * Real.exp (2 * lam * x) + d + e * Real.exp (lam * x)) := by
    ext x
    have h1 : Real.exp (lam * x) * Real.exp (lam * x) = Real.exp (2 * lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (lam * x) * (c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e)
        = c * (Real.exp (lam * x) * Real.exp (lam * x)) +
            d * (Real.exp (lam * x) * Real.exp (-lam * x)) + e * Real.exp (lam * x) := by ring
      _ = c * Real.exp (2 * lam * x) + d + e * Real.exp (lam * x) := by
          rw [h1, exp_mul_exp_cancel (by ring), mul_one]
  have hprod_d : Tendsto (fun x ↦ c * Real.exp (2 * lam * x) + d + e * Real.exp (lam * x))
      atBot (𝓝 d) := by
    have h1 : Tendsto (fun x ↦ c * Real.exp (2 * lam * x)) atBot (𝓝 0) := by
      simpa using hexp2.const_mul c
    have h2 : Tendsto (fun x ↦ e * Real.exp (lam * x)) atBot (𝓝 0) := by
      simpa using hexp1.const_mul e
    simpa using (h1.add tendsto_const_nhds).add h2
  rw [hprod_eq] at hprod0
  have hd : d = 0 := tendsto_nhds_unique hprod_d hprod0
  subst hd
  have he_lim : Tendsto (fun x ↦ c * Real.exp (lam * x) + 0 * Real.exp (-lam * x) + e)
      atBot (𝓝 e) := by
    have h1 : Tendsto (fun x ↦ c * Real.exp (lam * x)) atBot (𝓝 0) := by
      simpa using hexp1.const_mul c
    simpa using h1.add (tendsto_const_nhds (x := e))
  exact ⟨rfl, tendsto_nhds_unique he_lim ht⟩

/-- Vanishing at `-\infty` for `\lambda < 0`: if `c e^{\lambda x} + d e^{-\lambda x} + e \to 0`
as `x \to -\infty`, then `c = 0` and `e = 0`. -/
theorem tendsto_homogeneous_atBot_of_neg {lam c d e : ℝ} (hlam : lam < 0)
    (ht : Tendsto (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) atBot (𝓝 0)) :
    c = 0 ∧ e = 0 := by
  have ht' : Tendsto (fun x ↦ d * Real.exp ((-lam) * x) + c * Real.exp (-(-lam) * x) + e)
      atBot (𝓝 0) := by
    convert ht using 1; ext x; simp only [neg_neg]; ring
  exact tendsto_homogeneous_atBot_of_pos (neg_pos.mpr hlam) ht'

/-- Vanishing at `+\infty` for `\lambda > 0`: if `c e^{\lambda x} + d e^{-\lambda x} + e \to 0`
as `x \to +\infty`, then `c = 0` and `e = 0`. -/
theorem tendsto_homogeneous_atTop_of_pos {lam c d e : ℝ} (hlam : 0 < lam)
    (ht : Tendsto (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) atTop (𝓝 0)) :
    c = 0 ∧ e = 0 := by
  have ht' : Tendsto (fun x ↦ d * Real.exp (lam * x) + c * Real.exp (-lam * x) + e)
      atBot (𝓝 0) := by
    convert ht.comp tendsto_neg_atBot_atTop using 1
    ext x; simp only [Function.comp_apply, mul_neg, neg_mul, neg_neg]; ring
  exact tendsto_homogeneous_atBot_of_pos hlam ht'

/-- Vanishing at `+\infty` for `\lambda < 0`: if `c e^{\lambda x} + d e^{-\lambda x} + e \to 0`
as `x \to +\infty`, then `d = 0` and `e = 0`. -/
theorem tendsto_homogeneous_atTop_of_neg {lam c d e : ℝ} (hlam : lam < 0)
    (ht : Tendsto (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) atTop (𝓝 0)) :
    d = 0 ∧ e = 0 := by
  have ht' : Tendsto (fun x ↦ d * Real.exp ((-lam) * x) + c * Real.exp (-(-lam) * x) + e)
      atTop (𝓝 0) := by
    convert ht using 1; ext x; simp only [neg_neg]; ring
  exact tendsto_homogeneous_atTop_of_pos (neg_pos.mpr hlam) ht'

private theorem tendsto_of_eq_homogeneous {l : Filter ℝ} {lam c d e : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e)
    (hlim : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) l (𝓝 0) := by
  have heq : (fun x ↦ c * Real.exp (lam * x) + d * Real.exp (-lam * x) + e) = f :=
    funext fun x ↦ (hf x).symm
  rwa [heq]

/-- Case I at `-\infty`: mixed signs `\lambda_i > 0` for `i < r` and `\lambda_i < 0` for
`i \ge r` with vanishing boundary condition `U_i(-\infty) = 0` forces `d_i = e_i = 0` for `i < r`
and `c_i = e_i = 0` for `i \ge r`. -/
theorem rcam_case_I_atBot {m r : ℕ} {lam c d e : Fin m → ℝ} {X₀ : Fin m → ℝ → ℝ}
    (hX₀ : ∀ i x, X₀ i x = c i * Real.exp (lam i * x) + d i * Real.exp (-lam i * x) + e i)
    (hpos : ∀ i : Fin m, i.val < r → 0 < lam i)
    (hneg : ∀ i : Fin m, r ≤ i.val → lam i < 0)
    (hlim : ∀ i, Tendsto (X₀ i) atBot (𝓝 0)) :
    (∀ i : Fin m, i.val < r →
      d i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = c i * Real.exp (lam i * x)) ∧
    (∀ i : Fin m, r ≤ i.val →
      c i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = d i * Real.exp (-lam i * x)) := by
  constructor
  · intro i hi
    obtain ⟨hd, he⟩ := tendsto_homogeneous_atBot_of_pos (hpos i hi)
      (tendsto_of_eq_homogeneous (hX₀ i) (hlim i))
    exact ⟨hd, he, fun x ↦ by rw [hX₀ i x, hd, he]; ring⟩
  · intro i hi
    obtain ⟨hc, he⟩ := tendsto_homogeneous_atBot_of_neg (hneg i hi)
      (tendsto_of_eq_homogeneous (hX₀ i) (hlim i))
    exact ⟨hc, he, fun x ↦ by rw [hX₀ i x, hc, he]; ring⟩

/-- Case II at `-\infty`: when all `\lambda_i > 0` and `U_i(-\infty) = 0`, all `d_i = e_i = 0`
and the leading RCAM term reduces to `U_{i, 0}(x) = c_i e^{\lambda_i x}`. -/
theorem rcam_case_II_atBot {m : ℕ} {lam c d e : Fin m → ℝ} {X₀ : Fin m → ℝ → ℝ}
    (hX₀ : ∀ i x, X₀ i x = c i * Real.exp (lam i * x) + d i * Real.exp (-lam i * x) + e i)
    (hpos : ∀ i, 0 < lam i)
    (hlim : ∀ i, Tendsto (X₀ i) atBot (𝓝 0)) :
    ∀ i, d i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = c i * Real.exp (lam i * x) := fun i ↦
  (rcam_case_I_atBot (r := m) hX₀ (fun j _ ↦ hpos j)
    (fun j hj ↦ absurd hj (not_le_of_gt j.isLt)) hlim).1 i i.isLt

/-- Case III at `-\infty`: when all `\lambda_i < 0` and `U_i(-\infty) = 0`, all `c_i = e_i = 0`
and the leading RCAM term reduces to `U_{i, 0}(x) = d_i e^{-\lambda_i x}`. -/
theorem rcam_case_III_atBot {m : ℕ} {lam c d e : Fin m → ℝ} {X₀ : Fin m → ℝ → ℝ}
    (hX₀ : ∀ i x, X₀ i x = c i * Real.exp (lam i * x) + d i * Real.exp (-lam i * x) + e i)
    (hneg : ∀ i, lam i < 0)
    (hlim : ∀ i, Tendsto (X₀ i) atBot (𝓝 0)) :
    ∀ i, c i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = d i * Real.exp (-lam i * x) := fun i ↦
  (rcam_case_I_atBot (r := 0) hX₀ (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun j _ ↦ hneg j) hlim).2 i (Nat.zero_le _)

/-- Dual Case I at `+\infty`: mixed signs `\lambda_i > 0` (`i < r`) and `\lambda_i < 0` (`i \ge r`)
with `U_i(+\infty) = 0` forces `c_i = e_i = 0` for `i < r` and `d_i = e_i = 0` for `i \ge r`. -/
theorem rcam_case_I_atTop {m r : ℕ} {lam c d e : Fin m → ℝ} {X₀ : Fin m → ℝ → ℝ}
    (hX₀ : ∀ i x, X₀ i x = c i * Real.exp (lam i * x) + d i * Real.exp (-lam i * x) + e i)
    (hpos : ∀ i : Fin m, i.val < r → 0 < lam i)
    (hneg : ∀ i : Fin m, r ≤ i.val → lam i < 0)
    (hlim : ∀ i, Tendsto (X₀ i) atTop (𝓝 0)) :
    (∀ i : Fin m, i.val < r →
      c i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = d i * Real.exp (-lam i * x)) ∧
    (∀ i : Fin m, r ≤ i.val →
      d i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = c i * Real.exp (lam i * x)) := by
  constructor
  · intro i hi
    obtain ⟨hc, he⟩ := tendsto_homogeneous_atTop_of_pos (hpos i hi)
      (tendsto_of_eq_homogeneous (hX₀ i) (hlim i))
    exact ⟨hc, he, fun x ↦ by rw [hX₀ i x, hc, he]; ring⟩
  · intro i hi
    obtain ⟨hd, he⟩ := tendsto_homogeneous_atTop_of_neg (hneg i hi)
      (tendsto_of_eq_homogeneous (hX₀ i) (hlim i))
    exact ⟨hd, he, fun x ↦ by rw [hX₀ i x, hd, he]; ring⟩

/-- Dual boundary-condition remark at `+\infty` (`U_i(+\infty) = 0`): all `\lambda_i > 0` yields
`U_{i, 0}(x) = d_i e^{-\lambda_i x}` with `c_i = e_i = 0`, while all `\lambda_i < 0` yields
`U_{i, 0}(x) = c_i e^{\lambda_i x}` with `d_i = e_i = 0`. -/
theorem rcam_cases_atTop {m : ℕ} {lam c d e : Fin m → ℝ} {X₀ : Fin m → ℝ → ℝ}
    (hX₀ : ∀ i x, X₀ i x = c i * Real.exp (lam i * x) + d i * Real.exp (-lam i * x) + e i)
    (hlim : ∀ i, Tendsto (X₀ i) atTop (𝓝 0)) :
    ((∀ i, 0 < lam i) → ∀ i, c i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = d i * Real.exp (-lam i * x)) ∧
    ((∀ i, lam i < 0) → ∀ i, d i = 0 ∧ e i = 0 ∧ ∀ x, X₀ i x = c i * Real.exp (lam i * x)) :=
  ⟨fun hpos i ↦ (rcam_case_I_atTop (r := m) hX₀ (fun j _ ↦ hpos j)
      (fun j hj ↦ absurd hj (not_le_of_gt j.isLt)) hlim).1 i i.isLt,
   fun hneg i ↦ (rcam_case_I_atTop (r := 0) hX₀ (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun j _ ↦ hneg j) hlim).2 i (Nat.zero_le _)⟩

end

end Papers.arxiv_2011_01471
