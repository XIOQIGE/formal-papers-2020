module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.TrotterSchemes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Order Exact Error Representations for Time-Dependent Trotter Schemes

Formalization of Section 3.2 and Appendix B ( and
), together with shared exponential-conjugation calculus lemmas used
by the second-order representations, for Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded
Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Exponential-conjugation calculus helpers**: `expConj`, `expConj_def`, `expConj_zero`,
  `expConj_neg`, `expConj_neg_right`, `exp_neg_I_smul_mul_self`, `exp_I_smul_mul_neg`,
  `exp_neg_I_smul_mul_pos`, `hasDerivAt_exp_neg_I_smul`, `continuous_exp_neg_I_smul`,
  `continuous_expConj`, `exp_I_smul_conj_sub_eq`, `exp_I_smul_conj_taylor_two`,
  `smul_expConj_mul_taylor_two`, `scalar_taylor_two`, `scalar_half_taylor_two`.
- **First-order standard Trotter error representation**:
  `errorKernelStd1`, `errorKernelStd1_def`, `errorKernelStd1_apply`, `errorKernelStd1_eq_conj`,
  `error_rep_std1`.
- **First-order generalized Trotter error representation**:
  `errorKernelGen1`, `errorKernelGen1_def`, `errorKernelGen1_apply`, `errorKernelGen1_eq_conj`,
  `error_rep_gen1`, `errorKernelGen1Printed`, `errorKernelGen1Printed_def`,
  `errorKernelGen1Printed_apply`, `exists_counterexample_errorKernelGen1Printed`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 3.2 and Appendix B:
  -  (`main.tex:428-441`, `1496-1532`): `errorKernelStd1`,
    `errorKernelStd1_eq_conj`, `error_rep_std1`.
  -  (`main.tex:443-456`, `1468-1493`): `errorKernelGen1`,
    `errorKernelGen1_eq_conj`, `error_rep_gen1`, `errorKernelGen1Printed`,
    `exists_counterexample_errorKernelGen1Printed`.

## Formalization Notes

- In  (`main.tex:453` and `1489`), the upper integration limit inside
  the exponential conjugation `exp(ad_{I ∫ f₂(s') ds' H₂})([H₁, H₂])` is printed as `h` rather than
  the outer integration variable `s`. `errorKernelGen1` and `error_rep_gen1` formalize the
  corrected kernel with upper limit `s`, while `errorKernelGen1Printed` and
  `exists_counterexample_errorKernelGen1Printed` refute both the printed kernel and the printed
  integral representation on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Exponential Conjugation and Taylor Calculus Helpers -/

section ConjugationHelpers

/-- Imaginary-scaled exponential conjugation `exp((I * r) • A) * M * exp(-(I * r) • A)` in a
complex normed ring `B`. -/
noncomputable def expConj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A : B) (r : ℝ) (M : B) : B :=
  NormedSpace.exp ((Complex.I * (r : ℂ)) • A) * M *
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A)

/-- Definition unfolding of `expConj`. -/
theorem expConj_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A : B) (r : ℝ) (M : B) :
    expConj A r M = NormedSpace.exp ((Complex.I * (r : ℂ)) • A) * M *
      NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) := by
  rfl

/-- Evaluation of `expConj` at negated real parameter `-r`. -/
theorem expConj_neg {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A : B) (r : ℝ) (M : B) :
    expConj A (-r) M = NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) * M *
      NormedSpace.exp ((Complex.I * (r : ℂ)) • A) := by
  simp only [expConj, Complex.ofReal_neg, mul_neg, neg_neg]

/-- Evaluation of `expConj` at `r = 0`. -/
@[simp]
theorem expConj_zero {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A M : B) : expConj A 0 M = M := by
  simp [expConj]

/-- Negation in the conjugated argument of `expConj`. -/
theorem expConj_neg_right {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A : B) (r : ℝ) (M : B) : expConj A r (-M) = -expConj A r M := by
  simp only [expConj, mul_neg, neg_mul]

private lemma ad_comm_neg {B : Type*} [Ring B] (A₁ A₂ : B) : ad A₂ A₁ = -ad A₁ A₂ := by
  simp only [ad_apply]
  abel

/-- Commutation of `exp(-(I * r) • A)` with `A`. -/
theorem exp_neg_I_smul_mul_self {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (A : B) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) * A =
      A * NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) :=
  (Commute.smul_left (Commute.refl A) (-(Complex.I * (r : ℂ)))).exp_left.eq

/-- Cancellation `exp((I * r) • A) * exp(-(I * r) • A) = 1`. -/
theorem exp_I_smul_mul_neg {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (A : B) (r : ℝ) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • A) *
      NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) = 1 := by
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hcomm : Commute ((Complex.I * (r : ℂ)) • A) (-(Complex.I * (r : ℂ)) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]

/-- Cancellation `exp(-(I * r) • A) * exp((I * r) • A) = 1`. -/
theorem exp_neg_I_smul_mul_pos {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (A : B) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) *
      NormedSpace.exp ((Complex.I * (r : ℂ)) • A) = 1 := by
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hcomm : Commute (-(Complex.I * (r : ℂ)) • A) ((Complex.I * (r : ℂ)) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, neg_add_cancel, NormedSpace.exp_zero]

private lemma mul_smul_conj_sub {B : Type*} [Ring B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    {E Ep H : B} (hE : E * Ep = 1) (c : ℂ) :
    E * (c • (Ep * H * E - H)) = (c • H) * E - E * (c • H) := by
  rw [smul_sub, mul_sub, mul_smul_comm, ← mul_assoc E (Ep * H) E,
    ← mul_assoc E Ep H, hE, one_mul, smul_mul_assoc]

/-- Derivative of `τ ↦ exp(-(I * g τ) • A)` in a complex Banach algebra. -/
theorem hasDerivAt_exp_neg_I_smul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (A : B) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A))
      ((-(Complex.I * (g' : ℂ)) • A) * NormedSpace.exp (-(Complex.I * (g t : ℂ)) • A)) t := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hsmul (r : ℝ) : -(Complex.I * (r : ℂ)) • A = r • (-(Complex.I • A)) := by
    rw [neg_smul, mul_comm, ← smul_smul, Complex.coe_smul, ← smul_neg]
  have hfn : (fun τ ↦ NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A)) =
      fun τ ↦ NormedSpace.exp (g τ • (-(Complex.I • A))) :=
    funext fun τ ↦ congrArg NormedSpace.exp (hsmul (g τ))
  rw [hfn]
  refine ((hasDerivAt_exp_smul_const (-(Complex.I • A)) (g t)).scomp t hg).congr_deriv ?_
  have hcomm : NormedSpace.exp (g t • (-(Complex.I • A))) * (-(Complex.I • A)) =
      (-(Complex.I • A)) * NormedSpace.exp (g t • (-(Complex.I • A))) :=
    (Commute.smul_left (Commute.refl (-(Complex.I • A))) (g t)).exp_left.eq
  change g' • (NormedSpace.exp (g t • (-(Complex.I • A))) * (-(Complex.I • A))) = _
  rw [hcomm, ← smul_mul_assoc, ← hsmul (g t), ← hsmul g']

private lemma hasDerivAt_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have hd : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by decide)
  have heq : deriv (deriv f) t = iteratedDeriv 2 f t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact heq ▸ hd.differentiableAt.hasDerivAt

/-- Continuity of `s ↦ exp(-(I * g s) • A)` for continuous `g : ℝ → ℝ`. -/
theorem continuous_exp_neg_I_smul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g : ℝ → ℝ} (hg : Continuous g) (A : B) :
    Continuous (fun s ↦ NormedSpace.exp (-(Complex.I * (g s : ℂ)) • A)) := by
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  exact NormedSpace.exp_continuous.comp
    (((continuous_const.mul (Complex.continuous_ofReal.comp hg)).neg).smul continuous_const)

/-- Continuity of `s ↦ expConj A (g s) M` for continuous `g : ℝ → ℝ`. -/
theorem continuous_expConj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g : ℝ → ℝ} (hg : Continuous g) (A M : B) :
    Continuous (fun s ↦ expConj A (g s) M) := by
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have h1 : Continuous (fun s ↦ NormedSpace.exp ((Complex.I * (g s : ℂ)) • A)) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp hg)).smul continuous_const)
  exact (h1.mul continuous_const).mul (continuous_exp_neg_I_smul hg A)

private lemma hasDerivAt_complex_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {c : ℝ → ℂ} {c' : ℂ} {x : ℝ → B} {x' : B} {t : ℝ}
    (hc : HasDerivAt c c' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ c s • x s) (c' • x t + c t • x') t := by
  let : NormedSpace ℝ B := .restrictScalars ℝ ℂ B
  have hbl : IsBoundedBilinearMap ℝ (fun p : ℂ × B ↦ p.1 • p.2) :=
    { add_left := fun c₁ c₂ y ↦ add_smul c₁ c₂ y
      smul_left := fun r c y ↦ smul_assoc r c y
      add_right := fun c y₁ y₂ ↦ smul_add c y₁ y₂
      smul_right := fun r c y ↦ smul_comm c r y
      bound := ⟨1, zero_lt_one, fun c y ↦ by rw [one_mul, norm_smul]⟩ }
  exact (hbl.toContinuousLinearMap.hasDerivAt_of_bilinear
    (fun _ ↦ hc) (fun _ ↦ hx)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_ofReal_mul_I {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.I * (φ s : ℂ)) (Complex.I * (φ' : ℂ)) t := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ).const_mul Complex.I

private lemma taylor_order_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F F' F'' : ℝ → E}
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : ∀ s, HasDerivAt F' (F'' s) s)
    (hF'' : Continuous F'') (t : ℝ) :
    F t = F 0 + t • F' 0 + ∫ s in (0 : ℝ)..t, (t - s) • F'' s := by
  let φ : ℝ → E := fun s ↦ F s + (t - s) • F' s
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt φ ((t - s) • F'' s) s := fun s _ ↦ by
    refine ((hF s).add (((hasDerivAt_id s).const_sub t).smul (hF' s))).congr_deriv ?_
    simp only [neg_smul, one_smul]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).smul hF'').intervalIntegrable 0 t)
  simp only [φ, sub_self, zero_smul, add_zero, sub_zero] at hftc
  rw [hftc]
  abel

private lemma mul_hasDerivAt_order_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ψ ψ' : ℝ → E}
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : Continuous ψ') (t : ℝ) :
    t • ψ t = t • ψ 0 + ∫ s in (0 : ℝ)..t, t • ψ' s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ s)
    (hψ'.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul, hftc, smul_sub]
  abel

/-- First-order fundamental-theorem integral expansion of `expConj A (g h) B₀ - B₀` when
`g 0 = 0`. -/
theorem exp_I_smul_conj_sub_eq {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') (hg0 : g 0 = 0) (A B₀ : B) (h : ℝ) :
    expConj A (g h) B₀ - B₀ =
      ∫ s in (0 : ℝ)..h, (Complex.I * (g' s : ℂ)) • expConj A (g s) (ad A B₀) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  have hint : IntervalIntegrable
      (fun s ↦ (Complex.I * (g' s : ℂ)) • expConj A (g s) (ad A B₀))
      MeasureTheory.volume 0 h :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp hg')).smul
      (continuous_expConj hg_cont A (ad A B₀))).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_I_smul_conj (hg s) A B₀) hint
  simp only [hg0, Complex.ofReal_zero, mul_zero, zero_smul, neg_zero,
    NormedSpace.exp_zero, one_mul, mul_one] at hftc
  exact hftc.symm

/-- Second-order Taylor integral expansion of `expConj A (g h) B₀ - B₀` when `g 0 = 0`. -/
theorem exp_I_smul_conj_taylor_two {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g g' g'' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' (g'' s) s) (hg'' : Continuous g'') (hg0 : g 0 = 0)
    (A B₀ : B) (h : ℝ) :
    expConj A (g h) B₀ - B₀ =
      (Complex.I * ((h * g' 0 : ℝ) : ℂ)) • ad A B₀ +
        (∫ s in (0 : ℝ)..h,
          (Complex.I * ((g'' s * (h - s) : ℝ) : ℂ)) • expConj A (g s) (ad A B₀)) -
        (∫ s in (0 : ℝ)..h,
          ((g' s ^ 2 * (h - s) : ℝ) : ℂ) • expConj A (g s) (ad A (ad A B₀))) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun s ↦ (hg' s).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  let C₁ : ℝ → B := fun s ↦ expConj A (g s) (ad A B₀)
  let C₂ : ℝ → B := fun s ↦ expConj A (g s) (ad A (ad A B₀))
  let F : ℝ → B := fun s ↦ expConj A (g s) B₀
  let F' : ℝ → B := fun s ↦ (Complex.I * (g' s : ℂ)) • C₁ s
  let F'' : ℝ → B := fun s ↦
    (Complex.I * (g'' s : ℂ)) • C₁ s - ((g' s ^ 2 : ℝ) : ℂ) • C₂ s
  have hF' : ∀ s, HasDerivAt F' (F'' s) s := fun s ↦ by
    have hC₁ : HasDerivAt C₁ ((Complex.I * (g' s : ℂ)) • C₂ s) s :=
      hasDerivAt_exp_I_smul_conj (hg s) A (ad A B₀)
    refine (hasDerivAt_complex_smul (hasDerivAt_ofReal_mul_I (hg' s)) hC₁).congr_deriv ?_
    simp only [F'', Complex.ofReal_pow, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    calc Complex.I * (g' s : ℂ) * (Complex.I * (g' s : ℂ))
        = (Complex.I * Complex.I) * ((g' s : ℂ) ^ 2) := by ring
      _ = -((g' s : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  have hC₁_cont : Continuous C₁ := continuous_expConj hg_cont A (ad A B₀)
  have hC₂_cont : Continuous C₂ := continuous_expConj hg_cont A (ad A (ad A B₀))
  have hF''_cont : Continuous F'' :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (g'' s : ℂ)).smul hC₁_cont).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ ((g' s ^ 2 : ℝ) : ℂ)).smul hC₂_cont)
  have htay := taylor_order_two_of_hasDerivAt
    (fun s ↦ show HasDerivAt F (F' s) s from hasDerivAt_exp_I_smul_conj (hg s) A B₀)
    hF' hF''_cont h
  have hi1 : IntervalIntegrable
      (fun s ↦ (Complex.I * ((g'' s * (h - s) : ℝ) : ℂ)) • C₁ s) MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((g'' s * (h - s) : ℝ) : ℂ)).smul
      hC₁_cont).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable
      (fun s ↦ ((g' s ^ 2 * (h - s) : ℝ) : ℂ) • C₂ s) MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ ((g' s ^ 2 * (h - s) : ℝ) : ℂ)).smul
      hC₂_cont).intervalIntegrable 0 h
  have hint_eq : (∫ s in (0 : ℝ)..h, (h - s) • F'' s) =
      (∫ s in (0 : ℝ)..h, (Complex.I * ((g'' s * (h - s) : ℝ) : ℂ)) • C₁ s) -
        (∫ s in (0 : ℝ)..h, ((g' s ^ 2 * (h - s) : ℝ) : ℂ) • C₂ s) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F'', smul_sub, ← Complex.coe_smul (h - s), smul_smul, Complex.ofReal_mul]
    congr 2 <;> ring
  have hF0 : F 0 = B₀ := by simp [F, hg0]
  have hF'0 : h • F' 0 = (Complex.I * ((h * g' 0 : ℝ) : ℂ)) • ad A B₀ := by
    simp only [F', C₁, hg0, expConj_zero, ← Complex.coe_smul h, smul_smul, Complex.ofReal_mul]
    ring_nf
  change F h - B₀ = _
  rw [htay, hF0, hF'0, hint_eq]
  abel

private lemma contDiff_one_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 f :=
  hf.of_le (by decide)

private lemma hasDerivAt_comp_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u / 2)) ((1 / 2 : ℝ) * deriv f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_of_contDiff_one hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_comp_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deriv f (u / 2)) ((1 / 2 : ℝ) * iteratedDeriv 2 f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_deriv_of_contDiff_two hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

/-- Second-order Taylor expansion of a scalar `C²` function `f` at `0`. -/
theorem scalar_taylor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ) :
    f h = f 0 + h * deriv f 0 + ∫ s in (0 : ℝ)..h, iteratedDeriv 2 f s * (h - s) := by
  have ht := taylor_order_two_of_hasDerivAt (hasDerivAt_of_contDiff_one (contDiff_one_of_two hf))
    (hasDerivAt_deriv_of_contDiff_two hf) (hf.continuous_iteratedDeriv (m := 2) le_rfl) h
  simpa only [smul_eq_mul, mul_comm (h - _)] using ht

/-- Combined second-order Taylor expansion of `f (h / 2) + (h / 2) * deriv f (h / 2)` at `0`. -/
theorem scalar_half_taylor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ) :
    f (h / 2) + (h / 2) * deriv f (h / 2) =
      f 0 + h * deriv f 0 +
        ∫ s in (0 : ℝ)..h, (1 / 4 : ℝ) * iteratedDeriv 2 f (s / 2) * (2 * h - s) := by
  have hf1 := contDiff_one_of_two hf
  have hddf := hf.continuous_iteratedDeriv (m := 2) le_rfl
  let F : ℝ → ℝ := fun s ↦ f (s / 2)
  let F' : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * deriv f (s / 2)
  let F'' : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * iteratedDeriv 2 f (s / 2)
  have hF : ∀ s, HasDerivAt F (F' s) s := fun s ↦ hasDerivAt_comp_div_two hf1 s
  have hF' : ∀ s, HasDerivAt F' (F'' s) s := fun s ↦
    ((hasDerivAt_deriv_comp_div_two hf s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hF'' : Continuous F'' := by fun_prop
  have ht := taylor_order_two_of_hasDerivAt hF hF' hF'' h
  have hlin := mul_hasDerivAt_order_one hF' hF'' h
  have hi1 : IntervalIntegrable (fun s ↦ (h - s) * F'' s) MeasureTheory.volume 0 h :=
    ((continuous_const.sub continuous_id).mul hF'').intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun s ↦ h * F'' s) MeasureTheory.volume 0 h :=
    (continuous_const.mul hF'').intervalIntegrable 0 h
  have hint : (∫ s in (0 : ℝ)..h, (h - s) * F'' s) + (∫ s in (0 : ℝ)..h, h * F'' s) =
      ∫ s in (0 : ℝ)..h, (1 / 4 : ℝ) * iteratedDeriv 2 f (s / 2) * (2 * h - s) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F'']; ring
  simp only [F, F', smul_eq_mul, zero_div] at ht hlin
  linarith

/-- Second-order Taylor integral expansion of `(I * φ h) • expConj A (h * ψ h) B₀` at `0`. -/
theorem smul_expConj_mul_taylor_two {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {φ φ' φ'' ψ ψ' ψ'' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hφ'' : Continuous φ'') (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s) (hψ'' : Continuous ψ'') (A B₀ : B) (h : ℝ) :
    (Complex.I * (φ h : ℂ)) • expConj A (h * ψ h) B₀ =
      (Complex.I * (φ 0 : ℂ)) • B₀ + (Complex.I * ((h * φ' 0 : ℝ) : ℂ)) • B₀ -
      ((h * φ 0 * ψ 0 : ℝ) : ℂ) • ad A B₀ +
      (∫ s in (0 : ℝ)..h,
        (Complex.I * ((φ'' s * (h - s) : ℝ) : ℂ)) • expConj A (s * ψ s) B₀) -
      (∫ s in (0 : ℝ)..h, (((2 * φ' s * ψ s + 2 * φ s * ψ' s) * (h - s) : ℝ) : ℂ) •
        expConj A (s * ψ s) (ad A B₀)) -
      (∫ s in (0 : ℝ)..h, (((2 * φ' s * ψ' s + φ s * ψ'' s) * s * (h - s) : ℝ) : ℂ) •
        expConj A (s * ψ s) (ad A B₀)) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((φ s * ψ s ^ 2 * (h - s) : ℝ) : ℂ)) •
        expConj A (s * ψ s) (ad A (ad A B₀))) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((2 * φ s * ψ s * ψ' s * s * (h - s) : ℝ) : ℂ)) •
        expConj A (s * ψ s) (ad A (ad A B₀))) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((φ s * ψ' s ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
        expConj A (s * ψ s) (ad A (ad A B₀))) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ s).continuousAt
  have hφ'_c : Continuous φ' := continuous_iff_continuousAt.mpr fun s ↦ (hφ' s).continuousAt
  have hψ_c : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦ (hψ s).continuousAt
  have hψ'_c : Continuous ψ' := continuous_iff_continuousAt.mpr fun s ↦ (hψ' s).continuousAt
  let g : ℝ → ℝ := fun s ↦ s * ψ s
  let g' : ℝ → ℝ := fun s ↦ ψ s + s * ψ' s
  let g'' : ℝ → ℝ := fun s ↦ 2 * ψ' s + s * ψ'' s
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
    simpa [g, g'] using (hasDerivAt_id s).fun_mul (hψ s)
  have hg' : ∀ s, HasDerivAt g' (g'' s) s := fun s ↦ by
    refine ((hψ s).add ((hasDerivAt_id s).fun_mul (hψ' s))).congr_deriv ?_
    simp only [id, g'']; ring
  let C : ℝ → B := fun s ↦ expConj A (g s) B₀
  let C₁ : ℝ → B := fun s ↦ expConj A (g s) (ad A B₀)
  let C₂ : ℝ → B := fun s ↦ expConj A (g s) (ad A (ad A B₀))
  let F : ℝ → B := fun s ↦ (Complex.I * (φ s : ℂ)) • C s
  let F' : ℝ → B := fun s ↦ (Complex.I * (φ' s : ℂ)) • C s - ((φ s * g' s : ℝ) : ℂ) • C₁ s
  let F'' : ℝ → B := fun s ↦
    (Complex.I * (φ'' s : ℂ)) • C s -
      (((2 * φ' s * g' s + φ s * g'' s : ℝ) : ℂ)) • C₁ s -
      (Complex.I * ((φ s * g' s ^ 2 : ℝ) : ℂ)) • C₂ s
  have hF : ∀ s, HasDerivAt F (F' s) s := fun s ↦ by
    refine (hasDerivAt_complex_smul (hasDerivAt_ofReal_mul_I (hφ s))
      (hasDerivAt_exp_I_smul_conj (hg s) A B₀)).congr_deriv ?_
    simp only [F', Complex.ofReal_mul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    calc Complex.I * (φ s : ℂ) * (Complex.I * (g' s : ℂ))
        = (Complex.I * Complex.I) * ((φ s : ℂ) * (g' s : ℂ)) := by ring
      _ = -((φ s : ℂ) * (g' s : ℂ)) := by rw [Complex.I_mul_I]; ring
  have hF' : ∀ s, HasDerivAt F' (F'' s) s := fun s ↦ by
    have ht1 := hasDerivAt_complex_smul (hasDerivAt_ofReal_mul_I (hφ' s))
      (hasDerivAt_exp_I_smul_conj (hg s) A B₀)
    have hprod : HasDerivAt (fun u : ℝ ↦ ((φ u * g' u : ℝ) : ℂ))
        ((φ' s * g' s + φ s * g'' s : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hφ s).fun_mul (hg' s))
    refine (ht1.sub (hasDerivAt_complex_smul hprod
      (hasDerivAt_exp_I_smul_conj (hg s) A (ad A B₀)))).congr_deriv ?_
    simp only [F'', C, C₁, C₂, expConj_def, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, smul_smul]
    have hc₁ : Complex.I * (φ' s : ℂ) * (Complex.I * (g' s : ℂ)) =
        -((φ' s : ℂ) * (g' s : ℂ)) := by
      calc Complex.I * (φ' s : ℂ) * (Complex.I * (g' s : ℂ))
          = (Complex.I * Complex.I) * ((φ' s : ℂ) * (g' s : ℂ)) := by ring
        _ = -((φ' s : ℂ) * (g' s : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hc₂ : (φ s : ℂ) * (g' s : ℂ) * (Complex.I * (g' s : ℂ)) =
        Complex.I * ((φ s : ℂ) * (g' s : ℂ) ^ 2) := by ring
    rw [hc₁, hc₂]
    module
  have hg_c : Continuous g := continuous_id.mul hψ_c
  have hg'_c : Continuous g' := hψ_c.add (continuous_id.mul hψ'_c)
  have hg''_c : Continuous g'' := (continuous_const.mul hψ'_c).add (continuous_id.mul hψ'')
  have hC_c : Continuous C := continuous_expConj hg_c A B₀
  have hC₁_c : Continuous C₁ := continuous_expConj hg_c A (ad A B₀)
  have hC₂_c : Continuous C₂ := continuous_expConj hg_c A (ad A (ad A B₀))
  have hF''_c : Continuous F'' :=
    (((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (φ'' s : ℂ)).smul hC_c).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        ((2 * φ' s * g' s + φ s * g'' s : ℝ) : ℂ)).smul hC₁_c)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((φ s * g' s ^ 2 : ℝ) : ℂ)).smul hC₂_c)
  have htay := taylor_order_two_of_hasDerivAt hF hF' hF''_c h
  have hi₀ : IntervalIntegrable
      (fun s ↦ (Complex.I * ((φ'' s * (h - s) : ℝ) : ℂ)) • C s) MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((φ'' s * (h - s) : ℝ) : ℂ)).smul
      hC_c).intervalIntegrable 0 h
  have hi₁ : IntervalIntegrable (fun s ↦
      (((2 * φ' s * ψ s + 2 * φ s * ψ' s) * (h - s) : ℝ) : ℂ) • C₁ s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      (((2 * φ' s * ψ s + 2 * φ s * ψ' s) * (h - s) : ℝ) : ℂ)).smul
      hC₁_c).intervalIntegrable 0 h
  have hi₂ : IntervalIntegrable (fun s ↦
      (((2 * φ' s * ψ' s + φ s * ψ'' s) * s * (h - s) : ℝ) : ℂ) • C₁ s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      (((2 * φ' s * ψ' s + φ s * ψ'' s) * s * (h - s) : ℝ) : ℂ)).smul
      hC₁_c).intervalIntegrable 0 h
  have hi₃ : IntervalIntegrable
      (fun s ↦ (Complex.I * ((φ s * ψ s ^ 2 * (h - s) : ℝ) : ℂ)) • C₂ s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * ((φ s * ψ s ^ 2 * (h - s) : ℝ) : ℂ)).smul hC₂_c).intervalIntegrable 0 h
  have hi₄ : IntervalIntegrable
      (fun s ↦ (Complex.I * ((2 * φ s * ψ s * ψ' s * s * (h - s) : ℝ) : ℂ)) • C₂ s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * ((2 * φ s * ψ s * ψ' s * s * (h - s) : ℝ) : ℂ)).smul
      hC₂_c).intervalIntegrable 0 h
  have hi₅ : IntervalIntegrable
      (fun s ↦ (Complex.I * ((φ s * ψ' s ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) • C₂ s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * ((φ s * ψ' s ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)).smul
      hC₂_c).intervalIntegrable 0 h
  have hint_eq : (∫ s in (0 : ℝ)..h, (h - s) • F'' s) =
      (∫ s in (0 : ℝ)..h, (Complex.I * ((φ'' s * (h - s) : ℝ) : ℂ)) • C s) -
      (∫ s in (0 : ℝ)..h, (((2 * φ' s * ψ s + 2 * φ s * ψ' s) * (h - s) : ℝ) : ℂ) • C₁ s) -
      (∫ s in (0 : ℝ)..h, (((2 * φ' s * ψ' s + φ s * ψ'' s) * s * (h - s) : ℝ) : ℂ) • C₁ s) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((φ s * ψ s ^ 2 * (h - s) : ℝ) : ℂ)) • C₂ s) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((2 * φ s * ψ s * ψ' s * s * (h - s) : ℝ) : ℂ)) • C₂ s) -
      (∫ s in (0 : ℝ)..h, (Complex.I * ((φ s * ψ' s ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) • C₂ s) := by
    rw [← intervalIntegral.integral_sub hi₀ hi₁,
      ← intervalIntegral.integral_sub (hi₀.sub hi₁) hi₂,
      ← intervalIntegral.integral_sub ((hi₀.sub hi₁).sub hi₂) hi₃,
      ← intervalIntegral.integral_sub (((hi₀.sub hi₁).sub hi₂).sub hi₃) hi₄,
      ← intervalIntegral.integral_sub ((((hi₀.sub hi₁).sub hi₂).sub hi₃).sub hi₄) hi₅]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F'', g', g'', smul_sub, ← Complex.coe_smul (h - s), smul_smul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module
  have hF0 : F 0 = (Complex.I * (φ 0 : ℂ)) • B₀ := by simp [F, C, g]
  have hF'0 : h • F' 0 =
      (Complex.I * ((h * φ' 0 : ℝ) : ℂ)) • B₀ - ((h * φ 0 * ψ 0 : ℝ) : ℂ) • ad A B₀ := by
    simp only [F', C, C₁, g, g', zero_mul, add_zero, expConj_zero, smul_sub,
      ← Complex.coe_smul h, smul_smul]
    congr 1 <;> congr 1 <;> · push_cast; ring
  change F h = _
  rw [htay, hF0, hF'0, hint_eq]
  simp only [C, C₁, C₂, g]
  abel

end ConjugationHelpers

/-! ### First-Order Standard Trotter Error Representation -/

section ErrorStd1

/-- Exact error kernel `E_{s,1}(h)` for the first-order standard Trotter formula. -/
noncomputable def errorKernelStd1 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  (∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
    (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂))) -
  (Complex.I * ((h * deriv f₁ h : ℝ) : ℂ)) • H₁ -
  (Complex.I * ((h * deriv f₂ h : ℝ) : ℂ)) • H₂ +
  (∫ s in (0 : ℝ)..h, ((s * f₁ h * deriv f₂ s : ℝ) : ℂ) •
    (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂)))

/-- Function-level unfolding of `errorKernelStd1`. -/
theorem errorKernelStd1_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelStd1 f₁ f₂ H₁ H₂ = fun h ↦
      (∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂))) -
      (Complex.I * ((h * deriv f₁ h : ℝ) : ℂ)) • H₁ -
      (Complex.I * ((h * deriv f₂ h : ℝ) : ℂ)) • H₂ +
      (∫ s in (0 : ℝ)..h, ((s * f₁ h * deriv f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂))) := by
  rfl

/-- Pointwise evaluation of `errorKernelStd1`. -/
@[simp, grind =]
theorem errorKernelStd1_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd1 f₁ f₂ H₁ H₂ h =
      (∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂))) -
      (Complex.I * ((h * deriv f₁ h : ℝ) : ℂ)) • H₁ -
      (Complex.I * ((h * deriv f₂ h : ℝ) : ℂ)) • H₂ +
      (∫ s in (0 : ℝ)..h, ((s * f₁ h * deriv f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂))) := by
  rfl

/-- Equivalence between `errorKernelStd1` and its unexpanded exponential-conjugation form. -/
theorem errorKernelStd1_eq_conj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (f₁ : ℝ → ℝ) {f₂ : ℝ → ℝ} (hf₂ : ContDiff ℝ 1 f₂) (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd1 f₁ f₂ H₁ H₂ h =
      (Complex.I * (f₁ h : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((h * f₂ h : ℝ) : ℂ)) • H₂) * H₁ *
          NormedSpace.exp (-(Complex.I * ((h * f₂ h : ℝ) : ℂ)) • H₂) - H₁) -
      (Complex.I * ((h * deriv f₁ h : ℝ) : ℂ)) • H₁ -
      (Complex.I * ((h * deriv f₂ h : ℝ) : ℂ)) • H₂ := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf2_c := hf₂.continuous
  have hdf2_c := hf₂.continuous_deriv le_rfl
  have hg : ∀ s, HasDerivAt (fun u ↦ u * f₂ u) (f₂ s + s * deriv f₂ s) s := fun s ↦ by
    simpa using (hasDerivAt_id s).fun_mul (hasDerivAt_of_contDiff_one hf₂ s)
  have hconj := exp_I_smul_conj_sub_eq hg (by fun_prop) (by simp) H₂ H₁ h
  let E : ℝ → B := fun s ↦ expConj H₂ (s * f₂ s) (ad H₁ H₂)
  have hE_cont : Continuous E := continuous_expConj (continuous_id.mul hf2_c) H₂ (ad H₁ H₂)
  have hi1 : IntervalIntegrable (fun s ↦ ((f₁ h * f₂ s : ℝ) : ℂ) • E s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ ((f₁ h * f₂ s : ℝ) : ℂ)).smul
      hE_cont).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun s ↦ ((s * f₁ h * deriv f₂ s : ℝ) : ℂ) • E s)
      MeasureTheory.volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ ((s * f₁ h * deriv f₂ s : ℝ) : ℂ)).smul
      hE_cont).intervalIntegrable 0 h
  have hscaled : (Complex.I * (f₁ h : ℂ)) • (expConj H₂ (h * f₂ h) H₁ - H₁) =
      (∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) • E s) +
        (∫ s in (0 : ℝ)..h, ((s * f₁ h * deriv f₂ s : ℝ) : ℂ) • E s) := by
    rw [hconj, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [E, ad_comm_neg H₁ H₂, expConj_neg_right, smul_neg, smul_smul, ← neg_smul,
      ← add_smul]
    congr 1
    push_cast
    calc Complex.I * ↑(f₁ h) * -(Complex.I * (↑(f₂ s) + ↑s * ↑(deriv f₂ s)))
        = -((Complex.I * Complex.I) * (↑(f₁ h) * (↑(f₂ s) + ↑s * ↑(deriv f₂ s)))) := by ring
      _ = ↑(f₁ h) * ↑(f₂ s) + ↑s * ↑(f₁ h) * ↑(deriv f₂ s) := by
          rw [Complex.I_mul_I]; ring
  rw [errorKernelStd1_apply, ← expConj_def, hscaled]
  simp only [E, expConj_def]
  abel

/-- **Error representation of the first-order standard Trotter formula**: for `C¹` scalar
controls `f₁, f₂` and `0 ≤ h`,
`stdTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
  ∫ s in 0..h, exactPropagator f₁ f₂ H₁ H₂ h s * exp(-I s f₂(s) H₂) *
    errorKernelStd1 f₁ f₂ H₁ H₂ s * exp(-I s f₁(s) H₁)`. -/
theorem error_rep_std1 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (H₁ H₂ : B)
    {h : ℝ} (hh : 0 ≤ h) :
    stdTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      ∫ s in (0 : ℝ)..h,
        exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) *
          errorKernelStd1 f₁ f₂ H₁ H₂ s *
          NormedSpace.exp (-(Complex.I * ((s * f₁ s : ℝ) : ℂ)) • H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hdf1_c := hf₁.continuous_deriv le_rfl
  have hdf2_c := hf₂.continuous_deriv le_rfl
  let U_tilde : ℝ → B := fun τ ↦ stdTrotter1 f₁ f₂ H₁ H₂ τ 0
  let R : ℝ → B := fun s ↦
    NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) *
      errorKernelStd1 f₁ f₂ H₁ H₂ s *
      NormedSpace.exp (-(Complex.I * ((s * f₁ s : ℝ) : ℂ)) • H₁)
  have hK_cont : Continuous (fun s ↦ errorKernelStd1 f₁ f₂ H₁ H₂ s) := by
    simp_rw [errorKernelStd1_eq_conj f₁ hf₂ H₁ H₂, ← expConj_def]
    exact (((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₁ s : ℂ)).smul
      ((continuous_expConj (continuous_id.mul hf2_c) H₂ H₁).sub continuous_const)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((s * deriv f₁ s : ℝ) : ℂ)).smul
        continuous_const)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((s * deriv f₂ s : ℝ) : ℂ)).smul
        continuous_const)
  have hR_cont : Continuous R :=
    ((continuous_exp_neg_I_smul (continuous_id.mul hf2_c) H₂).mul hK_cont).mul
      (continuous_exp_neg_I_smul (continuous_id.mul hf1_c) H₁)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt U_tilde (controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ) τ := fun τ _ ↦ by
    have hg₂ : HasDerivAt (fun t ↦ t * f₂ t) (f₂ τ + τ * deriv f₂ τ) τ := by
      simpa using (hasDerivAt_id τ).fun_mul (hasDerivAt_of_contDiff_one hf₂ τ)
    have hg₁ : HasDerivAt (fun t ↦ t * f₁ t) (f₁ τ + τ * deriv f₁ τ) τ := by
      simpa using (hasDerivAt_id τ).fun_mul (hasDerivAt_of_contDiff_one hf₁ τ)
    have hU_eq : U_tilde =
        (fun t ↦ NormedSpace.exp (-(Complex.I * ((t * f₂ t : ℝ) : ℂ)) • H₂)) *
          (fun t ↦ NormedSpace.exp (-(Complex.I * ((t * f₁ t : ℝ) : ℂ)) • H₁)) := by
      ext t; simp [U_tilde, stdTrotter1_def, mul_comm]
    rw [hU_eq]
    refine ((hasDerivAt_exp_neg_I_smul hg₂ H₂).mul
      (hasDerivAt_exp_neg_I_smul hg₁ H₁)).congr_deriv ?_
    dsimp only [R]
    rw [Pi.mul_apply, controlGenerator_apply, errorKernelStd1_eq_conj f₁ hf₂ H₁ H₂ τ]
    set E₂ := NormedSpace.exp (-(Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂)
    set E₂p := NormedSpace.exp ((Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂)
    have h1 : E₂ * ((Complex.I * (f₁ τ : ℂ)) • (E₂p * H₁ * E₂ - H₁)) =
        (Complex.I * (f₁ τ : ℂ)) • H₁ * E₂ - E₂ * (Complex.I * (f₁ τ : ℂ)) • H₁ :=
      mul_smul_conj_sub (H := H₁) (exp_neg_I_smul_mul_pos H₂ (τ * f₂ τ)) (Complex.I * (f₁ τ : ℂ))
    have h2 : H₂ * E₂ = E₂ * H₂ := (exp_neg_I_smul_mul_self H₂ (τ * f₂ τ)).symm
    simp only [mul_sub, sub_mul, ← mul_assoc]
    rw [h1]
    simp only [Complex.ofReal_add, mul_add, neg_add, add_smul, sub_mul, add_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc, h2]
    noncomm_ring
    module
  have hsub := exactPropagator_sub_of_hasDerivAt hf1_c hf2_c H₁ H₂ hh
    (by simp [U_tilde, stdTrotter1_def]) hR_cont.continuousOn hderiv
  simpa only [U_tilde, R, mul_assoc] using hsub

end ErrorStd1

/-! ### First-Order Generalized Trotter Error Representation -/

section ErrorGen1

/-- Exact error kernel `E_{g,1}(h)` for the first-order generalized Trotter formula, with inner
integral upper limit `s`. -/
noncomputable def errorKernelGen1 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
    (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))

/-- Function-level unfolding of `errorKernelGen1`. -/
theorem errorKernelGen1_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelGen1 f₁ f₂ H₁ H₂ = fun h ↦
      ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂)) := by
  rfl

/-- Pointwise evaluation of `errorKernelGen1`. -/
@[simp, grind =]
theorem errorKernelGen1_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelGen1 f₁ f₂ H₁ H₂ h =
      ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂)) := by
  rfl

/-- Equivalence between `errorKernelGen1` and its unexpanded exponential-conjugation form. -/
theorem errorKernelGen1_eq_conj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (f₁ : ℝ → ℝ) {f₂ : ℝ → ℝ} (hf₂ : Continuous f₂) (H₁ H₂ : B) (h : ℝ) :
    errorKernelGen1 f₁ f₂ H₁ H₂ h =
      (Complex.I * (f₁ h : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) * H₁ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) - H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  let g : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f₂ u
  have hg : ∀ s, HasDerivAt g (f₂ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf₂.intervalIntegrable 0 s)
      (hf₂.stronglyMeasurableAtFilter _ _) hf₂.continuousAt
  have hconj := exp_I_smul_conj_sub_eq hg hf₂ (by simp [g]) H₂ H₁ h
  rw [errorKernelGen1_apply, ← expConj_def, hconj, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [g, ad_comm_neg H₁ H₂, expConj_neg_right, smul_neg, smul_smul, ← neg_smul]
  congr 1
  push_cast
  calc ↑(f₁ h) * ↑(f₂ s)
      = -((Complex.I * Complex.I) * (↑(f₁ h) * ↑(f₂ s))) := by rw [Complex.I_mul_I]; ring
    _ = Complex.I * ↑(f₁ h) * -(Complex.I * ↑(f₂ s)) := by ring

/-- **Error representation of the first-order generalized Trotter formula**: for continuous
scalar controls `f₁, f₂` and `0 ≤ h`,
`genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
  ∫ s in 0..h, exactPropagator f₁ f₂ H₁ H₂ h s * exp(-I (∫₀ˢ f₂) H₂) *
    errorKernelGen1 f₁ f₂ H₁ H₂ s * exp(-I (∫₀ˢ f₁) H₁)`. -/
theorem error_rep_gen1 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (H₁ H₂ : B)
    {h : ℝ} (hh : 0 ≤ h) :
    genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      ∫ s in (0 : ℝ)..h,
        exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
          errorKernelGen1 f₁ f₂ H₁ H₂ s *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₁ u : ℝ) : ℂ)) • H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  let g₁ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f₁ u
  let g₂ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f₂ u
  have hg₁ : ∀ s, HasDerivAt g₁ (f₁ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf₁.intervalIntegrable 0 s)
      (hf₁.stronglyMeasurableAtFilter _ _) hf₁.continuousAt
  have hg₂ : ∀ s, HasDerivAt g₂ (f₂ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf₂.intervalIntegrable 0 s)
      (hf₂.stronglyMeasurableAtFilter _ _) hf₂.continuousAt
  have hg₁_cont : Continuous g₁ := continuous_iff_continuousAt.mpr fun s ↦ (hg₁ s).continuousAt
  have hg₂_cont : Continuous g₂ := continuous_iff_continuousAt.mpr fun s ↦ (hg₂ s).continuousAt
  let U_tilde : ℝ → B := fun τ ↦ genTrotter1 f₁ f₂ H₁ H₂ τ 0
  let R : ℝ → B := fun s ↦
    NormedSpace.exp (-(Complex.I * ((g₂ s : ℝ) : ℂ)) • H₂) *
      errorKernelGen1 f₁ f₂ H₁ H₂ s *
      NormedSpace.exp (-(Complex.I * ((g₁ s : ℝ) : ℂ)) • H₁)
  have hK_cont : Continuous (fun s ↦ errorKernelGen1 f₁ f₂ H₁ H₂ s) := by
    simp_rw [errorKernelGen1_eq_conj f₁ hf₂ H₁ H₂, ← expConj_def]
    exact (by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₁ s : ℂ)).smul
      ((continuous_expConj hg₂_cont H₂ H₁).sub continuous_const)
  have hR_cont : Continuous R :=
    ((continuous_exp_neg_I_smul hg₂_cont H₂).mul hK_cont).mul
      (continuous_exp_neg_I_smul hg₁_cont H₁)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt U_tilde (controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ) τ := fun τ _ ↦ by
    have hU_eq : U_tilde =
        (fun t ↦ NormedSpace.exp (-(Complex.I * ((g₂ t : ℝ) : ℂ)) • H₂)) *
          (fun t ↦ NormedSpace.exp (-(Complex.I * ((g₁ t : ℝ) : ℂ)) • H₁)) := by
      ext t; simp [U_tilde, genTrotter1_def, g₁, g₂]
    rw [hU_eq]
    refine ((hasDerivAt_exp_neg_I_smul (hg₂ τ) H₂).mul
      (hasDerivAt_exp_neg_I_smul (hg₁ τ) H₁)).congr_deriv ?_
    dsimp only [R]
    rw [Pi.mul_apply, controlGenerator_apply, errorKernelGen1_eq_conj f₁ hf₂ H₁ H₂ τ]
    set E₂ := NormedSpace.exp (-(Complex.I * ((g₂ τ : ℝ) : ℂ)) • H₂)
    set E₂p := NormedSpace.exp ((Complex.I * ((g₂ τ : ℝ) : ℂ)) • H₂)
    have h1 : E₂ * ((Complex.I * (f₁ τ : ℂ)) • (E₂p * H₁ * E₂ - H₁)) =
        (Complex.I * (f₁ τ : ℂ)) • H₁ * E₂ - E₂ * (Complex.I * (f₁ τ : ℂ)) • H₁ :=
      mul_smul_conj_sub (H := H₁) (exp_neg_I_smul_mul_pos H₂ (g₂ τ)) (Complex.I * (f₁ τ : ℂ))
    simp only [sub_mul, ← mul_assoc]
    rw [h1]
    noncomm_ring
    module
  have hsub := exactPropagator_sub_of_hasDerivAt hf₁ hf₂ H₁ H₂ hh
    (by simp [U_tilde, genTrotter1_def]) hR_cont.continuousOn hderiv
  simpa only [U_tilde, R, g₁, g₂, mul_assoc] using hsub

/-- Literal printed expression for `E_{g,1}(h)` in `main.tex:453` and `1489`, which erroneously
places the outer upper limit `h` inside the inner integral `∫₀ʰ f₂(s') ds'`. -/
noncomputable def errorKernelGen1Printed {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
    (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂))

/-- Function-level unfolding of `errorKernelGen1Printed`. -/
theorem errorKernelGen1Printed_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelGen1Printed f₁ f₂ H₁ H₂ = fun h ↦
      ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂)) := by
  rfl

/-- Pointwise evaluation of `errorKernelGen1Printed`. -/
@[simp, grind =]
theorem errorKernelGen1Printed_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelGen1Printed f₁ f₂ H₁ H₂ h =
      ∫ s in (0 : ℝ)..h, ((f₁ h * f₂ s : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂)) := by
  rfl

private noncomputable def pauliXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 1 else v 0
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private noncomputable def pauliZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private lemma isSelfAdjoint_pauliXOp : IsSelfAdjoint pauliXOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pauliXOp]
  ring

private lemma isSelfAdjoint_pauliZOp : IsSelfAdjoint pauliZOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pauliZOp]

private lemma exp_smul_pauliZOp_apply (z : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    NormedSpace.exp (z • pauliZOp) v =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then Complex.exp z * v 0 else Complex.exp (-z) * v 1 := by
  have hpow : ∀ n : ℕ, ((z • pauliZOp) ^ n) v =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z ^ n * v 0 else (-z) ^ n * v 1 := by
    intro n
    induction n with
    | zero => ext i; fin_cases i <;> simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        ext i
        fin_cases i <;> simp [pauliZOp, pow_succ', mul_assoc]
  have hexp_sum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (z • pauliZOp) ^ n))
      (NormedSpace.exp (z • pauliZOp)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • pauliZOp)
  ext i
  let L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) v)
  have hL_sum : HasSum (fun n : ℕ ↦ L ((n.factorial : ℂ)⁻¹ • (z • pauliZOp) ^ n))
      (L (NormedSpace.exp (z • pauliZOp))) :=
    hexp_sum.map L L.continuous
  fin_cases i
  · have htarget : HasSum (fun n : ℕ ↦ L ((n.factorial : ℂ)⁻¹ • (z • pauliZOp) ^ n))
        (Complex.exp z * v 0) := by
      have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * z ^ n) (Complex.exp z) := by
        simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
      refine (h1.mul_right (v 0)).congr_fun fun n ↦ ?_
      simp [L, hpow n, mul_assoc]
    simpa [L] using hL_sum.unique htarget
  · have htarget : HasSum (fun n : ℕ ↦ L ((n.factorial : ℂ)⁻¹ • (z • pauliZOp) ^ n))
        (Complex.exp (-z) * v 1) := by
      have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * (-z) ^ n) (Complex.exp (-z)) := by
        simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-z)
      refine (h1.mul_right (v 1)).congr_fun fun n ↦ ?_
      simp [L, hpow n, mul_assoc]
    simpa [L] using hL_sum.unique htarget

/-- **Refutation of the printed  (`main.tex:453, 1489`)**: on
`EuclideanSpace ℂ (Fin 2)` with self-adjoint Pauli operators `H₁ = σ_x` and `H₂ = σ_z` and smooth
constant controls `f₁ ≡ 1, f₂ ≡ 1`, the printed kernel `errorKernelGen1Printed` (with inner upper
limit `h` instead of `s`) differs from the exact kernel `errorKernelGen1` at `h = π / 2`, and the
corresponding printed integral representation fails as an identity for `h ≥ 0`. -/
theorem exists_counterexample_errorKernelGen1Printed :
    ∃ (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ 2 f₁ ∧ ContDiff ℝ 2 f₂ ∧ IsSelfAdjoint H₁ ∧ IsSelfAdjoint H₂ ∧
      (∃ h : ℝ, 0 < h ∧ errorKernelGen1Printed f₁ f₂ H₁ H₂ h ≠ errorKernelGen1 f₁ f₂ H₁ H₂ h) ∧
      ¬ (∀ h : ℝ, 0 ≤ h →
        genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
          ∫ s in (0 : ℝ)..h,
            exactPropagator f₁ f₂ H₁ H₂ h s *
              NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
              errorKernelGen1Printed f₁ f₂ H₁ H₂ s *
              NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₁ u : ℝ) : ℂ)) • H₁)) := by
  let : NormedAlgebra ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    .restrictScalars ℝ ℂ _
  have hneq : errorKernelGen1Printed (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp (Real.pi / 2) ≠
      errorKernelGen1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp (Real.pi / 2) := by
    intro heq
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
    have h0 : (errorKernelGen1Printed (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp
          (Real.pi / 2) e₁) 0 =
        (errorKernelGen1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp (Real.pi / 2) e₁) 0 :=
      congrArg (fun T ↦ (T e₁) 0) heq
    have hexact : (errorKernelGen1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp
          (Real.pi / 2) e₁) 0 = -2 * Complex.I := by
      rw [errorKernelGen1_eq_conj _ continuous_const]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        smul_apply, sub_apply, mul_apply_eq_comp, PiLp.smul_apply, PiLp.sub_apply]
      rw [exp_smul_pauliZOp_apply, exp_smul_pauliZOp_apply]
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      simp only [pauliXOp, e₁, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, ↓reduceIte, h10, mul_one, neg_neg, Complex.ofReal_one]
      rw [← Complex.exp_add]
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
      ring
    have hprinted : (errorKernelGen1Printed (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp
          (Real.pi / 2) e₁) 0 = (Real.pi : ℂ) := by
      rw [errorKernelGen1Printed_apply]
      simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        ← Complex.coe_smul]
      simp only [smul_apply, mul_apply_eq_comp, PiLp.smul_apply, smul_eq_mul]
      rw [exp_smul_pauliZOp_apply, ad_apply, sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, exp_smul_pauliZOp_apply]
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      simp only [pauliXOp, pauliZOp, e₁, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, ↓reduceIte, h10, mul_zero, mul_one, neg_neg, PiLp.sub_apply,
        Complex.ofReal_one]
      have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          (-Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
          -2 * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
            Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [← harg, Complex.exp_add]
        ring
      rw [hexp, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [hprinted, hexact] at h0
    have hre := congrArg Complex.re h0
    simp at hre
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, pauliXOp, pauliZOp, contDiff_const, contDiff_const,
    isSelfAdjoint_pauliXOp, isSelfAdjoint_pauliZOp, ⟨Real.pi / 2, by positivity, hneq⟩, ?_⟩
  intro hEq
  let H := pauliXOp + pauliZOp
  let K_p : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun s ↦ errorKernelGen1Printed (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp s
  let K_e : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun s ↦ errorKernelGen1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp s
  let G : ℝ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun s ↦
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
      (K_p s - K_e s) *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp)
  have hKp_eq : ∀ s : ℝ, K_p s =
      (s : ℂ) • expConj pauliZOp s (ad pauliXOp pauliZOp) := fun s ↦ by
    dsimp only [K_p]
    rw [errorKernelGen1Printed_apply, expConj_def]
    simp [intervalIntegral.integral_const, Complex.coe_smul]
  have hKp_cont : Continuous K_p := by
    change Continuous (fun s ↦ K_p s)
    simp_rw [hKp_eq]
    exact Complex.continuous_ofReal.smul
      (continuous_expConj continuous_id pauliZOp (ad pauliXOp pauliZOp))
  have hKe_eq : ∀ s : ℝ, K_e s =
      Complex.I • (expConj pauliZOp s pauliXOp - pauliXOp) := fun s ↦ by
    dsimp only [K_e]
    rw [errorKernelGen1_eq_conj (fun _ ↦ 1) continuous_const pauliXOp pauliZOp s, expConj_def]
    simp [intervalIntegral.integral_const]
  have hKe_cont : Continuous K_e := by
    change Continuous (fun s ↦ K_e s)
    simp_rw [hKe_eq]
    exact (continuous_const : Continuous fun _ : ℝ ↦ Complex.I).smul
      ((continuous_expConj continuous_id pauliZOp pauliXOp).sub continuous_const)
  have hG_cont : Continuous G := by
    have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H) :=
      (continuous_exp_neg_I_smul continuous_neg H).congr fun s ↦ by simp
    have h2 := continuous_exp_neg_I_smul continuous_id pauliZOp
    have h3 := continuous_exp_neg_I_smul continuous_id pauliXOp
    exact ((h1.mul h2).mul (hKp_cont.sub hKe_cont)).mul h3
  have hΦ_zero : ∀ h : ℝ, 0 ≤ h → (∫ s in (0 : ℝ)..h, G s) = 0 := by
    intro h hh
    have h1 := hEq h hh
    have h2 := error_rep_gen1 (B := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (f₁ := fun _ ↦ 1) (f₂ := fun _ ↦ 1) continuous_const continuous_const pauliXOp pauliZOp hh
    have hdiff : (∫ s in (0 : ℝ)..h,
          exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h s *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
            K_p s *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp)) -
        (∫ s in (0 : ℝ)..h,
          exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h s *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
            K_e s *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp)) = 0 := by
      have h1' : genTrotter1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h 0 -
          exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h 0 =
          ∫ s in (0 : ℝ)..h,
            exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h s *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
              K_p s *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp) := by
        simpa [K_p, intervalIntegral.integral_const] using h1
      have h2' : genTrotter1 (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h 0 -
          exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h 0 =
          ∫ s in (0 : ℝ)..h,
            exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h s *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
              K_e s *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp) := by
        simpa [K_e, intervalIntegral.integral_const] using h2
      rw [← h1', ← h2', sub_self]
    have hprop_eq : ∀ s : ℝ,
        exactPropagator (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp h s =
          NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) := fun s ↦ by
      simpa [H] using exactPropagator_const (1 : ℝ) (1 : ℝ) pauliXOp pauliZOp h s
    have hL_comm : NormedSpace.exp ((Complex.I * (h : ℂ)) • H) *
        (∫ s in (0 : ℝ)..h,
          NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
            (K_p s - K_e s) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp)) =
        ∫ s in (0 : ℝ)..h, G s := by
      let M : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℝ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
        (ContinuousLinearMap.mul ℝ
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (NormedSpace.exp ((Complex.I * (h : ℂ)) • H))
      have hint : IntervalIntegrable (fun s ↦
          NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
            (K_p s - K_e s) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp))
          MeasureTheory.volume 0 h := by
        have hc1 := continuous_exp_neg_I_smul (g := fun s : ℝ ↦ h - s)
          (continuous_const.sub continuous_id) H
        have hc2 := continuous_exp_neg_I_smul continuous_id pauliZOp
        have hc3 := continuous_exp_neg_I_smul continuous_id pauliXOp
        exact (((hc1.mul hc2).mul (hKp_cont.sub hKe_cont)).mul hc3).intervalIntegrable 0 h
      have hM := M.intervalIntegral_comp_comm hint
      change M _ = _
      rw [← hM]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      let : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
        .restrictScalars ℚ ℂ _
      simp only [M, G, ContinuousLinearMap.mul_apply', ← mul_assoc]
      congr 3
      rw [← NormedSpace.exp_add_of_commute (Commute.smul_right (Commute.smul_left rfl _) _)]
      congr 1
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have hint_p : IntervalIntegrable (fun s ↦
        NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
          K_p s *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp))
        MeasureTheory.volume 0 h := by
      have hc1 := continuous_exp_neg_I_smul (g := fun s : ℝ ↦ h - s)
        (continuous_const.sub continuous_id) H
      have hc2 := continuous_exp_neg_I_smul continuous_id pauliZOp
      have hc3 := continuous_exp_neg_I_smul continuous_id pauliXOp
      exact (((hc1.mul hc2).mul hKp_cont).mul hc3).intervalIntegrable 0 h
    have hint_e : IntervalIntegrable (fun s ↦
        NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
          K_e s *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp))
        MeasureTheory.volume 0 h := by
      have hc1 := continuous_exp_neg_I_smul (g := fun s : ℝ ↦ h - s)
        (continuous_const.sub continuous_id) H
      have hc2 := continuous_exp_neg_I_smul continuous_id pauliZOp
      have hc3 := continuous_exp_neg_I_smul continuous_id pauliXOp
      exact (((hc1.mul hc2).mul hKe_cont).mul hc3).intervalIntegrable 0 h
    simp_rw [hprop_eq] at hdiff
    rw [← intervalIntegral.integral_sub hint_p hint_e] at hdiff
    have hdiff' : (∫ s in (0 : ℝ)..h,
        NormedSpace.exp (-(Complex.I * ((h - s : ℝ) : ℂ)) • H) *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliZOp) *
          (K_p s - K_e s) *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • pauliXOp)) = 0 := by
      rw [← hdiff]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      noncomm_ring
    rw [← hL_comm, hdiff', mul_zero]
  have hderiv_G : HasDerivAt (fun h : ℝ ↦ ∫ s in (0 : ℝ)..h, G s) (G (Real.pi / 2))
      (Real.pi / 2) :=
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 (Real.pi / 2))
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
  have hderiv_0 : HasDerivAt (fun h : ℝ ↦ ∫ s in (0 : ℝ)..h, G s) 0 (Real.pi / 2) := by
    refine (hasDerivAt_const (Real.pi / 2) (0 : _)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)] with h hh
    exact hΦ_zero h (le_of_lt hh)
  have hG0 : G (Real.pi / 2) = 0 := hderiv_G.unique hderiv_0
  have hKdiff : K_p (Real.pi / 2) - K_e (Real.pi / 2) = 0 := by
    have hmul := congrArg
      (fun T ↦ NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp) *
        (NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H) * T) *
        NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliXOp)) hG0
    simp only [G, mul_zero, zero_mul] at hmul
    have hinvH : NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H) = 1 :=
      exp_neg_I_smul_mul_pos H (Real.pi / 2)
    have hinvZ : NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp) *
        NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp) = 1 :=
      exp_I_smul_mul_neg pauliZOp (Real.pi / 2)
    have hinvX : NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliXOp) *
        NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliXOp) = 1 :=
      exp_neg_I_smul_mul_pos pauliXOp (Real.pi / 2)
    calc K_p (Real.pi / 2) - K_e (Real.pi / 2)
        = (1 * (K_p (Real.pi / 2) - K_e (Real.pi / 2))) * 1 := by simp
      _ = NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp) *
            (NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H) *
              (NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H) *
                NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp) *
                (K_p (Real.pi / 2) - K_e (Real.pi / 2)) *
                NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliXOp))) *
            NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliXOp) := by
          simp only [← mul_assoc]
          rw [mul_assoc (NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • pauliZOp))
            (NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • H)), hinvH]
          simp only [mul_one, hinvZ, one_mul, mul_assoc, hinvX]
      _ = 0 := hmul
  exact hneq (sub_eq_zero.mp hKdiff)

end ErrorGen1

end Papers.arxiv_2012_13105
