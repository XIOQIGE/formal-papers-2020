module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09562.Boundedness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sublinear Power-Cosine Boundedness Example (`arXiv:2011.09562v1`, Example 6.3)

Formalizes Example 6.3 (`\label{exsc3}`, lines 1044–1071) of Kassim and Tatar (`arXiv:2011.09562v1`)
together with an explicit non-vacuity witness for Section 6 under standard Lean axioms:

1. **Sublinear power-cosine nonlinearity and global boundedness**:
   - `exscSource`, `exscSource_def`: the nonlinearity
     $f(\tau, u, v) = \tau^{1/q - 2/3} e^{-\lambda \tau} u^{3/5} v^{1/3} \cos v$.
   - `condC6_exscSource`: verification of growth condition `(C6)` for $q > 3$ and $\lambda > 0$
     (note that `exscSource` blows up like $\tau^{1/q - 2/3}$ as $\tau \to 0^+$ and fails `(C5)`
     on positive constant inputs, which is why `bounded_exsc3` invokes
     `bounded_of_boundedCaputoIVP_without_C5`).
   - `bounded_exsc3`: global boundedness of any solution $x \in C^{2/3}[0, \infty)$ of
     $({}^C \mathfrak{D}_{0^+}^{2/3} x)(\tau) = f(\tau, x(\tau), ({}^C \mathfrak{D}_{0^+}^{1/3}
     x)(\tau))$, $x(0) = b$, for $q > 3$ and $\lambda > 0$.
2. **Non-vacuity witness**:
   - `exists_nonTrivial_boundedCaputoIVP_solution`: explicit non-degenerate witness with
     $b = 1 \ne 0$ and $x(\tau) = 1 + \tau e^{-\tau}$.

## Main declarations

- `Papers.«arxiv-2011.09562».exscSource`, `Papers.«arxiv-2011.09562».exscSource_def`,
  `Papers.«arxiv-2011.09562».condC6_exscSource`, `Papers.«arxiv-2011.09562».bounded_exsc3`.
- `Papers.«arxiv-2011.09562».exists_nonTrivial_boundedCaputoIVP_solution`.

## Source correspondence

- `kassim.tex` (Section 6, lines 1044–1071):
  - `\label{exsc3}` (`\eqref{exsc}`): `exscSource`, `condC6_exscSource`, `bounded_exsc3`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Sublinear Power-Cosine Example -/

section PowerCosineExample

/-- Sublinear power-cosine nonlinearity
$f(\tau, u, v) = \tau^{1/q - 2/3} e^{-\lambda \tau} u^{3/5} v^{1/3} \cos v$. -/
noncomputable def exscSource (q lam τ u v : ℝ) : ℝ :=
  τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ) * u ^ (3 / 5 : ℝ) *
    v ^ (1 / 3 : ℝ) * Real.cos v

/-- Definitional unfolding of `exscSource`. -/
lemma exscSource_def (q lam τ u v : ℝ) :
    exscSource q lam τ u v =
      τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ) * u ^ (3 / 5 : ℝ) *
        v ^ (1 / 3 : ℝ) * Real.cos v := rfl

private lemma abs_rpow_le_abs_rpow_of_pos {u p : ℝ} (hp : 0 < p) :
    |u ^ p| ≤ |u| ^ p := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.rpow_def_of_neg hu, abs_mul, Real.abs_exp, (Real.log_neg_eq_log u).symm,
      ← abs_of_neg hu, ← Real.rpow_def_of_pos (abs_pos.mpr hu.ne)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg u) p) (Real.abs_cos_le_one _)
  · rw [Real.zero_rpow hp.ne', abs_zero, Real.zero_rpow hp.ne']
  · rw [abs_of_pos hu, abs_of_pos (Real.rpow_pos_of_pos hu p)]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-a * τ)) (Ioi 0) := by
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) τ := by
      simpa using (hasDerivAt_id' τ).const_mul (-a)
    refine (h1.exp.const_mul (-a⁻¹)).congr_deriv ?_
    field_simp [ha.ne']
  have htend : Tendsto (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    simpa using hlim.const_mul (-a⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun τ _ ↦ (Real.exp_pos _).le) htend

private lemma exscSource_condC6_data {q lam : ℝ} (hq : 3 < q) (hlam : 0 < lam) :
    let h : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ)
    let φ₁ : ℝ → ℝ := fun r ↦ r ^ (3 / 5 : ℝ)
    let φ₂ : ℝ → ℝ := fun r ↦ r ^ (1 / 3 : ℝ)
    1 / ((2 / 3 : ℝ) - 1 / 3) < q ∧
      ContinuousOn h (Ici 0) ∧
      (∀ τ ≥ 0, 0 ≤ h τ) ∧
      IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0) ∧
      ∀ τ > 0, ∀ u v : ℝ,
        |exscSource q lam τ u v| ≤ τ ^ (1 / q - 2 / 3) * h τ * φ₁ |u| * φ₂ |v| := by
  have hq_pos : 0 < q := by linarith
  have hq' : 1 / ((2 / 3 : ℝ) - 1 / 3) < q := by norm_num; exact hq
  let h : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ)
  let φ₁ : ℝ → ℝ := fun r ↦ r ^ (3 / 5 : ℝ)
  let φ₂ : ℝ → ℝ := fun r ↦ r ^ (1 / 3 : ℝ)
  refine ⟨hq', (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-lam * τ)).continuousOn,
    fun τ _ ↦ (Real.exp_pos _).le, ?_, ?_⟩
  · have hcongr : (fun τ : ℝ ↦ h τ ^ q) = fun τ : ℝ ↦ Real.exp (-(q * lam) * τ) := by
      ext τ; dsimp only [h]; rw [← Real.exp_mul]; ring_nf
    rw [hcongr]
    exact integrableOn_exp_neg_mul_Ioi (mul_pos hq_pos hlam)
  · intro τ hτ u v
    rw [exscSource_def]
    have h1 : 0 ≤ τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ) :=
      mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le
    calc |τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ) * u ^ (3 / 5 : ℝ) *
            v ^ (1 / 3 : ℝ) * Real.cos v|
        = (τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ)) *
            |u ^ (3 / 5 : ℝ)| * |v ^ (1 / 3 : ℝ)| * |Real.cos v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1]
      _ ≤ (τ ^ (1 / q - 2 / 3 : ℝ) * Real.exp (-lam * τ)) *
            |u| ^ (3 / 5 : ℝ) * |v| ^ (1 / 3 : ℝ) * 1 := by
          gcongr
          · exact abs_rpow_le_abs_rpow_of_pos (by norm_num)
          · exact abs_rpow_le_abs_rpow_of_pos (by norm_num)
          · exact Real.abs_cos_le_one v
      _ = τ ^ (1 / q - 2 / 3) * h τ * φ₁ |u| * φ₂ |v| := by dsimp only [h, φ₁, φ₂]; ring

/-- Verification of `(C6)` for `exscSource`: for $q > 3$ and $\lambda > 0$, `exscSource q lam`
satisfies `CondC6 (2 / 3) (1 / 3)` with $h(\tau) = e^{-\lambda \tau}$, $\varphi_1(r) = r^{3/5}$,
and $\varphi_2(r) = r^{1/3}$ (while `exscSource` blows up like $\tau^{1/q - 2/3}$ at $0^+$ and
therefore fails `(C5)` on positive constant inputs, which is why `bounded_exsc3` invokes
`bounded_of_boundedCaputoIVP_without_C5`). -/
theorem condC6_exscSource {q lam : ℝ} (hq : 3 < q) (hlam : 0 < lam) :
    CondC6 (2 / 3) (1 / 3) (exscSource q lam) := by
  obtain ⟨hq', hh_cont, hh_nn, hh_int, hf_bound⟩ := exscSource_condC6_data hq hlam
  exact ⟨q, fun τ ↦ Real.exp (-lam * τ), fun r ↦ r ^ (3 / 5 : ℝ), fun r ↦ r ^ (1 / 3 : ℝ),
    hq', hh_cont, hh_nn, hh_int,
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num),
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num),
    fun r hr ↦ Real.rpow_nonneg hr _,
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num),
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num),
    fun r hr ↦ Real.rpow_nonneg hr _,
    hf_bound⟩

/-- Global boundedness for the sublinear power-cosine fractional initial value problem of order
$(2/3, 1/3)$: for $q > 3$ and $\lambda > 0$, every solution $x \in C^{2/3}[0, \infty)$ of
$({}^C \mathfrak{D}_{0^+}^{2/3} x)(\tau) = \mathrm{exscSource}(q, \lambda, \tau, x(\tau),
({}^C \mathfrak{D}_{0^+}^{1/3} x)(\tau))$, $x(0) = b$, satisfies $|x(\tau)| \le C$ and
$|({}^C \mathfrak{D}_{0^+}^{1/3} x)(\tau)| < C$ for all $\tau > 0$ and some constant $C > 0$.
(Uses `bounded_of_boundedCaputoIVP_without_C5` because `exscSource` blows up like
$\tau^{1/q - 2/3}$ at $0^+$.) -/
theorem bounded_exsc3
    {q lam b : ℝ} {x : ℝ → ℝ} (hq : 3 < q) (hlam : 0 < lam)
    (hx : IsBoundedCaputoIVP (2 / 3) (1 / 3) b (exscSource q lam) x) :
    ∃ C > 0, ∀ τ > 0, |x τ| ≤ C ∧ |caputoDeriv (1 / 3) 0 x τ| < C := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq', hh_cont, hh_nn, hh_int, hf_bound⟩ := exscSource_condC6_data hq hlam
  let φ₁ : ℝ → ℝ := fun r ↦ r ^ (3 / 5 : ℝ)
  let φ₂ : ℝ → ℝ := fun r ↦ r ^ (1 / 3 : ℝ)
  have hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) 1) atTop atTop := by
    have hformula : ∀ R ≥ (1 : ℝ), ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) 1 R =
        15 * (R ^ (1 / 15 : ℝ) - 1) := by
      intro R hR
      rw [ODE.bihariPrimitive_def]
      have hcongr : (∫ s in (1 : ℝ)..R, (φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q)⁻¹) =
          ∫ s in (1 : ℝ)..R, s ^ (-14 / 15 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR] at hs
        have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
        dsimp only [φ₁, φ₂]
        rw [← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le,
          show (1 / q) * (3 / 5 : ℝ) * q = 3 / 5 by field_simp [hq_pos.ne'],
          show (1 / q) * (1 / 3 : ℝ) * q = 1 / 3 by field_simp [hq_pos.ne'],
          ← Real.rpow_add hs_pos, show (3 / 5 : ℝ) + 1 / 3 = 14 / 15 by norm_num,
          ← Real.rpow_neg hs_pos.le]
        norm_num
      have hnot : (0 : ℝ) ∉ uIcc (1 : ℝ) R := by rw [uIcc_of_le hR]; rintro ⟨h0, _⟩; linarith
      rw [hcongr, integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
      norm_num; ring
    exact (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).atTop_add
      tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 15)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hformula R hR).symm)
  simpa only [caputoDerivUnitOrder_of_ne_zero (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
    bounded_of_boundedCaputoIVP_without_C5 (by norm_num) (by norm_num) (by norm_num)
      hq' hh_cont hh_nn hh_int
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      (fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num))
      (fun r hr ↦ Real.rpow_pos_of_pos hr _)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      (fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num))
      (fun r hr ↦ Real.rpow_pos_of_pos hr _)
      hf_bound zero_lt_one hdiv hx

end PowerCosineExample

/-! ### 2. Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witnessX (τ : ℝ) : ℝ :=
  1 + τ * Real.exp (-τ)

private lemma hasDerivAt_witnessX (τ : ℝ) :
    HasDerivAt witnessX ((1 - τ) * Real.exp (-τ)) τ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-τ)) τ := by
    simpa using (hasDerivAt_id' τ).neg.exp
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - τ) * Real.exp (-τ)) τ :=
    ((hasDerivAt_id' τ).mul hexp).congr_deriv (by ring)
  convert (hasDerivAt_const τ (1 : ℝ)).add h1 using 1
  · ext t; simp [witnessX]
  · ring

private lemma deriv_witnessX (τ : ℝ) :
    deriv witnessX τ = (1 - τ) * Real.exp (-τ) :=
  (hasDerivAt_witnessX τ).deriv

private lemma intervalIntegrable_sub_rpow_left {p a b : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ p) volume a b := by
  have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ p) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  simpa [sub_self] using (h0.comp_sub_left b).symm

private lemma continuousOn_caputoDeriv_witnessX :
    ContinuousOn (caputoDeriv (2 / 3) 0 witnessX) (Ici 0) := by
  intro τ hτ
  have hderiv_cont : Continuous (deriv witnessX) := by
    rw [show deriv witnessX = fun t : ℝ ↦ (1 - t) * Real.exp (-t) from funext deriv_witnessX]
    fun_prop
  have hmem : MemWeightedContinuousOn 0 0 (τ + 1) (deriv witnessX) :=
    MemWeightedContinuousOn.of_continuousOn le_rfl hderiv_cont.continuousOn
  have hrl : ContinuousOn (caputoDeriv (2 / 3) 0 witnessX) (Icc 0 (τ + 1)) := by
    rw [show caputoDeriv (2 / 3) 0 witnessX =
        riemannLiouvilleIntegral (1 - 2 / 3) 0 (deriv witnessX) from
        funext (caputoDeriv_def (2 / 3) 0 witnessX)]
    exact continuousOn_Icc_riemannLiouvilleIntegral_of_lt
      (by norm_num) zero_lt_one (by norm_num) hmem
  exact (hrl τ ⟨hτ, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (τ + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)

private lemma memCaputoContinuousHalfLine_witnessX :
    MemCaputoContinuousHalfLine (2 / 3) witnessX := by
  have hderiv_cont : Continuous (deriv witnessX) := by
    rw [show deriv witnessX = fun τ : ℝ ↦ (1 - τ) * Real.exp (-τ) from funext deriv_witnessX]
    fun_prop
  refine ⟨fun b hb ↦ ?_, fun τ _ ↦ ?_, 0, ?_⟩
  · let C : NNReal := ⟨1 + b, by positivity⟩
    have hlip : LipschitzOnWith C witnessX (Icc 0 b) := by
      refine (convex_Icc (0 : ℝ) b).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ (hasDerivAt_witnessX t).differentiableAt) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_witnessX, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have h1 : |1 - t| ≤ (C : ℝ) := by
        have hC : (C : ℝ) = 1 + b := rfl
        rw [hC, abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2]
      exact ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        (abs_nonneg _)).trans_eq (mul_one _)).trans h1
    rw [← uIcc_of_le hb.le] at hlip
    exact hlip.absolutelyContinuousOnInterval
  · exact ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hderiv_cont.continuousOn
  · refine continuousOn_caputoDeriv_witnessX.congr fun t _ ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Function.update_self, caputoDeriv_def, riemannLiouvilleIntegral_same]
    · rw [Function.update_of_ne ht]

private lemma abs_integral_sub_rpow_mul_le {a τ p M : ℝ} (ha : a ≤ τ) (hp : -1 < p)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a τ)) (hg_le : ∀ s ∈ Ioo a τ, |g s| ≤ M) :
    |∫ s in a..τ, (τ - s) ^ p * g s| ≤ M * ((τ - a) ^ (p + 1) / (p + 1)) := by
  have hint_ker : IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ p) volume a τ :=
    intervalIntegrable_sub_rpow_left hp
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ p * g s) volume a τ :=
    hint_ker.mul_continuousOn (by rw [uIcc_of_le ha]; exact hg_cont)
  have hint_G : IntervalIntegrable (fun s : ℝ ↦ M * (τ - s) ^ p) volume a τ :=
    hint_ker.const_mul M
  have habs_int : |∫ s in a..τ, (τ - s) ^ p * g s| ≤ ∫ s in a..τ, M * (τ - s) ^ p := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    calc |∫ s in Ioo a τ, (τ - s) ^ p * g s|
        ≤ ∫ s in Ioo a τ, |(τ - s) ^ p * g s| :=
          norm_integral_le_integral_norm (fun s ↦ (τ - s) ^ p * g s)
      _ ≤ ∫ s in Ioo a τ, M * (τ - s) ^ p := by
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hint_F).norm
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hint_G)
            measurableSet_Ioo fun s hs ↦ ?_
          have hts : 0 < τ - s := sub_pos.mpr hs.2
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_le s hs) (Real.rpow_nonneg hts.le _)
  have hval : (∫ s in a..τ, (τ - s) ^ p) = (τ - a) ^ (p + 1) / (p + 1) := by
    have hc := intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ p) τ (a := a) (b := τ)
    simp only [sub_self] at hc
    rw [hc, integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  rw [intervalIntegral.integral_const_mul, hval] at habs_int
  exact habs_int

private lemma exp_neg_le_six_div_cube {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 6 * y ^ (-3 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg hy.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hy3 : y ^ 3 / 6 ≤ Real.exp y := by
    have h3 : Nat.factorial 3 = 6 := rfl
    rw [h3] at hsum
    nlinarith [sq_nonneg y]
  rw [Real.exp_neg, Real.rpow_neg hy.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hinv := inv_anti₀ (by positivity) hy3
  rw [inv_div, div_eq_mul_inv] at hinv
  exact hinv

private lemma abs_caputoDeriv_witnessX_le_small {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    |caputoDeriv (2 / 3) 0 witnessX τ| ≤ (3 / Real.Gamma (1 / 3)) * τ ^ (1 / 3 : ℝ) := by
  have hG : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [caputoDeriv_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ0.le, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hG)]
  have hderiv_cont : Continuous (deriv witnessX) := by
    rw [show deriv witnessX = fun t : ℝ ↦ (1 - t) * Real.exp (-t) from funext deriv_witnessX]
    fun_prop
  have habs := abs_integral_sub_rpow_mul_le (a := 0) (τ := τ) (p := (1 / 3 : ℝ) - 1) (M := 1)
    hτ0.le (by norm_num) hderiv_cont.continuousOn fun s hs ↦ by
    rw [deriv_witnessX, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1s : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hτ1]
    exact (mul_le_mul h1s (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
      (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  rw [sub_zero, show (1 / 3 : ℝ) - 1 + 1 = 1 / 3 by norm_num] at habs
  calc (Real.Gamma (1 / 3))⁻¹ *
        |∫ s in (0 : ℝ)..τ, (τ - s) ^ ((1 / 3 : ℝ) - 1) * deriv witnessX s|
      ≤ (Real.Gamma (1 / 3))⁻¹ * (1 * (τ ^ (1 / 3 : ℝ) / (1 / 3))) := by gcongr
    _ = (3 / Real.Gamma (1 / 3)) * τ ^ (1 / 3 : ℝ) := by ring

private lemma integral_exp_neg_half_le (b : ℝ) :
    (∫ s in (0 : ℝ)..b, Real.exp (-s / 2)) ≤ 4 := by
  have h1 : (∫ s in (0 : ℝ)..b, Real.exp (-s / 2)) =
      ∫ s in (0 : ℝ)..b, Real.exp (-((1 / 2 : ℝ) * s)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.exp (-u)) (a := 0) (b := b) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hint : (∫ x in (0 : ℝ)..(1 / 2 * b), Real.exp (-x)) =
      (-Real.exp (-(1 / 2 * b))) - (-Real.exp (-0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable _ _)
  rw [h1, hcomp, hint, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(1 / 2 * b))]

private lemma half_rpow_neg {τ p : ℝ} (hτ : 0 < τ) :
    (τ / 2) ^ (-p) = 2 ^ p * τ ^ (-p) := by
  rw [div_eq_mul_inv, Real.mul_rpow hτ.le (by positivity), ← Real.rpow_neg_one,
    ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg, mul_comm]

private lemma abs_caputoDeriv_witnessX_le_large {τ : ℝ} (hτ1 : 1 ≤ τ) :
    |caputoDeriv (2 / 3) 0 witnessX τ| ≤ (400 / Real.Gamma (1 / 3)) * τ ^ (-5 / 3 : ℝ) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
  have hτ2 : 0 < τ / 2 := by linarith
  have hG : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [caputoDeriv_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ_pos.le, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hG)]
  have hderiv_cont : Continuous (deriv witnessX) := by
    rw [show deriv witnessX = fun t : ℝ ↦ (1 - t) * Real.exp (-t) from funext deriv_witnessX]
    fun_prop
  have hint_all : IntervalIntegrable
      (fun s : ℝ ↦ (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s) volume 0 τ :=
    (intervalIntegrable_sub_rpow_left (by norm_num)).mul_continuousOn hderiv_cont.continuousOn
  have hadj : (∫ s in (0 : ℝ)..τ, (τ - s) ^ ((1 / 3 : ℝ) - 1) * deriv witnessX s) =
      (∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s) +
      (∫ s in (τ / 2)..τ, (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s) := by
    rw [intervalIntegral.integral_congr (fun _ _ ↦ by norm_num :
      EqOn (fun s ↦ (τ - s) ^ ((1 / 3 : ℝ) - 1) * deriv witnessX s)
        (fun s ↦ (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s) [[0, τ]])]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (by
        rw [uIcc_of_le hτ2.le, uIcc_of_le hτ_pos.le]
        exact Icc_subset_Icc_right (by linarith)))
      (hint_all.mono_set (by
        rw [uIcc_of_le (by linarith : τ / 2 ≤ τ), uIcc_of_le hτ_pos.le]
        exact Icc_subset_Icc_left (by linarith)))).symm
  have hv_cont : ContinuousOn (fun s : ℝ ↦ s * Real.exp (-s)) (Icc 0 (τ / 2)) :=
    (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-s)).continuousOn
  have hibp :
      (∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s) =
        (τ - τ / 2) ^ (-2 / 3 : ℝ) * ((τ / 2) * Real.exp (-(τ / 2))) -
          (τ - 0) ^ (-2 / 3 : ℝ) * (0 * Real.exp (-0)) -
        ∫ s in (0 : ℝ)..(τ / 2),
          (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s)) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (uIcc_of_le hτ2.le ▸
        ((continuousOn_const (s := Icc 0 (τ / 2))).sub continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by linarith [hs.2] : τ - s ≠ 0))
      (uIcc_of_le hτ2.le ▸ hv_cont)
      (fun s hs ↦ by
        simp only [min_eq_left hτ2.le, max_eq_right hτ2.le] at hs
        have hsub : HasDerivAt (fun x : ℝ ↦ τ - x) (-1) s :=
          ((hasDerivAt_id' s).neg.const_add τ).congr_deriv (by ring)
        refine (hsub.rpow_const (p := (-2 / 3 : ℝ))
          (Or.inl (by linarith [hs.2] : τ - s ≠ 0))).congr_deriv ?_
        rw [show (-2 / 3 : ℝ) - 1 = -5 / 3 by norm_num]
        ring)
      (fun s _ ↦ by
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id' s).neg.exp
        rw [deriv_witnessX]
        exact ((hasDerivAt_id' s).mul hexp).congr_deriv (by ring))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ2.le]
        exact (continuousOn_const (c := (2 / 3 : ℝ)) (s := Icc 0 (τ / 2))).mul
          (((continuousOn_const (s := Icc 0 (τ / 2))).sub continuousOn_id).rpow_const
            fun s hs ↦ Or.inl (by linarith [hs.2] : τ - s ≠ 0))))
      (hderiv_cont.intervalIntegrable 0 (τ / 2))
  have hI1_abs : |∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s| ≤
      (τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2) +
      (2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 8 := by
    have hbdry : (τ - τ / 2) ^ (-2 / 3 : ℝ) * ((τ / 2) * Real.exp (-(τ / 2))) -
        (τ - 0) ^ (-2 / 3 : ℝ) * (0 * Real.exp (-0)) =
        (τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2) := by
      rw [show τ - τ / 2 = τ / 2 by ring, zero_mul, mul_zero, sub_zero, ← mul_assoc]
      nth_rw 2 [← Real.rpow_one (τ / 2)]
      rw [← Real.rpow_add hτ2, show (-2 / 3 : ℝ) + 1 = 1 / 3 by norm_num, neg_div]
    rw [hibp, hbdry]
    have hrem_le : |∫ s in (0 : ℝ)..(τ / 2),
        (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))| ≤
        (2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 8 := by
      have hint_rem : IntervalIntegrable
          (fun s : ℝ ↦ (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s)))
          volume 0 (τ / 2) :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hτ2.le]
          exact ((continuousOn_const (c := (2 / 3 : ℝ)) (s := Icc 0 (τ / 2))).mul
            (((continuousOn_const (s := Icc 0 (τ / 2))).sub continuousOn_id).rpow_const
              fun s hs ↦ Or.inl (by linarith [hs.2] : τ - s ≠ 0))).mul hv_cont)
      have hint_exp : IntervalIntegrable
          (fun s : ℝ ↦ ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * Real.exp (-s / 2))
          volume 0 (τ / 2) :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hτ2.le]
          exact (by fun_prop : Continuous fun s : ℝ ↦
            ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * Real.exp (-s / 2)).continuousOn)
      have hmono : |∫ s in (0 : ℝ)..(τ / 2),
          (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))| ≤
          ∫ s in (0 : ℝ)..(τ / 2),
            ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * Real.exp (-s / 2) := by
        rw [intervalIntegral.integral_of_le hτ2.le, intervalIntegral.integral_of_le hτ2.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        calc |∫ s in Ioo 0 (τ / 2),
              (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))|
            ≤ ∫ s in Ioo 0 (τ / 2),
                |(2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))| :=
              norm_integral_le_integral_norm
                (fun s ↦ (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s)))
          _ ≤ ∫ s in Ioo 0 (τ / 2),
                ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * Real.exp (-s / 2) := by
              refine setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ2.le).mp hint_rem).norm
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ2.le).mp hint_exp)
                measurableSet_Ioo fun s hs ↦ ?_
              have hpow : (τ - s) ^ (-5 / 3 : ℝ) ≤ (τ / 2) ^ (-5 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos hτ2 (by linarith [hs.2]) (by norm_num)
              have hs_exp : s * Real.exp (-s) ≤ 2 * Real.exp (-s / 2) := by
                calc s * Real.exp (-s)
                    ≤ (2 * Real.exp (s / 2)) * Real.exp (-s) :=
                      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 2)])
                        (Real.exp_pos _).le
                  _ = 2 * Real.exp (-s / 2) := by
                      rw [mul_assoc, ← Real.exp_add, show s / 2 + -s = -s / 2 by ring]
              rw [abs_of_nonneg (mul_nonneg
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hs.2]) _))
                (mul_nonneg hs.1.le (Real.exp_pos _).le))]
              calc (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))
                  ≤ ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ)) * (2 * Real.exp (-s / 2)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hs_exp
                      (mul_nonneg hs.1.le (Real.exp_pos _).le)
                      (mul_nonneg (by norm_num) (Real.rpow_nonneg hτ2.le _))
                _ = ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * Real.exp (-s / 2) := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      calc |∫ s in (0 : ℝ)..(τ / 2),
            (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s))|
          ≤ ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) *
              ∫ s in (0 : ℝ)..(τ / 2), Real.exp (-s / 2) := hmono
        _ ≤ ((2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 2) * 4 := by
            gcongr; exact integral_exp_neg_half_le (τ / 2)
        _ = (2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 8 := by ring
    have hnn1 : 0 ≤ (τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2) :=
      mul_nonneg (Real.rpow_nonneg hτ2.le _) (Real.exp_pos _).le
    have habs_sub := abs_sub_le ((τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2)) 0
      (∫ s in (0 : ℝ)..(τ / 2), (2 / 3 : ℝ) * (τ - s) ^ (-5 / 3 : ℝ) * (s * Real.exp (-s)))
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn1] at habs_sub
    linarith
  have hI2_abs : |∫ s in (τ / 2)..τ, (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s| ≤
      288 * τ ^ (-5 / 3 : ℝ) := by
    have habs2 := abs_integral_sub_rpow_mul_le (a := τ / 2) (τ := τ) (p := (-2 / 3 : ℝ))
      (M := 96 * τ ^ (-2 : ℝ)) (by linarith) (by norm_num) hderiv_cont.continuousOn fun s hs ↦ by
      have h1s : |1 - s| ≤ 2 * τ := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hτ1]
      have hexp_s : Real.exp (-s) ≤ 48 * τ ^ (-3 : ℝ) := by
        have hpow : (τ / 2) ^ (-3 : ℝ) = 8 * τ ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, half_rpow_neg hτ_pos]; norm_num
        linarith [Real.exp_le_exp.mpr (by linarith [hs.1] : -s ≤ -(τ / 2)),
          exp_neg_le_six_div_cube hτ2]
      rw [deriv_witnessX, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |1 - s| * Real.exp (-s)
          ≤ (2 * τ) * (48 * τ ^ (-3 : ℝ)) :=
            mul_le_mul h1s hexp_s (Real.exp_pos _).le (by positivity)
        _ = 96 * (τ ^ (1 : ℝ) * τ ^ (-3 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 96 * τ ^ (-2 : ℝ) := by rw [← Real.rpow_add hτ_pos]; norm_num
    rw [show τ - τ / 2 = τ / 2 by ring, show (-2 / 3 : ℝ) + 1 = 1 / 3 by norm_num] at habs2
    have hτ2_le : (τ / 2) ^ (1 / 3 : ℝ) ≤ τ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hτ2.le (by linarith) (by norm_num)
    calc |∫ s in (τ / 2)..τ, (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s|
        ≤ (96 * τ ^ (-2 : ℝ)) * ((τ / 2) ^ (1 / 3 : ℝ) / (1 / 3)) := habs2
      _ ≤ (96 * τ ^ (-2 : ℝ)) * (τ ^ (1 / 3 : ℝ) / (1 / 3)) := by gcongr
      _ = 288 * (τ ^ (-2 : ℝ) * τ ^ (1 / 3 : ℝ)) := by ring
      _ = 288 * τ ^ (-5 / 3 : ℝ) := by rw [← Real.rpow_add hτ_pos]; norm_num
  have hterm1 : (τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2) ≤ 48 * τ ^ (-5 / 3 : ℝ) := by
    have h2_83 : (2 : ℝ) ^ (8 / 3 : ℝ) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (8 / 3 : ℝ) ≤ 3)).trans_eq (by norm_num)
    have hτ_exp : τ ^ (-8 / 3 : ℝ) ≤ τ ^ (-5 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by norm_num)
    calc (τ / 2) ^ (1 / 3 : ℝ) * Real.exp (-τ / 2)
        ≤ (τ / 2) ^ (1 / 3 : ℝ) * (6 * (τ / 2) ^ (-3 : ℝ)) := by
          gcongr
          rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, neg_div]
          exact exp_neg_le_six_div_cube hτ2
      _ = 6 * (τ / 2) ^ (-8 / 3 : ℝ) := by rw [mul_left_comm, ← Real.rpow_add hτ2]; norm_num
      _ = 6 * (2 ^ (8 / 3 : ℝ) * τ ^ (-8 / 3 : ℝ)) := by
          rw [show (-8 / 3 : ℝ) = -(8 / 3 : ℝ) by norm_num, half_rpow_neg hτ_pos]
      _ ≤ 6 * (8 * τ ^ (-5 / 3 : ℝ)) := by gcongr
      _ = 48 * τ ^ (-5 / 3 : ℝ) := by ring
  have hterm2 : (2 / 3 : ℝ) * (τ / 2) ^ (-5 / 3 : ℝ) * 8 ≤ 22 * τ ^ (-5 / 3 : ℝ) := by
    have h2_53 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (5 / 3 : ℝ) ≤ 2)).trans_eq (by norm_num)
    rw [show (-5 / 3 : ℝ) = -(5 / 3 : ℝ) by norm_num, half_rpow_neg hτ_pos]
    nlinarith [Real.rpow_nonneg hτ_pos.le (-5 / 3 : ℝ)]
  have hsum_all : |∫ s in (0 : ℝ)..τ, (τ - s) ^ ((1 / 3 : ℝ) - 1) * deriv witnessX s| ≤
      400 * τ ^ (-5 / 3 : ℝ) := by
    rw [hadj]
    have hrpow_nn : 0 ≤ τ ^ (-5 / 3 : ℝ) := Real.rpow_nonneg hτ_pos.le _
    linarith [abs_add_le
      (∫ s in (0 : ℝ)..(τ / 2), (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s)
      (∫ s in (τ / 2)..τ, (τ - s) ^ (-2 / 3 : ℝ) * deriv witnessX s)]
  calc (Real.Gamma (1 / 3))⁻¹ *
        |∫ s in (0 : ℝ)..τ, (τ - s) ^ ((1 / 3 : ℝ) - 1) * deriv witnessX s|
      ≤ (Real.Gamma (1 / 3))⁻¹ * (400 * τ ^ (-5 / 3 : ℝ)) := by gcongr
    _ = (400 / Real.Gamma (1 / 3)) * τ ^ (-5 / 3 : ℝ) := by ring

/-- Non-vacuity witness for Section 6: with $\alpha = 2/3$, $\beta = 1/3$, $b = 1 \ne 0$,
$x(\tau) = 1 + \tau e^{-\tau}$, and $f(\tau, u, v) = ({}^C \mathfrak{D}_{0^+}^{2/3} x)(\tau)$,
we have $x \in C^{2/3}[0, \infty)$, $f$ satisfies `(C5)` and `(C6)`, $x$ solves the initial value
problem, and both $x$ and ${}^C \mathfrak{D}_{0^+}^{1/3} x$ remain globally bounded on
$(0, \infty)$. -/
theorem exists_nonTrivial_boundedCaputoIVP_solution :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ),
      MemCaputoContinuousHalfLine (2 / 3) x ∧
      CondC5 f ∧
      CondC6 (2 / 3) (1 / 3) f ∧
      IsBoundedCaputoIVP (2 / 3) (1 / 3) 1 f x ∧
      ∃ C > 0, ∀ τ > 0, |x τ| ≤ C ∧ |caputoDeriv (1 / 3) 0 x τ| < C := by
  let f : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ caputoDeriv (2 / 3) 0 witnessX τ
  have hx_reg : MemCaputoContinuousHalfLine (2 / 3) witnessX := memCaputoContinuousHalfLine_witnessX
  have hf5 : CondC5 f := fun _ _ _ _ ↦ continuousOn_caputoDeriv_witnessX
  have hivp : IsBoundedCaputoIVP (2 / 3) (1 / 3) 1 f witnessX :=
    ⟨hx_reg, fun _ _ ↦ rfl, by simp [witnessX]⟩
  let C₀ : ℝ := 4 * (400 / Real.Gamma (1 / 3))
  have hG : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by positivity
  let h : ℝ → ℝ := fun τ ↦ C₀ * (τ ^ (3 / 4 : ℝ) / (1 + τ) ^ 2)
  have hh_cont : ContinuousOn h (Ici 0) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).div
      (by fun_prop : Continuous fun τ : ℝ ↦ (1 + τ) ^ 2).continuousOn
      fun τ (hτ : 0 ≤ τ) ↦ by positivity)
  have hh_nn : ∀ τ ≥ 0, 0 ≤ h τ := fun τ hτ ↦
    mul_nonneg hC₀_pos.le (div_nonneg (Real.rpow_nonneg hτ _) (sq_nonneg _))
  have hh_int : IntegrableOn (fun τ : ℝ ↦ h τ ^ (4 : ℝ)) (Ioi 0) := by
    have hint2 : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-2 : ℝ)) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (g := fun s : ℝ ↦ -((1 + s)⁻¹))
        (fun s (hs : 0 ≤ s) ↦ by
          refine (((hasDerivAt_id' s).const_add (1 : ℝ)).inv (by linarith)).neg.congr_deriv ?_
          rw [neg_div, neg_neg, one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast (1 + s) 2,
            ← Real.rpow_mul (by linarith)]
          norm_num)
        (fun s (hs : 0 < s) ↦ Real.rpow_nonneg (by linarith) _)
        (by
          have htend0 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
            (tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id
          simpa using htend0.inv_tendsto_atTop.neg)
    refine (hint2.const_mul (C₀ ^ (4 : ℝ))).mono'
      (((hh_cont.mono Ioi_subset_Ici_self).rpow_const
        (fun _ _ ↦ Or.inr (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have h1τ : 0 < 1 + τ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh_nn τ hτ.le) _)]
    dsimp only [h]
    rw [Real.mul_rpow hC₀_pos.le (div_nonneg (Real.rpow_nonneg hτ.le _) (sq_nonneg _)),
      Real.div_rpow (Real.rpow_nonneg hτ.le _) (sq_nonneg _),
      ← Real.rpow_mul hτ.le, show (3 / 4 : ℝ) * 4 = 3 by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have hnum : τ ^ (3 : ℝ) ≤ (1 + τ) ^ (6 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      exact (pow_le_pow_left₀ hτ.le (by linarith) 3).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hden : (1 + τ) ^ (-2 : ℝ) = ((1 + τ) ^ (6 : ℝ)) / ((1 + τ) ^ 2) ^ 4 := by
      rw [← Real.rpow_natCast ((1 + τ) ^ 2) 4, ← Real.rpow_natCast (1 + τ) 2,
        ← Real.rpow_mul h1τ.le, div_eq_mul_inv, ← Real.rpow_neg h1τ.le, ← Real.rpow_add h1τ]
      norm_num
    rw [hden]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum
      (pow_nonneg (sq_nonneg (1 + τ)) 4)) (pow_nonneg hC₀_pos.le 4)
  have hf_bound : ∀ τ > 0, ∀ u v : ℝ,
      |f τ u v| ≤ τ ^ ((1 / 4 : ℝ) - 2 / 3) * h τ * (1 : ℝ) * (1 : ℝ) := by
    intro τ hτ _ _
    rw [mul_one, mul_one]
    have h1τ : 0 < 1 + τ := by linarith
    have h_eq : τ ^ ((1 / 4 : ℝ) - 2 / 3) * h τ = C₀ * (τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2) := by
      dsimp only [h]
      calc τ ^ ((1 / 4 : ℝ) - 2 / 3) * (C₀ * (τ ^ (3 / 4 : ℝ) / (1 + τ) ^ 2))
          = C₀ * ((τ ^ ((1 / 4 : ℝ) - 2 / 3) * τ ^ (3 / 4 : ℝ)) / (1 + τ) ^ 2) := by ring
        _ = C₀ * (τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2) := by rw [← Real.rpow_add hτ]; norm_num
    rw [h_eq]
    dsimp only [f]
    rcases le_total τ 1 with hτ1 | hτ1
    · have hsmall := abs_caputoDeriv_witnessX_le_small hτ hτ1
      have hdiv_le : τ ^ (1 / 3 : ℝ) / 4 ≤ τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hτ.le _) (sq_pos_of_pos h1τ) (by nlinarith)
      have hC_le : 3 / Real.Gamma (1 / 3) ≤ C₀ / 4 := by
        rw [show C₀ / 4 = 400 / Real.Gamma (1 / 3) by dsimp only [C₀]; ring]; gcongr; norm_num
      calc |caputoDeriv (2 / 3) 0 witnessX τ|
          ≤ (C₀ / 4) * τ ^ (1 / 3 : ℝ) :=
            hsmall.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hτ.le _))
        _ = C₀ * (τ ^ (1 / 3 : ℝ) / 4) := by ring
        _ ≤ C₀ * (τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2) := mul_le_mul_of_nonneg_left hdiv_le hC₀_pos.le
    · have hlarge := abs_caputoDeriv_witnessX_le_large hτ1
      have hdiv_le : τ ^ (1 / 3 : ℝ) / (4 * τ ^ 2) ≤ τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hτ.le _) (sq_pos_of_pos h1τ) (by nlinarith)
      have hpow_eq : τ ^ (1 / 3 : ℝ) / (4 * τ ^ 2) = (1 / 4 : ℝ) * τ ^ (-5 / 3 : ℝ) := by
        rw [← Real.rpow_natCast τ 2, div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hτ.le]
        calc τ ^ (1 / 3 : ℝ) * (τ ^ (-2 : ℝ) * 4⁻¹)
            = (1 / 4 : ℝ) * (τ ^ (1 / 3 : ℝ) * τ ^ (-2 : ℝ)) := by ring
          _ = (1 / 4 : ℝ) * τ ^ (-5 / 3 : ℝ) := by rw [← Real.rpow_add hτ]; norm_num
      calc |caputoDeriv (2 / 3) 0 witnessX τ|
          ≤ (400 / Real.Gamma (1 / 3)) * τ ^ (-5 / 3 : ℝ) := hlarge
        _ = C₀ * (τ ^ (1 / 3 : ℝ) / (4 * τ ^ 2)) := by rw [hpow_eq]; dsimp only [C₀]; ring
        _ ≤ C₀ * (τ ^ (1 / 3 : ℝ) / (1 + τ) ^ 2) := mul_le_mul_of_nonneg_left hdiv_le hC₀_pos.le
  have hq4 : 1 / ((2 / 3 : ℝ) - 1 / 3) < 4 := by norm_num
  have hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ (1 : ℝ) ^ (4 : ℝ) * (1 : ℝ) ^ (4 : ℝ)) 1) atTop atTop := by
    have hcongr : ODE.bihariPrimitive (fun s ↦ (1 : ℝ) ^ (4 : ℝ) * (1 : ℝ) ^ (4 : ℝ)) 1 =
        fun R ↦ R - 1 := by ext R; simp [ODE.bihariPrimitive_def]
    rw [hcongr]
    exact tendsto_id.atTop_add tendsto_const_nhds
  refine ⟨f, witnessX, hx_reg, hf5,
    ⟨4, h, fun _ ↦ 1, fun _ ↦ 1, hq4, hh_cont, hh_nn, hh_int,
      continuousOn_const, monotoneOn_const, fun _ _ ↦ zero_le_one,
      continuousOn_const, monotoneOn_const, fun _ _ ↦ zero_le_one, hf_bound⟩,
    hivp, by
      simpa only [caputoDerivUnitOrder_of_ne_zero (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
        bounded_of_boundedCaputoIVP (by norm_num) (by norm_num) (by norm_num) hf5 hq4
          hh_cont hh_nn hh_int continuousOn_const monotoneOn_const
          (fun _ _ ↦ zero_le_one) continuousOn_const monotoneOn_const
          (fun _ _ ↦ zero_le_one) hf_bound zero_lt_one hdiv hivp⟩

end NonVacuityWitness

end Papers.arxiv_2011_09562
