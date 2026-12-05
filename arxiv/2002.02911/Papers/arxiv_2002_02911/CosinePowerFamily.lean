module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02911.TestFunctions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cosine-Power Test-Function Family and Appendix B Fourier Transform

Formalization of the order-$d$ cosine-power test-function family
$\varphi_d(\ell) = C_d (1 - \cos(2\pi\ell))^d \mathbf{1}_{[0, 1]}(\ell)$, its $C^{2d-1}$
regularity, exact Fourier transform, monotone majorant tail bound, and membership in $\mathcal{T}$
from Sections 2.2, 4.1, and Appendix B of `arXiv:2002.02911v2`.

## Main declarations

- `Papers.arxiv_2002_02911.cosPowConst`, `Papers.arxiv_2002_02911.cosPowTestFun`,
  `Papers.arxiv_2002_02911.cosTestFun`, `Papers.arxiv_2002_02911.contDiff_cosPowTestFun`,
  `Papers.arxiv_2002_02911.integral_cosPowTestFun_eq_one`
- `Papers.arxiv_2002_02911.fourierWaveReal_cosPowTestFun`,
  `Papers.arxiv_2002_02911.fourierWaveReal_cosTestFun`,
  `Papers.arxiv_2002_02911.re_fourierWaveReal_cosPowTestFun`,
  `Papers.arxiv_2002_02911.testMajorant_cosPowTestFun_le`,
  `Papers.arxiv_2002_02911.isAdmissibleTestFun_cosPowTestFun`,
  `Papers.arxiv_2002_02911.isAdmissibleTestFun_cosTestFun`

## Source correspondence

- `main.tex`: lines 284--317,
  lines 506--514, lines 783--831.

## Formalization Notes

None.
-/

public section

open scoped ContDiff FourierTransform Real Topology Interval
open MeasureTheory Filter Set

namespace Papers.arxiv_2002_02911

private lemma integral_eq_intervalIntegral_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hsupp : Function.support f ⊆ Set.Icc 0 1) :
    ∫ ℓ : ℝ, f ℓ = ∫ ℓ in (0 : ℝ)..1, f ℓ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcompl : ∫ ℓ : ℝ, f ℓ = ∫ ℓ in Set.Icc (0 : ℝ) 1, f ℓ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ ↦
      Function.notMem_support.mp fun h ↦ hℓ (hsupp h)).symm
  rwa [← setIntegral_congr_set Ioc_ae_eq_Icc] at hcompl

private lemma integrableOn_testMajorant_of_bound {φ : ℝ → ℝ} (hnonneg : ∀ ℓ, 0 ≤ φ ℓ)
    (hint : ∫ ℓ : ℝ, φ ℓ = 1) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi c) volume) (hbound : ∀ k : ℝ, c < k → testMajorant φ k ≤ g k) :
    IntegrableOn (testMajorant φ) (Set.Ioi 0) volume := by
  have hmeas : Measurable (testMajorant φ) := (testMajorant_antitone φ).measurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi hc.le]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun k _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (testMajorant_nonneg φ k)]
    refine testMajorant_le_of_forall_ge fun y _ ↦ (Complex.abs_re_le_norm _).trans ?_
    rw [fourierWaveReal_def]
    refine (norm_fourierWave_le_integral_norm (fun ℓ ↦ (φ ℓ : ℂ)) y).trans_eq ?_
    have hnorm : (fun ℓ : ℝ ↦ ‖(φ ℓ : ℂ)‖) = φ := by
      ext ℓ; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg ℓ)]
    rw [hnorm, hint]
  · refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (testMajorant_nonneg φ k)]; exact hbound k hk

private lemma two_mul_I_mul_sin_eq (x : ℝ) :
    2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ))) := by
  have h2 := Complex.two_sin (x : ℂ); rw [← Complex.ofReal_sin] at h2
  have h2' : 2 * Complex.I * (Real.sin x : ℂ) =
      (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) *
        (Complex.I ^ 2) := by
    linear_combination Complex.I * h2
  rw [Complex.I_sq] at h2'
  have h2'' : 2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
    linear_combination h2'
  rw [h2'']; congr 2 <;> ring


/-! ### 4. Cosine-Power Test Function Family $\varphi_d$ and $\varphi = \varphi_1$ -/

section CosinePowerTestFun

/-- Normalization constant $C_d = \frac{2^d (d!)^2}{(2d)!}$ (`main.tex` line 311). -/
noncomputable def cosPowConst (d : ℕ) : ℝ :=
  (2 ^ d * (d.factorial : ℝ) ^ 2) / ((2 * d).factorial : ℝ)

/-- Definitional unfolding of `cosPowConst`. -/
theorem cosPowConst_def (d : ℕ) :
    cosPowConst d = (2 ^ d * (d.factorial : ℝ) ^ 2) / ((2 * d).factorial : ℝ) := by rfl

/-- `cosPowConst 0 = 1`. -/
@[simp] theorem cosPowConst_zero : cosPowConst 0 = 1 := by simp [cosPowConst_def]

/-- `cosPowConst 1 = 1`. -/
@[simp] theorem cosPowConst_one : cosPowConst 1 = 1 := by simp [cosPowConst_def]

/-- `cosPowConst d > 0` for every `d : ℕ`. -/
theorem cosPowConst_pos (d : ℕ) : 0 < cosPowConst d := by rw [cosPowConst_def]; positivity

/-- Order-$d$ cosine-power test function $\varphi_d(\ell) = C_d (1 - \cos(2\pi\ell))^d
\mathbf{1}_{[0, 1]}(\ell)$ (`main.tex` line 306). -/
noncomputable def cosPowTestFun (d : ℕ) (ℓ : ℝ) : ℝ :=
  if ℓ ∈ Set.Icc 0 1 then cosPowConst d * (1 - Real.cos (2 * Real.pi * ℓ)) ^ d else 0

/-- Definitional unfolding of `cosPowTestFun`. -/
theorem cosPowTestFun_def (d : ℕ) (ℓ : ℝ) : cosPowTestFun d ℓ =
    if ℓ ∈ Set.Icc 0 1 then cosPowConst d * (1 - Real.cos (2 * Real.pi * ℓ)) ^ d else 0 := by
  rfl

/-- Order-$1$ cosine test function $\varphi(\ell) = (1 - \cos(2\pi\ell))\mathbf{1}_{[0, 1]}(\ell)$
(`main.tex` line 284). -/
noncomputable def cosTestFun : ℝ → ℝ := cosPowTestFun 1

/-- Definitional unfolding of `cosTestFun`. -/
theorem cosTestFun_def : cosTestFun = cosPowTestFun 1 := by rfl

/-- Pointwise evaluation of `cosTestFun`. -/
theorem cosTestFun_apply (ℓ : ℝ) :
    cosTestFun ℓ = if ℓ ∈ Set.Icc 0 1 then 1 - Real.cos (2 * Real.pi * ℓ) else 0 := by
  rw [cosTestFun_def, cosPowTestFun_def, cosPowConst_one, one_mul, pow_one]

/-- `cosPowTestFun d` is nonnegative everywhere. -/
theorem cosPowTestFun_nonneg (d : ℕ) (ℓ : ℝ) : 0 ≤ cosPowTestFun d ℓ := by
  rw [cosPowTestFun_def]; split_ifs
  · exact mul_nonneg (cosPowConst_pos d).le (pow_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) d)
  · exact le_rfl

/-- Support inclusion $\mathrm{supp}(\varphi_d) \subseteq [0, 1]$. -/
theorem support_cosPowTestFun_subset (d : ℕ) :
    Function.support (cosPowTestFun d) ⊆ Set.Icc 0 1 := fun ℓ hℓ ↦ by
  rw [Function.mem_support, cosPowTestFun_def] at hℓ
  by_contra hnot
  exact hℓ (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot))

/-! #### Smoothness of $\varphi_d$: `contDiff_cosPowTestFun` -/

private lemma contDiff_ite_nonneg (n : ℕ) (f g : ℝ → ℝ)
    (hf_eq : ∀ x, f x = if 0 ≤ x then g x else 0) (hg : ContDiff ℝ n g)
    (hg0 : ∀ m ≤ n, iteratedDeriv m g 0 = 0) : ContDiff ℝ n f := by
  induction n generalizing f g with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero] at hg ⊢
    have hg00 : g 0 = 0 := by simpa using hg0 0 le_rfl
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (Iio_mem_nhds hx0)
        fun y hy ↦ by rw [hf_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_ge)])
    · have hf0 : f 0 = 0 := by
        rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hg00]
      refine continuousAt_iff_continuous_left_right.mpr
        ⟨continuousWithinAt_const.congr (fun y hy ↦ ?_) hf0,
          hg.continuousWithinAt.congr (fun y (hy : 0 ≤ y) ↦ by
            rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)])
            (by rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)])⟩
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact hf0
      · rw [hf_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)]
    · exact hg.continuousAt.congr (Eventually.mono (Ioi_mem_nhds hx0) fun y hy ↦ by
        rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h)])
  | succ n ih =>
    have hsucc := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (n : ℕ∞ω)) (f := f)
    have hg' : Differentiable ℝ g ∧ ContDiff ℝ n (deriv g) :=
      have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (n : ℕ∞ω)) (f := g)).mp hg; ⟨h.1, h.2.2⟩
    have hg00 : g 0 = 0 := by simpa using hg0 0 (by omega)
    have hderiv : ∀ x : ℝ, HasDerivAt f (if 0 ≤ x then deriv g x else 0) x := fun x ↦ by
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.not_ge)]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hx0)
          fun y hy ↦ by rw [hf_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_ge)])
      · have hdg0 : deriv g 0 = 0 := by simpa [iteratedDeriv_one] using hg0 1 (by omega)
        have hf0 : f 0 = 0 := by
          rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hg00]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hdg0, hasDerivAt_iff_tendsto]
        nth_rw 1 [← nhdsLE_sup_nhdsGE 0]
        refine tendsto_sup.mpr
          ⟨hasDerivWithinAt_iff_tendsto.mp ?_, hasDerivWithinAt_iff_tendsto.mp ?_⟩
        · refine (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr (fun y hy ↦ ?_) hf0
          rcases eq_or_lt_of_le hy with rfl | hlt
          · exact hf0
          · rw [hf_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)]
        · have hg0_d : HasDerivWithinAt g 0 (Set.Ici 0) 0 := by
            have hd := (hg'.1 (0 : ℝ)).hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
            rwa [hdg0] at hd
          exact hg0_d.congr (fun y (hy : 0 ≤ y) ↦ by
            rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)])
            (by rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)])
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0.le h)]
        exact (hg'.1 x).hasDerivAt.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx0)
          fun y hy ↦ by rw [hf_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h)])
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl, hsucc]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun h_om ↦ absurd h_om (by simp),
      ih (deriv f) (deriv g) (fun x ↦ (hderiv x).deriv) hg'.2 fun m hm ↦ ?_⟩
    rw [← iteratedDeriv_succ']; exact hg0 (m + 1) (by omega)

private lemma iteratedDeriv_comp_one_sub {n : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ∀ m ≤ n, ∀ y : ℝ,
      iteratedDeriv m (fun t ↦ u (1 - t)) y = (-1 : ℝ) ^ m * iteratedDeriv m u (1 - y) := by
  intro m
  induction m generalizing n u with
  | zero => intro _ y; simp
  | succ m ih =>
    intro hm y
    have hsucc := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (m : ℕ∞ω)) (f := u)).mp
      (hu.of_le (by exact_mod_cast hm))
    have hderiv : deriv (fun t ↦ u (1 - t)) = fun t ↦ -(deriv u (1 - t)) := by
      ext t
      simpa [Function.comp_def] using
        (((hsucc.1 (1 - t)).hasDerivAt).comp t ((hasDerivAt_id' t).const_sub 1)).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_fun_neg, ih hsucc.2.2 le_rfl y,
      iteratedDeriv_succ']
    ring

private lemma iteratedDeriv_eq_of_eventuallyEq {m : ℕ} {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    iteratedDeriv m f x = iteratedDeriv m g x := by
  induction m generalizing x f g with
  | zero => simpa using h.eq_of_nhds
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih (h.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.deriv_eq hy)

private lemma contDiff_piecewise_Icc (n : ℕ) (f g : ℝ → ℝ)
    (hf_eq : ∀ x, f x = if x ∈ Set.Icc 0 1 then g x else 0) (hg : ContDiff ℝ n g)
    (hg0 : ∀ m ≤ n, iteratedDeriv m g 0 = 0) (hg1 : ∀ m ≤ n, iteratedDeriv m g 1 = 0) :
    ContDiff ℝ n f := by
  let h₁ : ℝ → ℝ := fun x ↦ if 0 ≤ x then g x else 0
  have hh₁ : ContDiff ℝ n h₁ := contDiff_ite_nonneg n h₁ g (fun _ ↦ rfl) hg hg0
  let r : ℝ → ℝ := fun y ↦ h₁ (1 - y)
  have hr : ContDiff ℝ n r := hh₁.comp (contDiff_const.sub contDiff_id)
  have hh₁_ev : h₁ =ᶠ[𝓝 (1 : ℝ)] g := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx; simp [h₁, hx.le]
  have hr0 : ∀ m ≤ n, iteratedDeriv m r 0 = 0 := fun m hm ↦ by
    rw [iteratedDeriv_comp_one_sub hh₁ m hm 0, sub_zero,
      iteratedDeriv_eq_of_eventuallyEq hh₁_ev, hg1 m hm, mul_zero]
  let h₂ : ℝ → ℝ := fun y ↦ if 0 ≤ y then r y else 0
  have hh₂ : ContDiff ℝ n h₂ := contDiff_ite_nonneg n h₂ r (fun _ ↦ rfl) hr hr0
  have hf_comp : f = fun x ↦ h₂ (1 - x) := by
    ext x; rw [hf_eq]; simp only [h₂, r, h₁, sub_sub_cancel, Set.mem_Icc, sub_nonneg]
    by_cases hx1 : x ≤ 1 <;> by_cases hx0 : 0 ≤ x <;> simp [hx0, hx1]
  rw [hf_comp]; exact hh₂.comp (contDiff_const.sub contDiff_id)

private lemma iteratedDeriv_pow_mul_eq_zero_of_lt {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {a : ℝ}
    (hua : u a = 0) :
    ∀ (m k : ℕ) (v : ℝ → ℝ), ContDiff ℝ ∞ v → m < k →
      iteratedDeriv m (fun x ↦ u x ^ k * v x) a = 0 := by
  intro m
  induction m with
  | zero => intro k v _ hk; simp only [iteratedDeriv_zero]; rw [hua, zero_pow hk.ne', zero_mul]
  | succ m ih =>
    intro k v hv hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iteratedDeriv_succ']
    let w : ℝ → ℝ := fun x ↦ (k' + 1 : ℝ) * deriv u x * v x + u x * deriv v x
    have hw : ContDiff ℝ ∞ w :=
      ((contDiff_const.mul (contDiff_infty_iff_deriv.mp hu).2).mul hv).add
        (hu.mul (contDiff_infty_iff_deriv.mp hv).2)
    have hderiv : deriv (fun x ↦ u x ^ (k' + 1) * v x) = fun x ↦ u x ^ k' * w x := by
      ext x
      have hu_d := ((hu.differentiable (by simp)) x).hasDerivAt
      have hv_d := ((hv.differentiable (by simp)) x).hasDerivAt
      convert ((hu_d.pow (k' + 1)).mul hv_d).deriv using 1
      simp only [w, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    rw [hderiv]; exact ih k' w hw (by omega)

/-- Regularity of $\varphi_d$: for $d \ge 1$, $\varphi_d$ is of class $C^{2d-1}$ on $\mathbb{R}$
(`main.tex` line 309). -/
theorem contDiff_cosPowTestFun {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ ((2 * d - 1 : ℕ) : ℕ∞ω) (cosPowTestFun d) := by
  let g : ℝ → ℝ := fun ℓ ↦ cosPowConst d * (1 - Real.cos (2 * Real.pi * ℓ)) ^ d
  let u : ℝ → ℝ := fun ℓ ↦ Real.sin (Real.pi * ℓ)
  let v : ℝ → ℝ := fun _ ↦ cosPowConst d * 2 ^ d
  have hg_eq : g = fun ℓ ↦ u ℓ ^ (2 * d) * v ℓ := by
    ext ℓ
    have hcos : 1 - Real.cos (2 * Real.pi * ℓ) = 2 * Real.sin (Real.pi * ℓ) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (Real.pi * ℓ)
      rw [show 2 * (Real.pi * ℓ) = 2 * Real.pi * ℓ by ring] at h; linarith
    simp only [g, u, v, hcos, mul_pow, pow_mul]; ring
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hg_inf : ContDiff ℝ ∞ g := by rw [hg_eq]; exact (hu.pow (2 * d)).mul contDiff_const
  exact contDiff_piecewise_Icc (2 * d - 1) (cosPowTestFun d) g (fun x ↦ cosPowTestFun_def d x)
    (hg_inf.of_le (by simp))
    (fun m hm ↦ by
      rw [hg_eq]
      exact iteratedDeriv_pow_mul_eq_zero_of_lt hu (by simp [u]) m (2 * d) v contDiff_const
        (by omega))
    (fun m hm ↦ by
      rw [hg_eq]
      exact iteratedDeriv_pow_mul_eq_zero_of_lt hu (by simp [u]) m (2 * d) v contDiff_const
        (by omega))

/-! #### Two-Step Integration-by-Parts Recurrence for $I_d(k)$ -/

private noncomputable def cosPowIntegral (d : ℕ) (k : ℝ) : ℂ :=
  ∫ ℓ in (0 : ℝ)..1, (((1 - Real.cos (2 * Real.pi * ℓ)) ^ d : ℝ) : ℂ) *
    Complex.exp (Complex.I * ℓ * k)

private lemma fourierWaveReal_cosPowTestFun_eq_cosPowIntegral (d : ℕ) (k : ℝ) :
    fourierWaveReal (cosPowTestFun d) k = (cosPowConst d : ℂ) * cosPowIntegral d k := by
  rw [fourierWaveReal_def, fourierWave_def, cosPowIntegral, ← intervalIntegral.integral_const_mul]
  have hsupp : Function.support
      (fun ℓ : ℝ ↦ Complex.exp (Complex.I * ℓ * k) • (cosPowTestFun d ℓ : ℂ)) ⊆ Set.Icc 0 1 :=
    fun ℓ hℓ ↦ support_cosPowTestFun_subset d fun h ↦ hℓ (by simp [h])
  rw [integral_eq_intervalIntegral_zero_one hsupp]
  refine intervalIntegral.integral_congr fun ℓ hℓ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hℓ
  rw [cosPowTestFun_def, ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]
  simp only [smul_eq_mul, Complex.ofReal_mul]; ring

private lemma hasDerivAt_one_sub_cos_two_pi_pow (d : ℕ) (ℓ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.cos (2 * Real.pi * x)) ^ (d + 1))
      (2 * Real.pi * (d + 1 : ℝ) * Real.sin (2 * Real.pi * ℓ) *
        (1 - Real.cos (2 * Real.pi * ℓ)) ^ d) ℓ := by
  have hc : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x))
      (2 * Real.pi * Real.sin (2 * Real.pi * ℓ)) ℓ := by
    convert (((hasDerivAt_id' ℓ).const_mul (2 * Real.pi)).cos).const_sub 1 using 1; ring
  convert hc.pow (d + 1) using 1; push_cast; ring

private lemma hasDerivAt_deriv_one_sub_cos_two_pi_pow (d : ℕ) (ℓ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ 2 * Real.pi * (d + 1 : ℝ) * Real.sin (2 * Real.pi * x) *
        (1 - Real.cos (2 * Real.pi * x)) ^ d)
      (4 * Real.pi ^ 2 * (d + 1 : ℝ) *
        ((2 * d + 1 : ℝ) * (1 - Real.cos (2 * Real.pi * ℓ)) ^ d -
          (d + 1 : ℝ) * (1 - Real.cos (2 * Real.pi * ℓ)) ^ (d + 1))) ℓ := by
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * ℓ)) ℓ := by
    convert ((hasDerivAt_id' ℓ).const_mul (2 * Real.pi)).sin using 1; ring
  cases d with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero, pow_one]
    exact (hsin.const_mul (2 * Real.pi)).congr_deriv (by ring)
  | succ n =>
    have hc : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x))
        (2 * Real.pi * Real.sin (2 * Real.pi * ℓ)) ℓ := by
      convert (((hasDerivAt_id' ℓ).const_mul (2 * Real.pi)).cos).const_sub 1 using 1; ring
    convert ((hsin.const_mul (2 * Real.pi * ((n + 1 : ℕ) + 1 : ℝ))).mul (hc.pow (n + 1))) using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    have hsin_sq : Real.sin (2 * Real.pi * ℓ) ^ 2 = 1 - Real.cos (2 * Real.pi * ℓ) ^ 2 :=
      Real.sin_sq (2 * Real.pi * ℓ)
    push_cast
    linear_combination -4 * Real.pi ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) *
      (1 - Real.cos (2 * Real.pi * ℓ)) ^ n * hsin_sq

private lemma cosPowIntegral_succ_recurrence (d : ℕ) (k : ℝ) :
    (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2 - (k : ℂ) ^ 2) * cosPowIntegral (d + 1) k =
      4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) * (2 * d + 1 : ℂ) * cosPowIntegral d k := by
  let c : ℝ → ℝ := fun x ↦ 1 - Real.cos (2 * Real.pi * x)
  let u : ℝ → ℂ := fun x ↦ ((c x ^ (d + 1) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun x ↦
    ((2 * Real.pi * (d + 1 : ℝ) * Real.sin (2 * Real.pi * x) * c x ^ d : ℝ) : ℂ)
  let u'' : ℝ → ℂ := fun x ↦ ((4 * Real.pi ^ 2 * (d + 1 : ℝ) *
    ((2 * d + 1 : ℝ) * c x ^ d - (d + 1 : ℝ) * c x ^ (d + 1)) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x * k)
  let v' : ℝ → ℂ := fun x ↦ (Complex.I * k) * Complex.exp (Complex.I * x * k)
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' x) x := fun x _ ↦ by
    simpa [u, u', c, Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_one_sub_cos_two_pi_pow d x)
  have hu' : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u' (u'' x) x := fun x _ ↦ by
    simpa [u', u'', c, Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_deriv_one_sub_cos_two_pi_pow d x)
  have hv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' x) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (k : ℂ)) (Complex.I * (k : ℂ)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).mul_const (k : ℂ)
    convert hmul.cexp using 1; simp only [v']; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 1)
    ((by fun_prop : Continuous v').intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu' hv
    ((by fun_prop : Continuous u'').intervalIntegrable 0 1)
    ((by fun_prop : Continuous v').intervalIntegrable 0 1)
  have hu0 : u 0 = 0 := by simp [u, c]
  have hu1 : u 1 = 0 := by simp [u, c]
  have hu'0 : u' 0 = 0 := by simp [u', c]
  have hu'1 : u' 1 = 0 := by simp [u', c]
  simp only [hu0, hu1, hu'0, hu'1, zero_mul, sub_zero, zero_sub] at hibp1 hibp2
  have hlhs1 : ∫ x in (0 : ℝ)..1, u x * v' x = (Complex.I * k) * cosPowIntegral (d + 1) k := by
    rw [cosPowIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp only [u, v', c]; ring
  have hlhs2 :
      ∫ x in (0 : ℝ)..1, u' x * v' x = (Complex.I * k) * ∫ x in (0 : ℝ)..1, u' x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp only [v']; ring
  rw [hlhs1] at hibp1
  have hibp1' : ∫ x in (0 : ℝ)..1, u' x * v x = -(Complex.I * k) * cosPowIntegral (d + 1) k := by
    rw [← neg_neg (∫ x in (0 : ℝ)..1, u' x * v x), ← hibp1]; ring
  have hrhs2 : ∫ x in (0 : ℝ)..1, u'' x * v x =
      4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) * (2 * d + 1 : ℂ) * cosPowIntegral d k -
        4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2 * cosPowIntegral (d + 1) k := by
    have hsplit : (fun x : ℝ ↦ u'' x * v x) = fun x : ℝ ↦
        (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) * (2 * d + 1 : ℂ)) * (((c x ^ d : ℝ) : ℂ) * v x) -
          (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2) * (((c x ^ (d + 1) : ℝ) : ℂ) * v x) := by
      ext x; simp only [u'', Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    rw [hsplit, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hlhs2, hibp1', hrhs2] at hibp2
  have hI2 : Complex.I * (k : ℂ) * (-(Complex.I * (k : ℂ)) * cosPowIntegral (d + 1) k) =
      (k : ℂ) ^ 2 * cosPowIntegral (d + 1) k := by
    calc Complex.I * (k : ℂ) * (-(Complex.I * (k : ℂ)) * cosPowIntegral (d + 1) k)
        = -(Complex.I ^ 2) * ((k : ℂ) ^ 2 * cosPowIntegral (d + 1) k) := by ring
      _ = (k : ℂ) ^ 2 * cosPowIntegral (d + 1) k := by rw [Complex.I_sq]; ring
  rw [hI2] at hibp2; linear_combination -hibp2

private lemma cosPowIntegral_zero_freq (d : ℕ) :
    cosPowIntegral d 0 = ((2 * d).factorial : ℂ) / (2 ^ d * (d.factorial : ℂ) ^ 2) := by
  induction d with
  | zero => simp [cosPowIntegral]
  | succ d ih =>
    have hrec := cosPowIntegral_succ_recurrence d 0
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hrec
    have hd1 : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have hfd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have hpi : (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hd1
    have hstep : cosPowIntegral (d + 1) 0 =
        ((2 * d + 1 : ℂ) * cosPowIntegral d 0) / (d + 1 : ℂ) :=
      eq_div_of_mul_eq hd1 (mul_left_cancel₀ hpi (by linear_combination hrec))
    have hfac : ((2 * (d + 1)).factorial : ℂ) =
        (2 * (d + 1) : ℂ) * (2 * d + 1 : ℂ) * ((2 * d).factorial : ℂ) := by
      exact_mod_cast (by
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring : (2 * (d + 1)).factorial = (2 * d + 2) * (2 * d + 1) * (2 * d).factorial)
    have hfac_d : ((d + 1).factorial : ℂ) = (d + 1 : ℂ) * (d.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ d
    rw [hstep, ih, hfac, hfac_d]; field_simp [hd1, hfd]; ring

/-- At zero frequency, `fourierWaveReal (cosPowTestFun d) 0 = 1` (`main.tex` line 825). -/
@[simp] theorem fourierWaveReal_cosPowTestFun_zero (d : ℕ) :
    fourierWaveReal (cosPowTestFun d) 0 = 1 := by
  rw [fourierWaveReal_cosPowTestFun_eq_cosPowIntegral, cosPowIntegral_zero_freq, cosPowConst_def]
  have h2d : ((2 * d).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * d)
  have hfd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  push_cast; field_simp [h2d, hfd]

/-- Every $\varphi_d$ has total integral $1$ on $\mathbb{R}$ (`main.tex` line 308). -/
theorem integral_cosPowTestFun_eq_one (d : ℕ) : ∫ ℓ : ℝ, cosPowTestFun d ℓ = 1 := by
  have h := fourierWaveReal_cosPowTestFun_zero d
  rw [fourierWaveReal_zero, ← Complex.ofReal_one, Complex.ofReal_inj] at h; exact h

private lemma prod_Icc_neg_succ_real (d : ℕ) (f : ℤ → ℝ) :
    ∏ j ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ), f j =
      f (-((d + 1 : ℕ) : ℤ)) * f ((d + 1 : ℕ) : ℤ) *
        ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f j := by
  have hleft : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
      insert (-((d + 1 : ℕ) : ℤ)) (Finset.Icc (-(d : ℤ)) ((d + 1 : ℕ) : ℤ)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hright : Finset.Icc (-(d : ℤ)) ((d + 1 : ℕ) : ℤ) =
      insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (-(d : ℤ)) (d : ℤ)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hleft, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    hright, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma cosPowIntegral_zero_k {k : ℝ} (hk : k ≠ 0) :
    cosPowIntegral 0 k = ((Real.pi * (k / (2 * Real.pi)))⁻¹ : ℂ) *
      Complex.exp (Complex.I * k / 2) * (Real.sin (k / 2) : ℂ) := by
  have hIc : (Complex.I * (k : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hexp : ∫ ℓ in (0 : ℝ)..1, Complex.exp (Complex.I * (ℓ : ℂ) * (k : ℂ)) =
      (Complex.exp (Complex.I * (k : ℂ)) - 1) / (Complex.I * (k : ℂ)) := by
    have heq : (fun ℓ : ℝ ↦ Complex.exp (Complex.I * (ℓ : ℂ) * (k : ℂ))) =
        fun ℓ : ℝ ↦ Complex.exp ((Complex.I * (k : ℂ)) * (ℓ : ℂ)) := by ext ℓ; ring_nf
    rw [heq, integral_exp_mul_complex hIc, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
      mul_zero, Complex.exp_zero]
  have hnum : Complex.exp (Complex.I * (k : ℂ)) - 1 =
      Complex.exp (Complex.I * (k : ℂ) / 2) * (2 * Complex.I * (Real.sin (k / 2) : ℂ)) := by
    rw [two_mul_I_mul_sin_eq (k / 2), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha1 : Complex.I * (k : ℂ) / 2 + Complex.I * ((k / 2 : ℝ) : ℂ) =
        Complex.I * (k : ℂ) := by push_cast; ring
    have ha2 : Complex.I * (k : ℂ) / 2 + -(Complex.I * ((k / 2 : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    rw [ha1, ha2, Complex.exp_zero]
  rw [cosPowIntegral]
  simp only [pow_zero, Complex.ofReal_one, one_mul, hexp, hnum]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  push_cast; field_simp [hpi, hk_c, Complex.I_ne_zero]

private lemma cosPowIntegral_eq (d : ℕ) {k : ℝ}
    (hk : ∀ j : ℤ, -(d : ℤ) ≤ j → j ≤ d → k / (2 * Real.pi) + j ≠ 0) :
    cosPowIntegral d k =
      ((((-1 : ℝ) ^ d * ((2 * d).factorial : ℝ)) /
        (2 ^ d * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + j)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * k / 2) * (Real.sin (k / 2) : ℂ) := by
  induction d with
  | zero =>
    have hk0 : k / (2 * Real.pi) ≠ 0 := by simpa using hk 0 le_rfl le_rfl
    rw [cosPowIntegral_zero_k (fun h ↦ hk0 (by simp [h]))]
    simp only [pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.prod_singleton, Int.cast_zero, add_zero,
      one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  | succ d ih =>
    have hk_d : ∀ j : ℤ, -(d : ℤ) ≤ j → j ≤ d → k / (2 * Real.pi) + j ≠ 0 :=
      fun j hj1 hj2 ↦ hk j (by omega) (by omega)
    have hsub : k / (2 * Real.pi) - ((d : ℝ) + 1) ≠ 0 := by
      simpa [sub_eq_add_neg] using hk (-(d + 1 : ℤ)) le_rfl (by omega)
    have hadd : k / (2 * Real.pi) + ((d : ℝ) + 1) ≠ 0 := by
      simpa using hk (d + 1 : ℤ) (by omega) le_rfl
    have hden_ne : 4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2 - (k : ℂ) ^ 2 ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show 4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2 - (k : ℂ) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) *
        (((k : ℂ) / (2 * (Real.pi : ℂ)) - (d + 1 : ℂ)) *
          ((k : ℂ) / (2 * (Real.pi : ℂ)) + (d + 1 : ℂ))) by field_simp [hpi]; ring]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))
        (mul_ne_zero (by exact_mod_cast hsub) (by exact_mod_cast hadd))
    have hstep : cosPowIntegral (d + 1) k =
        (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) * (2 * d + 1 : ℂ) * cosPowIntegral d k) /
          (4 * (Real.pi : ℂ) ^ 2 * (d + 1 : ℂ) ^ 2 - (k : ℂ) ^ 2) :=
      eq_div_of_mul_eq hden_ne (by rw [mul_comm, cosPowIntegral_succ_recurrence d k])
    have hprod_split :
        ∏ j ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ), (k / (2 * Real.pi) + (j : ℝ)) =
          (k / (2 * Real.pi) - ((d : ℝ) + 1)) * (k / (2 * Real.pi) + ((d : ℝ) + 1)) *
            ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + (j : ℝ)) := by
      have hs := prod_Icc_neg_succ_real d (fun j : ℤ ↦ k / (2 * Real.pi) + (j : ℝ))
      push_cast at hs ⊢; simpa [sub_eq_add_neg] using hs
    have hprod_d_ne :
        (∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + (j : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hk_d j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hfac : ((2 * (d + 1)).factorial : ℝ) =
        2 * (d + 1 : ℝ) * (2 * d + 1 : ℝ) * ((2 * d).factorial : ℝ) := by
      exact_mod_cast (by
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring : (2 * (d + 1)).factorial = (2 * d + 2) * (2 * d + 1) * (2 * d).factorial)
    have hden_r : 4 * Real.pi ^ 2 * ((d : ℝ) + 1) ^ 2 - k ^ 2 ≠ 0 := fun h0 ↦
      hden_ne (by exact_mod_cast h0)
    have hcoeff_real :
        (4 * Real.pi ^ 2 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1)) /
          (4 * Real.pi ^ 2 * ((d : ℝ) + 1) ^ 2 - k ^ 2) *
          (((-1 : ℝ) ^ d * ((2 * d).factorial : ℝ)) /
            (2 ^ d * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + j))) =
        ((-1 : ℝ) ^ (d + 1) * ((2 * (d + 1)).factorial : ℝ)) /
          (2 ^ (d + 1) * Real.pi *
            ∏ j ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
              (k / (2 * Real.pi) + j)) := by
      have hden_eq : (k / (2 * Real.pi) - ((d : ℝ) + 1)) * (k / (2 * Real.pi) + ((d : ℝ) + 1)) =
          -(4 * Real.pi ^ 2 * ((d : ℝ) + 1) ^ 2 - k ^ 2) / (4 * Real.pi ^ 2) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [hprod_split, hfac, hden_eq]
      generalize hP_eq : ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + (j : ℝ)) = P
        at hprod_d_ne ⊢
      field_simp [hden_r, Real.pi_ne_zero, hprod_d_ne]; ring
    have hcoeff_c := congrArg (fun x : ℝ ↦ (x : ℂ)) hcoeff_real
    rw [Complex.ofReal_mul] at hcoeff_c
    have hpre :
        ((4 * Real.pi ^ 2 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) /
          (4 * Real.pi ^ 2 * ((d : ℝ) + 1) ^ 2 - k ^ 2) : ℝ) : ℂ) =
        (4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) * (2 * (d : ℂ) + 1)) /
          (4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) ^ 2 - (k : ℂ) ^ 2) := by push_cast; rfl
    rw [hpre] at hcoeff_c
    rw [hstep, ih hk_d]
    have hmul_assoc :
        4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) * (2 * (d : ℂ) + 1) *
          (((↑((-1 : ℝ) ^ d * ↑(2 * d).factorial /
            (2 ^ d * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + ↑j))) :
              ℂ) * Complex.exp (Complex.I * ↑k / 2) * ↑(Real.sin (k / 2)))) /
          (4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) ^ 2 - ↑k ^ 2) =
        ((4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) * (2 * (d : ℂ) + 1)) /
          (4 * (Real.pi : ℂ) ^ 2 * ((d : ℂ) + 1) ^ 2 - ↑k ^ 2) *
          (↑((-1 : ℝ) ^ d * ↑(2 * d).factorial /
            (2 ^ d * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + ↑j))) :
              ℂ)) * Complex.exp (Complex.I * ↑k / 2) * ↑(Real.sin (k / 2)) := by
      ring
    rw [hmul_assoc, hcoeff_c]

/-- Explicit Fourier transform of $\varphi_d$ (`main.tex` lines 315, 829):
$\hat{\varphi}_d(k) = \frac{(-1)^d (d!)^2}{\pi \prod_{j=-d}^d (k/(2\pi) + j)} e^{ik/2}\sin(k/2)$
whenever $k/(2\pi) + j \ne 0$ for all $j \in \{-d, \dots, d\}$. -/
theorem fourierWaveReal_cosPowTestFun (d : ℕ) {k : ℝ}
    (hk : ∀ j : ℤ, -(d : ℤ) ≤ j → j ≤ d → k / (2 * Real.pi) + j ≠ 0) :
    fourierWaveReal (cosPowTestFun d) k =
      ((((-1 : ℝ) ^ d * (d.factorial : ℝ) ^ 2) /
        (Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + j)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * k / 2) * (Real.sin (k / 2) : ℂ) := by
  rw [fourierWaveReal_cosPowTestFun_eq_cosPowIntegral, cosPowIntegral_eq d hk, cosPowConst_def]
  have h2d : ((2 * d).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * d)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod_c :
      ((∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + (j : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hk j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  push_cast; field_simp [h2d, hpi, hprod_c]

/-- Explicit Fourier transform of $\varphi = \varphi_1$ (`main.tex` Eq. `eq:FT_cos`):
$\hat{\varphi}(k) = -\frac{8\pi^2}{k(k - 2\pi)(k + 2\pi)} e^{ik/2} \sin(k/2)$ for
$k \notin \{0, \pm 2\pi\}$. -/
theorem fourierWaveReal_cosTestFun {k : ℝ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 2 * Real.pi) (hk2 : k ≠ -(2 * Real.pi)) :
    fourierWaveReal cosTestFun k =
      ((-(8 * Real.pi ^ 2) / (k * (k - 2 * Real.pi) * (k + 2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * k / 2) * (Real.sin (k / 2) : ℂ) := by
  have hk : ∀ j : ℤ, -(1 : ℤ) ≤ j → j ≤ 1 → k / (2 * Real.pi) + j ≠ 0 := by
    intro j hj1 hj2 h
    rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with rfl | rfl | rfl
    · exact hk1 ((div_eq_one_iff_eq Real.two_pi_pos.ne').mp (by push_cast at h; linarith))
    · simp only [Int.cast_zero, add_zero, div_eq_zero_iff] at h
      exact hk0 (h.resolve_right Real.two_pi_pos.ne')
    · have hmul := congrArg (· * (2 * Real.pi))
        (by push_cast at h; linarith : k / (2 * Real.pi) = -1)
      field_simp [Real.two_pi_pos.ne'] at hmul; exact hk2 (by linarith)
  rw [cosTestFun_def, fourierWaveReal_cosPowTestFun 1 hk]
  have hprod : ∏ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), (k / (2 * Real.pi) + (j : ℝ)) =
      (k * (k - 2 * Real.pi) * (k + 2 * Real.pi)) / (8 * Real.pi ^ 3) := by
    have hset : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hprod]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk0c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hk1c : (k : ℂ) - 2 * (Real.pi : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk1)
  have hk2c : (k : ℂ) + 2 * (Real.pi : ℂ) ≠ 0 := fun h ↦ hk2 (by
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h'; linarith)
  push_cast; field_simp [hpi, hk0c, hk1c, hk2c]; ring

/-- Real part of the Fourier transform of $\varphi_d$ (`main.tex` line 508):
$\mathrm{Re}\,\hat{\varphi}_d(k) =
\frac{(-1)^d (d!)^2 \sin(k)}{2\pi \prod_{j=-d}^d (k/(2\pi) + j)}$. -/
theorem re_fourierWaveReal_cosPowTestFun (d : ℕ) {k : ℝ}
    (hk : ∀ j : ℤ, -(d : ℤ) ≤ j → j ≤ d → k / (2 * Real.pi) + j ≠ 0) :
    (fourierWaveReal (cosPowTestFun d) k).re =
      ((-1 : ℝ) ^ d * (d.factorial : ℝ) ^ 2 * Real.sin k) /
        (2 * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + j)) := by
  rw [fourierWaveReal_cosPowTestFun d hk]
  set C : ℝ := ((-1 : ℝ) ^ d * (d.factorial : ℝ) ^ 2) /
    (Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) + j))
  have hexp : Complex.exp (Complex.I * (k : ℂ) / 2) =
      (Real.cos (k / 2) : ℂ) + (Real.sin (k / 2) : ℂ) * Complex.I := by
    rw [show Complex.I * (k : ℂ) / 2 = ((k / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((C : ℂ) * Complex.exp (Complex.I * (k : ℂ) / 2) * (Real.sin (k / 2) : ℂ)).re =
      C * Real.cos (k / 2) * Real.sin (k / 2) := by
    rw [hexp]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
  rw [hre, show Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (k / 2)]
  simp only [C]; ring

/-- Tail bound for the monotone majorant of $\varphi_d$ (`main.tex` line 512): for $k > 2\pi d$,
$F_{\varphi_d}(k) \le \frac{(d!)^2}{2\pi (k/(2\pi) - d)^{2d+1}}$. -/
theorem testMajorant_cosPowTestFun_le {d : ℕ} {k : ℝ} (hk : 2 * Real.pi * d < k) :
    testMajorant (cosPowTestFun d) k ≤
      (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) := by
  refine testMajorant_le_of_forall_ge fun y hy ↦ ?_
  have hy_gt : 2 * Real.pi * d < y := hk.trans_le hy
  have hk_base_pos : 0 < k / (2 * Real.pi) - d := by
    rw [sub_pos, lt_div_iff₀ Real.two_pi_pos]; linarith
  have hy_cond : ∀ j : ℤ, -(d : ℤ) ≤ j → j ≤ d → y / (2 * Real.pi) + j ≠ 0 := fun j hj1 _ ↦ by
    have hpos : 0 < y / (2 * Real.pi) - d := by
      rw [sub_pos, lt_div_iff₀ Real.two_pi_pos]; linarith
    have hj_r : -(d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    exact (hpos.trans_le (by linarith)).ne'
  rw [re_fourierWaveReal_cosPowTestFun d hy_cond]
  have hprod_lb : (k / (2 * Real.pi) - d) ^ (2 * d + 1) ≤
      ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (y / (2 * Real.pi) + j) := by
    have hcard : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card = 2 * d + 1 := by rw [Int.card_Icc]; omega
    have hpow : (k / (2 * Real.pi) - d) ^ (2 * d + 1) =
        ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (k / (2 * Real.pi) - d) := by
      rw [Finset.prod_const, hcard]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hk_base_pos.le) fun j hj ↦ ?_
    have h1 := div_le_div_of_nonneg_right hy Real.two_pi_pos.le
    have h2 : -(d : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    linarith
  have hden_pos :
      0 < 2 * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (y / (2 * Real.pi) + j) :=
    mul_pos Real.two_pi_pos ((pow_pos hk_base_pos _).trans_le hprod_lb)
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (sq_nonneg _)]
  calc (d.factorial : ℝ) ^ 2 * |Real.sin y| /
        (2 * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (y / (2 * Real.pi) + j))
      ≤ (d.factorial : ℝ) ^ 2 * 1 /
        (2 * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (y / (2 * Real.pi) + j)) := by
          gcongr; exact Real.abs_sin_le_one y
    _ = (d.factorial : ℝ) ^ 2 /
        (2 * Real.pi * ∏ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (y / (2 * Real.pi) + j)) := by
          rw [mul_one]
    _ ≤ (d.factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - d) ^ (2 * d + 1)) := by
          gcongr

/-- For every $d \ge 1$, $\varphi_d$ belongs to $\mathcal{T}$ with $T = 1$
(`main.tex` lines 309, 506–514). -/
theorem isAdmissibleTestFun_cosPowTestFun {d : ℕ} (hd : 1 ≤ d) :
    IsAdmissibleTestFun 1 (cosPowTestFun d) where
  continuous := (contDiff_cosPowTestFun hd).continuous
  nonneg := cosPowTestFun_nonneg d
  T_pos := one_pos
  support_subset := support_cosPowTestFun_subset d
  integral_eq_one := integral_cosPowTestFun_eq_one d
  integrableOn_testMajorant := by
    let c : ℝ := 2 * Real.pi * d + 1
    let C : ℝ := (d.factorial : ℝ) ^ 2 * (2 * Real.pi) ^ (2 * d)
    have hdom_u : IntegrableOn (fun u : ℝ ↦ C * u ^ (-(2 * d + 1 : ℝ))) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith) one_pos).const_mul C
    have hdom : IntegrableOn
        (fun k : ℝ ↦ C * (k - 2 * Real.pi * d) ^ (-(2 * d + 1 : ℝ))) (Set.Ioi c) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hind : (Set.Ioi c).indicator
          (fun k : ℝ ↦ C * (k - 2 * Real.pi * d) ^ (-(2 * d + 1 : ℝ))) = fun k ↦
          ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ C * u ^ (-(2 * d + 1 : ℝ))))
            (k - 2 * Real.pi * d) := by
        ext k; simp only [Set.indicator_apply, Set.mem_Ioi, c]
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
      rw [hind]
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr hdom_u).comp_sub_right
        (2 * Real.pi * d)
    refine integrableOn_testMajorant_of_bound (cosPowTestFun_nonneg d)
      (integral_cosPowTestFun_eq_one d) (by positivity : 0 < c) hdom fun k hk ↦ ?_
    have hc_gt : 2 * Real.pi * d < c := by simp [c]
    have hk_gt : 2 * Real.pi * d < k := hc_gt.trans hk
    have hdiff_pos : 0 < k - 2 * Real.pi * d := sub_pos.mpr hk_gt
    refine (testMajorant_cosPowTestFun_le hk_gt).trans_eq ?_
    rw [show k / (2 * Real.pi) - d = (k - 2 * Real.pi * d) / (2 * Real.pi) by
      field_simp [Real.two_pi_pos.ne'], div_pow, Real.rpow_neg hdiff_pos.le,
      show 2 * (d : ℝ) + 1 = ((2 * d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp only [C]; field_simp [Real.pi_ne_zero, hdiff_pos.ne']; ring

/-- The order-$1$ cosine test function $\varphi$ belongs to $\mathcal{T}$ with $T = 1$. -/
theorem isAdmissibleTestFun_cosTestFun : IsAdmissibleTestFun 1 cosTestFun := by
  rw [cosTestFun_def]; exact isAdmissibleTestFun_cosPowTestFun le_rfl

end CosinePowerTestFun

end Papers.arxiv_2002_02911
