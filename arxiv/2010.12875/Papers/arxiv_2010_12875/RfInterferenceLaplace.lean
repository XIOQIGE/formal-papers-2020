module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2010_12875.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Interference Laplace Functional and Shell Integral for CH-UAV RF Links

Formalizes the Nakagami-$m$ conditional coverage probability, Laplace-transform moment
derivatives, Nakagami-$m$ moment-generating function, Pfaff hypergeometric radial primitive,
three-piece spherical-shell integral $I_3$, and Poisson point process interference Laplace
functional from Section IV-B (Lemmas 4–5, Eqs. (28)–(34)) and Appendix III of
`arXiv:2010.12875v2` under standard Lean axioms.

## Main declarations

* `rfInterfDom_condCovProb`, `laplace_iteratedDeriv_moment`,
  `rfInterfDom_covProb_eq_sum_iteratedDeriv`: conditional RF coverage probability under
  Nakagami-$m$ fading and Laplace-transform derivative moments (Lemma 4, Eqs. (29)–(32)).
* `nakagamiGain_laplace`, `rfInterfF_hasDerivAt`, `rfInterfF_eq_integral`,
  `rfInterfI3_eq_shell_integral`, `rfInterfLaplace_eq_exp`: Nakagami-$m$ moment-generating
  function, Pfaff hypergeometric primitive, three-piece radial shell integral $I_3$, and Poisson
  point process interference Laplace functional (Lemma 5, Eqs. (33)–(34), Appendix III,
  Eqs. (59)–(63)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`):
  - Section IV-B (`\label{cprf}`, `\label{cprf1}`, `\label{lemmaesi}`, Eqs. (28)–(34)):
    `rfInterfDom_condCovProb`, `laplace_iteratedDeriv_moment`,
    `rfInterfDom_covProb_eq_sum_iteratedDeriv`, `rfInterfI3_eq_shell_integral`,
    `rfInterfLaplace_eq_exp`.
  - Appendix III (`\label{pdfdji1}`, `\label{esii6}`, `\label{mgfg}`, `\label{I333}`,
    `\label{I6ana}`, Eqs. (59)–(63)):
    `nakagamiGain_laplace`, `rfInterfF_hasDerivAt`, `rfInterfF_eq_integral`,
    `rfInterfI3_eq_shell_integral`, `rfInterfLaplace_eq_exp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Nat NNReal Real Topology

namespace Papers.arxiv_2010_12875

private lemma nakagamiGainPDF_eq (m : ℕ) (Ω : ℝ) :
    nakagamiGainPDF m Ω = fun x ↦
      if 0 < m ∧ 0 < Ω ∧ 0 < x then
        ((m : ℝ) / Ω) ^ m * (x ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          Real.exp (-((m : ℝ) / Ω) * x)
      else 0 := funext (nakagamiGainPDF_def m Ω)

private lemma rfInterfF_eq (m : ℕ) (Ω s α_r a b c : ℝ) :
    rfInterfF m Ω s α_r a b c =
      (2 / (((m : ℝ) + a) * α_r)) *
        (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * b ^ (α_r / 2)) * b ^ (((m : ℝ) + a) * α_r / 2) -
         Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * c ^ (α_r / 2)) * c ^ (((m : ℝ) + a) * α_r / 2)) :=
  rfInterfF_def m Ω s α_r a b c

private lemma rfInterfI3_eq (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
    rfInterfI3 m Ω s α_r D_min D_max d_kj =
      let dMin := (D_min - d_kj) ^ 2
      let dG1 := (D_min + d_kj) ^ 2
      let dG2 := (D_max - d_kj) ^ 2
      let dMax := (D_max + d_kj) ^ 2
      let V1 := rfShellVolume D_min D_max
      ((m : ℝ) / (Ω * s)) ^ m * (Real.pi / (2 * d_kj * V1)) *
        (rfInterfF m Ω s α_r (4 / α_r) dG1 dMin +
         2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG1 dMin +
         (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dG1 dMin +
         4 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG2 dG1 -
         rfInterfF m Ω s α_r (4 / α_r) dMax dG2 +
         2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dMax dG2 +
         (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dMax dG2) :=
  rfInterfI3_def m Ω s α_r D_min D_max d_kj

private lemma rfInterfExponent_eq (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
    rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj =
      lam_CH * rfShellVolume D_min D_max * (rfInterfI3 m Ω s α_r D_min D_max d_kj - 1) :=
  rfInterfExponent_def lam_CH m Ω s α_r D_min D_max d_kj

/-! ### 1. Interference-Dominated RF Coverage and Laplace Moments (Lemma 4) -/

/-- Conditional RF coverage probability $\Pr\{g_{kj} \ge \gamma_{\rm th} I d_{kj}^{\alpha_r} \mid
I, d_{kj}\} = 1 - F_g(\gamma_{\rm th} I d_{kj}^{\alpha_r})$ under Nakagami-$m$ fading for
$\gamma_{\rm th} \ge 0$, $d_{kj} > 0$, and $I \ge 0$ (Section IV-B, Lemma 4 proof, Eq. (30)). -/
theorem rfInterfDom_condCovProb (m : ℕ) {Ω γ_th α_r d_kj I : ℝ}
    (hγ : 0 ≤ γ_th) (hd : 0 < d_kj) (hI : 0 ≤ I) :
    1 - nakagamiGainCDF m Ω (γ_th * I * d_kj ^ α_r) =
      ∑ i ∈ Finset.range m,
        ((m : ℝ) / Ω) ^ (m - i - 1) *
          ((γ_th * I * d_kj ^ α_r) ^ (m - i - 1) / ((m - i - 1).factorial : ℝ)) *
          Real.exp (-((m : ℝ) * γ_th * I * d_kj ^ α_r / Ω)) := by
  have hx : 0 ≤ γ_th * I * d_kj ^ α_r :=
    mul_nonneg (mul_nonneg hγ hI) (Real.rpow_nonneg hd.le α_r)
  rw [nakagamiGainCDF_of_nonneg m Ω hx, sub_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; congr 2; ring

/-- Differential property of the Laplace transform
$\mathcal{L}(s) = \int_0^\infty e^{-st} f(t)\,dt$:
for $s > 0$ and $k \in \mathbb{N}$, $(-1)^k \mathcal{L}^{(k)}(s) = \int_0^\infty t^k e^{-st}
f(t)\,dt$ (Section IV-B, Lemma 4 proof, Eq. (32)). -/
theorem laplace_iteratedDeriv_moment {f : ℝ → ℝ}
    (hf : ∀ (k : ℕ) {r : ℝ}, 0 < r →
      IntegrableOn (fun t ↦ t ^ k * Real.exp (-r * t) * f t) (Ioi 0))
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t) s =
      ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-s * t) * f t := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hnhd : iteratedDeriv k (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t) =ᶠ[𝓝 s]
        fun u ↦ (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-u * t) * f t := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [← ih hu, ← mul_assoc, hsign, one_mul]
    have hs2 : 0 < s / 2 := half_pos hs
    have hdiff : HasDerivAt (fun u ↦ ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-u * t) * f t)
        (∫ t in Ioi (0 : ℝ), -t ^ (k + 1) * Real.exp (-s * t) * f t) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u t ↦ t ^ k * Real.exp (-u * t) * f t)
        (F' := fun u t ↦ -t ^ (k + 1) * Real.exp (-u * t) * f t)
        (Metric.ball_mem_nhds s hs2)
        ?_ (hf k hs) ?_ ?_ (hf (k + 1) hs2).norm ?_).2
      · filter_upwards [Metric.ball_mem_nhds s hs2] with u hu
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        exact (hf k (by linarith)).aestronglyMeasurable
      · exact ((hf (k + 1) hs).const_mul (-1)).aestronglyMeasurable.congr
          (ae_of_all _ fun t ↦ by ring)
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht u hu ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (pow_pos ht _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hus : -u ≤ -(s / 2) := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hus ht.le))
            (pow_nonneg ht.le _)) (abs_nonneg _)
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ u _ ↦ ?_
        convert (((hasDerivAt_neg u).mul_const t).exp.const_mul (t ^ k)).mul_const (f t) using 1
        rw [pow_succ]; ring
    rw [iteratedDeriv_succ, hnhd.deriv_eq, (hdiff.const_mul ((-1 : ℝ) ^ k)).deriv]
    have hneg : (∫ t in Ioi (0 : ℝ), -t ^ (k + 1) * Real.exp (-s * t) * f t) =
        -(∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-s * t) * f t) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hsq : (-1 : ℝ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    rw [hneg, pow_succ]
    calc
      (-1 : ℝ) ^ k * (-1 : ℝ) * ((-1 : ℝ) ^ k *
          -(∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-s * t) * f t))
          = (-1 : ℝ) ^ (k * 2) * ∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-s * t) * f t := by
            ring
      _ = ∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-s * t) * f t := by rw [hsq, one_mul]

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
    (∫ x in S, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in S, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (f := g a) (g := fun x ↦ ∑ i ∈ s, g i x)
      (hg a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Expectation expression for the interference-dominated RF coverage probability in terms of the
Laplace transform derivatives of $I$ (Section IV-B, Lemma 4, Eq. (29)). -/
theorem rfInterfDom_covProb_eq_sum_iteratedDeriv (m : ℕ) {Ω γ_th α_r D : ℝ}
    (hΩ : 0 < Ω) (hγ : 0 < γ_th) {f_I : ℝ → ℝ}
    (hf : ∀ (k : ℕ) {r : ℝ}, 0 < r →
      IntegrableOn (fun t ↦ t ^ k * Real.exp (-r * t) * f_I t) (Ioi 0))
    (hf_prod : ∀ k : ℕ, IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 ^ (α_r * (k : ℝ)) * p.2 ^ k *
        Real.exp (-((m : ℝ) * γ_th * p.1 ^ α_r / Ω) * p.2) *
        f_I p.2 * ballRadiusPDF D p.1) (Ioo 0 D ×ˢ Ioi 0)) :
    (∫ x in Ioo (0 : ℝ) D,
      (∫ t in Ioi (0 : ℝ), (1 - nakagamiGainCDF m Ω (γ_th * t * x ^ α_r)) * f_I t) *
        ballRadiusPDF D x) =
      ∑ i ∈ Finset.range m,
        (-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) * (1 / ((m - i - 1).factorial : ℝ)) *
          ∫ x in Ioo (0 : ℝ) D,
            x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
              iteratedDeriv (m - i - 1)
                (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f_I t)
                ((m : ℝ) * γ_th * x ^ α_r / Ω) * ballRadiusPDF D x := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Finset.range_zero, Finset.sum_empty]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have h0 : (∫ t in Ioi (0 : ℝ), (1 - nakagamiGainCDF 0 Ω (γ_th * t * x ^ α_r)) * f_I t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [nakagamiGainCDF_of_nonneg 0 Ω (mul_nonneg (mul_nonneg hγ.le ht.le)
        (Real.rpow_nonneg hx.1.le α_r))]; simp
    rw [h0, zero_mul]
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let L : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f_I t
  have hinner : ∀ x ∈ Ioo (0 : ℝ) D,
      (∫ t in Ioi (0 : ℝ), (1 - nakagamiGainCDF m Ω (γ_th * t * x ^ α_r)) * f_I t) *
        ballRadiusPDF D x =
      ∑ i ∈ Finset.range m,
        ((m : ℝ) / Ω) ^ (m - i - 1) * (γ_th ^ (m - i - 1) / ((m - i - 1).factorial : ℝ)) *
          (x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ (m - i - 1) *
              iteratedDeriv (m - i - 1) L ((m : ℝ) * γ_th * x ^ α_r / Ω)) *
            ballRadiusPDF D x) := by
    intro x hx; have hx0 : 0 < x := hx.1
    have hsx : 0 < (m : ℝ) * γ_th * x ^ α_r / Ω := by positivity
    have heq : EqOn (fun t ↦ (1 - nakagamiGainCDF m Ω (γ_th * t * x ^ α_r)) * f_I t)
        (fun t ↦ ∑ i ∈ Finset.range m,
          (((m : ℝ) / Ω) ^ (m - i - 1) * (γ_th ^ (m - i - 1) / ((m - i - 1).factorial : ℝ)) *
            x ^ (α_r * ((m - i - 1 : ℕ) : ℝ))) *
            (t ^ (m - i - 1) * Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * t) * f_I t))
        (Ioi 0) := by
      intro t ht; dsimp only
      rw [rfInterfDom_condCovProb m hγ.le hx0 ht.le, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ α_r), ← Real.rpow_mul hx0.le]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_finset_sum _ fun i _ ↦ (hf (m - i - 1) hsx).const_mul _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, ← laplace_iteratedDeriv_moment hf hsx (m - i - 1)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_finset_sum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (m - i - 1) * ((m : ℝ) / Ω) ^ (m - i - 1) * γ_th ^ (m - i - 1) =
        (-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [← hpow]; ring
  · have hprod_r : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
        p.2 ^ (m - i - 1) * Real.exp (-((m : ℝ) * γ_th * p.1 ^ α_r / Ω) * p.2) *
        f_I p.2 * ballRadiusPDF D p.1)
        ((volume.restrict (Ioo 0 D)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf_prod (m - i - 1)
    have hleft : IntegrableOn
        (fun x ↦ (((m : ℝ) / Ω) ^ (m - i - 1) *
          (γ_th ^ (m - i - 1) / ((m - i - 1).factorial : ℝ))) *
          ∫ y in Ioi (0 : ℝ), x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
            y ^ (m - i - 1) * Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * y) *
            f_I y * ballRadiusPDF D x) (Ioo 0 D) :=
      hprod_r.integral_prod_left.const_mul _
    refine hleft.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hsx : 0 < (m : ℝ) * γ_th * x ^ α_r / Ω := by have hx0 := hx.1; positivity
    dsimp only
    rw [laplace_iteratedDeriv_moment hf hsx (m - i - 1)]
    have h1 : (x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
        ∫ t in Ioi (0 : ℝ), t ^ (m - i - 1) *
          Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * t) * f_I t) * ballRadiusPDF D x =
        ∫ t in Ioi (0 : ℝ), x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
          (t ^ (m - i - 1) * Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * t) * f_I t) *
          ballRadiusPDF D x := by
      rw [← integral_const_mul, ← integral_mul_const]
    rw [h1]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-! ### 2. Interference Laplace Functional and Shell Integral (Lemma 5 & Appendix III) -/

/-- Moment-generating function of the Nakagami-$m$ channel power gain at $-s x^{-\alpha_r / 2}$
for $m \ge 1$ and $\Omega, s, x > 0$ (Appendix III, Eq. (61)). -/
theorem nakagamiGain_laplace {m : ℕ} (hm : 1 ≤ m) {Ω s x : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hx : 0 < x) (α_r : ℝ) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-s * y * x ^ (-α_r / 2)) * nakagamiGainPDF m Ω y) =
      (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let r : ℝ := (m : ℝ) / Ω + s * x ^ (-α_r / 2)
  have hr : 0 < r := by positivity
  have heq : EqOn (fun y ↦ Real.exp (-s * y * x ^ (-α_r / 2)) * nakagamiGainPDF m Ω y)
      (fun y ↦ (((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ)) *
        (y ^ ((m : ℝ) - 1) * Real.exp (-(r * y)))) (Ioi 0) := by
    intro y hy; dsimp only
    rw [nakagamiGainPDF_of_pos hm hΩ hy, ← Real.rpow_natCast y (m - 1), Nat.cast_sub hm,
      Nat.cast_one]
    have hexp : Real.exp (-s * y * x ^ (-α_r / 2)) * Real.exp (-((m : ℝ) / Ω) * y) =
        Real.exp (-(r * y)) := by rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
    calc
      Real.exp (-s * y * x ^ (-α_r / 2)) *
          (((m : ℝ) / Ω) ^ m * (y ^ ((m : ℝ) - 1) / ((m - 1).factorial : ℝ)) *
            Real.exp (-((m : ℝ) / Ω) * y))
          = (((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ)) * y ^ ((m : ℝ) - 1) *
              (Real.exp (-s * y * x ^ (-α_r / 2)) * Real.exp (-((m : ℝ) / Ω) * y)) := by ring
      _ = (((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ)) *
            (y ^ ((m : ℝ) - 1) * Real.exp (-(r * y))) := by rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hmR hr]
  have hm1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hm1, Real.Gamma_nat_eq_factorial, ← hm1, Real.rpow_natCast]
  have hfac : (((m - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hxa : x ^ (α_r / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hxneg : x ^ (-α_r / 2) = (x ^ (α_r / 2))⁻¹ := by
    rw [show -α_r / 2 = -(α_r / 2) by ring, Real.rpow_neg hx.le]
  have hinner : ((m : ℝ) / Ω) * (1 / r) =
      ((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) := by
    dsimp only [r]; rw [hxneg]
    have hrne : (m : ℝ) / Ω + s * (x ^ (α_r / 2))⁻¹ ≠ 0 := by positivity
    have hden : (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 := by positivity
    field_simp [hΩ.ne', hs.ne', hxa, hrne, hden]
  rw [← hinner, mul_pow]; field_simp [hfac]

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma ascPochhammer_succ_eval_eq_mul (r : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval r = r * (ascPochhammer ℝ n).eval (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]; ring

private lemma pfaff_contiguous_neg (u : ℝ) {v z : ℝ} (hv : 0 < v) (hz : z < 0) :
    u / (v + 1) * z * Real.ordinaryHypergeometricPfaff (u + 1) (v + 1) (v + 2) z +
      Real.ordinaryHypergeometricPfaff u v (v + 1) z = (1 - z) ^ (-u) := by
  have h1z : 0 < 1 - z := by linarith
  have hz1 : z - 1 < 0 := by linarith
  let y : ℝ := z / (z - 1)
  have hy0 : 0 < y := div_pos_of_neg_of_neg hz hz1
  have hy1 : y < 1 := (div_lt_one_of_neg hz1).mpr (by linarith)
  have hp1 : Real.ordinaryHypergeometricPfaff u v (v + 1) z =
      (1 - z) ^ (-u) * ordinaryHypergeometric u 1 (v + 1) y := by
    rw [Real.ordinaryHypergeometricPfaff_def]; congr 2; ring
  have hp2 : Real.ordinaryHypergeometricPfaff (u + 1) (v + 1) (v + 2) z =
      (1 - z) ^ (-u) * ((1 - z)⁻¹ * ordinaryHypergeometric (u + 1) 1 (v + 2) y) := by
    rw [Real.ordinaryHypergeometricPfaff_def,
      show -(u + 1) = -u + (-1 : ℝ) by ring, Real.rpow_add h1z, Real.rpow_neg_one,
      show (v + 2) - (v + 1) = 1 by ring]; ring
  have hzy : z * (1 - z)⁻¹ = -y := by
    dsimp only [y]
    rw [div_eq_mul_inv, show 1 - z = -(z - 1) by ring, inv_neg]; ring
  let a : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval u / (ascPochhammer ℝ n).eval (v + 1) * y ^ n
  have hpoch_ne : ∀ n : ℕ, (ascPochhammer ℝ n).eval (v + 1) ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (by positivity)
  have hsum1 : ordinaryHypergeometric u 1 (v + 1) y = ∑' n : ℕ, a n := by
    rw [ordinaryHypergeometric_eq_tsum]; refine tsum_congr fun n ↦ ?_
    simp only [smul_eq_mul, ascPochhammer_eval_one, a]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hpoch_ne n]
  have hsum2 : u / (v + 1) * y * ordinaryHypergeometric (u + 1) 1 (v + 2) y =
      ∑' n : ℕ, a (n + 1) := by
    rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hpoch2 : (ascPochhammer ℝ n).eval (v + 2) ≠ 0 := by
      have h1 := hpoch_ne (n + 1)
      rw [ascPochhammer_succ_eval_eq_mul, show v + 1 + 1 = v + 2 by ring] at h1
      exact right_ne_zero_of_mul h1
    simp only [smul_eq_mul, ascPochhammer_eval_one, a, ascPochhammer_succ_eval_eq_mul,
      show v + 1 + 1 = v + 2 by ring, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hpoch2,
      (by positivity : v + 1 ≠ 0)]
  have hsummable : Summable a := by
    let r : ℝ := (1 + y) / 2
    obtain ⟨N, hN⟩ := exists_nat_gt (|u - (v + 1)| / ((1 - y) / 2))
    refine summable_of_ratio_norm_eventually_le (r := r) (by dsimp only [r]; linarith [hy1]) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1y : 0 < 1 - y := by linarith [hy1]
    have hvn : 0 < v + 1 + (n : ℝ) := by positivity
    have hmul : |u - (v + 1)| < (n : ℝ) * ((1 - y) / 2) :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have htri : |u + (n : ℝ)| ≤ |u - (v + 1)| + (v + 1 + (n : ℝ)) := by
      rw [show |u + (n : ℝ)| = |(u - (v + 1)) + (v + 1 + (n : ℝ))| by ring_nf]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hvn])
    have hstep : (n : ℝ) * ((1 - y) / 2) ≤ (1 - y) / (2 * y) * (v + 1 + (n : ℝ)) := by
      rw [show (1 - y) / (2 * y) * (v + 1 + (n : ℝ)) =
        ((1 - y) / 2 * (v + 1 + (n : ℝ))) / y by field_simp [hy0.ne'], le_div_iff₀ hy0]
      nlinarith [show (n : ℝ) * y ≤ (n : ℝ) * 1 from
        mul_le_mul_of_nonneg_left hy1.le (Nat.cast_nonneg n)]
    have hbound : |u + (n : ℝ)| ≤ r / y * (v + 1 + (n : ℝ)) := by
      rw [show r / y = 1 + (1 - y) / (2 * y) by dsimp only [r]; field_simp [hy0.ne']; ring]
      linarith
    have hnum : |u + (n : ℝ)| * y ≤ r * (v + 1 + (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hbound hy0.le
      have h2 : r / y * (v + 1 + (n : ℝ)) * y = r * (v + 1 + (n : ℝ)) := by field_simp [hy0.ne']
      exact h1.trans_eq h2
    dsimp only [a]
    have ha_succ : ‖(ascPochhammer ℝ (n + 1)).eval u /
          (ascPochhammer ℝ (n + 1)).eval (v + 1) * y ^ (n + 1)‖ =
        (|(ascPochhammer ℝ n).eval u| / |(ascPochhammer ℝ n).eval (v + 1)| * y ^ n) *
          (|u + (n : ℝ)| * y / (v + 1 + (n : ℝ))) := by
      simp only [ascPochhammer_succ_eval, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hy0, abs_of_pos (pow_pos hy0 _), abs_of_pos hvn, pow_succ]
      field_simp [abs_ne_zero.mpr (hpoch_ne n), hvn.ne']
    have ha_n : r * ‖(ascPochhammer ℝ n).eval u / (ascPochhammer ℝ n).eval (v + 1) * y ^ n‖ =
        (|(ascPochhammer ℝ n).eval u| / |(ascPochhammer ℝ n).eval (v + 1)| * y ^ n) * r := by
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hy0 _)]
      ring
    rw [ha_succ, ha_n]
    gcongr
    exact (div_le_iff₀ hvn).mpr hnum
  rw [hp1, hp2]
  have halg : u / (v + 1) * z *
      ((1 - z) ^ (-u) * ((1 - z)⁻¹ * ordinaryHypergeometric (u + 1) 1 (v + 2) y)) +
      (1 - z) ^ (-u) * ordinaryHypergeometric u 1 (v + 1) y =
      (1 - z) ^ (-u) * (ordinaryHypergeometric u 1 (v + 1) y -
        u / (v + 1) * y * ordinaryHypergeometric (u + 1) 1 (v + 2) y) := by
    calc
      u / (v + 1) * z *
          ((1 - z) ^ (-u) * ((1 - z)⁻¹ * ordinaryHypergeometric (u + 1) 1 (v + 2) y)) +
          (1 - z) ^ (-u) * ordinaryHypergeometric u 1 (v + 1) y
          = (1 - z) ^ (-u) * (ordinaryHypergeometric u 1 (v + 1) y +
              u / (v + 1) * (z * (1 - z)⁻¹) * ordinaryHypergeometric (u + 1) 1 (v + 2) y) := by
            ring
      _ = (1 - z) ^ (-u) * (ordinaryHypergeometric u 1 (v + 1) y -
            u / (v + 1) * y * ordinaryHypergeometric (u + 1) 1 (v + 2) y) := by rw [hzy]; ring
  rw [halg, hsum1, hsum2, hsummable.tsum_eq_zero_add]
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0]; ring

/-- Derivative of the upper-limit primitive of `rfInterfF` via Pfaff's hypergeometric
continuation (Appendix III, Eq. (63)). -/
theorem rfInterfF_hasDerivAt {m : ℕ} (hm : 1 ≤ m) {Ω s α_r a b : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r) (hma : 0 < (m : ℝ) + a) (hb : 0 < b) :
    HasDerivAt
      (fun x ↦ (2 / (((m : ℝ) + a) * α_r)) *
        Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
          (-(m : ℝ) / (Ω * s) * x ^ (α_r / 2)) * x ^ (((m : ℝ) + a) * α_r / 2))
      (b ^ (((m : ℝ) + a) * α_r / 2 - 1) /
        ((m : ℝ) / (Ω * s) * b ^ (α_r / 2) + 1) ^ m) b := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let κ : ℝ := -(m : ℝ) / (Ω * s)
  have hκ : κ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hmR) (by positivity)
  let z : ℝ := κ * b ^ (α_r / 2)
  have hz : z < 0 := mul_neg_of_neg_of_pos hκ (Real.rpow_pos_of_pos hb _)
  have hc : ∀ n : ℕ, ((m : ℝ) + a + 1) + n ≠ 0 := fun n ↦ by positivity
  have hd_arg : HasDerivAt (fun x : ℝ ↦ κ * x ^ (α_r / 2))
      (κ * ((α_r / 2) * b ^ (α_r / 2 - 1))) b := by
    simpa using ((hasDerivAt_id b).rpow_const (Or.inl hb.ne')).const_mul κ
  have hd_pfaff : HasDerivAt
      (fun x : ℝ ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
        (κ * x ^ (α_r / 2)))
      (((m : ℝ) * ((m : ℝ) + a) / ((m : ℝ) + a + 1) *
        Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
          ((m : ℝ) + a + 1 + 1) z) *
        (κ * ((α_r / 2) * b ^ (α_r / 2 - 1)))) b := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) hc
        (by linarith : z < 1 / 2)).comp b hd_arg
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (((m : ℝ) + a) * α_r / 2))
      ((((m : ℝ) + a) * α_r / 2) * b ^ (((m : ℝ) + a) * α_r / 2 - 1)) b := by
    simpa using (hasDerivAt_id b).rpow_const (Or.inl hb.ne')
  have hd_prod := (hd_pfaff.mul hd_pow).const_mul (2 / (((m : ℝ) + a) * α_r))
  change HasDerivAt (fun x ↦ (2 / (((m : ℝ) + a) * α_r)) *
    (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
      (κ * x ^ (α_r / 2)) * x ^ (((m : ℝ) + a) * α_r / 2))) _ b at hd_prod
  convert hd_prod using 1
  · ext x; dsimp only [κ]; ring
  have hpow_merge : b ^ (α_r / 2 - 1) * b ^ (((m : ℝ) + a) * α_r / 2) =
      b ^ (((m : ℝ) + a) * α_r / 2 - 1) * b ^ (α_r / 2) := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb]; congr 1; ring
  have hp_ne : ((m : ℝ) + a) * α_r ≠ 0 := by positivity
  have h1z : 1 - z = (m : ℝ) / (Ω * s) * b ^ (α_r / 2) + 1 := by dsimp only [z, κ]; ring
  have hrpow_m : (1 - z) ^ (-(m : ℝ)) =
      (((m : ℝ) / (Ω * s) * b ^ (α_r / 2) + 1) ^ m)⁻¹ := by
    rw [h1z, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hscale : (2 / (((m : ℝ) + a) * α_r)) * (((m : ℝ) + a) * (α_r / 2)) = 1 := by
    field_simp [hp_ne]
  have h1 : (2 / (((m : ℝ) + a) * α_r)) *
      ((m : ℝ) * ((m : ℝ) + a) / ((m : ℝ) + a + 1) *
        Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
          ((m : ℝ) + a + 1 + 1) z * (κ * ((α_r / 2) * b ^ (α_r / 2 - 1))) *
        b ^ (((m : ℝ) + a) * α_r / 2)) =
      b ^ (((m : ℝ) + a) * α_r / 2 - 1) * ((m : ℝ) / ((m : ℝ) + a + 1) * z *
        Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
          ((m : ℝ) + a + 2) z) := by
    rw [show (m : ℝ) + a + 1 + 1 = (m : ℝ) + a + 2 by ring]
    calc
      (2 / (((m : ℝ) + a) * α_r)) *
          ((m : ℝ) * ((m : ℝ) + a) / ((m : ℝ) + a + 1) *
            Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
              ((m : ℝ) + a + 2) z * (κ * ((α_r / 2) * b ^ (α_r / 2 - 1))) *
            b ^ (((m : ℝ) + a) * α_r / 2))
          = ((2 / (((m : ℝ) + a) * α_r)) * (((m : ℝ) + a) * (α_r / 2))) *
              ((m : ℝ) / ((m : ℝ) + a + 1) * κ *
                Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
                  ((m : ℝ) + a + 2) z) *
              (b ^ (α_r / 2 - 1) * b ^ (((m : ℝ) + a) * α_r / 2)) := by ring
      _ = 1 * ((m : ℝ) / ((m : ℝ) + a + 1) * κ *
            Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
              ((m : ℝ) + a + 2) z) *
            (b ^ (((m : ℝ) + a) * α_r / 2 - 1) * b ^ (α_r / 2)) := by rw [hscale, hpow_merge]
      _ = b ^ (((m : ℝ) + a) * α_r / 2 - 1) * ((m : ℝ) / ((m : ℝ) + a + 1) * z *
            Real.ordinaryHypergeometricPfaff ((m : ℝ) + 1) ((m : ℝ) + a + 1)
              ((m : ℝ) + a + 2) z) := by
          dsimp only [z]; ring
  have h2 : (2 / (((m : ℝ) + a) * α_r)) *
      (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) z *
        ((((m : ℝ) + a) * α_r / 2) * b ^ (((m : ℝ) + a) * α_r / 2 - 1))) =
      b ^ (((m : ℝ) + a) * α_r / 2 - 1) *
        Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) z := by
    calc
      (2 / (((m : ℝ) + a) * α_r)) *
          (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) z *
            ((((m : ℝ) + a) * α_r / 2) * b ^ (((m : ℝ) + a) * α_r / 2 - 1)))
          = ((2 / (((m : ℝ) + a) * α_r)) * (((m : ℝ) + a) * (α_r / 2))) *
              (b ^ (((m : ℝ) + a) * α_r / 2 - 1) *
                Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) z) := by
            ring
      _ = b ^ (((m : ℝ) + a) * α_r / 2 - 1) *
            Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) z := by
          rw [hscale, one_mul]
  rw [mul_add, h1, h2, ← mul_add, pfaff_contiguous_neg (m : ℝ) hma hz, hrpow_m, div_eq_mul_inv]

/-- Interval integral representation of `rfInterfF` for positive endpoints $b, c > 0$
(Appendix III, Eq. (63)). -/
theorem rfInterfF_eq_integral {m : ℕ} (hm : 1 ≤ m) {Ω s α_r a b c : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r) (hma : 0 < (m : ℝ) + a)
    (hb : 0 < b) (hc : 0 < c) :
    rfInterfF m Ω s α_r a b c =
      ∫ x in c..b, x ^ (((m : ℝ) + a) * α_r / 2 - 1) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m := by
  have hpos : ∀ x ∈ uIcc c b, 0 < x := by
    intro x hx; rcases le_total c b with hcb | hbc
    · rw [uIcc_of_le hcb] at hx; linarith [hx.1]
    · rw [uIcc_of_ge hbc] at hx; linarith [hx.1]
  have hint : IntervalIntegrable
      (fun x ↦ x ^ (((m : ℝ) + a) * α_r / 2 - 1) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) volume c b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    refine (ContinuousAt.div (continuousAt_id.rpow_const (Or.inl hx0.ne'))
      ((((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul _).add continuousAt_const).pow m)
      (pow_ne_zero m
        (show (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 by positivity))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ rfInterfF_hasDerivAt hm hΩ hs hα hma (hpos x hx)) hint, rfInterfF_eq]
  ring

/-- Single-interferer Laplace-transform expectation $I_3$ as the radial-squared shell integral
over $[(D_{\min} - d_{kj})^2, (D_{\max} + d_{kj})^2]$ when $0 < d_{kj} < D_{\min}$ and
$D_{\min} + 2 d_{kj} < D_{\max}$ (Lemma 5, Eq. (34), and Appendix III, Eqs. (62)–(63)). -/
theorem rfInterfI3_eq_shell_integral {m : ℕ} (hm : 1 ≤ m) {Ω s α_r D_min D_max d_kj : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r)
    (hd : 0 < d_kj) (hd1 : d_kj < D_min) (hd2 : D_min + 2 * d_kj < D_max) :
    rfInterfI3 m Ω s α_r D_min D_max d_kj =
      ((m : ℝ) / (Ω * s)) ^ m * (Real.pi / (2 * d_kj * rfShellVolume D_min D_max)) *
        ∫ x in (D_min - d_kj) ^ 2..(D_max + d_kj) ^ 2,
          (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) *
            ((min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2) := by
  let dMin := (D_min - d_kj) ^ 2; let dG1 := (D_min + d_kj) ^ 2
  let dG2 := (D_max - d_kj) ^ 2; let dMax := (D_max + d_kj) ^ 2
  have hdMin_pos : 0 < dMin := sq_pos_of_pos (by linarith)
  have hdG1_pos : 0 < dG1 := sq_pos_of_pos (by linarith)
  have hdG2_pos : 0 < dG2 := sq_pos_of_pos (by linarith)
  have hdMax_pos : 0 < dMax := sq_pos_of_pos (by linarith)
  have h12 : dMin ≤ dG1 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  have h23 : dG1 ≤ dG2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  have h34 : dG2 ≤ dMax :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  let g : ℝ → ℝ := fun x ↦
    (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) *
      ((min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2)
  have hg_cont : ContinuousOn g (Icc dMin dMax) := by
    intro x hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
    refine (ContinuousAt.mul
      (ContinuousAt.div (continuousAt_id.rpow_const (Or.inl hx0.ne'))
        ((((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul _).add continuousAt_const).pow m)
        (pow_ne_zero m (show (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 by positivity)))
      (((continuous_const.min (Real.continuous_sqrt.add continuous_const)).pow 2).sub
        ((continuous_const.max (Real.continuous_sqrt.sub continuous_const)).pow 2)
        |>.continuousAt)).continuousWithinAt
  have hi12 : IntervalIntegrable g volume dMin dG1 :=
    (hg_cont.mono (uIcc_of_le h12 ▸ Icc_subset_Icc_right (h23.trans h34))).intervalIntegrable
  have hi23 : IntervalIntegrable g volume dG1 dG2 :=
    (hg_cont.mono (uIcc_of_le h23 ▸ Icc_subset_Icc h12 h34)).intervalIntegrable
  have hi34 : IntervalIntegrable g volume dG2 dMax :=
    (hg_cont.mono (uIcc_of_le h34 ▸ Icc_subset_Icc_left (h12.trans h23))).intervalIntegrable
  have hsplit : ∫ x in dMin..dMax, g x =
      (∫ x in dMin..dG1, g x) + (∫ x in dG1..dG2, g x) + (∫ x in dG2..dMax, g x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi12.trans hi23) hi34,
      ← intervalIntegral.integral_add_adjacent_intervals hi12 hi23]
  let fPow : ℝ → ℝ → ℝ := fun a x ↦
    x ^ (((m : ℝ) + a) * α_r / 2 - 1) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m
  have hf_int : ∀ a : ℝ, 0 < a → ∀ u v : ℝ, 0 < u → 0 < v →
      IntervalIntegrable (fPow a) volume u v := by
    intro a _ u v hu hv
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 : 0 < x := by
      rcases le_total u v with huv | hvu
      · rw [uIcc_of_le huv] at hx; linarith [hx.1]
      · rw [uIcc_of_ge hvu] at hx; linarith [hx.1]
    refine (ContinuousAt.div (continuousAt_id.rpow_const (Or.inl hx0.ne'))
      ((((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul _).add continuousAt_const).pow m)
      (pow_ne_zero m
        (show (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 by positivity))).continuousWithinAt
  have hterm : ∀ {x : ℝ}, 0 < x → ∀ c : ℝ,
      x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m * x ^ c =
        x ^ ((m : ℝ) * α_r / 2 + c) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m := by
    intro x hx0 c; rw [div_mul_eq_mul_div, ← Real.rpow_add hx0]
  have hpow4 : ((m : ℝ) + 4 / α_r) * α_r / 2 - 1 = (m : ℝ) * α_r / 2 + 1 := by
    field_simp [hα.ne']; ring
  have hpow3 : ((m : ℝ) + 3 / α_r) * α_r / 2 - 1 = (m : ℝ) * α_r / 2 + 1 / 2 := by
    field_simp [hα.ne']; ring
  have hpow2 : ((m : ℝ) + 2 / α_r) * α_r / 2 - 1 = (m : ℝ) * α_r / 2 := by
    field_simp [hα.ne']; ring
  have hp1 : ∫ x in dMin..dG1, g x =
      rfInterfF m Ω s α_r (4 / α_r) dG1 dMin +
      2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG1 dMin +
      (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dG1 dMin := by
    rw [rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdG1_pos hdMin_pos,
      rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdG1_pos hdMin_pos,
      rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdG1_pos hdMin_pos,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (hf_int _ (by positivity) _ _ hdMin_pos hdG1_pos)
        ((hf_int _ (by positivity) _ _ hdMin_pos hdG1_pos).const_mul _),
      ← intervalIntegral.integral_add
        ((hf_int _ (by positivity) _ _ hdMin_pos hdG1_pos).add
          ((hf_int _ (by positivity) _ _ hdMin_pos hdG1_pos).const_mul _))
        ((hf_int _ (by positivity) _ _ hdMin_pos hdG1_pos).const_mul _)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h12] at hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
    have hsq1 : D_min - d_kj ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min - d_kj)]; exact Real.sqrt_le_sqrt hx.1
    have hsq2 : Real.sqrt x ≤ D_min + d_kj := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min + d_kj)]; exact Real.sqrt_le_sqrt hx.2
    dsimp only [g, fPow]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), hpow4, hpow3, hpow2,
      ← hterm hx0 1, ← hterm hx0 (1 / 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    calc
      x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
          ((Real.sqrt x + d_kj) ^ 2 - D_min ^ 2)
          = x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
              (Real.sqrt x ^ 2 + 2 * d_kj * Real.sqrt x + (d_kj ^ 2 - D_min ^ 2)) := by ring
      _ = x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m * x +
            2 * d_kj * (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
              Real.sqrt x) +
            (d_kj ^ 2 - D_min ^ 2) *
              (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) := by
            rw [hsqx]; ring
  have hp2 : ∫ x in dG1..dG2, g x = 4 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG2 dG1 := by
    rw [rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdG2_pos hdG1_pos,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h23] at hx; have hx0 : 0 < x := lt_of_lt_of_le hdG1_pos hx.1
    have hsq1 : D_min + d_kj ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min + d_kj)]; exact Real.sqrt_le_sqrt hx.1
    have hsq2 : Real.sqrt x ≤ D_max - d_kj := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max - d_kj)]; exact Real.sqrt_le_sqrt hx.2
    dsimp only [g, fPow]
    rw [min_eq_right (by linarith), max_eq_right (by linarith), hpow3,
      ← hterm hx0 (1 / 2), ← Real.sqrt_eq_rpow]; ring
  have hp3 : ∫ x in dG2..dMax, g x =
      -rfInterfF m Ω s α_r (4 / α_r) dMax dG2 +
      2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dMax dG2 +
      (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dMax dG2 := by
    have hadd1 := intervalIntegral.integral_add
      (hf_int (4 / α_r) (by positivity) dG2 dMax hdG2_pos hdMax_pos).neg
      ((hf_int (3 / α_r) (by positivity) dG2 dMax hdG2_pos hdMax_pos).const_mul (2 * d_kj))
    have hadd2 := intervalIntegral.integral_add
      ((hf_int (4 / α_r) (by positivity) dG2 dMax hdG2_pos hdMax_pos).neg.add
        ((hf_int (3 / α_r) (by positivity) dG2 dMax hdG2_pos hdMax_pos).const_mul (2 * d_kj)))
      ((hf_int (2 / α_r) (by positivity) dG2 dMax hdG2_pos hdMax_pos).const_mul
        (D_max ^ 2 - d_kj ^ 2))
    simp only [Pi.neg_apply] at hadd1 hadd2
    rw [rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdMax_pos hdG2_pos,
      rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdMax_pos hdG2_pos,
      rfInterfF_eq_integral hm hΩ hs hα (by positivity) hdMax_pos hdG2_pos,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← hadd1, ← hadd2]
    dsimp only [fPow]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h34] at hx; have hx0 : 0 < x := lt_of_lt_of_le hdG2_pos hx.1
    have hsq1 : D_max - d_kj ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max - d_kj)]; exact Real.sqrt_le_sqrt hx.1
    have hsq2 : Real.sqrt x ≤ D_max + d_kj := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max + d_kj)]; exact Real.sqrt_le_sqrt hx.2
    dsimp only [g]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), hpow4, hpow3, hpow2,
      ← hterm hx0 1, ← hterm hx0 (1 / 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    calc
      x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
          (D_max ^ 2 - (Real.sqrt x - d_kj) ^ 2)
          = x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
              (-Real.sqrt x ^ 2 + 2 * d_kj * Real.sqrt x + (D_max ^ 2 - d_kj ^ 2)) := by ring
      _ = -(x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m * x) +
            2 * d_kj * (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m *
              Real.sqrt x) +
            (D_max ^ 2 - d_kj ^ 2) *
              (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) := by
            rw [hsqx]; ring
  rw [rfInterfI3_eq, hsplit, hp1, hp2, hp3]; ring

private lemma shell_area_integral {D_min D_max d_kj : ℝ}
    (hd : 0 < d_kj) (hd1 : d_kj < D_min) (hd2 : D_min + 2 * d_kj < D_max) :
    (∫ x in (D_min - d_kj) ^ 2..(D_max + d_kj) ^ 2,
      ((min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2)) =
      (8 / 3) * d_kj * (D_max ^ 3 - D_min ^ 3) := by
  let dMin := (D_min - d_kj) ^ 2; let dG1 := (D_min + d_kj) ^ 2
  let dG2 := (D_max - d_kj) ^ 2; let dMax := (D_max + d_kj) ^ 2
  have hdMin_pos : 0 < dMin := sq_pos_of_pos (by linarith)
  have h12 : dMin ≤ dG1 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  have h23 : dG1 ≤ dG2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  have h34 : dG2 ≤ dMax :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  let w : ℝ → ℝ := fun x ↦
    (min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2
  have hw_cont : Continuous w :=
    ((continuous_const.min (Real.continuous_sqrt.add continuous_const)).pow 2).sub
      ((continuous_const.max (Real.continuous_sqrt.sub continuous_const)).pow 2)
  have hsplit : ∫ x in dMin..dMax, w x =
      (∫ x in dMin..dG1, w x) + (∫ x in dG1..dG2, w x) + (∫ x in dG2..dMax, w x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hw_cont.intervalIntegrable dMin dG2) (hw_cont.intervalIntegrable dG2 dMax),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hw_cont.intervalIntegrable dMin dG1) (hw_cont.intervalIntegrable dG1 dG2)]
  have hd_rpow : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt x) x := by
    intro x hx0
    exact ((hasDerivAt_id x).rpow_const (p := (3 : ℝ) / 2) (Or.inl hx0.ne')).congr_deriv
      (by simp only [id_eq, Real.sqrt_eq_rpow]; ring_nf)
  have hcub : ∀ {u : ℝ}, 0 ≤ u → ((u ^ 2) ^ ((3 : ℝ) / 2)) = u ^ 3 := by
    intro u hu
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu,
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp1 : ∫ x in dMin..dG1, w x =
      (dG1 ^ 2 / 2 + (4 / 3) * d_kj * (D_min + d_kj) ^ 3 + (d_kj ^ 2 - D_min ^ 2) * dG1) -
      (dMin ^ 2 / 2 + (4 / 3) * d_kj * (D_min - d_kj) ^ 3 + (d_kj ^ 2 - D_min ^ 2) * dMin) := by
    have hF1 : ∀ x ∈ uIcc dMin dG1,
        HasDerivAt (fun t : ℝ ↦
          t ^ 2 / 2 + (4 / 3) * d_kj * t ^ ((3 : ℝ) / 2) + (d_kj ^ 2 - D_min ^ 2) * t)
          (w x) x := by
      intro x hx; rw [uIcc_of_le h12] at hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
      have hsq1 : D_min - d_kj ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min - d_kj)]; exact Real.sqrt_le_sqrt hx.1
      have hsq2 : Real.sqrt x ≤ D_min + d_kj := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min + d_kj)]; exact Real.sqrt_le_sqrt hx.2
      refine ((((hasDerivAt_pow 2 x).div_const 2).add
        ((hd_rpow hx0).const_mul ((4 / 3) * d_kj))).add
        ((hasDerivAt_id x).const_mul (d_kj ^ 2 - D_min ^ 2))).congr_deriv ?_
      dsimp only [w]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      calc
        (2 * x ^ 1) / 2 + (4 / 3) * d_kj * ((3 / 2) * Real.sqrt x) +
            (d_kj ^ 2 - D_min ^ 2) * 1
            = Real.sqrt x ^ 2 + 2 * d_kj * Real.sqrt x + (d_kj ^ 2 - D_min ^ 2) := by
              rw [hsqx]; ring
        _ = (Real.sqrt x + d_kj) ^ 2 - D_min ^ 2 := by ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1 (hw_cont.intervalIntegrable dMin dG1),
      hcub (by linarith), hcub (by linarith)]
  have hp2 : ∫ x in dG1..dG2, w x =
      (8 / 3) * d_kj * (D_max - d_kj) ^ 3 - (8 / 3) * d_kj * (D_min + d_kj) ^ 3 := by
    have hF2 : ∀ x ∈ uIcc dG1 dG2,
        HasDerivAt (fun t : ℝ ↦ (8 / 3) * d_kj * t ^ ((3 : ℝ) / 2)) (w x) x := by
      intro x hx; rw [uIcc_of_le h23] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hx.1
      have hsq1 : D_min + d_kj ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min + d_kj)]; exact Real.sqrt_le_sqrt hx.1
      have hsq2 : Real.sqrt x ≤ D_max - d_kj := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max - d_kj)]; exact Real.sqrt_le_sqrt hx.2
      refine ((hd_rpow hx0).const_mul ((8 / 3) * d_kj)).congr_deriv ?_
      dsimp only [w]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 (hw_cont.intervalIntegrable dG1 dG2),
      hcub (by linarith), hcub (by linarith)]
  have hp3 : ∫ x in dG2..dMax, w x =
      (-dMax ^ 2 / 2 + (4 / 3) * d_kj * (D_max + d_kj) ^ 3 + (D_max ^ 2 - d_kj ^ 2) * dMax) -
      (-dG2 ^ 2 / 2 + (4 / 3) * d_kj * (D_max - d_kj) ^ 3 + (D_max ^ 2 - d_kj ^ 2) * dG2) := by
    have hF3 : ∀ x ∈ uIcc dG2 dMax,
        HasDerivAt (fun t : ℝ ↦
          -t ^ 2 / 2 + (4 / 3) * d_kj * t ^ ((3 : ℝ) / 2) + (D_max ^ 2 - d_kj ^ 2) * t)
          (w x) x := by
      intro x hx; rw [uIcc_of_le h34] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hx.1
      have hsq1 : D_max - d_kj ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max - d_kj)]; exact Real.sqrt_le_sqrt hx.1
      have hsq2 : Real.sqrt x ≤ D_max + d_kj := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max + d_kj)]; exact Real.sqrt_le_sqrt hx.2
      refine (((((hasDerivAt_pow 2 x).neg).div_const 2).add
        ((hd_rpow hx0).const_mul ((4 / 3) * d_kj))).add
        ((hasDerivAt_id x).const_mul (D_max ^ 2 - d_kj ^ 2))).congr_deriv ?_
      dsimp only [w]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      calc
        -(2 * x ^ 1) / 2 + (4 / 3) * d_kj * ((3 / 2) * Real.sqrt x) +
            (D_max ^ 2 - d_kj ^ 2) * 1
            = -Real.sqrt x ^ 2 + 2 * d_kj * Real.sqrt x + (D_max ^ 2 - d_kj ^ 2) := by
              rw [hsqx]; ring
        _ = D_max ^ 2 - (Real.sqrt x - d_kj) ^ 2 := by ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF3 (hw_cont.intervalIntegrable dG2 dMax),
      hcub (by linarith), hcub (by linarith)]
  rw [hsplit, hp1, hp2, hp3]; dsimp only [dMin, dG1, dG2, dMax]; ring

/-- Poisson point process interference Laplace functional $\mathbb{E}_I[e^{-sI}] =
\exp(\mathcal{A}(s, d_{kj}))$ evaluated via `TauCeti.Probability.IsPoissonRandomMeasure`
(Lemma 5, Eq. (33), and Appendix III, Eq. (60)). -/
theorem rfInterfLaplace_eq_exp {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : Ω₀ → Measure (ℝ × ℝ)} {lam_CH : ℝ} {m : ℕ} {Ω s α_r D_min D_max d_kj : ℝ}
    (hlam : 0 ≤ lam_CH) (hm : 1 ≤ m) (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r)
    (hd : 0 < d_kj) (hd1 : d_kj < D_min) (hd2 : D_min + 2 * d_kj < D_max)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((volume.restrict (Ioo ((D_min - d_kj) ^ 2) ((D_max + d_kj) ^ 2))).withDensity
          (fun x ↦ ENNReal.ofReal (lam_CH * Real.pi *
            ((min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2) /
            (2 * d_kj))) |>.prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun g ↦ ENNReal.ofReal (nakagamiGainPDF m Ω g))))) :
    P.laplaceFunctional N (fun p : ℝ × ℝ ↦ ENNReal.ofReal (s * p.2 * p.1 ^ (-α_r / 2))) =
      ENNReal.ofReal (Real.exp (rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj)) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (s * p.2 * p.1 ^ (-α_r / 2))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul measurable_snd).mul (measurable_fst.pow_const _))
  rw [hN.laplaceFunctional_eq_expNeg hf]
  let dMin := (D_min - d_kj) ^ 2; let dMax := (D_max + d_kj) ^ 2
  have hdMin_pos : 0 < dMin := sq_pos_of_pos (by linarith)
  have h14 : dMin ≤ dMax :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  let ρ_x : ℝ → ℝ := fun x ↦
    lam_CH * Real.pi * ((min D_max (Real.sqrt x + d_kj)) ^ 2 -
      (max D_min (Real.sqrt x - d_kj)) ^ 2) / (2 * d_kj)
  have hρ_meas : Measurable ρ_x :=
    ((measurable_const.mul
      (((measurable_const.min
          (Measurable.add Real.continuous_sqrt.measurable measurable_const)).pow_const 2).sub
        ((measurable_const.max
          (Measurable.sub Real.continuous_sqrt.measurable
            measurable_const)).pow_const 2))).div_const
      _)
  have hg_meas : Measurable (nakagamiGainPDF m Ω) := by
    rw [nakagamiGainPDF_eq]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (MeasurableSet.const (0 < m)).inter
      ((MeasurableSet.const (0 < Ω)).inter measurableSet_Ioi)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hg_int : IntegrableOn (nakagamiGainPDF m Ω) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun y ↦ Real.exp (-((m : ℝ) / Ω) * y) * (((m : ℝ) / Ω) * y) ^ ((m : ℝ) - 1))
        (Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff
        (fun x ↦ Real.exp (-x) * x ^ ((m : ℝ) - 1)) 0 (div_pos hmR hΩ)).mpr
        (by simpa using Real.GammaIntegral_convergent hmR)
      exact h.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi
    have h2 : IntegrableOn
        (fun y ↦ ((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ) *
          (Real.exp (-((m : ℝ) / Ω) * y) * (((m : ℝ) / Ω) * y) ^ ((m : ℝ) - 1) *
            (((m : ℝ) / Ω)⁻¹ ^ ((m : ℝ) - 1)))) (Ioi 0) :=
      (h1.mul_const (((m : ℝ) / Ω)⁻¹ ^ ((m : ℝ) - 1))).const_mul
        (((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ))
    refine h2.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [nakagamiGainPDF_of_pos hm hΩ hy, ← Real.rpow_natCast y (m - 1), Nat.cast_sub hm,
      Nat.cast_one, Real.mul_rpow (by positivity) hy.le]
    have hinv : ((m : ℝ) / Ω) ^ ((m : ℝ) - 1) * ((m : ℝ) / Ω)⁻¹ ^ ((m : ℝ) - 1) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ (by positivity),
        Real.one_rpow]
    calc
      ((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ) *
          (Real.exp (-((m : ℝ) / Ω) * y) *
            (((m : ℝ) / Ω) ^ ((m : ℝ) - 1) * y ^ ((m : ℝ) - 1)) *
            ((m : ℝ) / Ω)⁻¹ ^ ((m : ℝ) - 1))
          = ((m : ℝ) / Ω) ^ m * (y ^ ((m : ℝ) - 1) / ((m - 1).factorial : ℝ)) *
              Real.exp (-((m : ℝ) / Ω) * y) *
              (((m : ℝ) / Ω) ^ ((m : ℝ) - 1) * ((m : ℝ) / Ω)⁻¹ ^ ((m : ℝ) - 1)) := by ring
      _ = ((m : ℝ) / Ω) ^ m * (y ^ ((m : ℝ) - 1) / ((m - 1).factorial : ℝ)) *
            Real.exp (-((m : ℝ) / Ω) * y) := by rw [hinv, mul_one]
  let μ_x := (volume.restrict (Ioo dMin dMax)).withDensity (fun x ↦ ENNReal.ofReal (ρ_x x))
  let μ_g := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun g ↦ ENNReal.ofReal (nakagamiGainPDF m Ω g))
  have h_sigma : SigmaFinite μ_g := (isFiniteMeasure_withDensity_ofReal hg_int.2).toSigmaFinite
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
  have hinner_g : ∀ x ∈ Ioo dMin dMax,
      (∫⁻ g, (1 - (ENNReal.expNeg (f (x, g)) : ℝ≥0∞)) ∂μ_g) =
        ENNReal.ofReal (1 - (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
          ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m) := by
    intro x hx; have hx0 : 0 < x := hdMin_pos.trans hx.1
    dsimp only [μ_g]
    have hg_dens : Measurable (fun g ↦ ENNReal.ofReal (nakagamiGainPDF m Ω g)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hg_int_meas : Measurable (fun g : ℝ ↦ 1 - (ENNReal.expNeg (f (x, g)) : ℝ≥0∞)) :=
      hmeas_int.comp measurable_prodMk_left
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg_dens.aemeasurable hg_int_meas.aemeasurable]
    have heq_g : EqOn
        (fun g ↦ ENNReal.ofReal (nakagamiGainPDF m Ω g) *
          (1 - (ENNReal.expNeg (f (x, g)) : ℝ≥0∞)))
        (fun g ↦ ENNReal.ofReal (nakagamiGainPDF m Ω g -
          Real.exp (-s * g * x ^ (-α_r / 2)) * nakagamiGainPDF m Ω g)) (Ioi 0) := by
      intro g hg
      have hg_nn : 0 ≤ nakagamiGainPDF m Ω g := by
        rw [nakagamiGainPDF_of_pos hm hΩ hg]
        exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hmR.le hΩ.le) _)
          (div_nonneg (pow_nonneg hg.le _) (Nat.cast_nonneg _))) (Real.exp_nonneg _)
      have harg_nn : 0 ≤ s * g * x ^ (-α_r / 2) :=
        mul_nonneg (mul_nonneg hs.le hg.le) (Real.rpow_nonneg hx0.le _)
      have hexp_eq : (ENNReal.expNeg (ENNReal.ofReal (s * g * x ^ (-α_r / 2))) : ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-s * g * x ^ (-α_r / 2))) := by
        rw [ENNReal.ofReal_eq_coe_nnreal harg_nn, ENNReal.expNeg_coe]
        congr 2; simp [neg_mul]
      dsimp only [f]
      rw [hexp_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul hg_nn]
      congr 1; ring
    have hbdd_g : IntegrableOn
        (fun g ↦ Real.exp (-s * g * x ^ (-α_r / 2)) * nakagamiGainPDF m Ω g) (Ioi 0) :=
      hg_int.bdd_mul ((measurable_const.mul measurable_id).mul_const _).exp.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun g hg ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have : 0 ≤ s * g * x ^ (-α_r / 2) :=
            mul_nonneg (mul_nonneg hs.le hg.le) (Real.rpow_nonneg hx0.le _)
          linarith)
    have hnorm1 : (∫ g in Ioi (0 : ℝ), nakagamiGainPDF m Ω g) = 1 := by
      have heq1 : EqOn (nakagamiGainPDF m Ω)
          (fun y ↦ (((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ)) *
            (y ^ ((m : ℝ) - 1) * Real.exp (-(((m : ℝ) / Ω) * y)))) (Ioi 0) := by
        intro y hy
        rw [nakagamiGainPDF_of_pos hm hΩ hy, ← Real.rpow_natCast y (m - 1), Nat.cast_sub hm,
          Nat.cast_one]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi heq1, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hmR (div_pos hmR hΩ)]
      have hm1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
      rw [hm1, Real.Gamma_nat_eq_factorial, ← hm1, Real.rpow_natCast]
      have hfac : (((m - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hΩ.ne', hmR.ne', hfac]
      rw [← mul_pow]; field_simp [hΩ.ne', hmR.ne']; exact one_pow m
    have hsub_int : IntegrableOn
        (fun g ↦ nakagamiGainPDF m Ω g -
          Real.exp (-s * g * x ^ (-α_r / 2)) * nakagamiGainPDF m Ω g) (Ioi 0) :=
      (hg_int.sub hbdd_g).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun g hg ↦ by
        simp only [Pi.mul_apply]; exact heq_g hg),
      ← ofReal_integral_eq_lintegral_ofReal hsub_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun g hg ↦ by
          have hg_nn : 0 ≤ nakagamiGainPDF m Ω g := by
            rw [nakagamiGainPDF_of_pos hm hΩ hg]
            exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hmR.le hΩ.le) _)
              (div_nonneg (pow_nonneg hg.le _) (Nat.cast_nonneg _))) (Real.exp_nonneg _)
          have hexp_le : Real.exp (-s * g * x ^ (-α_r / 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ s * g * x ^ (-α_r / 2) :=
              mul_nonneg (mul_nonneg hs.le hg.le) (Real.rpow_nonneg hx0.le _)
            linarith
          exact sub_nonneg.mpr (mul_le_of_le_one_left hg_nn hexp_le)),
      integral_sub hg_int hbdd_g, nakagamiGain_laplace hm hΩ hs hx0 α_r, hnorm1]
  have hρ_nn : ∀ x ∈ Ioo dMin dMax, 0 ≤ ρ_x x := by
    intro x hx
    have hsq1 : D_min - d_kj ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_min - d_kj)]; exact Real.sqrt_le_sqrt hx.1.le
    have hsq2 : Real.sqrt x ≤ D_max + d_kj := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D_max + d_kj)]; exact Real.sqrt_le_sqrt hx.2.le
    have hle : max D_min (Real.sqrt x - d_kj) ≤ min D_max (Real.sqrt x + d_kj) := by
      simp only [le_min_iff, max_le_iff]; constructor <;> constructor <;> linarith
    have hnonneg : 0 ≤ max D_min (Real.sqrt x - d_kj) := le_max_of_le_left (by linarith)
    have hsq_le : (max D_min (Real.sqrt x - d_kj)) ^ 2 ≤ (min D_max (Real.sqrt x + d_kj)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_of_nonneg (hnonneg.trans hle)]; exact hle)
    dsimp only [ρ_x]
    have : 0 ≤ (min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2 :=
      sub_nonneg.mpr hsq_le
    positivity
  have hint_nonneg : ∀ x ∈ Ioo dMin dMax,
      0 ≤ ρ_x x * (1 - (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m) := by
    intro x hx; have hx0 : 0 < x := hdMin_pos.trans hx.1
    have hden_pos : 0 < (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 := by positivity
    have hle1 : ((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    exact mul_nonneg (hρ_nn x hx) (sub_nonneg.mpr (pow_le_one₀ (by positivity) hle1))
  have houter_eval : (∫ x in Ioo dMin dMax,
      ρ_x x * (1 - (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
        ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m)) =
      -rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h14]
    let w : ℝ → ℝ := fun x ↦
      (min D_max (Real.sqrt x + d_kj)) ^ 2 - (max D_min (Real.sqrt x - d_kj)) ^ 2
    let q : ℝ → ℝ := fun x ↦
      (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) * w x
    have hw_int : IntervalIntegrable w volume dMin dMax :=
      (((continuous_const.min (Real.continuous_sqrt.add continuous_const)).pow 2).sub
        ((continuous_const.max (Real.continuous_sqrt.sub continuous_const)).pow 2))
        |>.intervalIntegrable dMin dMax
    have hq_cont : ContinuousOn q (Icc dMin dMax) := by
      intro x hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
      refine (ContinuousAt.mul
        (ContinuousAt.div (continuousAt_id.rpow_const (Or.inl hx0.ne'))
          ((((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul _).add
            continuousAt_const).pow m)
          (pow_ne_zero m (show (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 by positivity)))
        (((continuous_const.min (Real.continuous_sqrt.add continuous_const)).pow 2).sub
          ((continuous_const.max (Real.continuous_sqrt.sub continuous_const)).pow 2)
          |>.continuousAt)).continuousWithinAt
    have hrew : EqOn
        (fun x ↦ ρ_x x * (1 - (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
          ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m))
        (fun x ↦ (lam_CH * Real.pi / (2 * d_kj)) * w x -
          (lam_CH * Real.pi / (2 * d_kj) * ((m : ℝ) / (Ω * s)) ^ m) * q x) (uIcc dMin dMax) := by
      intro x hx; rw [uIcc_of_le h14] at hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
      have hden : (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 := by positivity
      have hpow_eq : (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
          ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m =
          ((m : ℝ) / (Ω * s)) ^ m *
            (x ^ ((m : ℝ) * α_r / 2) / ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1) ^ m) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (x ^ (α_r / 2)), ← Real.rpow_mul hx0.le,
          show α_r / 2 * (m : ℝ) = (m : ℝ) * α_r / 2 by ring]; ring
      dsimp only [ρ_x, q, w]; rw [hpow_eq]; ring
    rw [intervalIntegral.integral_congr hrew,
      intervalIntegral.integral_sub (hw_int.const_mul _)
        ((hq_cont.mono (uIcc_of_le h14 ▸ Subset.rfl)).intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      shell_area_integral hd hd1 hd2]
    have hV1 : 0 < rfShellVolume D_min D_max := by
      rw [rfShellVolume_def]
      have : D_min ^ 3 < D_max ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      positivity
    have hvol : (lam_CH * Real.pi / (2 * d_kj)) * ((8 / 3) * d_kj * (D_max ^ 3 - D_min ^ 3)) =
        lam_CH * rfShellVolume D_min D_max := by
      rw [rfShellVolume_def]; field_simp [hd.ne']; ring
    have hI3_eq : (lam_CH * Real.pi / (2 * d_kj) * ((m : ℝ) / (Ω * s)) ^ m) *
        (∫ x in dMin..dMax, q x) =
        lam_CH * rfShellVolume D_min D_max * rfInterfI3 m Ω s α_r D_min D_max d_kj := by
      rw [rfInterfI3_eq_shell_integral hm hΩ hs hα hd hd1 hd2]
      dsimp only [dMin, dMax, q, w]; field_simp [hd.ne', hV1.ne']
    rw [hvol, hI3_eq, rfInterfExponent_eq]; ring
  let integrand : ℝ → ℝ := fun x ↦ ρ_x x * (1 - (((m : ℝ) / (Ω * s) * x ^ (α_r / 2)) /
    ((m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1)) ^ m)
  have hint_cont : ContinuousOn integrand (Icc dMin dMax) := by
    intro x hx; have hx0 : 0 < x := lt_of_lt_of_le hdMin_pos hx.1
    refine (ContinuousAt.mul
      ((continuous_const.mul
        (((continuous_const.min (Real.continuous_sqrt.add continuous_const)).pow 2).sub
          ((continuous_const.max (Real.continuous_sqrt.sub continuous_const)).pow 2))).div_const
        _).continuousAt
      ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).sub (ContinuousAt.pow
        (ContinuousAt.div ((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul
          ((m : ℝ) / (Ω * s)))
          (((continuousAt_id.rpow_const (Or.inl hx0.ne')).const_mul ((m : ℝ) / (Ω * s))).add
            (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x))
          (show (m : ℝ) / (Ω * s) * x ^ (α_r / 2) + 1 ≠ 0 by positivity)) m))).continuousWithinAt
  have hρ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ_x x)) (volume.restrict (Ioo dMin dMax)) :=
    (ENNReal.measurable_ofReal.comp hρ_meas).aemeasurable
  have houter : (∫⁻ x, ∫⁻ g, (1 - (ENNReal.expNeg (f (x, g)) : ℝ≥0∞)) ∂μ_g ∂μ_x) =
      ENNReal.ofReal (-rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj) := by
    dsimp only [μ_x]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_aem
        (hmeas_int.lintegral_prod_right').aemeasurable,
      lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        simp only [Pi.mul_apply]
        rw [hinner_g x hx, ← ENNReal.ofReal_mul (hρ_nn x hx)]),
      ← ofReal_integral_eq_lintegral_ofReal
        ((hint_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo hint_nonneg),
      houter_eval]
  have hexp_nn : 0 ≤ -rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj := by
    rw [← houter_eval]; exact setIntegral_nonneg measurableSet_Ioo hint_nonneg
  rw [lintegral_prod _ hmeas_int.aemeasurable, houter, ENNReal.ofReal_eq_coe_nnreal hexp_nn,
    ENNReal.expNeg_coe]
  simp [NNReal.coe_mk, neg_neg, ENNReal.ofReal]

end Papers.arxiv_2010_12875
