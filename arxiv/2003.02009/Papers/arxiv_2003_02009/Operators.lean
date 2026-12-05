module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02009.HerzBanach

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Weighted Multilinear $p$-Adic Hardy Operators and Sphere-Wise Minkowski/Hölder Estimates

This module defines the weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ and its
dual operator $H^{p, m, *}_\psi$, along with their 1-variable specializations $H^p_\psi$ and
$H^p$, in both extended nonnegative (`ℝ≥0∞`) and Bochner (`ℝ`) forms, and establishes their
joint measurability, a.e. invariance, pointwise multilinearity, and core sphere-wise
Minkowski/Hölder/scaling estimates.

## Main declarations

* `Papers.arxiv_2003_02009.padicMultilinearHardyENorm`,
  `Papers.arxiv_2003_02009.padicMultilinearHardyDualENorm`: extended $\mathbb{R}_{\ge 0}^\infty$
  operators $H^{p, m}_\psi$ and $H^{p, m, *}_\psi$.
* `Papers.arxiv_2003_02009.padicMultilinearHardy`,
  `Papers.arxiv_2003_02009.padicMultilinearHardyDual`: real-valued Bochner integral operators
  $H^{p, m}_\psi$ and $H^{p, m, *}_\psi$.
* `Papers.arxiv_2003_02009.padicWeightedHardy`,
  `Papers.arxiv_2003_02009.padicClassicalHardy`: 1-variable weighted and classical $p$-adic
  Hardy operators $H^p_\psi$ and $H^p$.
* `Papers.arxiv_2003_02009.eLpNorm_padicMultilinearHardyENorm_sphere_le`,
  `Papers.arxiv_2003_02009.eLpNorm_padicMultilinearHardyDualENorm_sphere_le`: sphere-wise
  Minkowski + multilinear Hölder + $p$-adic dilation estimates on $L^{Q_0}(S_k)$.
* `Papers.arxiv_2003_02009.enorm_eq_ofReal_of_nonneg`: extended norm conversion on $[0, \infty)$.

## Source correspondence

* `main.tex`:
  - Section 1, lines 63–70: $H^p_\psi$ and $H^p$ (`padicWeightedHardy`, `padicClassicalHardy`)
  - Section 1, lines 75–77: $H^{p, m}_\psi$ (`padicMultilinearHardy`,
    `padicMultilinearHardyENorm`)
  - Section 1, lines 79–81: $H^{p, m, *}_\psi$ (`padicMultilinearHardyDual`,
    `padicMultilinearHardyDualENorm`)
  - Section 2, lines 108–116 & Section 3, lines 193–195: sphere-wise $L^{Q_0}(S_k)$ estimate

## Formalization Notes

* In `main.tex` lines 79–80, the definition of the dual operator $H^{p, m, *}_\psi$ contains
  typographical misprints (writing $H^{p, m}_\psi$ on the left-hand side, $x$ in the last
  factor, and dividing by $|\mathbf{t}_i|_p$ rather than $t_i$); `padicMultilinearHardyDual`
  formalizes the true $p$-adic dual operator $f_i(t_i^{-1} \mathbf{x}) |t_i|_p^{-n}$ matching
  Theorems 2.2 and 3.2; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section OperatorDefinitions

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Extended $\mathbb{R}_{\ge 0}^\infty$ weighted multilinear $p$-adic Hardy operator
$H^{p, m}_\psi(f_1, \dots, f_m)(\mathbf{x}) = \int_{(\mathbb{Z}_p^*)^m}
f_1(t_1 \mathbf{x}) \cdots f_m(t_m \mathbf{x}) \psi(t_1, \dots, t_m) \, dt_1 \dots dt_m$
(`main.tex` line 76). -/
noncomputable def padicMultilinearHardyENorm
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (x : Fin n → ℚ_[p]) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, f i (t i • x)) * ψ t ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyENorm_def
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardyENorm p n m ψ f x =
      ∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, f i (t i • x)) * ψ t
        ∂(padicUnitsPowMeasure p m) := rfl

/-- Extended $\mathbb{R}_{\ge 0}^\infty$ dual weighted multilinear $p$-adic Hardy operator
$H^{p, m, *}_\psi(f_1, \dots, f_m)(\mathbf{x}) = \int_{(\mathbb{Z}_p^*)^m}
f_1(t_1^{-1} \mathbf{x}) \cdots f_m(t_m^{-1} \mathbf{x}) |t_1|_p^{-n} \cdots |t_m|_p^{-n}
\psi(t_1, \dots, t_m) \, dt_1 \dots dt_m$ (`main.tex` line 80). -/
noncomputable def padicMultilinearHardyDualENorm
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (x : Fin n → ℚ_[p]) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p],
    (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyDualENorm_def
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardyDualENorm p n m ψ f x =
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t
          ∂(padicUnitsPowMeasure p m) := rfl

/-- Real-valued Bochner weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$
(`main.tex` line 76). -/
noncomputable def padicMultilinearHardy
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) : ℝ :=
  ∫ t : Fin m → ℚ_[p], (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal
    ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardy_def
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardy p n m ψ f x =
      ∫ t : Fin m → ℚ_[p], (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal
        ∂(padicUnitsPowMeasure p m) := rfl

/-- Real-valued Bochner dual weighted multilinear $p$-adic Hardy operator $H^{p, m, *}_\psi$
(`main.tex` line 80). -/
noncomputable def padicMultilinearHardyDual
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) : ℝ :=
  ∫ t : Fin m → ℚ_[p],
    (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) * (ψ t).toReal
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyDual_def
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardyDual p n m ψ f x =
      ∫ t : Fin m → ℚ_[p],
        (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) * (ψ t).toReal
          ∂(padicUnitsPowMeasure p m) := rfl

/-- The 1-variable weighted $p$-adic Hardy operator
$H^p_\psi f(\mathbf{x}) = \int_{\mathbb{Z}_p^*} f(t \mathbf{x}) \psi(t) \, dt$
(`main.tex` line 64). -/
noncomputable def padicWeightedHardy
    (ψ : ℚ_[p] → ℝ≥0∞) (f : (Fin n → ℚ_[p]) → ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  padicMultilinearHardy p n 1 (fun t ↦ ψ (t 0)) (fun _ ↦ f) x

/-- The classical $n$-dimensional $p$-adic Hardy operator
$H^p f(\mathbf{x}) = |\mathbf{x}|_p^{-n} \int_{|\mathbf{y}|_p \le |\mathbf{x}|_p}
f(\mathbf{y}) \, d\mathbf{y}$ (`main.tex` line 69). -/
noncomputable def padicClassicalHardy (f : (Fin n → ℚ_[p]) → ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  (‖x‖ ^ (-(n : ℝ))) * ∫ y : Fin n → ℚ_[p] in {y | ‖y‖ ≤ ‖x‖}, f y ∂(padicVecHaar p n)

end OperatorDefinitions

section ShellShiftAndScaling

variable (p : ℕ) [Fact p.Prime]

/-- For $t \in \mathbb{Z}_p^*$, the unique $j \in \mathbb{N}$ such that $|t|_p = p^{-j}$ (and
$0$ otherwise). -/
noncomputable def padicUnitExponent (t : ℚ_[p]) : ℕ := by
  classical
  exact if ht : t ∈ padicUnitsSet p then
    (exists_norm_eq_neg_nat_of_mem_padicUnitsSet p ht).choose else 0

theorem padicUnitExponent_def (t : ℚ_[p]) :
    padicUnitExponent p t = by
      classical
      exact if ht : t ∈ padicUnitsSet p then
        (exists_norm_eq_neg_nat_of_mem_padicUnitsSet p ht).choose else 0 := rfl

theorem norm_eq_zpow_neg_padicUnitExponent {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) :
    ‖t‖ = (p : ℝ) ^ (-(padicUnitExponent p t : ℤ)) := by
  classical
  simp only [padicUnitExponent_def, ht, ↓reduceDIte]
  exact (exists_norm_eq_neg_nat_of_mem_padicUnitsSet p ht).choose_spec

theorem norm_inv_eq_zpow_padicUnitExponent {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) :
    ‖t⁻¹‖ = (p : ℝ) ^ ((padicUnitExponent p t : ℤ)) := by
  rw [norm_inv, norm_eq_zpow_neg_padicUnitExponent p ht, ← zpow_neg, neg_neg]

theorem nnnorm_rpow_eq_ofReal_rpow {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) (s : ℝ) :
    (‖t‖₊ : ℝ≥0∞) ^ s = ENNReal.ofReal ((p : ℝ) ^ (-(padicUnitExponent p t : ℝ) * s)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have htn : (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) ^ (-(padicUnitExponent p t : ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_eq_zpow_neg_padicUnitExponent p ht,
      ← Real.rpow_intCast]
    push_cast
    rfl
  rw [htn, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp_pos _),
    ← Real.rpow_mul hp_pos.le]

theorem enorm_norm_rpow_neg_of_ne_zero {t : ℚ_[p]} (ht : t ≠ 0) (k : ℕ) :
    ‖(‖t‖ : ℝ) ^ (-(k : ℝ))‖ₑ = (‖t‖₊ : ℝ≥0∞) ^ (-(k : ℝ)) := by
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr ht)]

theorem enorm_norm_rpow_neg_le (t : ℚ_[p]) (k : ℕ) :
    ‖(‖t‖ : ℝ) ^ (-(k : ℝ))‖ₑ ≤ (‖t‖₊ : ℝ≥0∞) ^ (-(k : ℝ)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_neg : (-(k : ℝ)) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hk)
      simp [Real.zero_rpow hk_neg.ne, ENNReal.zero_rpow_of_neg hk_neg]
  · exact (enorm_norm_rpow_neg_of_ne_zero p ht k).le

end ShellShiftAndScaling

section QuasiMeasurePreservingAndMeasurability

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- For `padicUnitsPowMeasure p m`-a.e. $t \in (\mathbb{Z}_p^*)^m$, every coordinate $t_i$ lies
in $\mathbb{Z}_p^*$ (in particular $t_i \ne 0$ and $|t_i|_p \le 1$). -/
theorem ae_coord_mem_padicUnitsSet :
    ∀ᵐ t ∂(padicUnitsPowMeasure p m), ∀ i : Fin m, t i ∈ padicUnitsSet p := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hset : {t : Fin m → ℚ_[p] | ¬ t i ∈ padicUnitsSet p} =
      Set.univ.pi fun j ↦ if j = i then (padicUnitsSet p)ᶜ else Set.univ := by
    ext t
    simp [eq_comm]
  rw [padicUnitsPowMeasure_def, hset, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [padicUnitsMeasure_def, Measure.restrict_apply (measurableSet_padicUnitsSet p).compl]

/-- The product action $(t, \mathbf{x}) \mapsto t_i \mathbf{x}$ is quasi-measure-preserving from
$(\mathbb{Z}_p^*)^m \times \mathbb{Q}_p^n$ to $\mathbb{Q}_p^n$. -/
theorem quasiMeasurePreserving_smul (i : Fin m) :
    QuasiMeasurePreserving (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ z.1 i • z.2)
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) (padicVecHaar p n) := by
  have hmeas : Measurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ z.1 i • z.2) :=
    ((measurable_pi_apply i).comp measurable_fst).smul measurable_snd
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hzero : (fun t : Fin m → ℚ_[p] ↦
      padicVecHaar p n (Prod.mk t ⁻¹'
        ((fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ z.1 i • z.2) ⁻¹' s))) =ᵐ[
        padicUnitsPowMeasure p m] 0 := by
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    have hti : t i ≠ 0 := (ht i).1
    have hind : (Prod.mk t ⁻¹'
        ((fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ z.1 i • z.2) ⁻¹' s)).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) =
        fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t i • x) := by
      ext x
      by_cases hx : t i • x ∈ s <;> simp [hx]
    rw [Pi.zero_apply, ← lintegral_indicator_one (measurable_prodMk_left (hmeas hs)),
      Pi.one_def, hind,
      lintegral_comp_smul_padicVecHaar p n hti (s.indicator fun _ ↦ (1 : ℝ≥0∞)),
      ← Pi.one_def, lintegral_indicator_one hs, hs0, mul_zero]
  rw [lintegral_congr_ae hzero]
  simp only [Pi.zero_apply, lintegral_zero]

/-- The dual product action $(t, \mathbf{x}) \mapsto t_i^{-1} \mathbf{x}$ is
quasi-measure-preserving from $(\mathbb{Z}_p^*)^m \times \mathbb{Q}_p^n$ to $\mathbb{Q}_p^n$. -/
theorem quasiMeasurePreserving_inv_smul (i : Fin m) :
    QuasiMeasurePreserving (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ (z.1 i)⁻¹ • z.2)
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) (padicVecHaar p n) := by
  have hmeas :
      Measurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ (z.1 i)⁻¹ • z.2) :=
    ((measurable_pi_apply i).comp measurable_fst).inv.smul measurable_snd
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hzero : (fun t : Fin m → ℚ_[p] ↦
      padicVecHaar p n (Prod.mk t ⁻¹'
        ((fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ (z.1 i)⁻¹ • z.2) ⁻¹' s))) =ᵐ[
        padicUnitsPowMeasure p m] 0 := by
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    have hti : (t i)⁻¹ ≠ 0 := inv_ne_zero (ht i).1
    have hind : (Prod.mk t ⁻¹'
        ((fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ (z.1 i)⁻¹ • z.2) ⁻¹' s)).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) =
        fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((t i)⁻¹ • x) := by
      ext x
      by_cases hx : (t i)⁻¹ • x ∈ s <;> simp [hx]
    rw [Pi.zero_apply, ← lintegral_indicator_one (measurable_prodMk_left (hmeas hs)),
      Pi.one_def, hind,
      lintegral_comp_smul_padicVecHaar p n hti (s.indicator fun _ ↦ (1 : ℝ≥0∞)),
      ← Pi.one_def, lintegral_indicator_one hs, hs0, mul_zero]
  rw [lintegral_congr_ae hzero]
  simp only [Pi.zero_apply, lintegral_zero]

/-- Joint a.e. strong measurability of $(t, \mathbf{x}) \mapsto f(t_i \mathbf{x})$ with respect to
$(\mathbb{Z}_p^*)^m \otimes \mathbb{Q}_p^n$. -/
theorem aestronglyMeasurable_smul_prod {E : Type*} [TopologicalSpace E] (i : Fin m)
    {f : (Fin n → ℚ_[p]) → E} (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    AEStronglyMeasurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ f (z.1 i • z.2))
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul p n m i)

/-- Joint a.e. strong measurability of $(t, \mathbf{x}) \mapsto f(t_i^{-1} \mathbf{x})$ with
respect to $(\mathbb{Z}_p^*)^m \otimes \mathbb{Q}_p^n$. -/
theorem aestronglyMeasurable_inv_smul_prod {E : Type*} [TopologicalSpace E] (i : Fin m)
    {f : (Fin n → ℚ_[p]) → E} (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    AEStronglyMeasurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ f ((z.1 i)⁻¹ • z.2))
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_smul p n m i)

/-- Joint a.e. measurability of $(\mathbf{x}, t) \mapsto \left(\prod_{i=1}^m f_i(t_i \mathbf{x})
\right) \psi(t)$ with respect to $\mathbb{Q}_p^n \otimes (\mathbb{Z}_p^*)^m$. -/
theorem aemeasurable_hardyIntegrand_swap
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    AEMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (∏ i : Fin m, f i (z.2 i • z.1)) * ψ z.2)
      ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := by
  have hprod : AEMeasurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦
      (∏ i : Fin m, f i (z.1 i • z.2)) * ψ z.1)
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) := by
    refine AEMeasurable.mul ?_ hψ.comp_fst
    exact Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      (hf i).comp_quasiMeasurePreserving (quasiMeasurePreserving_smul p n m i)
  exact hprod.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := padicVecHaar p n)
      (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving

/-- Joint a.e. measurability of $(\mathbf{x}, t) \mapsto \left(\prod_{i=1}^m
f_i(t_i^{-1} \mathbf{x}) |t_i|_p^{-n}\right) \psi(t)$ with respect to
$\mathbb{Q}_p^n \otimes (\mathbb{Z}_p^*)^m$. -/
theorem aemeasurable_hardyDualIntegrand_swap
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    AEMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (∏ i : Fin m, f i ((z.2 i)⁻¹ • z.1) * (‖z.2 i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ z.2)
      ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := by
  have hnorm_swap : ∀ i : Fin m,
      AEMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (‖z.2 i‖₊ : ℝ≥0∞) ^ (-(n : ℝ)))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := fun i ↦
    ((ENNReal.continuous_coe.comp continuous_nnNorm).measurable.pow_const (-(n : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_snd) |>.aemeasurable
  have hsmul_swap : ∀ i : Fin m,
      AEMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦ f i ((z.2 i)⁻¹ • z.1))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := fun i ↦
    (((hf i).comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_smul p n m i)
      ).comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := padicVecHaar p n)
          (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving)
  have hfac : ∀ i : Fin m,
      AEMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        f i ((z.2 i)⁻¹ • z.1) * (‖z.2 i‖₊ : ℝ≥0∞) ^ (-(n : ℝ)))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) :=
    fun i ↦ (hsmul_swap i).mul (hnorm_swap i)
  exact (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ hfac i).mul hψ.comp_snd

theorem aemeasurable_padicMultilinearHardyENorm
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    AEMeasurable (padicMultilinearHardyENorm p n m ψ f) (padicVecHaar p n) :=
  (aemeasurable_hardyIntegrand_swap p n m hψ hf).lintegral_prod_right'

theorem aemeasurable_padicMultilinearHardyDualENorm
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    AEMeasurable (padicMultilinearHardyDualENorm p n m ψ f) (padicVecHaar p n) :=
  (aemeasurable_hardyDualIntegrand_swap p n m hψ hf).lintegral_prod_right'

theorem aestronglyMeasurable_hardyIntegrand_swap_real
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    AEStronglyMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (∏ i : Fin m, f i (z.2 i • z.1)) * (ψ z.2).toReal)
      ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := by
  have h1 : AEStronglyMeasurable (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦
      (∏ i : Fin m, f i (z.1 i • z.2)) * (ψ z.1).toReal)
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) := by
    refine AEStronglyMeasurable.mul ?_ hψ.ennreal_toReal.aestronglyMeasurable.comp_fst
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      aestronglyMeasurable_smul_prod p n m i (hf i)
  exact h1.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := padicVecHaar p n)
      (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving

theorem aestronglyMeasurable_hardyDualIntegrand_swap_real
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    AEStronglyMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (∏ i : Fin m, f i ((z.2 i)⁻¹ • z.1) * (‖z.2 i‖) ^ (-(n : ℝ))) * (ψ z.2).toReal)
      ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := by
  have hnorm_swap : ∀ i : Fin m,
      AEStronglyMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        (‖z.2 i‖ : ℝ) ^ (-(n : ℝ)))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := fun i ↦
    (continuous_norm.measurable.pow_const (-(n : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_snd) |>.aestronglyMeasurable
  have hsmul_swap : ∀ i : Fin m,
      AEStronglyMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦ f i ((z.2 i)⁻¹ • z.1))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) := fun i ↦
    (aestronglyMeasurable_inv_smul_prod p n m i (hf i)).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := padicVecHaar p n)
        (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving
  have hfac : ∀ i : Fin m,
      AEStronglyMeasurable (fun z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p]) ↦
        f i ((z.2 i)⁻¹ • z.1) * (‖z.2 i‖) ^ (-(n : ℝ)))
        ((padicVecHaar p n).prod (padicUnitsPowMeasure p m)) :=
    fun i ↦ (hsmul_swap i).mul (hnorm_swap i)
  exact (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hfac i).mul
    hψ.ennreal_toReal.aestronglyMeasurable.comp_snd

theorem aestronglyMeasurable_padicMultilinearHardy
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    AEStronglyMeasurable (padicMultilinearHardy p n m ψ f) (padicVecHaar p n) :=
  (aestronglyMeasurable_hardyIntegrand_swap_real p n m hψ hf).integral_prod_right'

theorem aestronglyMeasurable_padicMultilinearHardyDual
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    AEStronglyMeasurable (padicMultilinearHardyDual p n m ψ f) (padicVecHaar p n) :=
  (aestronglyMeasurable_hardyDualIntegrand_swap_real p n m hψ hf).integral_prod_right'

private lemma ae_swap_congr_of_coord {E G : Type*}
    (act : ℚ_[p] → (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]))
    (hqmp : ∀ i : Fin m, QuasiMeasurePreserving
      (fun z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ act (z.1 i) z.2)
      ((padicUnitsPowMeasure p m).prod (padicVecHaar p n)) (padicVecHaar p n))
    {f₁ f₂ : Fin m → (Fin n → ℚ_[p]) → E}
    (hf : ∀ i : Fin m, f₁ i =ᵐ[padicVecHaar p n] f₂ i)
    {ψ₁ ψ₂ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : ψ₁ =ᵐ[padicUnitsPowMeasure p m] ψ₂)
    (combine : (Fin m → E) → (Fin m → ℚ_[p]) → ℝ≥0∞ → G) :
    ∀ᵐ x ∂(padicVecHaar p n), ∀ᵐ t ∂(padicUnitsPowMeasure p m),
      combine (fun i ↦ f₁ i (act (t i) x)) t (ψ₁ t) =
        combine (fun i ↦ f₂ i (act (t i) x)) t (ψ₂ t) := by
  have hcoord : ∀ i : Fin m, ∀ᵐ z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p])
      ∂((padicUnitsPowMeasure p m).prod (padicVecHaar p n)),
      f₁ i (act (z.1 i) z.2) = f₂ i (act (z.1 i) z.2) :=
    fun i ↦ (hqmp i).ae (hf i)
  rw [← ae_all_iff] at hcoord
  have hψ_prod : ∀ᵐ z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p])
      ∂((padicUnitsPowMeasure p m).prod (padicVecHaar p n)), ψ₁ z.1 = ψ₂ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hψ
  have hprod_ae : ∀ᵐ z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p])
      ∂((padicUnitsPowMeasure p m).prod (padicVecHaar p n)),
      combine (fun i ↦ f₁ i (act (z.1 i) z.2)) z.1 (ψ₁ z.1) =
        combine (fun i ↦ f₂ i (act (z.1 i) z.2)) z.1 (ψ₂ z.1) := by
    filter_upwards [hcoord, hψ_prod] with z hfz hψz
    rw [hψz, show (fun i ↦ f₁ i (act (z.1 i) z.2)) = (fun i ↦ f₂ i (act (z.1 i) z.2))
      from funext hfz]
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := padicVecHaar p n)
      (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving.ae hprod_ae)

/-- A.e. congruence for `padicMultilinearHardyENorm`. -/
theorem padicMultilinearHardyENorm_congr_ae
    {ψ₁ ψ₂ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : ψ₁ =ᵐ[padicUnitsPowMeasure p m] ψ₂)
    {f₁ f₂ : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, f₁ i =ᵐ[padicVecHaar p n] f₂ i) :
    padicMultilinearHardyENorm p n m ψ₁ f₁ =ᵐ[padicVecHaar p n]
      padicMultilinearHardyENorm p n m ψ₂ f₂ := by
  filter_upwards [ae_swap_congr_of_coord p n m (fun c x ↦ c • x)
    (quasiMeasurePreserving_smul p n m) hf hψ
    (fun v _ w ↦ (∏ i : Fin m, v i) * w)] with x hx
  exact lintegral_congr_ae hx

/-- A.e. congruence for `padicMultilinearHardyDualENorm`. -/
theorem padicMultilinearHardyDualENorm_congr_ae
    {ψ₁ ψ₂ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : ψ₁ =ᵐ[padicUnitsPowMeasure p m] ψ₂)
    {f₁ f₂ : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, f₁ i =ᵐ[padicVecHaar p n] f₂ i) :
    padicMultilinearHardyDualENorm p n m ψ₁ f₁ =ᵐ[padicVecHaar p n]
      padicMultilinearHardyDualENorm p n m ψ₂ f₂ := by
  filter_upwards [ae_swap_congr_of_coord p n m (fun c x ↦ c⁻¹ • x)
    (quasiMeasurePreserving_inv_smul p n m) hf hψ
    (fun v t w ↦ (∏ i : Fin m, v i * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * w)] with x hx
  exact lintegral_congr_ae hx

/-- A.e. congruence for the Bochner operator `padicMultilinearHardy`. -/
theorem padicMultilinearHardy_congr_ae
    {ψ₁ ψ₂ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : ψ₁ =ᵐ[padicUnitsPowMeasure p m] ψ₂)
    {f₁ f₂ : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, f₁ i =ᵐ[padicVecHaar p n] f₂ i) :
    padicMultilinearHardy p n m ψ₁ f₁ =ᵐ[padicVecHaar p n]
      padicMultilinearHardy p n m ψ₂ f₂ := by
  filter_upwards [ae_swap_congr_of_coord p n m (fun c x ↦ c • x)
    (quasiMeasurePreserving_smul p n m) hf hψ
    (fun v _ w ↦ (∏ i : Fin m, v i) * w.toReal)] with x hx
  exact integral_congr_ae hx

/-- A.e. congruence for the Bochner dual operator `padicMultilinearHardyDual`. -/
theorem padicMultilinearHardyDual_congr_ae
    {ψ₁ ψ₂ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : ψ₁ =ᵐ[padicUnitsPowMeasure p m] ψ₂)
    {f₁ f₂ : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, f₁ i =ᵐ[padicVecHaar p n] f₂ i) :
    padicMultilinearHardyDual p n m ψ₁ f₁ =ᵐ[padicVecHaar p n]
      padicMultilinearHardyDual p n m ψ₂ f₂ := by
  filter_upwards [ae_swap_congr_of_coord p n m (fun c x ↦ c⁻¹ • x)
    (quasiMeasurePreserving_inv_smul p n m) hf hψ
    (fun v t w ↦ (∏ i : Fin m, v i * (‖t i‖) ^ (-(n : ℝ))) * w.toReal)] with x hx
  exact integral_congr_ae hx

theorem enorm_eq_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Real.norm_of_nonneg hx]

theorem enorm_finset_prod_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ‖∏ i ∈ s, g i‖ₑ = ∏ i ∈ s, ‖g i‖ₑ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, eNorm_mul, ih]

/-- Pointwise extended-norm domination of `padicMultilinearHardy` by
`padicMultilinearHardyENorm`. -/
theorem enorm_padicMultilinearHardy_le
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    ‖padicMultilinearHardy p n m ψ f x‖ₑ ≤
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  rw [eNorm_mul, enorm_finset_prod_real]
  exact mul_le_mul_right
    (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le) _

/-- Pointwise extended-norm domination of `padicMultilinearHardyDual` by
`padicMultilinearHardyDualENorm`. -/
theorem enorm_padicMultilinearHardyDual_le
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (f : Fin m → (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    ‖padicMultilinearHardyDual p n m ψ f x‖ₑ ≤
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  rw [eNorm_mul, enorm_finset_prod_real]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
    (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le)
  rw [eNorm_mul]
  exact mul_le_mul_right (enorm_norm_rpow_neg_le p (t i) n) _

/-- Equality between `‖padicMultilinearHardy p n m ψ f x‖ₑ` and
`padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x` for a.e. `x` when `f i` are
nonnegative, `ψ` is finite a.e., and the extended integral is finite a.e. -/
theorem enorm_padicMultilinearHardy_eq_of_nonneg
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hψ_fin : ∀ᵐ t ∂(padicUnitsPowMeasure p m), ψ t ≠ ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_meas : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hf_nn : ∀ i : Fin m, ∀ᵐ x ∂(padicVecHaar p n), 0 ≤ f i x)
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) :
    (fun x ↦ ‖padicMultilinearHardy p n m ψ f x‖ₑ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) := by
  have hprod := aestronglyMeasurable_hardyIntegrand_swap_real p n m hψ hf_meas
  have hnn_prod : ∀ᵐ z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p])
      ∂((padicUnitsPowMeasure p m).prod (padicVecHaar p n)),
      ∀ i : Fin m, 0 ≤ f i (z.1 i • z.2) := by
    rw [ae_all_iff]
    exact fun i ↦ (quasiMeasurePreserving_smul p n m i).ae (hf_nn i)
  have hnn_swap : ∀ᵐ z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p])
      ∂((padicVecHaar p n).prod (padicUnitsPowMeasure p m)),
      ∀ i : Fin m, 0 ≤ f i (z.2 i • z.1) :=
    (Measure.measurePreserving_swap (μ := padicVecHaar p n)
      (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving.ae hnn_prod
  filter_upwards [hprod.prodMk_left, Measure.ae_ae_of_ae_prod hnn_swap, hfin] with
    x hx_meas hx_nn hx_fin
  have hx_nn' : 0 ≤ᵐ[padicUnitsPowMeasure p m]
      fun t ↦ (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal := by
    filter_upwards [hx_nn] with t ht
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ ht i) ENNReal.toReal_nonneg
  have hx_int : Integrable (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal)
      (padicUnitsPowMeasure p m) := by
    refine ⟨hx_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
    rw [eNorm_mul, enorm_finset_prod_real]
    exact mul_le_mul_right
      (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le) _
  rw [padicMultilinearHardy, enorm_eq_ofReal_of_nonneg (integral_nonneg_of_ae hx_nn'),
    ofReal_integral_eq_lintegral_ofReal hx_int hx_nn']
  refine lintegral_congr_ae ?_
  filter_upwards [hψ_fin, hx_nn] with t hψt ht
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ ht i), ENNReal.ofReal_toReal hψt,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ht i]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (enorm_eq_ofReal_of_nonneg (ht i)).symm

/-- Equality between `‖padicMultilinearHardyDual p n m ψ f x‖ₑ` and
`padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x` for a.e. `x` when `f i` are
nonnegative, `ψ` is finite a.e., and the extended integral is finite a.e. -/
theorem enorm_padicMultilinearHardyDual_eq_of_nonneg
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hψ_fin : ∀ᵐ t ∂(padicUnitsPowMeasure p m), ψ t ≠ ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf_meas : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hf_nn : ∀ i : Fin m, ∀ᵐ x ∂(padicVecHaar p n), 0 ≤ f i x)
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) :
    (fun x ↦ ‖padicMultilinearHardyDual p n m ψ f x‖ₑ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) := by
  have hprod := aestronglyMeasurable_hardyDualIntegrand_swap_real p n m hψ hf_meas
  have hnn_prod : ∀ᵐ z : (Fin m → ℚ_[p]) × (Fin n → ℚ_[p])
      ∂((padicUnitsPowMeasure p m).prod (padicVecHaar p n)),
      ∀ i : Fin m, 0 ≤ f i ((z.1 i)⁻¹ • z.2) := by
    rw [ae_all_iff]
    exact fun i ↦ (quasiMeasurePreserving_inv_smul p n m i).ae (hf_nn i)
  have hnn_swap : ∀ᵐ z : (Fin n → ℚ_[p]) × (Fin m → ℚ_[p])
      ∂((padicVecHaar p n).prod (padicUnitsPowMeasure p m)),
      ∀ i : Fin m, 0 ≤ f i ((z.2 i)⁻¹ • z.1) :=
    (Measure.measurePreserving_swap (μ := padicVecHaar p n)
      (ν := padicUnitsPowMeasure p m)).quasiMeasurePreserving.ae hnn_prod
  filter_upwards [hprod.prodMk_left, Measure.ae_ae_of_ae_prod hnn_swap, hfin] with
    x hx_meas hx_nn hx_fin
  have hx_nn' : 0 ≤ᵐ[padicUnitsPowMeasure p m]
      fun t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) * (ψ t).toReal := by
    filter_upwards [hx_nn] with t ht
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (ht i) (Real.rpow_nonneg (norm_nonneg _) _)) ENNReal.toReal_nonneg
  have hx_int : Integrable (fun t ↦
      (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) * (ψ t).toReal)
      (padicUnitsPowMeasure p m) := by
    refine ⟨hx_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
    rw [eNorm_mul, enorm_finset_prod_real]
    refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
      (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le)
    rw [eNorm_mul]
    exact mul_le_mul_right (enorm_norm_rpow_neg_le p (t i) n) _
  rw [padicMultilinearHardyDual, enorm_eq_ofReal_of_nonneg (integral_nonneg_of_ae hx_nn'),
    ofReal_integral_eq_lintegral_ofReal hx_int hx_nn']
  refine lintegral_congr_ae ?_
  filter_upwards [hψ_fin, hx_nn, ae_coord_mem_padicUnitsSet p m] with t hψt ht htu
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (ht i) (Real.rpow_nonneg (norm_nonneg _) _)),
    ENNReal.ofReal_toReal hψt,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (ht i) (Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (ht i), ← enorm_eq_ofReal_of_nonneg (ht i),
    ← enorm_eq_ofReal_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    enorm_norm_rpow_neg_of_ne_zero p (htu i).1 n]

end QuasiMeasurePreservingAndMeasurability

section SphereMinkowskiHolderEstimates

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Helper: joint a.e. measurability on `ℤ × β` from slice-wise `AEMeasurable`. -/
theorem aemeasurable_uncurry_int {β : Type*} [MeasurableSpace β]
    (μ : Measure ℤ) (ν : Measure β) [SFinite ν] {G : ℤ → β → ℝ≥0∞}
    (hG : ∀ k : ℤ, AEMeasurable (G k) ν) :
    AEMeasurable (Function.uncurry G) (μ.prod ν) := by
  let Gmk : ℤ → β → ℝ≥0∞ := fun k ↦ (hG k).mk (G k)
  have hGmk_meas : Measurable (Function.uncurry Gmk) := by
    intro s hs
    have hunion : Function.uncurry Gmk ⁻¹' s = ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ (Gmk k ⁻¹' s) := by
      ext ⟨k, t⟩
      simp [Gmk]
    rw [hunion]
    exact MeasurableSet.iUnion fun k ↦
      (measurableSet_singleton k).prod ((hG k).measurable_mk hs)
  have hae : ∀ k : ℤ, ∃ N : Set β, {t : β | G k t ≠ Gmk k t} ⊆ N ∧ MeasurableSet N ∧ ν N = 0 :=
    fun k ↦ exists_measurable_superset_of_null (ae_iff.mp (hG k).ae_eq_mk)
  choose N hN_sub hN_meas hN_zero using hae
  refine ⟨Function.uncurry Gmk, hGmk_meas, ae_iff.mpr ?_⟩
  have hsub : {a : ℤ × β | Function.uncurry G a ≠ Function.uncurry Gmk a} ⊆
      ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ N k := by
    rintro ⟨k, t⟩ hkt
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_singleton k, hN_sub k hkt⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [Measure.prod_prod, hN_zero k, mul_zero]

private lemma aemeasurable_comp_smul_left {t : ℚ_[p]} (ht : t ≠ 0)
    {f : (Fin n → ℚ_[p]) → ℝ≥0∞} (hf : AEMeasurable f (padicVecHaar p n)) :
    AEMeasurable (fun x ↦ f (t • x)) (padicVecHaar p n) := by
  refine ⟨fun x ↦ hf.mk f (t • x), hf.measurable_mk.comp (measurable_const_smul t),
    ae_iff.mpr ?_⟩
  have hnull : (padicVecHaar p n) {x : Fin n → ℚ_[p] | f x ≠ hf.mk f x} = 0 :=
    ae_iff.mp hf.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hsub : {x : Fin n → ℚ_[p] | f (t • x) ≠ hf.mk f (t • x)} ⊆ (fun y ↦ t • y) ⁻¹' N :=
    fun x hx ↦ hN_sub hx
  refine measure_mono_null hsub ?_
  rw [← lintegral_indicator_one ((measurable_const_smul t) hN_meas)]
  have hind : ((fun y ↦ t • y) ⁻¹' N).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      fun x ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • x) := by
    ext x
    by_cases hx : t • x ∈ N <;> simp [hx]
  rw [Pi.one_def, hind,
    lintegral_comp_smul_padicVecHaar p n ht (N.indicator fun _ ↦ (1 : ℝ≥0∞)),
    ← Pi.one_def, lintegral_indicator_one hN_meas, hN_zero, mul_zero]

/-- **Sphere-wise Minkowski + Hölder + scaling bound for $H^{p, m}_\psi$** (`main.tex` lines
108–116 & 193–195):
$$\|H^{p, m}_\psi(f_1, \dots, f_m) \chi_{S_k}\|_{L^{Q_0}(\mathbb{Q}_p^n)} \le
\int_{(\mathbb{Z}_p^*)^m} \left(\prod_{i=1}^m |t_i|_p^{-n/Q_i}
\|f_i \chi_{S_{k - j_i(t)}}\|_{L^{Q_i}(\mathbb{Q}_p^n)}\right) \psi(t) \, dt.$$ -/
theorem eLpNorm_padicMultilinearHardyENorm_sphere_le
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n))
    (k : ℤ) :
    eLpNorm (padicMultilinearHardyENorm p n m ψ f) (ENNReal.ofReal Q₀)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ) / Q i) *
          eLpNorm (f i) (ENNReal.ofReal (Q i))
            ((padicVecHaar p n).restrict
              (padicOriginSphere p n (k - (padicUnitExponent p (t i) : ℤ))))) *
          ψ t ∂(padicUnitsPowMeasure p m) := by
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  have hQ₀_ne : ENNReal.ofReal Q₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hQ₀_pos
  have hQ₀_top : ENNReal.ofReal Q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hhardy_meas : AEStronglyMeasurable (padicMultilinearHardyENorm p n m ψ f)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    (aemeasurable_padicMultilinearHardyENorm p n m hψ hf).restrict.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQ₀_ne hQ₀_top hhardy_meas,
    ENNReal.toReal_ofReal hQ₀_pos.le]
  change (∫⁻ x in padicOriginSphere p n k,
      (padicMultilinearHardyENorm p n m ψ f x) ^ Q₀ ∂(padicVecHaar p n)) ^ (1 / Q₀) ≤ _
  simp_rw [padicMultilinearHardyENorm]
  let F : (Fin n → ℚ_[p]) → (Fin m → ℚ_[p]) → ℝ≥0∞ :=
    fun x t ↦ (∏ i : Fin m, f i (t i • x)) * ψ t
  have hF_meas : AEMeasurable (Function.uncurry F)
      (((padicVecHaar p n).restrict (padicOriginSphere p n k)).prod
        (padicUnitsPowMeasure p m)) :=
    (aemeasurable_hardyIntegrand_swap p n m hψ hf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmink :
      (∫⁻ x in padicOriginSphere p n k, (∫⁻ t, F x t ∂(padicUnitsPowMeasure p m)) ^ Q₀
        ∂(padicVecHaar p n)) ^ (1 / Q₀) ≤
      ∫⁻ t, (∫⁻ x in padicOriginSphere p n k, F x t ^ Q₀ ∂(padicVecHaar p n)) ^ (1 / Q₀)
        ∂(padicUnitsPowMeasure p m) :=
    TauCeti.lintegral_Lp_lintegral_le
      (μ := (padicVecHaar p n).restrict (padicOriginSphere p n k))
      (ν := padicUnitsPowMeasure p m) hF_meas hQ₀
  refine hmink.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
  have hFi : ∀ i : Fin m,
      AEMeasurable (fun x : Fin n → ℚ_[p] ↦ f i (t i • x) ^ Q i)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    fun i ↦ ((aemeasurable_comp_smul_left p n (ht i).1 (hf i)).restrict).pow_const _
  have hprod_meas : AEMeasurable (fun x : Fin n → ℚ_[p] ↦ (∏ i : Fin m, f i (t i • x)) ^ Q₀)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      (aemeasurable_comp_smul_left p n (ht i).1 (hf i)).restrict).pow_const _
  have hw_sum : ∑ i : Fin m, Q₀ / Q i = 1 := by
    have hdiv : ∀ i : Fin m, Q₀ / Q i = Q₀ * (1 / Q i) := fun i ↦ div_eq_mul_one_div Q₀ (Q i)
    simp_rw [hdiv, ← Finset.mul_sum, hsumQ, mul_one_div_cancel hQ₀_pos.ne']
  have hw_nn : ∀ i : Fin m, 0 ≤ Q₀ / Q i := fun i ↦ div_nonneg hQ₀_pos.le (hQ i).le
  have hholder :
      ∫⁻ x in padicOriginSphere p n k, (∏ i : Fin m, f i (t i • x)) ^ Q₀
        ∂(padicVecHaar p n) ≤
      ∏ i : Fin m, (∫⁻ x in padicOriginSphere p n k,
        f i (t i • x) ^ Q i ∂(padicVecHaar p n)) ^ (Q₀ / Q i) := by
    have hprod_eq : ∀ x, (∏ i : Fin m, f i (t i • x)) ^ Q₀ =
        ∏ i : Fin m, (f i (t i • x) ^ Q i) ^ (Q₀ / Q i) := by
      intro x
      rw [← ENNReal.prod_rpow_of_nonneg hQ₀_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (hQ i).ne']
    simp_rw [hprod_eq]
    exact ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun i _ ↦ hFi i)
      hw_sum (fun i _ ↦ hw_nn i)
  calc (∫⁻ x in padicOriginSphere p n k, ((∏ i : Fin m, f i (t i • x)) * ψ t) ^ Q₀
        ∂(padicVecHaar p n)) ^ (1 / Q₀)
    _ = ((∫⁻ x in padicOriginSphere p n k, (∏ i : Fin m, f i (t i • x)) ^ Q₀
          ∂(padicVecHaar p n)) * ψ t ^ Q₀) ^ (1 / Q₀) := by
        congr 1
        rw [← lintegral_mul_const'' _ hprod_meas]
        refine lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hQ₀_pos.le
    _ = (∫⁻ x in padicOriginSphere p n k, (∏ i : Fin m, f i (t i • x)) ^ Q₀
          ∂(padicVecHaar p n)) ^ (1 / Q₀) * ψ t := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hQ₀_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hQ₀_pos.ne', ENNReal.rpow_one]
    _ ≤ (∏ i : Fin m, (∫⁻ x in padicOriginSphere p n k,
          f i (t i • x) ^ Q i ∂(padicVecHaar p n)) ^ (Q₀ / Q i)) ^ (1 / Q₀) *
          ψ t := by
        gcongr
    _ = (∏ i : Fin m, (∫⁻ x in padicOriginSphere p n k,
          f i (t i • x) ^ Q i ∂(padicVecHaar p n)) ^ (1 / Q i)) * ψ t := by
        congr 1
        rw [← ENNReal.prod_rpow_of_nonneg (one_div_nonneg.mpr hQ₀_pos.le)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_one_div_cancel hQ₀_pos.ne', one_div]
    _ = (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ) / Q i) *
          eLpNorm (f i) (ENNReal.ofReal (Q i))
            ((padicVecHaar p n).restrict
              (padicOriginSphere p n (k - (padicUnitExponent p (t i) : ℤ))))) * ψ t := by
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hQi_ne : ENNReal.ofReal (Q i) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hQ i)
        have hQi_top : ENNReal.ofReal (Q i) ≠ ∞ := ENNReal.ofReal_ne_top
        have hscale := eLpNorm_comp_smul_padicOriginSphere p n (ht i).1
          (norm_eq_zpow_neg_padicUnitExponent p (ht i)) k (hQ i) (f i)
          (hf i).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQi_ne hQi_top
            (aemeasurable_comp_smul_left p n (ht i).1 (hf i)).restrict.aestronglyMeasurable,
          ENNReal.toReal_ofReal (hQ i).le] at hscale
        change (∫⁻ x in padicOriginSphere p n k, f i (t i • x) ^ Q i ∂(padicVecHaar p n)) ^
            (1 / Q i) = _ at hscale
        rw [hscale, nnnorm_rpow_eq_ofReal_rpow p (ht i)]
        congr 2
        push_cast
        ring_nf

/-- **Sphere-wise Minkowski + Hölder + scaling bound for $H^{p, m, *}_\psi$**:
$$\|H^{p, m, *}_\psi(f_1, \dots, f_m) \chi_{S_k}\|_{L^{Q_0}(\mathbb{Q}_p^n)} \le
\int_{(\mathbb{Z}_p^*)^m} \left(\prod_{i=1}^m |t_i|_p^{-n(1 - 1/Q_i)}
\|f_i \chi_{S_{k + j_i(t)}}\|_{L^{Q_i}(\mathbb{Q}_p^n)}\right) \psi(t) \, dt.$$ -/
theorem eLpNorm_padicMultilinearHardyDualENorm_sphere_le
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n))
    (k : ℤ) :
    eLpNorm (padicMultilinearHardyDualENorm p n m ψ f) (ENNReal.ofReal Q₀)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ) * (1 - 1 / Q i)) *
          eLpNorm (f i) (ENNReal.ofReal (Q i))
            ((padicVecHaar p n).restrict
              (padicOriginSphere p n (k + (padicUnitExponent p (t i) : ℤ))))) *
          ψ t ∂(padicUnitsPowMeasure p m) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  have hQ₀_ne : ENNReal.ofReal Q₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hQ₀_pos
  have hQ₀_top : ENNReal.ofReal Q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hhardy_meas : AEStronglyMeasurable (padicMultilinearHardyDualENorm p n m ψ f)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    (aemeasurable_padicMultilinearHardyDualENorm p n m hψ hf).restrict.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQ₀_ne hQ₀_top hhardy_meas,
    ENNReal.toReal_ofReal hQ₀_pos.le]
  change (∫⁻ x in padicOriginSphere p n k,
      (padicMultilinearHardyDualENorm p n m ψ f x) ^ Q₀ ∂(padicVecHaar p n)) ^ (1 / Q₀) ≤ _
  simp_rw [padicMultilinearHardyDualENorm]
  let F : (Fin n → ℚ_[p]) → (Fin m → ℚ_[p]) → ℝ≥0∞ :=
    fun x t ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t
  have hF_meas : AEMeasurable (Function.uncurry F)
      (((padicVecHaar p n).restrict (padicOriginSphere p n k)).prod
        (padicUnitsPowMeasure p m)) :=
    (aemeasurable_hardyDualIntegrand_swap p n m hψ hf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmink :
      (∫⁻ x in padicOriginSphere p n k, (∫⁻ t, F x t ∂(padicUnitsPowMeasure p m)) ^ Q₀
        ∂(padicVecHaar p n)) ^ (1 / Q₀) ≤
      ∫⁻ t, (∫⁻ x in padicOriginSphere p n k, F x t ^ Q₀ ∂(padicVecHaar p n)) ^ (1 / Q₀)
        ∂(padicUnitsPowMeasure p m) :=
    TauCeti.lintegral_Lp_lintegral_le
      (μ := (padicVecHaar p n).restrict (padicOriginSphere p n k))
      (ν := padicUnitsPowMeasure p m) hF_meas hQ₀
  refine hmink.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
  have hFi : ∀ i : Fin m,
      AEMeasurable (fun x : Fin n → ℚ_[p] ↦ f i ((t i)⁻¹ • x) ^ Q i)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    fun i ↦ ((aemeasurable_comp_smul_left p n (inv_ne_zero (ht i).1) (hf i)).restrict).pow_const _
  have hprod_meas :
      AEMeasurable (fun x : Fin n → ℚ_[p] ↦ (∏ i : Fin m, f i ((t i)⁻¹ • x)) ^ Q₀)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      (aemeasurable_comp_smul_left p n (inv_ne_zero (ht i).1) (hf i)).restrict).pow_const _
  have hw_sum : ∑ i : Fin m, Q₀ / Q i = 1 := by
    have hdiv : ∀ i : Fin m, Q₀ / Q i = Q₀ * (1 / Q i) := fun i ↦ div_eq_mul_one_div Q₀ (Q i)
    simp_rw [hdiv, ← Finset.mul_sum, hsumQ, mul_one_div_cancel hQ₀_pos.ne']
  have hw_nn : ∀ i : Fin m, 0 ≤ Q₀ / Q i := fun i ↦ div_nonneg hQ₀_pos.le (hQ i).le
  have hholder :
      ∫⁻ x in padicOriginSphere p n k, (∏ i : Fin m, f i ((t i)⁻¹ • x)) ^ Q₀
        ∂(padicVecHaar p n) ≤
      ∏ i : Fin m, (∫⁻ x in padicOriginSphere p n k,
        f i ((t i)⁻¹ • x) ^ Q i ∂(padicVecHaar p n)) ^ (Q₀ / Q i) := by
    have hprod_eq : ∀ x, (∏ i : Fin m, f i ((t i)⁻¹ • x)) ^ Q₀ =
        ∏ i : Fin m, (f i ((t i)⁻¹ • x) ^ Q i) ^ (Q₀ / Q i) := by
      intro x
      rw [← ENNReal.prod_rpow_of_nonneg hQ₀_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (hQ i).ne']
    simp_rw [hprod_eq]
    exact ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun i _ ↦ hFi i)
      hw_sum (fun i _ ↦ hw_nn i)
  calc (∫⁻ x in padicOriginSphere p n k,
        ((∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t) ^ Q₀
          ∂(padicVecHaar p n)) ^ (1 / Q₀)
    _ = ((∫⁻ x in padicOriginSphere p n k,
          (∏ i : Fin m, f i ((t i)⁻¹ • x)) ^ Q₀ ∂(padicVecHaar p n)) *
            ((∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t) ^ Q₀) ^ (1 / Q₀) := by
        congr 1
        rw [← lintegral_mul_const'' _ hprod_meas]
        refine lintegral_congr fun x ↦ ?_
        rw [Finset.prod_mul_distrib, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hQ₀_pos.le]
    _ = ((∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t) *
          (∫⁻ x in padicOriginSphere p n k, (∏ i : Fin m, f i ((t i)⁻¹ • x)) ^ Q₀
            ∂(padicVecHaar p n)) ^ (1 / Q₀) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hQ₀_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hQ₀_pos.ne', ENNReal.rpow_one, mul_comm]
    _ ≤ ((∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ))) * ψ t) *
          (∏ i : Fin m, (∫⁻ x in padicOriginSphere p n k,
            f i ((t i)⁻¹ • x) ^ Q i ∂(padicVecHaar p n)) ^ (Q₀ / Q i)) ^ (1 / Q₀) := by
        gcongr
    _ = (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ)) *
          (∫⁻ x in padicOriginSphere p n k,
            f i ((t i)⁻¹ • x) ^ Q i ∂(padicVecHaar p n)) ^ (1 / Q i)) * ψ t := by
        rw [← ENNReal.prod_rpow_of_nonneg (one_div_nonneg.mpr hQ₀_pos.le),
          mul_right_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        rw [← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_one_div_cancel hQ₀_pos.ne', one_div]
    _ = (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(n : ℝ) * (1 - 1 / Q i)) *
          eLpNorm (f i) (ENNReal.ofReal (Q i))
            ((padicVecHaar p n).restrict
              (padicOriginSphere p n (k + (padicUnitExponent p (t i) : ℤ))))) * ψ t := by
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hQi_ne : ENNReal.ofReal (Q i) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hQ i)
        have hQi_top : ENNReal.ofReal (Q i) ≠ ∞ := ENNReal.ofReal_ne_top
        have hscale := eLpNorm_comp_smul_padicOriginSphere p n (inv_ne_zero (ht i).1)
          (norm_inv_eq_zpow_padicUnitExponent p (ht i)) k (hQ i) (f i)
          (hf i).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQi_ne hQi_top
            (aemeasurable_comp_smul_left p n (inv_ne_zero (ht i).1)
              (hf i)).restrict.aestronglyMeasurable,
          ENNReal.toReal_ofReal (hQ i).le] at hscale
        change (∫⁻ x in padicOriginSphere p n k, f i ((t i)⁻¹ • x) ^ Q i
            ∂(padicVecHaar p n)) ^ (1 / Q i) = _ at hscale
        rw [hscale, ← mul_assoc]
        congr 1
        rw [nnnorm_rpow_eq_ofReal_rpow p (ht i), nnnorm_rpow_eq_ofReal_rpow p (ht i),
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le,
          ← Real.rpow_add hp_pos]
        congr 2
        push_cast
        ring

end SphereMinkowskiHolderEstimates

section PointwiseMultilinearity

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Coordinatewise additivity of `padicMultilinearHardy` at points of integrability. -/
theorem padicMultilinearHardy_update_add [DecidableEq (Fin m)]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ) (i : Fin m) (g₁ g₂ : (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p])
    (hint₁ : Integrable (fun t ↦ (∏ j, Function.update f i g₁ j (t j • x)) * (ψ t).toReal)
      (padicUnitsPowMeasure p m))
    (hint₂ : Integrable (fun t ↦ (∏ j, Function.update f i g₂ j (t j • x)) * (ψ t).toReal)
      (padicUnitsPowMeasure p m)) :
    padicMultilinearHardy p n m ψ (Function.update f i (g₁ + g₂)) x =
      padicMultilinearHardy p n m ψ (Function.update f i g₁) x +
        padicMultilinearHardy p n m ψ (Function.update f i g₂) x := by
  simp only [padicMultilinearHardy, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have split_prod : ∀ h : (Fin n → ℚ_[p]) → ℝ,
      (∏ j : Fin m, Function.update f i h j (t j • x)) =
        h (t i • x) * ∏ j ∈ Finset.univ.erase i, f j (t j • x) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update f i h j (t j • x)) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [split_prod (g₁ + g₂), split_prod g₁, split_prod g₂, Pi.add_apply]
  ring

/-- Coordinatewise homogeneity of `padicMultilinearHardy`. -/
theorem padicMultilinearHardy_update_smul [DecidableEq (Fin m)]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ) (i : Fin m) (c : ℝ) (g : (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardy p n m ψ (Function.update f i (c • g)) x =
      c * padicMultilinearHardy p n m ψ (Function.update f i g) x := by
  simp only [padicMultilinearHardy, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have split_prod : ∀ h : (Fin n → ℚ_[p]) → ℝ,
      (∏ j : Fin m, Function.update f i h j (t j • x)) =
        h (t i • x) * ∏ j ∈ Finset.univ.erase i, f j (t j • x) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update f i h j (t j • x)) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [split_prod (c • g), split_prod g, Pi.smul_apply, smul_eq_mul]
  ring

/-- Coordinatewise additivity of `padicMultilinearHardyDual` at points of integrability. -/
theorem padicMultilinearHardyDual_update_add [DecidableEq (Fin m)]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ) (i : Fin m) (g₁ g₂ : (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p])
    (hint₁ : Integrable (fun t ↦
        (∏ j, Function.update f i g₁ j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) * (ψ t).toReal)
      (padicUnitsPowMeasure p m))
    (hint₂ : Integrable (fun t ↦
        (∏ j, Function.update f i g₂ j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) * (ψ t).toReal)
      (padicUnitsPowMeasure p m)) :
    padicMultilinearHardyDual p n m ψ (Function.update f i (g₁ + g₂)) x =
      padicMultilinearHardyDual p n m ψ (Function.update f i g₁) x +
        padicMultilinearHardyDual p n m ψ (Function.update f i g₂) x := by
  simp only [padicMultilinearHardyDual, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have split_prod : ∀ h : (Fin n → ℚ_[p]) → ℝ,
      (∏ j : Fin m, Function.update f i h j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) =
        (h ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) *
          ∏ j ∈ Finset.univ.erase i, f j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ)) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update f i h j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ)))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [split_prod (g₁ + g₂), split_prod g₁, split_prod g₂, Pi.add_apply]
  ring

/-- Coordinatewise homogeneity of `padicMultilinearHardyDual`. -/
theorem padicMultilinearHardyDual_update_smul [DecidableEq (Fin m)]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ) (i : Fin m) (c : ℝ) (g : (Fin n → ℚ_[p]) → ℝ)
    (x : Fin n → ℚ_[p]) :
    padicMultilinearHardyDual p n m ψ (Function.update f i (c • g)) x =
      c * padicMultilinearHardyDual p n m ψ (Function.update f i g) x := by
  simp only [padicMultilinearHardyDual, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have split_prod : ∀ h : (Fin n → ℚ_[p]) → ℝ,
      (∏ j : Fin m, Function.update f i h j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) =
        (h ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) *
          ∏ j ∈ Finset.univ.erase i, f j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ)) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update f i h j ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ)))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [split_prod (c • g), split_prod g, Pi.smul_apply, smul_eq_mul]
  ring

end PointwiseMultilinearity

end Papers.arxiv_2003_02009
