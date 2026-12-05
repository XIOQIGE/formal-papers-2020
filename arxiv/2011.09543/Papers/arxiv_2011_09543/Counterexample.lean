module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.AsmpHpModels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Sharpness of the `o_{H^s}(ε)` Rate in Theorem 1

In Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543v2`, `draft_03.tex`), Theorem 1 asserts under Assumptions 1 and 2 (`s ≥ 1`)
that the solitary wave branch satisfies `V^ε = σ + o_{H^s}(ε)` — formalized verbatim as
`MainTheorem.main_theorem` via `MainTheorem.main_theorem_unconditional`.

This module establishes a sharpness remark showing that Assumptions 1 and 2 alone do **not**
imply the stronger quantitative power-law error estimate
`V^ε = σ + O_{H^s}(|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})` without an additional
bound on `ε^2 ‖T_ε(σ, σ, σ)‖_{H^s}` (such as the hypothesis in `MainTheorem.main_theorem_repaired`
or `MainTheorem.main_theorem_of_soliton_bound`).

At `s = 1`, taking the smooth ASMP symbol quadruple `(whithamM, asmpF, asmpG, asmpH)` (for which
`β = 0`, `sₕ = 0`, and `γ = 9 / 2`), we define a continuous `ℝ`-linear functional
`ceEll : H_e^1(ℝ) →L[ℝ] ℝ` via pairing in `L²(ℝ)` against the even real function
`g₀(x) = |x|^{-5/8} 1_{|x| ≥ 1} ∈ L²(ℝ)`, and set `ceT(f, g, h) := (ceEll f * ceEll g) • h`.

1. Since `‖S_ε^0 u‖_{H^0} = |ε|^{-1/2} ‖u‖_{H^0}`, we have `‖(ceT)_ε‖ ≤ ‖cePhi0‖^2 |ε|^{-1}`, and
   `ceEll(S_ε σ) = ∫ kdvSolitonFun (9/2) (ε x) g₀(x) dx = O(|ε|^{-3/8})`, so
   `|ε| ‖(ceT)_ε(σ, σ, σ)‖_{H^1} = O(|ε|^{1/4}) → 0`. Hence `ceT` satisfies Assumption 2 with
   `sₜ = 1 < 2` (and in particular satisfies Theorem 1's `V^ε = σ + o_{H^1}(ε)` conclusion).
2. On the other hand, for `0 < ε ≤ 1 / 16`, restricting the nonnegative integral to `[1, ε⁻¹]`
   gives `ceEll(S_ε σ) ≥ c₀ ε^{-3/8}`, so `ε^2 (ceT)_ε(σ, σ, σ) ≥ c₁ ε^{5/4} σ` in amplitude,
   leading to `‖Φ(σ, ε)‖_{H^1} ≥ c₂ ε^{5/4}` whereas the stronger power-law rate at
   `β = 0, sₕ = 0, sₜ = 1` would require `O(ε^{3/2} + ε^2)`. By the mean value theorem applied to
   `y ↦ Φ(y, ε)` around `σ`, no branch `V^ε` solving Eq. (1.3) can satisfy
   `‖V^ε - σ‖_{H^1} ≤ C (ε^{3/2} + ε^2)` on any interval `(0, ε₀)`.

## Main declarations

- `Papers.arxiv_2011_09543.ceEll`, `Papers.arxiv_2011_09543.ceT`:
  the pairing functional and bounded trilinear operator on `H_e^1(ℝ)`.
- `Papers.arxiv_2011_09543.isAdmissibleTrilinearOp_ceT`:
  verification of Assumption 2 (`IsAdmissibleTrilinearOp (9 / 2) 1 ceT`).
- `Papers.arxiv_2011_09543.main_theorem_literal_rate_false`:
  sharpness result showing Assumptions 1 and 2 alone do not force the stronger power-law rate
  `O_{H^s}(|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})`.
- `Papers.arxiv_2011_09543.main_theorem_literal_rate_false_twosided`:
  companion two-sided sharpness result in the signature of `main_theorem_repaired`.

## Source correspondence

- Assumption 2 and Theorem 1 (`draft_03.tex:773-802`): sharpness of `o_{H^s}(ε)` relative to
  power-law rates (`MainTheorem.main_theorem`, `MainTheorem.main_theorem_repaired`).
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology Metric
open scoped ENNReal BesselPotentialSpace FourierTransform Real Interval SchwartzMap

namespace Papers.arxiv_2011_09543

section CounterexampleConstruction

private def ceG0 (x : ℝ) : ℝ :=
  if 1 ≤ |x| then |x| ^ (-5 / 8 : ℝ) else 0

private lemma ceG0_nonneg (x : ℝ) : 0 ≤ ceG0 x := by
  unfold ceG0; split_ifs
  · exact Real.rpow_nonneg (abs_nonneg x) _
  · exact le_rfl

private lemma ceG0_even (x : ℝ) : ceG0 (-x) = ceG0 x := by
  simp [ceG0, abs_neg]

private lemma ceG0_measurable : Measurable ceG0 := by
  unfold ceG0
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    (continuous_abs.measurable.pow_const (-5 / 8 : ℝ)) measurable_const

private lemma ceG0_complex_aestronglyMeasurable :
    AEStronglyMeasurable (fun x : ℝ ↦ (ceG0 x : ℂ)) volume :=
  (Complex.continuous_ofReal.measurable.comp ceG0_measurable).aestronglyMeasurable

private lemma ceG0_memLp : MemLp (fun x : ℝ ↦ (ceG0 x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ceG0_complex_aestronglyMeasurable).mpr ?_
  let rpos : ℝ → ℝ := Set.indicator (Ioi 1) (fun x : ℝ ↦ x ^ (-5 / 4 : ℝ))
  have hrpos_int : Integrable rpos volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) zero_lt_one)
  have hrneg_int : Integrable (fun x : ℝ ↦ rpos (-x)) volume := hrpos_int.comp_neg
  have hmid_int : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hdom_int : Integrable (fun x : ℝ ↦
      rpos x + rpos (-x) + Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) x) volume :=
    (hrpos_int.add hrneg_int).add hmid_int
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖(ceG0 x : ℂ)‖ ^ 2) volume :=
    ((Complex.continuous_ofReal.measurable.comp ceG0_measurable).norm.pow_const
      2).aestronglyMeasurable
  refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
  have hnorm_eq : ‖‖(ceG0 x : ℂ)‖ ^ 2‖ = ceG0 x ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg (ceG0_nonneg x)]
  rw [hnorm_eq]
  have hr_nonneg : ∀ y : ℝ, 0 ≤ rpos y := fun y ↦ by
    dsimp [rpos]; rw [Set.indicator_apply]; split_ifs with hz
    · exact Real.rpow_nonneg (zero_le_one.trans hz.le) _
    · exact le_rfl
  have hm_nonneg : 0 ≤ Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) x := by
    rw [Set.indicator_apply]; split_ifs <;> positivity
  rcases lt_or_ge 1 x with hx1 | hx1
  · have hce : ceG0 x ^ 2 = x ^ (-5 / 4 : ℝ) := by
      have habs : |x| = x := abs_of_pos (zero_lt_one.trans hx1)
      have h1x : 1 ≤ x := hx1.le
      have hite : ceG0 x = x ^ (-5 / 8 : ℝ) := by
        unfold ceG0; rw [habs]; split_ifs; rfl
      rw [hite, ← Real.rpow_natCast (x ^ (-5 / 8 : ℝ)) 2,
        ← Real.rpow_mul (zero_lt_one.trans hx1).le]
      norm_num
    have hrp : rpos x = x ^ (-5 / 4 : ℝ) := by simp [rpos, hx1]
    linarith [hr_nonneg (-x), hm_nonneg]
  · rcases lt_or_ge x (-1) with hxm1 | hxm1
    · have hce : ceG0 x ^ 2 = (-x) ^ (-5 / 4 : ℝ) := by
        have hxpos : 0 < -x := by linarith
        have h1le : 1 ≤ -x := by linarith
        have habs : |x| = -x := abs_of_neg (by linarith)
        have hite : ceG0 x = (-x) ^ (-5 / 8 : ℝ) := by
          unfold ceG0; rw [habs]; split_ifs; rfl
        rw [hite, ← Real.rpow_natCast ((-x) ^ (-5 / 8 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
        norm_num
      have hrn : rpos (-x) = (-x) ^ (-5 / 4 : ℝ) := by
        dsimp [rpos]; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
      linarith [hr_nonneg x, hm_nonneg]
    · have hmem : x ∈ Icc (-1 : ℝ) 1 := ⟨hxm1, hx1⟩
      have hmid : Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hmem _
      have hle1 : ceG0 x ^ 2 ≤ 1 := by
        have hce1 : ceG0 x ≤ 1 := by
          unfold ceG0; split_ifs with h
          · exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
          · exact zero_le_one
        have hce0 : 0 ≤ ceG0 x := ceG0_nonneg x
        nlinarith
      linarith [hr_nonneg x, hr_nonneg (-x)]

private def cePhi0_H0 : H^{0}(ℝ) :=
  ofLp 0 (ceG0_memLp.toLp (fun x : ℝ ↦ (ceG0 x : ℂ)))

private lemma cePhi0_mem : cePhi0_H0 ∈ evenRealSubmodule 0 := by
  rw [mem_evenRealSubmodule_iff_ae_real_even le_rfl, BesselPotentialSpace.inclusion_self,
    cePhi0_H0, toLp_ofLp]
  have hae := ceG0_memLp.coeFn_toLp
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [hx, Complex.ofReal_im]
  · filter_upwards [hae, hqmp.ae_eq_comp hae] with x h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2, ceG0_even x]

private def cePhi0 : EvenRealBesselSpace 0 := ⟨cePhi0_H0, cePhi0_mem⟩

private lemma cePhi0_toLp_ae :
    ((cePhi0 : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (ceG0 x : ℂ) := by
  change (cePhi0_H0.toLp : ℝ → ℂ) =ᵐ[volume] _
  rw [cePhi0_H0, toLp_ofLp]
  exact ceG0_memLp.coeFn_toLp

/-- Continuous `ℝ`-linear functional `u ↦ ⟪φ₀, u⟫_{L²}` on `H_e^1(ℝ)`, where
`φ₀(x) = |x|^{-5/8} 1_{|x| ≥ 1} ∈ H_e^0(ℝ)`. -/
def ceEll : EvenRealBesselSpace 1 →L[ℝ] ℝ :=
  (innerSL ℝ cePhi0).comp (evenRealInclusion zero_le_one)

private lemma ceEll_apply (u : EvenRealBesselSpace 1) :
    ceEll u = inner ℝ cePhi0 (evenRealInclusion zero_le_one u) := rfl

private def ceBilin : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := EvenRealBesselSpace 1 →L[ℝ] ℝ)).flip ceEll).comp ceEll

private lemma ceBilin_apply (f g : EvenRealBesselSpace 1) :
    ceBilin f g = ceEll f * ceEll g := rfl

/-- Counterexample trilinear operator `ceT(f, g, h) := (ceEll f * ceEll g) • h` on `H_e^1(ℝ)`. -/
def ceT : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
    EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 :=
  (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace 1) ℝ
    (EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := EvenRealBesselSpace 1))).comp ceBilin

@[simp] theorem ceT_apply (f g h : EvenRealBesselSpace 1) :
    ceT f g h = (ceEll f * ceEll g) • h := by rfl

theorem rescaleTrilinear_ceT {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace 1) :
    rescaleTrilinear ceT hε f g h =
      (ceEll (evenRealDilation 1 hε f) * ceEll (evenRealDilation 1 hε g)) • h := by
  rw [rescaleTrilinear_apply, ceT_apply, map_smul, ← evenRealDilation_symm 1 hε,
    ContinuousLinearEquiv.symm_apply_apply]

end CounterexampleConstruction

section ScalingAndIntegrals

private lemma norm_evenRealDilation_zero {ε : ℝ} (hε : ε ≠ 0) (w : EvenRealBesselSpace 0) :
    ‖evenRealDilation 0 hε w‖ = |ε| ^ (-1 / 2 : ℝ) * ‖w‖ := by
  set lhsF : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 ((evenRealDilation 0 hε w : H^{0}(ℝ)).toLp)
  set rhsF : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (w : H^{0}(ℝ)).toLp
  have hae : (lhsF : ℝ → ℂ) =ᵐ[volume] (|ε|⁻¹ : ℝ) • fun ξ : ℝ ↦ rhsF (ε⁻¹ • ξ) := by
    filter_upwards [weightedFourierEquiv_evenRealDilation 0 hε w] with ξ hξ
    change lhsF ξ = (|ε|⁻¹ : ℝ) • rhsF (ε⁻¹ • ξ)
    dsimp [lhsF, rhsF]
    rw [hξ]
    simp only [zero_div, Real.rpow_zero, div_one, mul_one, inv_mul_eq_div]
  have hL : ‖evenRealDilation 0 hε w‖ = (eLpNorm (lhsF : ℝ → ℂ) 2 volume).toReal := by
    calc ‖evenRealDilation 0 hε w‖
        = ‖(evenRealDilation 0 hε w : H^{0}(ℝ))‖ := (Submodule.norm_coe _).symm
      _ = ‖weightedFourierEquiv 0 (evenRealDilation 0 hε w : H^{0}(ℝ))‖ :=
            ((weightedFourierEquiv 0).norm_map _).symm
      _ = (eLpNorm (lhsF : ℝ → ℂ) 2 volume).toReal := by
            rw [weightedFourierEquiv_apply, Lp.norm_def]
  have hR : ‖w‖ = (eLpNorm (rhsF : ℝ → ℂ) 2 volume).toReal := by
    calc ‖w‖
        = ‖(w : H^{0}(ℝ))‖ := (Submodule.norm_coe _).symm
      _ = ‖weightedFourierEquiv 0 (w : H^{0}(ℝ))‖ := ((weightedFourierEquiv 0).norm_map _).symm
      _ = (eLpNorm (rhsF : ℝ → ℂ) 2 volume).toReal := by
            rw [weightedFourierEquiv_apply, Lp.norm_def]
  have heLp : eLpNorm (lhsF : ℝ → ℂ) 2 volume =
      ENNReal.ofReal |ε|⁻¹ *
        (ENNReal.ofReal (|ε| ^ ((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) *
          eLpNorm (rhsF : ℝ → ℂ) 2 volume) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (inv_nonneg.mpr (abs_nonneg ε))]
    congr 1
    exact Measure.eLpNorm_comp_inv_smul volume (fun ξ ↦ rhsF ξ) hε 2
  rw [hL, heLp, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), Module.finrank_self, Nat.cast_one,
    ENNReal.toReal_ofNat, ← hR, ← mul_assoc]
  congr 1
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  calc |ε|⁻¹ * |ε| ^ (1 / 2 : ℝ) = |ε| ^ (-1 : ℝ) * |ε| ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one]
    _ = |ε| ^ (-1 + 1 / 2 : ℝ) := (Real.rpow_add habs_pos _ _).symm
    _ = |ε| ^ (-1 / 2 : ℝ) := by norm_num

private lemma abs_ceEll_evenRealDilation_le {ε : ℝ} (hε : ε ≠ 0) (f : EvenRealBesselSpace 1) :
    |ceEll (evenRealDilation 1 hε f)| ≤ ‖cePhi0‖ * |ε| ^ (-1 / 2 : ℝ) * ‖f‖ := by
  rw [ceEll_apply, evenRealInclusion_evenRealDilation zero_le_one hε f]
  have h1 : |inner ℝ cePhi0 (evenRealDilation 0 hε (evenRealInclusion zero_le_one f))| ≤
      ‖cePhi0‖ * ‖evenRealDilation 0 hε (evenRealInclusion zero_le_one f)‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖evenRealDilation 0 hε (evenRealInclusion zero_le_one f)‖ ≤
      |ε| ^ (-1 / 2 : ℝ) * ‖f‖ := by
    rw [norm_evenRealDilation_zero hε]
    exact mul_le_mul_of_nonneg_left (norm_evenRealInclusion_apply_le zero_le_one f) (by positivity)
  calc |inner ℝ cePhi0 (evenRealDilation 0 hε (evenRealInclusion zero_le_one f))|
      ≤ ‖cePhi0‖ * ‖evenRealDilation 0 hε (evenRealInclusion zero_le_one f)‖ := h1
    _ ≤ ‖cePhi0‖ * (|ε| ^ (-1 / 2 : ℝ) * ‖f‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖cePhi0‖ * |ε| ^ (-1 / 2 : ℝ) * ‖f‖ := by ring

private lemma ceEll_dilation_soliton_eq {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun x : ℝ ↦ kdvSolitonFun (9 / 2) (ε * x) * ceG0 x) volume ∧
      ceEll (evenRealDilation 1 hε (kdvSoliton (9 / 2) 1)) =
        ∫ x : ℝ, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x := by
  set ψ₀ : evenRealSchwartzSubmodule :=
    ⟨kdvSechSqSchwartz, kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule⟩
  set ψ_eps : 𝓢(ℝ, ℂ) :=
    (1 / 3 : ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε) : ℝ ≃L[ℝ] ℝ) kdvSechSqSchwartz
  have hψ_val (x : ℝ) : ψ_eps x = (kdvSolitonFun (9 / 2) (ε * x) : ℂ) := by
    change ((1 / 3 : ℝ) • kdvSechSqSchwartz (ε • x)) = _
    rw [kdvSechSqSchwartz_apply, Complex.real_smul, ← Complex.ofReal_mul, kdvSolitonFun_def]
    congr 1; simp only [smul_eq_mul]; ring
  have hsol_eq : evenRealInclusion zero_le_one (evenRealDilation 1 hε (kdvSoliton (9 / 2) 1)) =
      evenRealDilation 0 hε (kdvSoliton (9 / 2) 0) := by
    rw [evenRealInclusion_evenRealDilation zero_le_one hε, evenRealInclusion_kdvSoliton zero_le_one]
  have hdil_coe : ((evenRealDilation 0 hε (kdvSoliton (9 / 2) 0) : EvenRealBesselSpace 0) :
      H^{0}(ℝ)) = SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ_eps := by
    have hcoeff : (3 / (2 * (9 / 2 : ℝ))) = 1 / 3 := by norm_num
    rw [kdvSoliton_def, hcoeff, map_smul, kdvSechSqEvenReal_def, evenRealDilation_schwartz 0 hε ψ₀,
      ← map_smul (evenRealSchwartzToSpace 0), coe_evenRealSchwartzToSpace]
    rfl
  set ψLp : Lp ℂ 2 (volume : Measure ℝ) := ψ_eps.toLp 2
  have htoLp : ((evenRealDilation 0 hε (kdvSoliton (9 / 2) 0) : EvenRealBesselSpace 0) :
      H^{0}(ℝ)).toLp = ψLp := by
    rw [hdil_coe, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  have hint_inner : Integrable (fun x : ℝ ↦
      inner ℂ ((cePhi0 : H^{0}(ℝ)).toLp x) (ψLp x)) volume :=
    L2.integrable_inner ((cePhi0 : H^{0}(ℝ)).toLp) ψLp
  have hae_integrand : (fun x : ℝ ↦ (inner ℂ ((cePhi0 : H^{0}(ℝ)).toLp x)
        (ψLp x)).re) =ᵐ[volume]
      fun x : ℝ ↦ kdvSolitonFun (9 / 2) (ε * x) * ceG0 x := by
    filter_upwards [cePhi0_toLp_ae, ψ_eps.coeFn_toLp 2 volume] with x hx1 hx2
    have hψLp : ψLp x = (ψ_eps.toLp 2 : ℝ → ℂ) x := rfl
    rw [hx1, hψLp, hx2, hψ_val x, RCLike.inner_apply, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hint_real : Integrable (fun x : ℝ ↦ kdvSolitonFun (9 / 2) (ε * x) * ceG0 x) volume :=
    hint_inner.re.congr hae_integrand
  refine ⟨hint_real, ?_⟩
  rw [ceEll_apply, hsol_eq, evenRealInner_eq_re_inner]
  change (inner ℂ (cePhi0 : H^{0}(ℝ)).toLp
    ((evenRealDilation 0 hε (kdvSoliton (9 / 2) 0) : EvenRealBesselSpace 0) :
      H^{0}(ℝ)).toLp).re = _
  rw [htoLp, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re hint_inner]
  exact integral_congr_ae hae_integrand

private lemma kdvSechSq_le_four_exp_neg_abs (y : ℝ) :
    kdvSechSq y ≤ 4 * Real.exp (-|y|) := by
  have hcosh : Real.exp (|y| / 2) / 2 ≤ Real.cosh (y / 2) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (|y| / 2) ≤ Real.exp (y / 2) + Real.exp (-(y / 2)) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(y / 2))]
      · rw [abs_of_nonpos hy, neg_div]; linarith [Real.exp_pos (y / 2)]
    linarith
  have hexp_pos : 0 < Real.exp (|y| / 2) / 2 := by positivity
  have hinv : (Real.cosh (y / 2))⁻¹ ≤ 2 * Real.exp (-(|y| / 2)) := by
    have h1 : (Real.cosh (y / 2))⁻¹ ≤ (Real.exp (|y| / 2) / 2)⁻¹ :=
      inv_anti₀ hexp_pos hcosh
    have h2 : (Real.exp (|y| / 2) / 2)⁻¹ = 2 * Real.exp (-(|y| / 2)) := by
      rw [inv_div, Real.exp_neg]; ring
    exact h1.trans_eq h2
  have hsq := pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos _)).le hinv 2
  have hexp_sq : (2 * Real.exp (-(|y| / 2))) ^ 2 = 4 * Real.exp (-|y|) := by
    calc (2 * Real.exp (-(|y| / 2))) ^ 2
        = 4 * (Real.exp (-(|y| / 2)) * Real.exp (-(|y| / 2))) := by ring
      _ = 4 * Real.exp (-|y|) := by rw [← Real.exp_add]; ring_nf
  rw [kdvSechSq_def]
  exact hsq.trans_eq hexp_sq

private lemma integrable_kdvSolitonFun_mul_abs_rpow :
    Integrable (fun y : ℝ ↦ kdvSolitonFun (9 / 2) y * |y| ^ (-5 / 8 : ℝ)) volume := by
  let f : ℝ → ℝ := fun y ↦ kdvSolitonFun (9 / 2) y * |y| ^ (-5 / 8 : ℝ)
  have hf_nonneg (y : ℝ) : 0 ≤ f y := by
    dsimp [f]; rw [kdvSolitonFun_def]
    exact mul_nonneg (mul_nonneg (by norm_num) (kdvSechSq_nonneg _))
      (Real.rpow_nonneg (abs_nonneg y) _)
  let g1 : ℝ → ℝ := Set.indicator (Ioo 0 1) (fun y : ℝ ↦ (1 / 3 : ℝ) * y ^ (-5 / 8 : ℝ))
  let g2 : ℝ → ℝ := Set.indicator (Ioi 1) (fun y : ℝ ↦ (4 / 3 : ℝ) * Real.exp (-y))
  let g : ℝ → ℝ := fun y ↦
    g1 y + g1 (-y) + g2 y + g2 (-y) + Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) y
  have hg1_int : Integrable g1 volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < -5 / 8)).const_mul (1 / 3 : ℝ)
  have hg2_int : Integrable g2 volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
      (fun y _ ↦ by simp) measurableSet_Ioi |>.const_mul (4 / 3 : ℝ)
  have hg3_int : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hg_int : Integrable g volume :=
    (((hg1_int.add hg1_int.comp_neg).add hg2_int).add hg2_int.comp_neg).add hg3_int
  have hmeas_f : AEStronglyMeasurable f volume := by
    have hm1 : Continuous (kdvSolitonFun (9 / 2)) := by
      have heq : kdvSolitonFun (9 / 2) = fun y ↦ (1 / 3 : ℝ) * kdvSechSq y := by
        ext y; rw [kdvSolitonFun_def]; ring
      rw [heq]; exact continuous_const.mul (contDiff_kdvSechSq (n := 0)).continuous
    exact (hm1.measurable.mul
      (continuous_abs.measurable.pow_const (-5 / 8 : ℝ))).aestronglyMeasurable
  refine hg_int.mono' hmeas_f (.of_forall fun y ↦ ?_)
  have hfnorm : ‖f y‖ = f y := Real.norm_of_nonneg (hf_nonneg y)
  rw [hfnorm]
  have hg1_nn : ∀ z : ℝ, 0 ≤ g1 z := fun z ↦ by
    dsimp [g1]; rw [Set.indicator_apply]; split_ifs with hw
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hw.1.le _)
    · exact le_rfl
  have hg2_nn : ∀ z : ℝ, 0 ≤ g2 z := fun z ↦ by
    dsimp [g2]; rw [Set.indicator_apply]; split_ifs
    · exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    · exact le_rfl
  have hg3_nn : 0 ≤ Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) y := by
    rw [Set.indicator_apply]; split_ifs <;> positivity
  have hkdv_le1 (z : ℝ) : kdvSolitonFun (9 / 2) z ≤ 1 / 3 := by
    rw [kdvSolitonFun_def]
    have hq : kdvSechSq z ≤ 1 := by
      rw [kdvSechSq_def]
      have h0 : 0 ≤ (Real.cosh (z / 2))⁻¹ := (inv_pos.mpr (Real.cosh_pos _)).le
      have h1 : (Real.cosh (z / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      nlinarith
    linarith
  have hkdv_exp (z : ℝ) : kdvSolitonFun (9 / 2) z ≤ (4 / 3 : ℝ) * Real.exp (-|z|) := by
    rw [kdvSolitonFun_def]; linarith [kdvSechSq_le_four_exp_neg_abs z]
  by_cases hy0 : y = 0
  · subst hy0
    have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (by norm_num : (-5 / 8 : ℝ) ≠ 0)]
    linarith [hg1_nn 0, hg1_nn (-0), hg2_nn 0, hg2_nn (-0), hg3_nn]
  · by_cases hy1 : |y| = 1
    · have hmem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
      have hg3 : Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) y = 1 :=
        Set.indicator_of_mem hmem _
      have hf1 : f y ≤ 1 := by
        dsimp [f]; rw [hy1, Real.one_rpow, mul_one]; exact (hkdv_le1 y).trans (by norm_num)
      linarith [hg1_nn y, hg1_nn (-y), hg2_nn y, hg2_nn (-y)]
    · rcases lt_or_gt_of_ne hy1 with hlt | hgt
      · rcases lt_or_gt_of_ne hy0 with hneg | hpos
        · have hmem : -y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by rw [abs_of_neg hneg] at hlt; linarith⟩
          have hg1n : g1 (-y) = (1 / 3 : ℝ) * (-y) ^ (-5 / 8 : ℝ) := Set.indicator_of_mem hmem _
          have hf_le : f y ≤ g1 (-y) := by
            dsimp [f]; rw [hg1n, abs_of_neg hneg]
            exact mul_le_mul_of_nonneg_right (hkdv_le1 y) (Real.rpow_nonneg (by linarith) _)
          linarith [hg1_nn y, hg2_nn y, hg2_nn (-y), hg3_nn]
        · have hmem : y ∈ Ioo (0 : ℝ) 1 := ⟨hpos, by rw [abs_of_pos hpos] at hlt; linarith⟩
          have hg1p : g1 y = (1 / 3 : ℝ) * y ^ (-5 / 8 : ℝ) := Set.indicator_of_mem hmem _
          have hf_le : f y ≤ g1 y := by
            dsimp [f]; rw [hg1p, abs_of_pos hpos]
            exact mul_le_mul_of_nonneg_right (hkdv_le1 y) (Real.rpow_nonneg hpos.le _)
          linarith [hg1_nn (-y), hg2_nn y, hg2_nn (-y), hg3_nn]
      · rcases le_total 0 y with hy | hy
        · have hmem : y ∈ Ioi (1 : ℝ) := by rw [abs_of_nonneg hy] at hgt; exact hgt
          have hg2p : g2 y = (4 / 3 : ℝ) * Real.exp (-y) := Set.indicator_of_mem hmem _
          have hr1 : |y| ^ (-5 / 8 : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num)
          have hf_le : f y ≤ g2 y := by
            dsimp [f]; rw [hg2p]
            have hkdv_nn : 0 ≤ kdvSolitonFun (9 / 2) y := by
              rw [kdvSolitonFun_def]; exact mul_nonneg (by norm_num) (kdvSechSq_nonneg y)
            have h1 : f y ≤ kdvSolitonFun (9 / 2) y * 1 :=
              mul_le_mul_of_nonneg_left hr1 hkdv_nn
            rw [mul_one] at h1
            exact h1.trans (by simpa [abs_of_nonneg hy] using hkdv_exp y)
          linarith [hg1_nn y, hg1_nn (-y), hg2_nn (-y), hg3_nn]
        · have hmem : -y ∈ Ioi (1 : ℝ) := by rw [abs_of_nonpos hy] at hgt; exact hgt
          have hg2n : g2 (-y) = (4 / 3 : ℝ) * Real.exp (- -y) := Set.indicator_of_mem hmem _
          have hr1 : |y| ^ (-5 / 8 : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num)
          have hf_le : f y ≤ g2 (-y) := by
            dsimp [f]; rw [hg2n]
            have hkdv_nn : 0 ≤ kdvSolitonFun (9 / 2) y := by
              rw [kdvSolitonFun_def]; exact mul_nonneg (by norm_num) (kdvSechSq_nonneg y)
            have h1 : f y ≤ kdvSolitonFun (9 / 2) y * 1 :=
              mul_le_mul_of_nonneg_left hr1 hkdv_nn
            rw [mul_one] at h1
            exact h1.trans (by simpa [abs_of_nonpos hy] using hkdv_exp y)
          linarith [hg1_nn y, hg1_nn (-y), hg2_nn y, hg3_nn]

private lemma ceEll_dilation_soliton_upper_bound :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) →
      |ceEll (evenRealDilation 1 hε (kdvSoliton (9 / 2) 1))| ≤ C * |ε| ^ (-3 / 8 : ℝ) := by
  set I₀ := ∫ y : ℝ, kdvSolitonFun (9 / 2) y * |y| ^ (-5 / 8 : ℝ)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y ↦ by
    rw [kdvSolitonFun_def]
    exact mul_nonneg (mul_nonneg (by norm_num) (kdvSechSq_nonneg _))
      (Real.rpow_nonneg (abs_nonneg y) _)
  refine ⟨I₀, hI₀_nn, fun ε hε ↦ ?_⟩
  obtain ⟨hint, hce⟩ := ceEll_dilation_soliton_eq hε
  rw [hce]
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  have hpos_int : 0 ≤ ∫ x : ℝ, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x :=
    integral_nonneg fun x ↦ by
      rw [kdvSolitonFun_def]
      exact mul_nonneg (mul_nonneg (by norm_num) (kdvSechSq_nonneg _)) (ceG0_nonneg x)
  rw [abs_of_nonneg hpos_int]
  have hpt : ∀ x : ℝ, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x ≤
      |ε| ^ (5 / 8 : ℝ) * (kdvSolitonFun (9 / 2) (ε * x) * |ε * x| ^ (-5 / 8 : ℝ)) := fun x ↦ by
    have hk_nn : 0 ≤ kdvSolitonFun (9 / 2) (ε * x) := by
      rw [kdvSolitonFun_def]; exact mul_nonneg (by norm_num) (kdvSechSq_nonneg _)
    have hpow_le : ceG0 x ≤ |ε| ^ (5 / 8 : ℝ) * |ε * x| ^ (-5 / 8 : ℝ) := by
      unfold ceG0; split_ifs with h1
      · have hx_ne : x ≠ 0 := fun h0 ↦ by subst h0; norm_num at h1
        have hmul : |x| = |ε|⁻¹ * |ε * x| := by
          rw [abs_mul, ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]
        rw [hmul, Real.mul_rpow (inv_nonneg.mpr habs_pos.le) (abs_nonneg _),
          Real.inv_rpow habs_pos.le, ← Real.rpow_neg habs_pos.le]
        norm_num
      · exact mul_nonneg (Real.rpow_nonneg habs_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    calc kdvSolitonFun (9 / 2) (ε * x) * ceG0 x
        ≤ kdvSolitonFun (9 / 2) (ε * x) * (|ε| ^ (5 / 8 : ℝ) * |ε * x| ^ (-5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le hk_nn
      _ = |ε| ^ (5 / 8 : ℝ) * (kdvSolitonFun (9 / 2) (ε * x) * |ε * x| ^ (-5 / 8 : ℝ)) := by ring
  have hint_sc : Integrable (fun x : ℝ ↦
      |ε| ^ (5 / 8 : ℝ) * (kdvSolitonFun (9 / 2) (ε * x) * |ε * x| ^ (-5 / 8 : ℝ))) volume :=
    (integrable_kdvSolitonFun_mul_abs_rpow.comp_mul_left' hε).const_mul _
  have hmono := integral_mono hint hint_sc hpt
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ kdvSolitonFun (9 / 2) y * |y| ^ (-5 / 8 : ℝ)) ε, smul_eq_mul, abs_inv] at hmono
  calc ∫ x : ℝ, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x
      ≤ |ε| ^ (5 / 8 : ℝ) * (|ε|⁻¹ * I₀) := hmono
    _ = I₀ * (|ε| ^ (5 / 8 : ℝ) * |ε| ^ (-1 : ℝ)) := by rw [← Real.rpow_neg_one]; ring
    _ = I₀ * |ε| ^ (-3 / 8 : ℝ) := by
        rw [← Real.rpow_add habs_pos]; norm_num

private lemma ceEll_dilation_soliton_lower_bound :
    ∃ c₀ > 0, ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ 1 / 16 →
      c₀ * ε ^ (-3 / 8 : ℝ) ≤ ceEll (evenRealDilation 1 hε.ne' (kdvSoliton (9 / 2) 1)) := by
  set c₀ : ℝ := (1 / 3 : ℝ) * kdvSechSq 1 * (4 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]; exact mul_pos (mul_pos (by norm_num) (kdvSechSq_pos 1)) (by norm_num)
  refine ⟨c₀, hc₀, fun ε hε hε16 ↦ ?_⟩
  have hε0 : ε ≠ 0 := hε.ne'
  obtain ⟨hint, hce⟩ := ceEll_dilation_soliton_eq hε.ne'
  rw [hce]
  have h1le_inv : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε]; linarith
  have hset_le : ∫ x in Icc (1 : ℝ) ε⁻¹, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x ≤
      ∫ x : ℝ, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x :=
    setIntegral_le_integral hint (.of_forall fun x ↦ by
      dsimp only [Pi.zero_apply]
      rw [kdvSolitonFun_def]
      exact mul_nonneg (mul_nonneg (by norm_num) (kdvSechSq_nonneg _)) (ceG0_nonneg x))
  have hint_pow : IntegrableOn (fun x : ℝ ↦ ((1 / 3 : ℝ) * kdvSechSq 1) * x ^ (-5 / 8 : ℝ))
      (Icc (1 : ℝ) ε⁻¹) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le h1le_inv]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -5 / 8)).const_mul _
  have hmono_set : ∫ x in Icc (1 : ℝ) ε⁻¹, ((1 / 3 : ℝ) * kdvSechSq 1) * x ^ (-5 / 8 : ℝ) ≤
      ∫ x in Icc (1 : ℝ) ε⁻¹, kdvSolitonFun (9 / 2) (ε * x) * ceG0 x := by
    refine setIntegral_mono_on hint_pow hint.integrableOn measurableSet_Icc fun x hx ↦ ?_
    have hx1 : 1 ≤ x := hx.1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hce_x : ceG0 x = x ^ (-5 / 8 : ℝ) := by
      have habs : |x| = x := abs_of_pos hxpos
      simp [ceG0, habs, hx1]
    have hsech : kdvSechSq 1 ≤ kdvSechSq (ε * x) := by
      have harg : |ε * x / 2| ≤ |1 / 2| := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
        have hmx : ε * x ≤ 1 := by
          calc ε * x ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left hx.2 hε.le
            _ = 1 := mul_inv_cancel₀ hε0
        linarith
      have hc := Real.cosh_le_cosh.mpr harg
      have hcp : 0 < Real.cosh (ε * x / 2) := Real.cosh_pos _
      have hinv := inv_anti₀ hcp hc
      rw [kdvSechSq_def, kdvSechSq_def]
      exact pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos _)).le hinv 2
    rw [hce_x, kdvSolitonFun_def]
    have h13 : (3 / (2 * (9 / 2 : ℝ))) = 1 / 3 := by norm_num
    rw [h13]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsech (by norm_num))
      (Real.rpow_nonneg hxpos.le _)
  have heval : ∫ x in Icc (1 : ℝ) ε⁻¹, ((1 / 3 : ℝ) * kdvSechSq 1) * x ^ (-5 / 8 : ℝ) =
      ((1 / 3 : ℝ) * kdvSechSq 1) * ((8 / 3 : ℝ) * ((ε⁻¹) ^ (3 / 8 : ℝ) - 1)) := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h1le_inv,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -5 / 8))]
    congr 1; norm_num; ring
  have hexp_ge : 2 ≤ (ε⁻¹) ^ (3 / 8 : ℝ) := by
    have h16 : (16 : ℝ) ≤ ε⁻¹ := by
      calc (16 : ℝ) = (1 / 16 : ℝ)⁻¹ := by norm_num
        _ ≤ ε⁻¹ := inv_anti₀ hε hε16
    have h2_eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16_eq, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := h2_eq
      _ ≤ (16 : ℝ) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (ε⁻¹) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hdiff_ge : (1 / 2 : ℝ) * ε ^ (-3 / 8 : ℝ) ≤ (ε⁻¹) ^ (3 / 8 : ℝ) - 1 := by
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at hexp_ge
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
    linarith only [hexp_ge]
  have hlow : c₀ * ε ^ (-3 / 8 : ℝ) ≤
      ((1 / 3 : ℝ) * kdvSechSq 1) * ((8 / 3 : ℝ) * ((ε⁻¹) ^ (3 / 8 : ℝ) - 1)) := by
    dsimp [c₀]
    calc (1 / 3 : ℝ) * kdvSechSq 1 * (4 / 3 : ℝ) * ε ^ (-3 / 8 : ℝ)
        = (1 / 3 : ℝ) * kdvSechSq 1 * ((8 / 3 : ℝ) * ((1 / 2 : ℝ) * ε ^ (-3 / 8 : ℝ))) := by ring
      _ ≤ (1 / 3 : ℝ) * kdvSechSq 1 * ((8 / 3 : ℝ) * ((ε⁻¹) ^ (3 / 8 : ℝ) - 1)) := by
          gcongr; exact (mul_pos (by norm_num) (kdvSechSq_pos 1)).le
  exact hlow.trans (heval.symm.trans_le (hmono_set.trans hset_le))

/-- `ceT` satisfies Assumption 2 on `H_e^1(ℝ)` with `sₜ = 1 < 2` and `γ = 9 / 2`. -/
theorem isAdmissibleTrilinearOp_ceT :
    IsAdmissibleTrilinearOp (9 / 2) 1 ceT := by
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨‖cePhi0‖ ^ 2, sq_nonneg _, fun ε hε _ ↦ ?_⟩, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_ceT hε, norm_smul, Real.norm_eq_abs, abs_mul]
    have hf := abs_ceEll_evenRealDilation_le hε f
    have hg := abs_ceEll_evenRealDilation_le hε g
    have habs_pos : 0 < |ε| := abs_pos.mpr hε
    have hpows : |ε| ^ (-1 / 2 : ℝ) * |ε| ^ (-1 / 2 : ℝ) = |ε| ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add habs_pos]; norm_num
    calc |ceEll (evenRealDilation 1 hε f)| * |ceEll (evenRealDilation 1 hε g)| * ‖h‖
        ≤ (‖cePhi0‖ * |ε| ^ (-1 / 2 : ℝ) * ‖f‖) *
            (‖cePhi0‖ * |ε| ^ (-1 / 2 : ℝ) * ‖g‖) * ‖h‖ := by gcongr
      _ = ‖cePhi0‖ ^ 2 * (|ε| ^ (-1 / 2 : ℝ) * |ε| ^ (-1 / 2 : ℝ)) * ‖f‖ * ‖g‖ * ‖h‖ := by ring
      _ = ‖cePhi0‖ ^ 2 * |ε| ^ (-(1 : ℝ)) * ‖f‖ * ‖g‖ * ‖h‖ := by rw [hpows]
  · obtain ⟨C, hC, hup⟩ := ceEll_dilation_soliton_upper_bound
    set σ := kdvSoliton (9 / 2) 1
    have hlim : Tendsto (fun ε : ℝ ↦ (C ^ 2 * ‖σ‖) * |ε| ^ (1 / 4 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ |ε| ^ (1 / 4 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
        have ht := ((continuous_abs.tendsto (0 : ℝ)).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).mono_left
            (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
        simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using ht
      simpa using h0.const_mul (C ^ 2 * ‖σ‖)
    refine squeeze_zero' (Eventually.of_forall fun ε ↦ by split_ifs <;> positivity) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε, rescaleTrilinear_ceT hε, norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 := hup ε hε
    have habs_pos : 0 < |ε| := abs_pos.mpr hε
    have hpows : |ε| * (|ε| ^ (-3 / 8 : ℝ) * |ε| ^ (-3 / 8 : ℝ)) = |ε| ^ (1 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one |ε|]
      rw [← Real.rpow_add habs_pos, ← Real.rpow_add habs_pos]; norm_num
    calc |ε| * (|ceEll (evenRealDilation 1 hε σ)| * |ceEll (evenRealDilation 1 hε σ)| * ‖σ‖)
        ≤ |ε| * ((C * |ε| ^ (-3 / 8 : ℝ)) * (C * |ε| ^ (-3 / 8 : ℝ)) * ‖σ‖) := by gcongr
      _ = (C ^ 2 * ‖σ‖) * (|ε| * (|ε| ^ (-3 / 8 : ℝ) * |ε| ^ (-3 / 8 : ℝ))) := by ring
      _ = (C ^ 2 * ‖σ‖) * |ε| ^ (1 / 4 : ℝ) := by rw [hpows]

end ScalingAndIntegrals

section CounterexampleProof

private lemma invSqDiffScaledOpEps_asmp_sub_le {ξ₁ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ 0 0)
    (u : EvenRealBesselSpace 1) :
    ∃ C_J ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) →
      ‖invSqDiffScaledOpEps hA 1 hε u -
        (3 : ℝ) • ((physBesselEquiv 1 2).symm
          (evenRealInclusion (by norm_num : (1 : ℝ) - 2 ≤ 1) u))‖ ≤ C_J * ε ^ 2 := by
  obtain ⟨C_D, hC_D, hD⟩ := exists_norm_invDiffScaledOp_sub_le hA 1
  obtain ⟨C_S, hC_S, hS⟩ := exists_norm_invSumOpEps_le hA 1
  obtain ⟨C_Sdiff, hC_Sdiff, hSdiff⟩ := exists_norm_physBessel_inv_two_invSumOp_sub_sq_le hA 1
  set Jinv : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 :=
    (physBesselEquiv 1 2).symm.toContinuousLinearMap.comp
      (evenRealInclusion (by norm_num : (1 : ℝ) - 2 ≤ 1))
  have hcM : -2 / iteratedDeriv 2 whithamM 0 = 6 := by
    rw [iteratedDeriv_two_whithamM_zero]; norm_num
  have hcsum : (2 * whithamM 0)⁻¹ = (1 / 2 : ℝ) := by
    rw [whithamM_zero]; norm_num
  refine ⟨C_D * C_S * ‖u‖ + 6 * C_Sdiff * ‖u‖, by positivity, fun ε hε ↦ ?_⟩
  set Sε := invSumOpEps hA 1 ε
  set Dε := invDiffScaledOpEps hA 1 hε
  have hsplit : invSqDiffScaledOpEps hA 1 hε u - (3 : ℝ) • Jinv u =
      (Dε - (6 : ℝ) • Jinv) (Sε u) +
        (6 : ℝ) • (Jinv.comp
          (Sε - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace 1))) u := by
    have hcomm : Sε (Jinv u) = Jinv (Sε u) :=
      invSumOpEps_physBessel_inv_two_comm hA 1 ε u
    rw [invSqDiffScaledOpEps_apply]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul, smul_sub, smul_smul]
    norm_num; abel
  have ht1 : ‖(Dε - (6 : ℝ) • Jinv) (Sε u)‖ ≤ C_D * ε ^ 2 * (C_S * ‖u‖) := by
    have h1 := (Dε - (-2 / iteratedDeriv 2 whithamM 0) • Jinv).le_of_opNorm_le (hD ε hε) (Sε u)
    rw [hcM] at h1
    have h2 := Sε.le_of_opNorm_le (hS ε) u
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_D.le (sq_nonneg ε)))
  have ht2 : ‖(6 : ℝ) • (Jinv.comp
      (Sε - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace 1))) u‖ ≤
      6 * (C_Sdiff * ε ^ 2 * ‖u‖) := by
    have h1 := (Jinv.comp
      (Sε - (2 * whithamM 0)⁻¹ • ContinuousLinearMap.id ℝ _)).le_of_opNorm_le (hSdiff ε) u
    rw [hcsum] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  change ‖invSqDiffScaledOpEps hA 1 hε u - (3 : ℝ) • Jinv u‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma phiMap_ceT_soliton_lower_bound {ξ₁ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ 0 0) :
    ∃ c₂ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
        c₂ * ε ^ (5 / 4 : ℝ) ≤
          ‖phiMap hA le_rfl (by norm_num : (0 : ℝ) / 2 ≤ 1) ceT
            (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1) ε‖ := by
  have hs1 : (1 : ℝ) ≤ 1 := le_rfl
  have hs_sh : (0 : ℝ) / 2 ≤ 1 := by norm_num
  have hγ : gamma whithamM asmpF asmpG asmpH = 9 / 2 := asmp_gamma_eq
  set σ : EvenRealBesselSpace 1 := kdvSoliton (9 / 2) 1
  set Jinvσ : EvenRealBesselSpace 1 :=
    (physBesselEquiv 1 2).symm (evenRealInclusion (by norm_num : (1 : ℝ) - 2 ≤ 1) σ)
  have hJinvσ_ne : (3 : ℝ) • Jinvσ ≠ 0 := by
    refine smul_ne_zero (by norm_num) ?_
    intro h0
    have hinc0 : evenRealInclusion (by norm_num : (1 : ℝ) - 2 ≤ 1) σ = 0 :=
      (physBesselEquiv 1 2).symm.injective
        (h0.trans (map_zero (physBesselEquiv 1 2).symm).symm)
    exact kdvSoliton_ne_zero (by norm_num : (9 / 2 : ℝ) ≠ 0) 1
      (evenRealInclusion_injective (by norm_num : (1 : ℝ) - 2 ≤ 1)
        (hinc0.trans (map_zero (evenRealInclusion (by norm_num : (1 : ℝ) - 2 ≤ 1))).symm))
  set m : ℝ := ‖(3 : ℝ) • Jinvσ‖
  have hm_pos : 0 < m := norm_pos_iff.mpr hJinvσ_ne
  obtain ⟨c₀, hc₀, hce_low⟩ := ceEll_dilation_soliton_lower_bound
  obtain ⟨C_J, hC_J, hJ_sub⟩ := invSqDiffScaledOpEps_asmp_sub_le hA σ
  have hZeroT : IsAdmissibleTrilinearOp (gamma whithamM asmpF asmpG asmpH) 0
      (0 : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
        EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1) := by
    rw [isAdmissibleTrilinearOp_iff]
    refine ⟨by norm_num, ⟨0, le_rfl, fun ε hε _ ↦ ?_⟩, ?_⟩
    · have h0T : rescaleTrilinear (0 : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
          EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1) hε = 0 := by
        ext f g h; simp [rescaleTrilinear_apply]
      rw [h0T, ContinuousLinearMap.opNorm_zero]
      simp
    · have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      split_ifs <;> simp [rescaleTrilinear_apply]
  obtain ⟨C₀, hC₀, hphi0⟩ := exists_norm_phiMap_soliton_le hA hs1 (by norm_num : (0 : ℝ) ≤ 2) hZeroT
  set c₂ : ℝ := (1 / 4 : ℝ) * m * c₀ ^ 2
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₂, hc₂, ?_⟩
  have h_pow_tend : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_id.tendsto (0 : ℝ)).rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using ht
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (min (1 / 16 : ℝ) 1) :=
    Ioo_mem_nhdsGT (by positivity)
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, C_J * ε ^ 2 ≤ (1 / 2 : ℝ) * m := by
    have ht : Tendsto (fun ε : ℝ ↦ C_J * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have ht := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa using ht
      simpa using hsq.const_mul C_J
    exact ht (Iic_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * m))
  have hev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, C₀ * ε ^ (1 / 4 : ℝ) ≤ c₂ :=
    (h_pow_tend.const_mul C₀) (Iic_mem_nhds (by simpa using hc₂ : C₀ * 0 < c₂))
  filter_upwards [hev1, hev2, hev3] with ε h1 h2 h3
  have hε_pos : 0 < ε := h1.1
  have hε0 : ε ≠ 0 := hε_pos.ne'
  have hε16 : ε ≤ 1 / 16 := h1.2.le.trans (min_le_left _ _)
  have hε1 : |ε| ≤ 1 := by
    rw [abs_of_pos hε_pos]; exact h1.2.le.trans (min_le_right _ _)
  have hEll := hce_low ε hε_pos hε16
  have hJnorm : (1 / 2 : ℝ) * m ≤ ‖invSqDiffScaledOpEps hA 1 hε0 σ‖ := by
    have htri := norm_le_norm_sub_add ((3 : ℝ) • Jinvσ) (invSqDiffScaledOpEps hA 1 hε0 σ)
    have hsub := hJ_sub ε hε0
    rw [norm_sub_rev] at htri
    dsimp [m, Jinvσ] at *; linarith only [htri, hsub, h2]
  have hT_eq : invSqDiffScaledOpEps hA 1 hε0 ((ε ^ 2) • rescaleTrilinear ceT hε0 σ σ σ) =
      (ε ^ 2 * (ceEll (evenRealDilation 1 hε0 σ)) ^ 2) • invSqDiffScaledOpEps hA 1 hε0 σ := by
    rw [rescaleTrilinear_ceT hε0, smul_smul, map_smul]; congr 1; ring
  have hT_low : 2 * c₂ * ε ^ (5 / 4 : ℝ) ≤
      ‖invSqDiffScaledOpEps hA 1 hε0 ((ε ^ 2) • rescaleTrilinear ceT hε0 σ σ σ)‖ := by
    rw [hT_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg _))]
    have hsq_ell : c₀ ^ 2 * ε ^ (-3 / 4 : ℝ) ≤ (ceEll (evenRealDilation 1 hε0 σ)) ^ 2 := by
      have hpow2 := pow_le_pow_left₀ (mul_nonneg hc₀.le (Real.rpow_nonneg hε_pos.le _)) hEll 2
      have hexp2 : (c₀ * ε ^ (-3 / 8 : ℝ)) ^ 2 = c₀ ^ 2 * ε ^ (-3 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (ε ^ (-3 / 8 : ℝ)) 2, ← Real.rpow_mul hε_pos.le]
        congr 2; norm_num
      exact hexp2 ▸ hpow2
    have hpow_eps : ε ^ 2 * ε ^ (-3 / 4 : ℝ) = ε ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε_pos]; norm_num
    have hc_prod : (c₀ ^ 2 * (1 / 2 : ℝ) * m) * ε ^ (5 / 4 : ℝ) ≤
        (ε ^ 2 * (ceEll (evenRealDilation 1 hε0 σ)) ^ 2) *
          ‖invSqDiffScaledOpEps hA 1 hε0 σ‖ := by
      calc (c₀ ^ 2 * (1 / 2 : ℝ) * m) * ε ^ (5 / 4 : ℝ)
          = (ε ^ 2 * (c₀ ^ 2 * ε ^ (-3 / 4 : ℝ))) * ((1 / 2 : ℝ) * m) := by
              rw [← hpow_eps]; ring
        _ ≤ (ε ^ 2 * (ceEll (evenRealDilation 1 hε0 σ)) ^ 2) *
              ‖invSqDiffScaledOpEps hA 1 hε0 σ‖ := by gcongr
    exact (by dsimp [c₂]; ring : 2 * c₂ * ε ^ (5 / 4 : ℝ) =
      (c₀ ^ 2 * (1 / 2 : ℝ) * m) * ε ^ (5 / 4 : ℝ)).symm ▸ hc_prod
  have hphi_split : phiMap hA hs1 hs_sh ceT σ ε =
      phiMap hA hs1 hs_sh 0 σ ε -
        invSqDiffScaledOpEps hA 1 hε0 ((ε ^ 2) • rescaleTrilinear ceT hε0 σ σ σ) := by
    rw [phiMap_of_ne_zero hA hs1 hs_sh ceT hε0 hε1, phiMap_of_ne_zero hA hs1 hs_sh 0 hε0 hε1]
    have h0tr : rescaleTrilinear (0 : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
        EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1) hε0 σ σ σ = 0 := by
      simp [rescaleTrilinear_apply]
    rw [h0tr, smul_zero, add_zero, map_add]
    abel
  have hphi0_le : ‖phiMap hA hs1 hs_sh 0 σ ε‖ ≤ c₂ * ε ^ (5 / 4 : ℝ) := by
    have hσ_eq : kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1 = σ := by
      rw [hγ]
    have h0tr : rescaleTrilinear (0 : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
        EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1) hε0
        (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1)
        (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1)
        (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1) = 0 := by
      simp [rescaleTrilinear_apply]
    have hbd1 : ‖phiMap hA hs1 hs_sh 0
        (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1) ε‖ ≤ C₀ * ε ^ (3 / 2 : ℝ) := by
      have h1 := hphi0 ε hε0 hε1
      have hexp0 : (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = (3 : ℝ) / 2 := by norm_num
      have hrhs : |ε| ^ ((3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ))) +
          ε ^ 2 * ‖rescaleTrilinear (0 : EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1 →L[ℝ]
            EvenRealBesselSpace 1 →L[ℝ] EvenRealBesselSpace 1) hε0
            (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1)
            (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1)
            (kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1)‖ = ε ^ (3 / 2 : ℝ) := by
        rw [h0tr, norm_zero, abs_of_pos hε_pos, hexp0]; ring
      exact h1.trans_eq (congrArg (C₀ * ·) hrhs)
    rw [hσ_eq] at hbd1
    have hexp_split : ε ^ ((3 : ℝ) / 2) = ε ^ (1 / 4 : ℝ) * ε ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hε_pos]; congr 1; norm_num
    calc ‖phiMap hA hs1 hs_sh 0 σ ε‖
        ≤ C₀ * ε ^ (3 / 2 : ℝ) := hbd1
      _ = (C₀ * ε ^ (1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) := by rw [hexp_split]; ring
      _ ≤ c₂ * ε ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hε_pos.le _)
  have htri : ‖invSqDiffScaledOpEps hA 1 hε0 ((ε ^ 2) • rescaleTrilinear ceT hε0 σ σ σ)‖ ≤
      ‖phiMap hA hs1 hs_sh ceT σ ε‖ + ‖phiMap hA hs1 hs_sh 0 σ ε‖ := by
    have hrev : invSqDiffScaledOpEps hA 1 hε0 ((ε ^ 2) • rescaleTrilinear ceT hε0 σ σ σ) =
        phiMap hA hs1 hs_sh 0 σ ε - phiMap hA hs1 hs_sh ceT σ ε := by
      rw [hphi_split, sub_sub_cancel]
    rw [hrev]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hfinal : c₂ * ε ^ (5 / 4 : ℝ) ≤ ‖phiMap hA hs1 hs_sh ceT σ ε‖ := by
    linarith only [hT_low, htri, hphi0_le]
  have hσ_eq : σ = kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1 := by
    rw [hγ]
  exact hσ_eq ▸ hfinal

/-- **Sharpness witness for the power-law rate**: there exist admissible symbols `(M, F, G, H)`
(`IsAdmissibleSymbolQuadruple`, `β = 0`, `sₕ = 0`) and an admissible trilinear operator `T`
(`IsAdmissibleTrilinearOp`, `s = 1`, `sₜ = 1 < 2`) such that no branch `V : ℝ → H_e^1(ℝ)` solving
Eq. (1.3) on any right neighborhood `(0, ε₀)` can satisfy the stronger power-law error bound
`‖V ε - σ‖_{H^1} ≤ C (|ε|^{(3 - 2β)/(2 - β)} + |ε|^{4 - 2 max(sₕ, sₜ)})` (while the branch
constructed by `main_theorem` still satisfies Theorem 1's `V^ε = σ + o_{H^1}(ε)` estimate). -/
theorem main_theorem_literal_rate_false :
    ∃ (M F G H : ℝ → ℝ) (ξ₁ β sₕ s sₜ : ℝ)
      (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (hs1 : 1 ≤ s)
      (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
        EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s),
      IsAdmissibleTrilinearOp (gamma M F G H) sₜ T ∧
      ¬ ∃ (ε₀ : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ 0 ≤ C ∧
        (∀ ε ∈ Set.Ioo 0 ε₀,
          (hε : ε ≠ 0) →
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤
            C * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ))) := by
  obtain ⟨ξ₁, _hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_asmp
  have hs1 : (1 : ℝ) ≤ 1 := le_rfl
  have hs_sh : (0 : ℝ) / 2 ≤ 1 := by norm_num
  have hγ : gamma whithamM asmpF asmpG asmpH = 9 / 2 := asmp_gamma_eq
  have hceT : IsAdmissibleTrilinearOp (gamma whithamM asmpF asmpG asmpH) 1 ceT := by
    rw [hγ]; exact isAdmissibleTrilinearOp_ceT
  refine ⟨whithamM, asmpF, asmpG, asmpH, ξ₁, 0, 0, 1, 1, hA, hs1, ceT, hceT, ?_⟩
  rintro ⟨ε₀, V, C, hε₀, hC, hVprop⟩
  set σ : EvenRealBesselSpace 1 := kdvSoliton (gamma whithamM asmpF asmpG asmpH) 1
  have hD_cont := continuousAt_phiVertDeriv hA hs1 (by norm_num : (0 : ℝ) < 2) hceT
  set K : ℝ := ‖phiVertDeriv hA hs1 hs_sh ceT σ 0‖ + 1
  have hK_pos : 0 < K := by positivity
  have hD_nhds : {p : ℝ × EvenRealBesselSpace 1 |
      ‖phiVertDeriv hA hs1 hs_sh ceT p.2 p.1‖ ≤ K} ∈ 𝓝 (0, σ) := by
    have hball : Metric.ball (phiVertDeriv hA hs1 hs_sh ceT σ 0) 1 ∈
        𝓝 (phiVertDeriv hA hs1 hs_sh ceT σ 0) :=
      Metric.ball_mem_nhds _ one_pos
    filter_upwards [hD_cont.preimage_mem_nhds hball] with p hp
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hp
    have htri := norm_le_norm_sub_add (phiVertDeriv hA hs1 hs_sh ceT p.2 p.1)
      (phiVertDeriv hA hs1 hs_sh ceT σ 0)
    change ‖phiVertDeriv hA hs1 hs_sh ceT p.2 p.1‖ ≤ K
    linarith
  rw [nhds_prod_eq, mem_prod_iff] at hD_nhds
  rcases hD_nhds with ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hs₂
  obtain ⟨c₂, hc₂_pos, hev_low⟩ := phiMap_ceT_soliton_lower_bound hA
  have h_pow_tend : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_id.tendsto (0 : ℝ)).rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using ht
  have hev_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (min (min ε₀ 1) δ₁) :=
    Ioo_mem_nhdsGT (by positivity)
  have hev_ball : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * (ε ^ (3 / 2 : ℝ) + ε ^ 2) < δ₂ := by
    have ht : Tendsto (fun ε : ℝ ↦ C * (ε ^ (3 / 2 : ℝ) + ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have ht_aux := ((continuous_id.tendsto (0 : ℝ)).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using ht_aux
      have h2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have ht := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa using ht
      simpa using (h1.add h2).const_mul C
    exact ht (Iio_mem_nhds hδ₂_pos)
  have hev_contra : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * K * C * ε ^ (1 / 4 : ℝ) < c₂ :=
    (h_pow_tend.const_mul (2 * K * C))
      (Iio_mem_nhds (by simpa using hc₂_pos : 2 * K * C * 0 < c₂))
  obtain ⟨ε, hε_mem, hε_ball, hε_low, hε_contra⟩ :=
    (hev_eps.and (hev_ball.and (hev_low.and hev_contra))).exists
  have hε_pos : 0 < ε := hε_mem.1
  have hε0 : ε ≠ 0 := hε_pos.ne'
  have hε1 : |ε| ≤ 1 := by
    rw [abs_of_pos hε_pos]; exact hε_mem.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_eps0 : ε ∈ Set.Ioo 0 ε₀ :=
    ⟨hε_pos, hε_mem.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_s1 : ε ∈ s₁ := hδ₁_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_mem.2.trans_le (min_le_right _ _))
  obtain ⟨hsol, hrate⟩ := hVprop ε hε_eps0 hε0
  have hrate' : ‖V ε - σ‖ ≤ C * (ε ^ (3 / 2 : ℝ) + ε ^ 2) := by
    simpa only [show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num,
      show (4 - 2 * max (0 : ℝ) 1) = 2 by norm_num, Real.rpow_two, abs_of_pos hε_pos] using hrate
  have hV_mem_ball : V ε ∈ Metric.ball σ δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hrate'.trans_lt hε_ball
  have hphi_V_zero : phiMap hA hs1 hs_sh ceT (V ε) ε = 0 :=
    (solvesSolitaryEq_iff_phiMap_zero hA hs1 hs_sh ceT hε0 hε1 (V ε)).mp
      ((solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 hs_sh ceT _ _).mp hsol)
  have hmvt : ‖phiMap hA hs1 hs_sh ceT σ ε - phiMap hA hs1 hs_sh ceT (V ε) ε‖ ≤
      K * ‖σ - V ε‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (E := EvenRealBesselSpace 1) (G := EvenRealBesselSpace 1)
      (f := fun y ↦ phiMap hA hs1 hs_sh ceT y ε)
      (f' := fun y ↦ phiVertDeriv hA hs1 hs_sh ceT y ε)
      (s := Metric.ball σ δ₂)
      (fun y _ ↦ (hasFDerivAt_phiMap hA hs1 hs_sh ceT y ε).hasFDerivWithinAt)
      (fun y hy ↦ by
        have hm := hs₁₂ (mk_mem_prod hε_s1 (hδ₂_sub hy))
        simpa only [Set.mem_ofPred_eq] using hm)
      (convex_ball σ δ₂) hV_mem_ball (Metric.mem_ball_self hδ₂_pos)
  rw [hphi_V_zero, sub_zero, norm_sub_rev σ (V ε)] at hmvt
  have hlow := hε_low
  have hε_sq_le : ε ^ 2 ≤ ε ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos (abs_of_pos hε_pos ▸ hε1) (by norm_num)
  have hexp_split : ε ^ (3 / 2 : ℝ) = ε ^ (1 / 4 : ℝ) * ε ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hε_pos]; congr 1; norm_num
  have hup : ‖phiMap hA hs1 hs_sh ceT σ ε‖ ≤ (2 * K * C * ε ^ (1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) := by
    calc ‖phiMap hA hs1 hs_sh ceT σ ε‖ ≤ K * ‖V ε - σ‖ := hmvt
      _ ≤ K * (C * (ε ^ (3 / 2 : ℝ) + ε ^ 2)) := mul_le_mul_of_nonneg_left hrate' hK_pos.le
      _ ≤ K * (C * (ε ^ (3 / 2 : ℝ) + ε ^ (3 / 2 : ℝ))) := by gcongr
      _ = (2 * K * C * ε ^ (1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) := by
          rw [hexp_split]; ring
  have hchain : c₂ * ε ^ (5 / 4 : ℝ) ≤ (2 * K * C * ε ^ (1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) :=
    hlow.trans hup
  have heps54_pos : 0 < ε ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hε_pos _
  have hle := le_of_mul_le_mul_right hchain heps54_pos
  linarith only [hle, hε_contra]

/-- Companion two-sided sharpness witness in the full statement format of
`main_theorem_repaired`. -/
theorem main_theorem_literal_rate_false_twosided :
    ∃ (M F G H : ℝ → ℝ) (ξ₁ β sₕ s sₜ : ℝ)
      (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (hs1 : 1 ≤ s)
      (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
        EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s),
      IsAdmissibleTrilinearOp (gamma M F G H) sₜ T ∧
      ¬ ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
        V 0 = kdvSoliton (gamma M F G H) s ∧
        ContinuousAt V 0 ∧
        (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
            SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
              ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
          ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤
            C * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ))) := by
  obtain ⟨M, F, G, H, ξ₁, β, sₕ, s, sₜ, hA, hs1, T, hT, hneg⟩ :=
    main_theorem_literal_rate_false
  refine ⟨M, F, G, H, ξ₁, β, sₕ, s, sₜ, hA, hs1, T, hT, ?_⟩
  rintro ⟨ε₀, _r, V, C, hε₀, _, _, hC, _, _, hprop⟩
  apply hneg
  refine ⟨ε₀, V, C, hε₀, hC, fun ε hε_mem hε0 ↦ ?_⟩
  obtain ⟨hsol, _, hrate⟩ := hprop ε ⟨by linarith [hε_mem.1], hε_mem.2⟩ hε0
  exact ⟨hsol, hrate⟩

end CounterexampleProof

end Papers.arxiv_2011_09543

end
