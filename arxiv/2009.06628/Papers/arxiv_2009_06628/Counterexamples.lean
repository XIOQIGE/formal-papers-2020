module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_06628.Forcing
public import Papers.arxiv_2009_06628.RBVMS

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Intended-Domain Non-Vacuity and Source-Errata Counterexamples

Constructs the canonical open unit square `unitSquare ⊆ ℝ²` and establishes, under standard Lean
axioms:

* Joint intended-domain non-vacuity of `IsSemiDiscreteCHNSSolution` together with all regularity,
  boundedness, no-vertical-flux, and Lipschitz hypotheses of `advection_estimate`,
  `energy_law_quartic`, and `energy_stability_poly` (`nonvacuous_semiDiscreteCHNSSolution`),
  realized by a non-trivial hydrostatic equilibrium with genuinely unequal phase densities and
  viscosities.
* Joint intended-domain non-vacuity of `IsRBVMSDiscreteSolution`
  (`nonvacuous_rbvmsDiscreteSolution`) on `unitSquare` with genuinely unequal densities and
  viscosities, wired strong residuals vanishing a.e., and strictly positive stabilization
  parameters.
* Compiling counterexamples anchored to `unitSquare` for all six compiled source discrepancies:
  genuine Sobolev / `C^∞` carrier counterexamples for Errata 1–3 and 5–6, and algebraic
  time-step / denominator-sign counterexamples anchored to `(volume unitSquare).toReal` and
  `alpha` for Erratum 4:
  1. `counterexample_energy_functional_grouping` (`eqn:energy_functional`, gravitational grouping);
  2. `counterexample_viscous_dissipation_sqrt` (Lemma 6 display `√η̃` vs. `η̃`);
  3. `counterexample_viscous_dissipation_no_grad` (Theorem 1 `energy_law` missing `∇`);
  4. `counterexample_timestep_condition_literal` & `counterexample_timestep_alpha_sign`
     (`eqn:timestep_condition_thr` missing `²` on `L_{v,max}` and `|·|` on `α`);
  5. `counterexample_forcing_aside_literal` (Proposition 2 `prop:forcing_aside` swapped indices);
  6. `counterexample_strong_forcing_literal` (Corollary 1 `Strong equivalence of forcing`).
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Canonical test domain: the open unit square `(0, 1)² ⊆ ℝ²` -/

/-- The canonical open unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

@[simp]
lemma mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev sqSet : Set R2 := (unitSquare : Set R2)
private abbrev μSq : Measure R2 := volume.restrict sqSet

private def euclid2EquivProd : R2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_euclid2EquivProd :
    MeasurePreserving euclid2EquivProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma euclid2EquivProd_symm_apply (p : ℝ × ℝ) (i : Fin 2) :
    euclid2EquivProd.symm p i = if i = 0 then p.1 else p.2 := by
  fin_cases i <;> rfl

private lemma euclid2EquivProd_symm_continuous :
    Continuous (fun p : ℝ × ℝ ↦ euclid2EquivProd.symm p) := by
  have hlin : (fun p : ℝ × ℝ ↦ euclid2EquivProd.symm p) = fun p ↦
      p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext p i; fin_cases i <;> simp [euclid2EquivProd_symm_apply]
  rw [hlin]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma euclid2EquivProd_preimage_square :
    euclid2EquivProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (unitSquare : Set R2) := by
  ext x; rfl

/-- The open unit square has Lebesgue measure `1`. -/
theorem volume_unitSquare :
    volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [← euclid2EquivProd_preimage_square,
    volume_preserving_euclid2EquivProd.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    mul_one]

/-- The open unit square is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquare :
    IsBounded (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_ball (x := (0 : R2)) (r := 2)).subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_unitSquare_iff] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖x 0‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2]
    have h1 : ‖x 1‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.2.1, hx.2.2]
    linarith
  nlinarith [norm_nonneg x]

private lemma volume_unitSquare_lt_top : volume sqSet < ⊤ := by
  rw [volume_unitSquare]; exact ENNReal.one_lt_top

private lemma isFiniteMeasure_unitSquare : IsFiniteMeasure μSq :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]; exact ENNReal.one_lt_top⟩

private lemma w1p_value_zero : W1p.value (0 : W1p volume unitSquare 2) = 0 := by
  rw [← W1p.valueL_apply, map_zero]

private lemma w1p_zero_val_ae :
    W1p.value (0 : W1p volume unitSquare 2) =ᵐ[μSq] fun _ ↦ (0 : ℝ) := by
  rw [w1p_value_zero]; exact Lp.coeFn_zero ℝ 2 _

private lemma w1p_zero_grad_ae (i : Fin 2) :
    w1pPartialDerivL i (0 : W1p volume unitSquare 2) =ᵐ[μSq] fun _ ↦ (0 : ℝ) := by
  rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _

private lemma setIntegral_zero_of_ae {f : R2 → ℝ} (hf : f =ᵐ[μSq] fun _ ↦ (0 : ℝ)) :
    ∫ x in sqSet, f x = 0 :=
  (integral_congr_ae hf).trans (by simp)

private lemma l2Inner_zero_of_ae {f g : R2 → ℝ} (hg : g =ᵐ[μSq] fun _ ↦ (0 : ℝ)) :
    l2Inner unitSquare f g = 0 := by
  rw [l2Inner_def]; exact setIntegral_zero_of_ae (hg.mono fun x hx ↦ by simp [hx])

private lemma setIntegral_unitSquare_eq (f : R2 → ℝ) :
    ∫ x in sqSet, f x = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f (euclid2EquivProd.symm p) := by
  dsimp only [sqSet]; rw [← euclid2EquivProd_preimage_square]
  simpa using volume_preserving_euclid2EquivProd.setIntegral_preimage_emb
    euclid2EquivProd.measurableEmbedding (fun p ↦ f (euclid2EquivProd.symm p))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

private lemma setIntegral_unitSquare_yCoord :
    ∫ x in sqSet, yCoord (by decide : 1 < 2) x = 1 / 2 := by
  rw [setIntegral_unitSquare_eq]
  have hfun : (fun p : ℝ × ℝ ↦ yCoord (by decide : 1 < 2) (euclid2EquivProd.symm p)) =
      fun p ↦ p.2 := by
    ext p; rw [yCoord_def, euclid2EquivProd_symm_apply]; rfl
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      (volume.prod volume) :=
    (continuous_snd.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [hfun, Measure.volume_eq_prod, setIntegral_prod _ hint]
  have hinner : ∀ _ : ℝ, ∫ b in Ioo (0 : ℝ) 1, b = (1 / 2 : ℝ) := fun _ ↦ by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ y ^ 2 / 2) (f' := fun y : ℝ ↦ y)
      (fun y _ ↦ by convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring)
      (continuous_id.intervalIntegrable 0 1)
    rw [hftc]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo fun a _ ↦ hinner a, setIntegral_const, smul_eq_mul]
  simp [Measure.real, Real.volume_Ioo]

/-! ### 1. Intended-domain joint non-vacuity (`nonvacuous_semiDiscreteCHNSSolution`) -/

private lemma timeAvg_self_w1p (a : W1p volume unitSquare 2) : timeAvg a a = a := by
  rw [timeAvg_def, ← two_smul ℝ a, smul_smul]; norm_num

private lemma timeAvg_self_vec (a : SobolevH10Vec unitSquare) : timeAvg a a = a := by
  rw [timeAvg_def, ← two_smul ℝ a, smul_smul]; norm_num

private lemma zero_vec_apply (i : Fin 2) :
    ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) = 0 := rfl

private lemma hydrostatic_pressure_gravity (yW φ0 p0 : W1p volume unitSquare 2)
    (hp0_eq : p0 = (-2 : ℝ) • yW) (hφ0_val : W1p.value φ0 =ᵐ[μSq] fun _ ↦ (1 : ℝ))
    (hyW_grad : ∀ i : Fin 2,
      w1pPartialDerivL i yW =ᵐ[μSq] fun _ ↦ -gravityVec (by decide : 1 < 2) i)
    (w : SobolevH10Vec unitSquare) :
    -(1 / 2 : ℝ) * (∑ i : Fin 2,
        l2Inner unitSquare (w1pPartialDerivL i (w i : W1p volume unitSquare 2))
          (W1p.value p0)) =
      ∑ i : Fin 2,
        l2Inner unitSquare (W1p.value (w i : W1p volume unitSquare 2))
          (fun x ↦ density 1 2 (W1p.value φ0 x) * gravityVec (by decide : 1 < 2) i / 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := w1p0_ibp (u := w i) (f := p0) i
  have hneg : -(1 / 2 : ℝ) *
      l2Inner unitSquare (w1pPartialDerivL i (w i : W1p volume unitSquare 2)) (W1p.value p0) =
      (1 / 2 : ℝ) * l2Inner unitSquare (W1p.value (w i : W1p volume unitSquare 2))
        (w1pPartialDerivL i p0) := by linarith
  rw [hneg, l2Inner_def, l2Inner_def, ← integral_const_mul, hp0_eq, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (-2 : ℝ) (w1pPartialDerivL i yW),
    hyW_grad i, hφ0_val] with x hs hy hφx
  rw [hs, Pi.smul_apply, smul_eq_mul, hy, hφx, density_one one_ne_zero]; ring

private lemma hydrostatic_solution (yW φ0 p0 : W1p volume unitSquare 2)
    (hp0_eq : p0 = (-2 : ℝ) • yW) (hφ0_val : W1p.value φ0 =ᵐ[μSq] fun _ ↦ (1 : ℝ))
    (hφ0_grad : ∀ i : Fin 2, w1pPartialDerivL i φ0 = 0)
    (hyW_grad : ∀ i : Fin 2,
      w1pPartialDerivL i yW =ᵐ[μSq] fun _ ↦ -gravityVec (by decide : 1 < 2) i) :
    IsSemiDiscreteCHNSSolution (by decide : 1 < 2) unitSquare 1 2 1 2 1 1 2 1 1 1
      0 0 p0 p0 φ0 φ0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; intro w
    simp only [timeAvg_self_vec, timeAvg_self_w1p, zero_vec_apply]
    have hcomb : ∀ a b c d e f g : ℝ,
        a = 0 → b = 0 → c = 0 → d = 0 → f = 0 → -(1 / 2 : ℝ) * e = g →
        a + b + 1 / 1 * c - 1 / 2 * d - 1 / 2 * e + 1 / 1 * f - g = 0 :=
      fun _ _ _ _ _ _ _ ha hb hc hd hf heg ↦ by linarith
    refine hcomb _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      (hydrostatic_pressure_gravity yW φ0 p0 hp0_eq hφ0_val hyW_grad w)
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [l2Inner_def]
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae (w1p_zero_val_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae ((w1p_zero_grad_ae j).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae ((Lp.coeFn_zero ℝ 2 μSq).mono fun x hx ↦ by
          dsimp only; rw [hφ0_grad i, hx]; simp)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae ((w1p_zero_grad_ae j).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  · intro q; rw [map_zero]; exact l2Inner_zero_of_ae (Lp.coeFn_zero ℝ 2 _)
  · intro q; rw [map_zero]; exact l2Inner_zero_of_ae (Lp.coeFn_zero ℝ 2 _)
  · dsimp only; intro q; simp only [timeAvg_self_w1p]
    have hcomb : ∀ a b c : ℝ, a = 0 → b = 0 → c = 0 → -a + b + 1 ^ 2 * c = 0 :=
      fun _ _ _ ha hb hc ↦ by linarith
    refine hcomb _ _ _ (l2Inner_zero_of_ae w1p_zero_val_ae)
      (l2Inner_zero_of_ae (hφ0_val.mono fun x hx ↦ by
        dsimp only; rw [hx, freeEnergyDeriv_def]; ring))
      (Finset.sum_eq_zero fun i _ ↦ by
        rw [hφ0_grad i]; exact l2Inner_zero_of_ae (Lp.coeFn_zero ℝ 2 _))
  · dsimp only; intro q; simp only [timeAvg_self_vec, timeAvg_self_w1p, zero_vec_apply]
    have hcomb : ∀ a b c : ℝ, a = 0 → b = 0 → c = 0 → a - b + 1 / (1 * 1) * c = 0 :=
      fun _ _ _ ha hb hc ↦ by linarith
    refine hcomb _ _ _ (by simp [l2Inner_def])
      (Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae (w1p_zero_val_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring))
      (Finset.sum_eq_zero fun i _ ↦ l2Inner_zero_of_ae (w1p_zero_grad_ae i))

/-- Intended-domain joint non-vacuity on `unitSquare`: with genuinely unequal densities
(`ρ_+ = 1, ρ_- = 2`) and viscosities (`η_+ = 1, η_- = 2`) and physical parameters
`(Pe, Re, We, Cn, Fr, δt) = (1, 1, 2, 1, 1, 1)`, the hydrostatic equilibrium
`v = 0, φ ≡ 1, μ ≡ 0, p = -(We / Fr) ρ(1) y` satisfies `IsSemiDiscreteCHNSSolution` with
`p_k ≠ 0` and `φ_k ≠ 0`, and simultaneously satisfies all boundedness, `H²`, vertical-flux, and
Lipschitz hypotheses of `advection_estimate`, `energy_law_quartic`, and `energy_stability_poly`. -/
theorem nonvacuous_semiDiscreteCHNSSolution :
    ∃ (v_k v_k1 : SobolevH10Vec unitSquare)
      (p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume unitSquare 2),
      IsSemiDiscreteCHNSSolution (by decide : 1 < 2) unitSquare 1 2 1 2 1 1 2 1 1 1
        v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1 ∧
      p_k ≠ 0 ∧ φ_k ≠ 0 ∧
      IsBoundedW1p φ_k ∧ IsBoundedW1p φ_k1 ∧
      IsBoundedW1p μ_k ∧ IsBoundedW1p μ_k1 ∧
      (∀ i : Fin 2, IsBoundedW1p (v_k i : W1p volume unitSquare 2)) ∧
      (∀ i : Fin 2, IsBoundedW1p (v_k1 i : W1p volume unitSquare 2)) ∧
      (∃ dφ : Fin 2 → W1p volume unitSquare 2,
        (∀ i : Fin 2, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1)) ∧
        (∀ i : Fin 2, IsBoundedW1p (dφ i))) ∧
      l2Inner unitSquare (fun _ ↦ 1)
        (w1pPartialDerivL ⟨1, by decide⟩ (timeAvg μ_k μ_k1)) = 0 ∧
      (∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        |W1p.value φ_k1 x - W1p.value φ_k x| ≤ (0 : ℝ) * 1) ∧
      (∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        velDiffSqNorm v_k v_k1 x ≤ ((0 : ℝ) * 1) ^ 2) ∧
      (∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        (1 / 24 : ℝ) * |freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x)| ≤ 1) := by
  have _ : IsFiniteMeasure μSq := isFiniteMeasure_unitSquare
  obtain ⟨yW, hyW_val, hyW_grad⟩ := exists_w1p_yCoord (by decide : 1 < 2) isBounded_unitSquare
  let φ0 : W1p volume unitSquare 2 := constW1p volume_unitSquare_lt_top 1
  let p0 : W1p volume unitSquare 2 := (-2 : ℝ) • yW
  have hφ0_val := value_constW1p_ae volume_unitSquare_lt_top (1 : ℝ)
  have hφ0_grad := fun i : Fin 2 ↦ w1pPartialDerivL_constW1p volume_unitSquare_lt_top i (1 : ℝ)
  have hzero_bdd : IsBoundedW1p (0 : W1p volume unitSquare 2) :=
    (isBoundedW1p_iff _).mpr ((memLp_const (0 : ℝ)).ae_eq w1p_zero_val_ae.symm)
  have hφ0_bdd : IsBoundedW1p φ0 :=
    (isBoundedW1p_iff _).mpr ((memLp_const (1 : ℝ)).ae_eq hφ0_val.symm)
  have hp0_ne : p0 ≠ 0 := by
    intro h
    have hint0 : ∫ x in sqSet, W1p.value p0 x = 0 :=
      setIntegral_zero_of_ae (by rw [h]; exact w1p_zero_val_ae)
    have hint1 : ∫ x in sqSet, W1p.value p0 x = -1 := by
      have hae : W1p.value p0 =ᵐ[μSq] fun x ↦ (-2 : ℝ) * yCoord (by decide : 1 < 2) x := by
        filter_upwards [W1p.value_smul_ae (-2 : ℝ) yW, hyW_val] with x hs hy
        rw [hs, Pi.smul_apply, smul_eq_mul, hy]
      rw [integral_congr_ae hae, integral_const_mul, setIntegral_unitSquare_yCoord]; norm_num
    linarith
  have hφ0_ne : φ0 ≠ 0 := by
    intro h
    have hnorm := norm_constW1p_sq volume_unitSquare_lt_top (1 : ℝ)
    change ‖φ0‖ ^ 2 = 1 ^ 2 * (volume sqSet).toReal at hnorm
    rw [h, norm_zero, zero_pow two_ne_zero, volume_unitSquare, ENNReal.toReal_one] at hnorm
    norm_num at hnorm
  refine ⟨0, 0, p0, p0, φ0, φ0, 0, 0,
    hydrostatic_solution yW φ0 p0 rfl hφ0_val hφ0_grad hyW_grad, hp0_ne, hφ0_ne, hφ0_bdd, hφ0_bdd,
    hzero_bdd, hzero_bdd, fun _ ↦ hzero_bdd, fun _ ↦ hzero_bdd, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ 0, fun i ↦ by rw [timeAvg_self_w1p φ0, hφ0_grad i, w1p_value_zero],
      fun _ ↦ hzero_bdd⟩
  · rw [timeAvg_self_w1p 0]; exact l2Inner_zero_of_ae (w1p_zero_grad_ae ⟨1, by decide⟩)
  · exact Eventually.of_forall fun _ ↦ by simp
  · exact Eventually.of_forall fun x ↦ by rw [velDiffSqNorm_def]; simp
  · rw [timeAvg_self_w1p φ0]
    filter_upwards [hφ0_val] with x hx
    rw [hx, freeEnergyThirdDeriv_def]; norm_num

private lemma hydrostatic_rbvms_solution (yW φ0 p0 : W1p volume unitSquare 2)
    (hp0_eq : p0 = (-2 : ℝ) • yW) (hφ0_val : W1p.value φ0 =ᵐ[μSq] fun _ ↦ (1 : ℝ))
    (hφ0_grad : ∀ i : Fin 2, w1pPartialDerivL i φ0 = 0)
    (hyW_grad : ∀ i : Fin 2,
      w1pPartialDerivL i yW =ᵐ[μSq] fun _ ↦ -gravityVec (by decide : 1 < 2) i)
    (hRm : ∀ i : Fin 2,
      rbvmsResidualM (by decide : 1 < 2) 1 2 1 1 2 1 1 0 p0 φ0 0 (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) i =ᵐ[μSq] 0)
    (hRc : rbvmsResidualC (0 : SobolevH10Vec unitSquare) =ᵐ[μSq] 0)
    (hRphi : rbvmsResidualPhi (Ω := unitSquare) 1 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) =ᵐ[μSq] 0) :
    IsRBVMSDiscreteSolution (by decide : 1 < 2) unitSquare 1 2 1 2 1 1 2 1 1 1 6 6
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊤ ⊤
      0 p0 φ0 0 (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨Submodule.mem_top, Submodule.mem_top, Submodule.mem_top, Submodule.mem_top,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    filter_upwards [w1p_zero_val_ae, Lp.coeFn_zero ℝ 2 μSq] with x hx hz
    rw [hφ0_grad i, hφ0_grad j]
    simp only [hx, hz, Pi.zero_apply, mul_zero]
  · intro i k
    filter_upwards [w1p_zero_val_ae, w1p_zero_grad_ae k] with x hx hg
    simp only [zero_vec_apply, hx, hg, mul_zero]
  · intro i
    filter_upwards [w1p_zero_val_ae] with x hx
    simp only [zero_vec_apply, hx, zero_mul]
  · intro i
    filter_upwards [w1p_zero_val_ae, w1p_zero_grad_ae i] with x hx hg
    simp only [hx, hg, mul_zero]
  · dsimp only; intro w _
    simp only [zero_vec_apply]
    have hcomb : ∀ a1 a2 z1' z2' z3' a3 z4' a4 a5 z5' a6 a7 : ℝ,
        a1 = 0 → a2 = 0 → z1' = 0 → z2' = 0 → z3' = 0 → a3 = 0 → z4' = 0 →
        a4 = 0 → z5' = 0 → a6 = 0 → -(1 / 2 : ℝ) * a5 = a7 →
        a1 + a2 - z1' + z2' - z3' + 1 / 1 * a3 + 1 / 1 * z4' - 1 / 2 * a4 - 1 / 2 * a5 +
          1 / 2 * z5' + 1 / 1 * a6 - a7 = 0 :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦ by linarith
    refine hcomb _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hydrostatic_pressure_gravity yW φ0 p0 hp0_eq hφ0_val hyW_grad w)
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [l2Inner_def]
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae (w1p_zero_val_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae ((hRm j).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae ((w1p_zero_grad_ae j).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae ((Lp.coeFn_zero ℝ 2 μSq).mono fun x hx ↦ by
          dsimp only; rw [hφ0_grad i, hx]; simp)
    · exact Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae (hRc.mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        l2Inner_zero_of_ae ((w1p_zero_grad_ae j).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  · dsimp only; intro q _
    have h1 : l2Inner unitSquare (W1p.value q) (sobolevDivH10L (0 : SobolevH10Vec unitSquare)) =
        0 := by
      rw [map_zero]; exact l2Inner_zero_of_ae (Lp.coeFn_zero ℝ 2 _)
    have h2 : (∑ i : Fin 2, l2Inner unitSquare (w1pPartialDerivL i q)
        (fun x ↦ (rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ0 x))
          (viscosity 1 2 (W1p.value φ0 x)) 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun k ↦ W1p.value ((0 : SobolevH10Vec unitSquare) k : W1p volume unitSquare 2) x)
          (fun j ↦ thermoFlux 1 2 1 (0 : W1p volume unitSquare 2) j x) /
            density 1 2 (W1p.value φ0 x)) *
          rbvmsResidualM (by decide : 1 < 2) 1 2 1 1 2 1 1 0 p0 φ0 0 (fun _ _ ↦ 0)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) i x)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_of_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    linarith
  · dsimp only; intro q _
    simp only [zero_vec_apply]
    have hcomb : ∀ a1 a2 z1' z2' a3 : ℝ,
        a1 = 0 → a2 = 0 → z1' = 0 → z2' = 0 → a3 = 0 →
        a1 - a2 + z1' + z2' - 1 / (1 * 1) * a3 = 0 :=
      fun _ _ _ _ _ h1 h2 h3 h4 h5 ↦ by linarith
    refine hcomb _ _ _ _ _ (by simp [l2Inner_def]) ?_ ?_ ?_ ?_
    · exact Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae (w1p_zero_val_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    · exact Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_of_ae ((hRm i).mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun _ _ ↦
        l2Inner_zero_of_ae (hRphi.mono fun x hx ↦ by simp [hx])
    · exact Finset.sum_eq_zero fun i _ ↦
        l2Inner_zero_of_ae ((w1p_zero_grad_ae i).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  · intro q _
    have hcomb : ∀ a b c : ℝ, a = 0 → b = 0 → c = 0 → -a + b + 1 ^ 2 * c = 0 :=
      fun _ _ _ ha hb hc ↦ by linarith
    refine hcomb _ _ _ (l2Inner_zero_of_ae w1p_zero_val_ae)
      (l2Inner_zero_of_ae (hφ0_val.mono fun x hx ↦ by
        dsimp only; rw [hx, freeEnergyDeriv_def]; ring))
      (Finset.sum_eq_zero fun i _ ↦ by
        rw [hφ0_grad i]; exact l2Inner_zero_of_ae (Lp.coeFn_zero ℝ 2 _))

/-- Intended-domain joint non-vacuity of Definition 2 (`IsRBVMSDiscreteSolution`) on `unitSquare`:
with genuinely unequal densities (`ρ_+ = 1, ρ_- = 2`) and viscosities (`η_+ = 1, η_- = 2`),
`(Pe, Re, We, Cn, Fr, Δt, C_I, C_phi) = (1, 1, 2, 1, 1, 1, 6, 6)`, metric tensor `G ≡ I₂`, and
`Vh = ⊤, Qh = ⊤`, the hydrostatic equilibrium `v = 0, φ ≡ 1, μ ≡ 0, p = -2y` satisfies
`IsRBVMSDiscreteSolution` with `p ≠ 0`, `φ ≠ 0`, all three wired strong residuals vanishing a.e.
on `unitSquare` (with non-trivial pressure-buoyancy cancellation in `rbvmsResidualM`), and all
three RBVMS stabilization parameters `τ_m`, `τ_c`, `τ_φ` strictly positive a.e. on `unitSquare`. -/
theorem nonvacuous_rbvmsDiscreteSolution :
    ∃ (v : SobolevH10Vec unitSquare) (p φ μ : W1p volume unitSquare 2)
      (dvdt : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (dφdt mBar : EuclideanSpace ℝ (Fin 2) → ℝ)
      (phiStress viscStress : Fin 2 → Fin 2 → W1p volume unitSquare 2)
      (advPhi mobGradMu : Fin 2 → W1p volume unitSquare 2),
      IsRBVMSDiscreteSolution (by decide : 1 < 2) unitSquare 1 2 1 2 1 1 2 1 1 1 6 6
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊤ ⊤
        v p φ μ dvdt dφdt mBar phiStress viscStress advPhi mobGradMu ∧
      p ≠ 0 ∧ φ ≠ 0 ∧
      (∀ i : Fin 2,
        rbvmsResidualM (by decide : 1 < 2) 1 2 1 1 2 1 1 v p φ μ dvdt phiStress viscStress i =ᵐ[
          volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0) ∧
      (rbvmsResidualC v =ᵐ[
        volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0) ∧
      (rbvmsResidualPhi 1 1 dφdt advPhi mobGradMu =ᵐ[
        volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0) ∧
      (∀ᵐ x ∂volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        0 < rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ x)) (viscosity 1 2 (W1p.value φ x)) 6
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun i ↦ W1p.value (v i : W1p volume unitSquare 2) x)
          (fun j ↦ thermoFlux 1 2 1 μ j x) ∧
        0 < rbvmsTauC (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ x)) (viscosity 1 2 (W1p.value φ x)) 6
            (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (fun i ↦ W1p.value (v i : W1p volume unitSquare 2) x)
            (fun j ↦ thermoFlux 1 2 1 μ j x)) ∧
        0 < rbvmsTauPhi 1 1 1 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun i ↦ W1p.value (v i : W1p volume unitSquare 2) x)) := by
  have _ : IsFiniteMeasure μSq := isFiniteMeasure_unitSquare
  obtain ⟨yW, hyW_val, hyW_grad⟩ := exists_w1p_yCoord (by decide : 1 < 2) isBounded_unitSquare
  let φ0 : W1p volume unitSquare 2 := constW1p volume_unitSquare_lt_top 1
  let p0 : W1p volume unitSquare 2 := (-2 : ℝ) • yW
  have hφ0_val : W1p.value φ0 =ᵐ[μSq] fun _ ↦ (1 : ℝ) :=
    value_constW1p_ae volume_unitSquare_lt_top (1 : ℝ)
  have hφ0_grad : ∀ i : Fin 2, w1pPartialDerivL i φ0 = 0 :=
    fun i ↦ w1pPartialDerivL_constW1p volume_unitSquare_lt_top i (1 : ℝ)
  have hp0_ne : p0 ≠ 0 := by
    intro h
    have hint0 : ∫ x in sqSet, W1p.value p0 x = 0 :=
      setIntegral_zero_of_ae (by rw [h]; exact w1p_zero_val_ae)
    have hint1 : ∫ x in sqSet, W1p.value p0 x = -1 := by
      have hae : W1p.value p0 =ᵐ[μSq] fun x ↦ (-2 : ℝ) * yCoord (by decide : 1 < 2) x := by
        filter_upwards [W1p.value_smul_ae (-2 : ℝ) yW, hyW_val] with x hs hy
        rw [hs, Pi.smul_apply, smul_eq_mul, hy]
      rw [integral_congr_ae hae, integral_const_mul, setIntegral_unitSquare_yCoord]; norm_num
    linarith
  have hφ0_ne : φ0 ≠ 0 := by
    intro h
    have hnorm := norm_constW1p_sq volume_unitSquare_lt_top (1 : ℝ)
    change ‖φ0‖ ^ 2 = 1 ^ 2 * (volume sqSet).toReal at hnorm
    rw [h, norm_zero, zero_pow two_ne_zero, volume_unitSquare, ENNReal.toReal_one] at hnorm
    norm_num at hnorm
  have hRc : rbvmsResidualC (0 : SobolevH10Vec unitSquare) =ᵐ[μSq] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μSq] with x hx
    change rbvmsResidualC (0 : SobolevH10Vec unitSquare) x = 0
    rw [rbvmsResidualC_def, map_zero, hx]; rfl
  have hRm : ∀ i : Fin 2,
      rbvmsResidualM (by decide : 1 < 2) 1 2 1 1 2 1 1 0 p0 φ0 0 (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) i =ᵐ[μSq] 0 := by
    intro i
    have hp0_grad :
        w1pPartialDerivL i p0 =ᵐ[μSq] fun _ ↦ (2 : ℝ) * gravityVec (by decide : 1 < 2) i := by
      change w1pPartialDerivL i ((-2 : ℝ) • yW) =ᵐ[μSq] _
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (-2 : ℝ) (w1pPartialDerivL i yW), hyW_grad i] with x hs hy
      rw [hs, Pi.smul_apply, smul_eq_mul, hy]; ring
    filter_upwards [hφ0_val, hp0_grad, w1p_zero_grad_ae 0, w1p_zero_grad_ae 1] with
      x hφx hpx hg0 hg1
    change rbvmsResidualM (by decide : 1 < 2) 1 2 1 1 2 1 1 0 p0 φ0 0 (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) i x = 0
    rw [rbvmsResidualM_def]
    simp only [zero_vec_apply, Fin.sum_univ_two, hφx, density_one one_ne_zero, hpx, hg0, hg1]
    ring
  have hRphi :
      rbvmsResidualPhi (Ω := unitSquare) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) =ᵐ[μSq] 0 := by
    filter_upwards [w1p_zero_grad_ae 0, w1p_zero_grad_ae 1] with x hg0 hg1
    change rbvmsResidualPhi (Ω := unitSquare) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x = 0
    rw [rbvmsResidualPhi_def]
    simp only [Fin.sum_univ_two, hg0, hg1]
    ring
  have hsol := hydrostatic_rbvms_solution yW φ0 p0 rfl hφ0_val hφ0_grad hyW_grad hRm hRc hRphi
  have htau :
      ∀ᵐ x ∂μSq,
        0 < rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ0 x)) (viscosity 1 2 (W1p.value φ0 x)) 6
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun i ↦ W1p.value ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) x)
          (fun j ↦ thermoFlux 1 2 1 (0 : W1p volume unitSquare 2) j x) ∧
        0 < rbvmsTauC (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ0 x)) (viscosity 1 2 (W1p.value φ0 x)) 6
            (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (fun i ↦ W1p.value ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) x)
            (fun j ↦ thermoFlux 1 2 1 (0 : W1p volume unitSquare 2) j x)) ∧
        0 < rbvmsTauPhi 1 1 1 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun i ↦ W1p.value ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) x) := by
    have hI_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
      ⟨Matrix.isHermitian_one, fun x ↦ by
        simp only [star_trivial, Finsupp.sum, Matrix.one_apply]
        refine Finset.sum_nonneg fun i hi ↦ ?_
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, hi, ↓reduceIte]
        exact mul_self_nonneg (x i)⟩
    have hI_tr : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      simp [Matrix.trace]
    filter_upwards [w1p_zero_val_ae] with x hx
    have htm :
        0 < rbvmsTauM 1 1 1 (density 1 2 (W1p.value φ0 x)) (viscosity 1 2 (W1p.value φ0 x)) 6
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun i ↦ W1p.value ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) x)
          (fun j ↦ thermoFlux 1 2 1 (0 : W1p volume unitSquare 2) j x) := by
      refine rbvmsTauM_pos (by norm_num) hI_psd ?_
      have h0 : ∀ i : Fin 2,
          W1p.value ((0 : SobolevH10Vec unitSquare) i : W1p volume unitSquare 2) x = 0 := by
        intro i; rw [zero_vec_apply]; exact hx
      simp_rw [h0, zero_mul, Finset.sum_const_zero, mul_zero]
      norm_num
    exact ⟨htm, rbvmsTauC_pos hI_tr htm, rbvmsTauPhi_pos one_ne_zero (by norm_num) hI_psd⟩
  exact ⟨0, p0, φ0, 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    hsol, hp0_ne, hφ0_ne, hRm, hRc, hRphi, htau⟩

/-! ### 2. Erratum 1 (`eqn:energy_functional`, gravitational grouping) -/

/-- Counterexample to the literal parenthesization of `eqn:energy_functional`: on `unitSquare`
with `(ρ_+, ρ_-, We, Cn, Fr) = (1, 2, 2, 1, 1)`, `v = 0`, and `φ ≡ 1`, the repaired total energy
equals `1 / 2` whereas the literal expression places `(1 / Fr) ρ(φ) y` inside the `1 / (Cn We)`
prefactor and yields `1 / 4`. -/
theorem counterexample_energy_functional_grouping :
    ∃ (v : SobolevH10Vec unitSquare) (φ : W1p volume unitSquare 2),
      totalEnergy (by decide : 1 < 2) 1 2 2 1 1 v φ = 1 / 2 ∧
      totalEnergyLiteral (by decide : 1 < 2) 1 2 2 1 1 v φ = 1 / 4 ∧
      totalEnergyLiteral (by decide : 1 < 2) 1 2 2 1 1 v φ ≠
        totalEnergy (by decide : 1 < 2) 1 2 2 1 1 v φ := by
  let φ0 : W1p volume unitSquare 2 := constW1p volume_unitSquare_lt_top 1
  have hφ0_val : W1p.value φ0 =ᵐ[μSq] fun _ ↦ (1 : ℝ) :=
    value_constW1p_ae volume_unitSquare_lt_top 1
  have hvel0 : (∫ x in sqSet,
      density 1 2 (W1p.value φ0 x) * velSqNorm (0 : SobolevH10Vec unitSquare) x) = 0 :=
    setIntegral_zero_of_ae (w1p_zero_val_ae.mono fun x hx ↦ by
      dsimp only
      rw [velSqNorm_def, Fin.sum_univ_two, zero_vec_apply, zero_vec_apply, hx]
      ring)
  have hgrad0 : phiGradSqNorm φ0 =ᵐ[μSq] fun _ ↦ (0 : ℝ) := by
    have hae : ∀ i : Fin 2, w1pPartialDerivL i φ0 =ᵐ[μSq] fun _ ↦ (0 : ℝ) := fun i ↦ by
      rw [w1pPartialDerivL_constW1p volume_unitSquare_lt_top i 1]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [ae_all_iff.mpr hae] with x hx
    rw [phiGradSqNorm_def]; simp [hx]
  have hchem0 : (∫ x in sqSet,
      freeEnergy (W1p.value φ0 x) + (1 ^ 2 / 2 : ℝ) * phiGradSqNorm φ0 x) = 0 :=
    setIntegral_zero_of_ae (by
      filter_upwards [hφ0_val, hgrad0] with x hφx hgx
      rw [hφx, hgx, freeEnergy_def]; norm_num)
  have hgrav : (∫ x in sqSet, density 1 2 (W1p.value φ0 x) * yCoord (by decide : 1 < 2) x) =
      1 / 2 :=
    (integral_congr_ae (hφ0_val.mono fun x hφx ↦ by
      rw [hφx, density_one one_ne_zero, one_mul])).trans setIntegral_unitSquare_yCoord
  have hlit_int : (∫ x in sqSet,
      freeEnergy (W1p.value φ0 x) + (1 ^ 2 / 2 : ℝ) * phiGradSqNorm φ0 x +
        (1 / 1 : ℝ) * density 1 2 (W1p.value φ0 x) * yCoord (by decide : 1 < 2) x) = 1 / 2 :=
    (integral_congr_ae (by
      filter_upwards [hφ0_val, hgrad0] with x hφx hgx
      rw [hφx, hgx, freeEnergy_def, density_one one_ne_zero]; ring)).trans
      setIntegral_unitSquare_yCoord
  refine ⟨0, φ0, ?_, ?_, ?_⟩
  · rw [totalEnergy_def, hvel0, hchem0, hgrav]; norm_num
  · rw [totalEnergyLiteral_def, hvel0, hlit_int]; norm_num
  · rw [totalEnergyLiteral_def, totalEnergy_def, hvel0, hchem0, hgrav, hlit_int]; norm_num

/-! ### Shared smooth compactly supported bump field on `unitSquare` -/

private def squareCenter : R2 := WithLp.toLp 2 ![1 / 2, 1 / 2]

private def squareBump : ContDiffBump squareCenter where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma squareBump_tsupport_subset : tsupport (squareBump : R2 → ℝ) ⊆ sqSet := by
  rw [squareBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hcoord : ∀ i : Fin 2, |x i - (1 / 2 : ℝ)| ≤ 1 / 4 := fun i ↦ by
    have hle : ‖x i - squareCenter i‖ ≤ ‖x - squareCenter‖ := by
      simpa using PiLp.norm_apply_le (x - squareCenter) i
    have hci : squareCenter i = 1 / 2 := by fin_cases i <;> rfl
    rw [hci, Real.norm_eq_abs] at hle; exact hle.trans hx
  rw [SetLike.mem_coe, mem_unitSquare_iff]
  have h0 := abs_le.mp (hcoord 0); have h1 := abs_le.mp (hcoord 1)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def squareBumpTest : 𝓓(unitSquare, ℝ) :=
  TestFunction.mk squareBump squareBump.contDiff squareBump.hasCompactSupport
    squareBump_tsupport_subset

private def squareBumpW1p0 : W1p0 volume unitSquare 2 :=
  ⟨W1p.ofTestFunctionₗ volume unitSquare 2 squareBumpTest,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule squareBumpTest⟩

private def squareBumpVec : SobolevH10Vec unitSquare :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then squareBumpW1p0 else 0)

private lemma squareBumpVec_apply_zero :
    (squareBumpVec 0 : W1p volume unitSquare 2) =
      W1p.ofTestFunctionₗ volume unitSquare 2 squareBumpTest := rfl

private lemma squareBumpVec_apply_one : (squareBumpVec 1 : W1p volume unitSquare 2) = 0 := rfl

private lemma squareBump_differentiable : Differentiable ℝ (squareBump : R2 → ℝ) :=
  (squareBump.contDiff (n := 1)).differentiable (by simp)

private lemma squareBump_cont_fderiv : Continuous (fderiv ℝ (squareBump : R2 → ℝ)) :=
  (squareBump.contDiff (n := 1)).continuous_fderiv (by simp)

private lemma squareBump_cont_partial_sq (j : Fin 2) :
    Continuous (fun x : R2 ↦
      (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single j (1 : ℝ))) ^ 2) :=
  (squareBump_cont_fderiv.clm_apply continuous_const).pow 2

private lemma squareBumpVec_velSqNorm_ae :
    velSqNorm squareBumpVec =ᵐ[μSq] fun x ↦ (squareBump x) ^ 2 := by
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitSquare) (p := 2)
      squareBumpTest, w1p_zero_val_ae] with x h0 hz
  rw [velSqNorm_def, Fin.sum_univ_two, squareBumpVec_apply_zero, squareBumpVec_apply_one, h0, hz]
  simp [squareBumpTest]

private lemma squareBumpTest_partial_ae (j : Fin 2) :
    w1pPartialDerivL j (W1p.ofTestFunctionₗ volume unitSquare 2 squareBumpTest) =ᵐ[μSq]
      fun x ↦ fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume unitSquare 2
      squareBumpTest),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitSquare) 2 squareBumpTest]
    with x hdx hgx
  rw [W1p.gradient_ofTestFunctionₗ] at hdx
  rw [hdx, hgx]
  have hcoe : (squareBumpTest : R2 → ℝ) = (squareBump : R2 → ℝ) := TestFunction.coe_mk
  rw [hcoe, (squareBump_differentiable x).hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply]

private lemma squareBumpVec_gradFrobSqNorm_ae :
    gradFrobSqNorm squareBumpVec =ᵐ[μSq]
      fun x ↦ (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 +
        (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := by
  filter_upwards [squareBumpTest_partial_ae 0, squareBumpTest_partial_ae 1,
    w1p_zero_grad_ae 0, w1p_zero_grad_ae 1] with x h0 h1 hz0 hz1
  simp only [gradFrobSqNorm_def, Fin.sum_univ_two, squareBumpVec_apply_zero,
    squareBumpVec_apply_one, h0, h1, hz0, hz1]
  ring

private lemma hasDerivAt_slice_x0 {f : R2 → ℝ} (hf : Differentiable ℝ f) (t y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (euclid2EquivProd.symm (s, y)))
      (fderiv ℝ f (euclid2EquivProd.symm (t, y)) (EuclideanSpace.single 0 (1 : ℝ))) t := by
  let γ : ℝ → R2 := fun s ↦ euclid2EquivProd.symm (s, y)
  have hγ : HasDerivAt γ (EuclideanSpace.single 0 (1 : ℝ)) t := by
    have hlin : γ = fun s ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp [γ, euclid2EquivProd_symm_apply]
    rw [hlin]
    simpa using ((hasDerivAt_id t).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact (hf (γ t)).hasFDerivAt.comp_hasDerivAt t hγ

private lemma slice_mid_mem_unitSquare {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) (7 / 8)) :
    euclid2EquivProd.symm (t, 1 / 2) ∈ sqSet := by
  rw [SetLike.mem_coe, mem_unitSquare_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [euclid2EquivProd_symm_apply] <;> linarith [ht.1, ht.2]

private lemma squareBump_zero_of_x0_far {t y : ℝ} (ht : 1 / 4 ≤ |t - 1 / 2|) :
    squareBump (euclid2EquivProd.symm (t, y)) = 0 := by
  refine squareBump.zero_of_le_dist ?_
  have hle : ‖(euclid2EquivProd.symm (t, y)) 0 - squareCenter 0‖ ≤
      dist (euclid2EquivProd.symm (t, y)) squareCenter := by
    rw [dist_eq_norm]
    simpa using PiLp.norm_apply_le (euclid2EquivProd.symm (t, y) - squareCenter) 0
  have hval : ‖(euclid2EquivProd.symm (t, y)) 0 - squareCenter 0‖ = |t - 1 / 2| := by
    rw [euclid2EquivProd_symm_apply, Real.norm_eq_abs]; simp [squareCenter]
  have hrOut : squareBump.rOut = 1 / 4 := rfl
  linarith

private lemma setIntegral_unitSquare_sq_d0_bump_pos :
    (0 : ℝ) < ∫ x in sqSet,
      (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ squareBump (euclid2EquivProd.symm (s, 1 / 2))
  let g' : ℝ → ℝ := fun s ↦ fderiv ℝ (squareBump : R2 → ℝ)
    (euclid2EquivProd.symm (s, 1 / 2)) (EuclideanSpace.single 0 (1 : ℝ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    hasDerivAt_slice_x0 squareBump_differentiable s (1 / 2)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (1 / 2 : ℝ) < 7 / 8)
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
  have hcenter : euclid2EquivProd.symm (1 / 2, 1 / 2) = squareCenter := by
    ext i; fin_cases i <;> rfl
  have hg1 : g (1 / 2) = 1 := by
    dsimp only [g]; rw [hcenter]
    exact squareBump.one_of_mem_closedBall (Metric.mem_closedBall_self squareBump.rIn_pos.le)
  have hg0 : g (7 / 8) = 0 := squareBump_zero_of_x0_far (by norm_num)
  have hg'_ne : g' t₀ ≠ 0 := by rw [hslope, hg0, hg1]; norm_num
  let x₀ : R2 := euclid2EquivProd.symm (t₀, 1 / 2)
  let F : R2 → ℝ := fun x ↦ (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2
  have hF_pos : 0 < F x₀ := sq_pos_of_ne_zero hg'_ne
  have hopen : IsOpen (sqSet ∩ F ⁻¹' Ioi (F x₀ / 2)) :=
    unitSquare.isOpen.inter (isOpen_Ioi.preimage (squareBump_cont_partial_sq 0))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀
    ⟨slice_mid_mem_unitSquare ht₀, by change F x₀ / 2 < F x₀; linarith⟩
  have hF_int : IntegrableOn F sqSet volume :=
    ((squareBump_cont_partial_sq 0).continuousOn.integrableOn_compact
      isBounded_unitSquare.isCompact_closure).mono_set subset_closure
  have hball_sub : Metric.ball x₀ r ⊆ sqSet := hr_sub.trans inter_subset_left
  have hle1 : ∫ x in Metric.ball x₀ r, F x ≤ ∫ x in sqSet, F x :=
    setIntegral_mono_set hF_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hball_sub hx)
  have hle2 : (volume (Metric.ball x₀ r)).toReal * (F x₀ / 2) ≤ ∫ x in Metric.ball x₀ r, F x := by
    rw [← show ∫ _ in Metric.ball x₀ r, (F x₀ / 2) =
        (volume (Metric.ball x₀ r)).toReal * (F x₀ / 2) by rw [setIntegral_const, smul_eq_mul]; rfl]
    exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hF_int.mono_set hball_sub) measurableSet_ball fun _ hx ↦ le_of_lt (hr_sub hx).2
  have hvol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr_pos).ne' measure_ball_lt_top.ne
  linarith [mul_pos hvol_pos (half_pos hF_pos)]

private lemma setIntegral_unitSquare_d0_le_gradFrobSqNorm :
    ∫ x in sqSet, (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 ≤
      ∫ x in sqSet, gradFrobSqNorm squareBumpVec x := by
  rw [integral_congr_ae squareBumpVec_gradFrobSqNorm_ae]
  have hint : ∀ j : Fin 2, IntegrableOn (fun x : R2 ↦
      (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single j (1 : ℝ))) ^ 2) sqSet volume :=
    fun j ↦ ((squareBump_cont_partial_sq j).continuousOn.integrableOn_compact
      isBounded_unitSquare.isCompact_closure).mono_set subset_closure
  rw [integral_add (hint 0) (hint 1)]
  have hnn : 0 ≤ ∫ x in sqSet,
      (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 :=
    setIntegral_nonneg unitSquare.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

/-! ### 3. Erratum 2 (Lemma 6 `√η̃` vs. `η̃`) -/

/-- Counterexample to the literal display integral `∫_Ω √(η(φ̃)) ‖∇ṽ‖_F² dx` in Lemma 6: on
`unitSquare` with `(η_+, η_-) = (1, 4)`, `φ̃ ≡ -1` (so `η(φ̃) = 4` while `√η(φ̃) = 2`), and the
compactly supported smooth velocity field `squareBumpVec ∈ H₀¹(unitSquare)²`, the literal integral
equals half the true viscous dissipation and strictly differs from it. -/
theorem counterexample_viscous_dissipation_sqrt :
    ∃ (φTilde : W1p volume unitSquare 2) (vTilde : SobolevH10Vec unitSquare),
      viscousDissipationLiteralSqrt 1 4 φTilde vTilde ≠
        viscousDissipation 1 4 φTilde vTilde := by
  let φm1 : W1p volume unitSquare 2 := constW1p volume_unitSquare_lt_top (-1)
  have hφ_val : W1p.value φm1 =ᵐ[μSq] fun _ ↦ (-1 : ℝ) :=
    value_constW1p_ae volume_unitSquare_lt_top (-1)
  have hlit : viscousDissipationLiteralSqrt 1 4 φm1 squareBumpVec =
      2 * ∫ x in sqSet, gradFrobSqNorm squareBumpVec x := by
    rw [viscousDissipationLiteralSqrt_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hx
    rw [hx, viscosity_neg_one one_ne_zero,
      show Real.sqrt (4 / 1 : ℝ) = 2 by
        rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have htrue : viscousDissipation 1 4 φm1 squareBumpVec =
      4 * ∫ x in sqSet, gradFrobSqNorm squareBumpVec x := by
    rw [viscousDissipation_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hx
    rw [hx, viscosity_neg_one one_ne_zero]; norm_num
  refine ⟨φm1, squareBumpVec, ?_⟩
  rw [hlit, htrue]
  linarith [setIntegral_unitSquare_sq_d0_bump_pos, setIntegral_unitSquare_d0_le_gradFrobSqNorm]

/-! ### 4. Erratum 3 (Theorem 1 `energy_law` omits `∇`) -/

private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let c : ℝ := (∫ t in a..b, f t) / (b - a)
    have hsq_int : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hf_int : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
    have hnonneg : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexpand : (∫ t in a..b, (f t - c) ^ 2) =
        (∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2 := by
      have hsub : (fun t ↦ (f t - c) ^ 2) = fun t ↦ ((f t) ^ 2 - 2 * c * f t) + c ^ 2 := by
        ext t; ring
      rw [hsub, intervalIntegral.integral_add (hsq_int.sub (hf_int.const_mul (2 * c)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hsq_int (hf_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [hexpand] at hnonneg
    have hmul : 0 ≤ (b - a) *
        ((∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2) :=
      mul_nonneg hpos.le hnonneg
    have hident : (b - a) *
        ((∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2) =
        (b - a) * (∫ t in a..b, (f t) ^ 2) - (∫ t in a..b, f t) ^ 2 := by
      dsimp only [c]; field_simp [hpos.ne']; ring
    linarith

private lemma poincare_1d_slice (y : ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, (squareBump (euclid2EquivProd.symm (t, y))) ^ 2 ≤
      (1 / 4 : ℝ) * ∫ t in Ioo (0 : ℝ) 1,
        (fderiv ℝ (squareBump : R2 → ℝ) (euclid2EquivProd.symm (t, y))
          (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ squareBump (euclid2EquivProd.symm (t, y))
  let h' : ℝ → ℝ := fun t ↦ fderiv ℝ (squareBump : R2 → ℝ) (euclid2EquivProd.symm (t, y))
    (EuclideanSpace.single 0 (1 : ℝ))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦
    hasDerivAt_slice_x0 squareBump_differentiable t y
  have hh'_cont : Continuous h' :=
    (squareBump_cont_fderiv.comp
      (euclid2EquivProd_symm_continuous.comp (continuous_id.prodMk continuous_const))).clm_apply
      continuous_const
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have hzero_out : ∀ t : ℝ, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → h t = 0 := fun t ht ↦
    squareBump_zero_of_x0_far (by
      rcases ht with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith)
  have hh'_sq : Continuous (fun s ↦ (h' s) ^ 2) := (continuous_pow 2).comp hh'_cont
  have hh_sq : Continuous (fun s ↦ (h s) ^ 2) := (continuous_pow 2).comp hh_cont
  have hbound : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      (h t) ^ 2 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (h' s) ^ 2 := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := h) (f' := h') (a := 1 / 4) (b := t)
      (fun s _ ↦ hh_deriv s) (hh'_cont.intervalIntegrable _ _)
    rw [hzero_out (1 / 4) (Or.inl le_rfl), sub_zero] at hftc
    have hcs := sq_intervalIntegral_le ht.1 hh'_cont.continuousOn; rw [hftc] at hcs
    have h1 : ∫ s in (1 / 4 : ℝ)..t, (h' s) ^ 2 ≤ ∫ s in (1 / 4 : ℝ)..1, (h' s) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hh'_sq.intervalIntegrable (1 / 4) t) (hh'_sq.intervalIntegrable t 1)]
      have hpos : 0 ≤ ∫ s in t..1, (h' s) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [ht.2]) fun _ _ ↦ sq_nonneg _
      linarith
    have h2 : ∫ s in (1 / 4 : ℝ)..1, (h' s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (h' s) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hh'_sq.intervalIntegrable 0 (1 / 4)) (hh'_sq.intervalIntegrable (1 / 4) 1)]
      have hpos : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4), (h' s) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      linarith
    have hle : ∫ s in (1 / 4 : ℝ)..t, (h' s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (h' s) ^ 2 := h1.trans h2
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (h' s) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hlen : t - 1 / 4 ≤ 1 / 2 := by linarith [ht.2]
    have hnn' : 0 ≤ t - 1 / 4 := by linarith [ht.1]
    nlinarith
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hsplit : ∫ t in (0 : ℝ)..1, (h t) ^ 2 =
      (∫ t in (0 : ℝ)..(1 / 4), (h t) ^ 2) + (∫ t in (1 / 4 : ℝ)..(3 / 4), (h t) ^ 2) +
        (∫ t in (3 / 4 : ℝ)..1, (h t) ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hh_sq.intervalIntegrable 0 (1 / 4)) (hh_sq.intervalIntegrable (1 / 4) (3 / 4)),
      intervalIntegral.integral_add_adjacent_intervals
      (hh_sq.intervalIntegrable 0 (3 / 4)) (hh_sq.intervalIntegrable (3 / 4) 1)]
  have hleft : ∫ t in (0 : ℝ)..(1 / 4), (h t) ^ 2 = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht; simp [hzero_out t (Or.inl ht.2)]
  have hright : ∫ t in (3 / 4 : ℝ)..1, (h t) ^ 2 = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at ht; simp [hzero_out t (Or.inr ht.1)]
  have hmid : ∫ t in (1 / 4 : ℝ)..(3 / 4), (h t) ^ 2 ≤
      (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..1, (h' s) ^ 2 := by
    have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      (hh_sq.intervalIntegrable (1 / 4) (3 / 4)) (intervalIntegrable_const (μ := volume)) hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  linarith

/-- Counterexample to the Theorem 1 `energy_law` display omitting `∇` in the viscous dissipation
term: on `unitSquare` with `(η_+, η_-) = (1, 1)`, `φ̃ ≡ 1`, and `squareBumpVec ∈ H₀¹(unitSquare)²`,
the 1D Poincaré bound yields `∫_Ω ‖ṽ‖² ≤ (1 / 4) ∫_Ω ‖∇ṽ‖_F² < ∫_Ω ‖∇ṽ‖_F²`, so
`viscousDissipationNoGrad` strictly differs from `viscousDissipation`. -/
theorem counterexample_viscous_dissipation_no_grad :
    ∃ (φTilde : W1p volume unitSquare 2) (vTilde : SobolevH10Vec unitSquare),
      viscousDissipationNoGrad 1 1 φTilde vTilde ≠
        viscousDissipation 1 1 φTilde vTilde := by
  let φ1 : W1p volume unitSquare 2 := constW1p volume_unitSquare_lt_top 1
  have hφ_val : W1p.value φ1 =ᵐ[μSq] fun _ ↦ (1 : ℝ) :=
    value_constW1p_ae volume_unitSquare_lt_top (1 : ℝ)
  have hnoGrad : viscousDissipationNoGrad 1 1 φ1 squareBumpVec =
      ∫ x in sqSet, (squareBump x) ^ 2 := by
    rw [viscousDissipationNoGrad_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val, squareBumpVec_velSqNorm_ae] with x hφx hvx
    rw [hφx, viscosity_one one_ne_zero, one_mul, hvx]
  have hgrad : viscousDissipation 1 1 φ1 squareBumpVec =
      ∫ x in sqSet, gradFrobSqNorm squareBumpVec x := by
    rw [viscousDissipation_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hφx
    rw [hφx, viscosity_one one_ne_zero, one_mul]
  have hpoincare : ∫ x in sqSet, (squareBump x) ^ 2 ≤
      (1 / 4 : ℝ) * ∫ x in sqSet,
        (fderiv ℝ (squareBump : R2 → ℝ) x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 := by
    rw [setIntegral_unitSquare_eq, setIntegral_unitSquare_eq, Measure.volume_eq_prod]
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hintL : IntegrableOn (fun p : ℝ × ℝ ↦ (squareBump (euclid2EquivProd.symm p)) ^ 2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
      (((squareBump.continuous.comp euclid2EquivProd_symm_continuous).pow 2).continuousOn
        |>.integrableOn_compact hK).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hintR : IntegrableOn (fun p : ℝ × ℝ ↦
        (fderiv ℝ (squareBump : R2 → ℝ) (euclid2EquivProd.symm p)
          (EuclideanSpace.single 0 (1 : ℝ))) ^ 2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
      (((squareBump_cont_partial_sq 0).comp euclid2EquivProd_symm_continuous).continuousOn
        |>.integrableOn_compact hK).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hintL' : Integrable (fun p : ℝ × ℝ ↦ (squareBump (euclid2EquivProd.symm p)) ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      simpa only [IntegrableOn, ← Measure.prod_restrict] using hintL
    have hintR' : Integrable (fun p : ℝ × ℝ ↦
        (fderiv ℝ (squareBump : R2 → ℝ) (euclid2EquivProd.symm p)
          (EuclideanSpace.single 0 (1 : ℝ))) ^ 2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      simpa only [IntegrableOn, ← Measure.prod_restrict] using hintR
    rw [← Measure.prod_restrict, integral_prod_symm _ hintL', integral_prod_symm _ hintR',
      ← integral_const_mul]
    exact setIntegral_mono_on hintL'.integral_prod_right
      (hintR'.integral_prod_right.const_mul (1 / 4 : ℝ)) measurableSet_Ioo
      fun y _ ↦ poincare_1d_slice y
  refine ⟨φ1, squareBumpVec, ?_⟩
  rw [hnoGrad, hgrad]
  linarith [setIntegral_unitSquare_sq_d0_bump_pos, setIntegral_unitSquare_d0_le_gradFrobSqNorm]

/-! ### 5. Erratum 4 (`eqn:timestep_condition_thr`, missing `²` on `L_{v,max}` and `|·|` on `α`) -/

/-- Counterexample to the literal algebraic time-step implication in `eqn:timestep_condition_thr`
(`numerical_method.tex:733, 836-838`) omitting the square on `L_{v,max}`: on `unitSquare` with
`C_m = (volume unitSquare).toReal = 1`, `ρ_+ = 2, ρ_- = 1` (so `α = alpha 2 1 = 1/4 > 0`), and
`L_{v,max} = 8`, the parameters satisfy the literal square-root bound `δt = 1 ≤ √4 = 2` while
violating `(1 / 8) C_m α L_φ L_v² δt³ ≤ dissip · δt` (`2 > 1`). -/
theorem counterexample_timestep_condition_literal :
    let C_m := (volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))).toReal
    ∃ ρPos ρNeg Lφ Lv Pmax We Cn dissip δt : ℝ,
      0 < ρPos ∧ 0 < ρNeg ∧ 0 < alpha ρPos ρNeg ∧ 0 < Lφ ∧ 0 < Lv ∧ 0 ≤ Pmax ∧
      0 < We ∧ 0 < Cn ∧ 0 < dissip ∧ 0 < δt ∧
      δt ≤ Real.sqrt (dissip /
        (C_m * Lφ ^ 3 * Pmax / (We * Cn) + C_m * alpha ρPos ρNeg * Lφ * Lv / 8)) ∧
      dissip * δt < (1 / 8 : ℝ) * C_m * alpha ρPos ρNeg * Lφ * Lv ^ 2 * δt ^ 3 := by
  have hCm : (volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
    rw [volume_unitSquare, ENNReal.toReal_one]
  have hα : alpha 2 1 = 1 / 4 := by rw [alpha_def]; norm_num
  refine ⟨2, 1, 1, 8, 0, 1, 1, 1, 1,
    by norm_num, by norm_num, by rw [hα]; norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hCm, hα]
    have hval : (1 : ℝ) / ((1 : ℝ) * 1 ^ 3 * 0 / (1 * 1) + 1 * (1 / 4) * 1 * 8 / 8) = 4 := by
      norm_num
    rw [hval, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [hCm, hα]; norm_num

/-- Counterexample to omitting `|·|` around `α` in `eqn:timestep_condition_thr` on `unitSquare`
(`C_m = (volume unitSquare).toReal = 1`): whenever `ρ_+ < ρ_-` (e.g., `ρ_+ = 1, ρ_- = 2`),
`α = alpha 1 2 = -1 / 2 < 0` makes the literal denominator strictly negative for
`P_max = 0, L_φ = L_v = 1`. -/
theorem counterexample_timestep_alpha_sign :
    let C_m := (volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))).toReal
    alpha 1 2 < 0 ∧
    ∀ We Cn : ℝ, 0 < We → 0 < Cn →
      C_m * (1 : ℝ) ^ 3 * (0 : ℝ) / (We * Cn) +
        C_m * alpha 1 2 * (1 : ℝ) * (1 : ℝ) / 8 < 0 := by
  have hCm : (volume (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
    rw [volume_unitSquare, ENNReal.toReal_one]
  have hα : alpha 1 2 = -1 / 2 := by rw [alpha_def]; norm_num
  refine ⟨by linarith, fun _ _ _ _ ↦ by rw [hCm, hα]; norm_num⟩

/-! ### 6. Erratum 5 (Proposition 2 `prop:forcing_aside`, swapped indices) -/

/-- Counterexample to the literal RHS index order in Appendix Proposition 2 (`prop:forcing_aside`):
on `unitSquare` with `φ(x) = x₀ x₁` and `x₀ = (1/4, 3/4) ∈ unitSquare`, for `i = 0` the LHS
`∑ⱼ (∂ⱼ φ)(∂ⱼ ∂₀ φ)` equals `1 / 4`, whereas both the un-summed literal RHS (`j = 1`) and the
Einstein-summed literal RHS equal `3 / 4`. -/
theorem counterexample_forcing_aside_literal :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ 2 φ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x₀ ∈ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∑ j : Fin 2,
        fderiv ℝ φ x₀ (EuclideanSpace.single j (1 : ℝ)) *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) x₀
            (EuclideanSpace.single j (1 : ℝ))) ≠
        (1 / 2 : ℝ) *
          fderiv ℝ (fun y ↦ (fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) x₀
            (EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∑ j : Fin 2,
        fderiv ℝ φ x₀ (EuclideanSpace.single j (1 : ℝ)) *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) x₀
            (EuclideanSpace.single j (1 : ℝ))) ≠
        (1 / 2 : ℝ) * ∑ j : Fin 2,
          fderiv ℝ (fun y ↦ (fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) x₀
            (EuclideanSpace.single j (1 : ℝ)) := by
  let p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let φ : R2 → ℝ := fun x ↦ p0 x * p1 x
  let x₀ : R2 := WithLp.toLp 2 ![1 / 4, 3 / 4]
  have hfd_φ : ∀ x : R2, fderiv ℝ φ x = p0 x • p1 + p1 x • p0 :=
    fun x ↦ (p0.hasFDerivAt.mul p1.hasFDerivAt).fderiv
  have hd0_fun : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) = p1 := by
    ext y; rw [hfd_φ y]; simp [p0, p1]
  have hfd_d0 : fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) x₀ = p1 := by
    rw [hd0_fun]; exact p1.hasFDerivAt.fderiv
  have hfd_sq : fderiv ℝ (fun y ↦ (fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) x₀ =
      (2 * p1 x₀) • p1 := by
    have hsq_fun : (fun y ↦ (fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
        fun y ↦ (p1 y) ^ 2 := by ext y; rw [congrFun hd0_fun y]
    rw [hsq_fun]
    convert ((p1.hasFDerivAt (x := x₀)).pow 2).fderiv using 1
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  refine ⟨φ, x₀, (p0.contDiff.mul p1.contDiff).contDiffOn, ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_unitSquare_iff]
    exact ⟨⟨by norm_num [x₀], by norm_num [x₀]⟩, ⟨by norm_num [x₀], by norm_num [x₀]⟩⟩
  · rw [Fin.sum_univ_two, hfd_φ x₀, hfd_d0, hfd_sq]; norm_num [p0, p1, x₀]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hfd_φ x₀, hfd_d0, hfd_sq]; norm_num [p0, p1, x₀]

/-! ### 7. Erratum 6 (Corollary 1 `Strong equivalence of forcing`) -/

private lemma contDiff_partial_top {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : R2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ f y v) :=
  (hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const

private lemma derivs_zero_of_eventuallyEq_const {f : R2 → ℝ} {x : R2} {c : ℝ}
    (hc : f =ᶠ[𝓝 x] fun _ ↦ c) :
    (∀ j : Fin 2, fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) = 0) ∧
    (∀ j : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) = 0) := by
  have hfd0 : fderiv ℝ f =ᶠ[𝓝 x] fun _ ↦ (0 : R2 →L[ℝ] ℝ) := by
    filter_upwards [EventuallyEq.fderiv (𝕜 := ℝ) hc] with y hy
    rw [hy, fderiv_const_apply]
  refine ⟨fun j ↦ by rw [hfd0.self_of_nhds]; rfl, fun j ↦ ?_⟩
  have h1 : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hfd0.mono fun y hy ↦ by dsimp only; rw [hy]; rfl
  rw [h1.fderiv_eq, fderiv_const_apply]; rfl

/-- Counterexample to the literal pointwise equality claimed in Appendix Corollary 1
(`Strong equivalence of forcing`): on `unitSquare` with `Cn = We = 1`, the smooth compactly
supported phase field `φ = squareBump` and its exact strong chemical potential
`μ = ψ'(φ) - Cn² Δφ` are both `C^∞` and compactly supported inside `unitSquare`, yet the capillary
stress divergence `(Cn / We) ∑ⱼ ∂ⱼ(∂₀ φ ∂ⱼ φ)` differs strictly from `(1 / (We Cn)) φ ∂₀ μ` at a
point `x ∈ unitSquare` because their difference is the nonzero gradient
`-(Cn / We) ∂₀((μ φ - ψ(φ)) / Cn² - (1 / 2) ‖∇φ‖²)`. -/
theorem counterexample_strong_forcing_literal :
    ∃ (φ μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) μ ∧
      HasCompactSupport φ ∧ HasCompactSupport μ ∧
      tsupport φ ⊆ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
      tsupport μ ⊆ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        μ x = freeEnergyDeriv (φ x) - (1 : ℝ) ^ 2 *
          ∑ j : Fin 2,
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ))) ∧
      ∃ x ∈ (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        ((1 : ℝ) / 1) * (∑ j : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ)) *
            fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
            (EuclideanSpace.single j (1 : ℝ))) ≠
        (1 / ((1 : ℝ) * 1)) * (φ x * fderiv ℝ μ x (EuclideanSpace.single 0 (1 : ℝ))) := by
  let φ : R2 → ℝ := squareBump
  let μ : R2 → ℝ := fun x ↦ freeEnergyDeriv (φ x) - (1 : ℝ) ^ 2 *
    ∑ j : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := squareBump.contDiff
  have hμ_cd : ContDiff ℝ (⊤ : ℕ∞) μ := by
    have hfe : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ freeEnergyDeriv (φ x)) := by
      have heq : (fun x ↦ freeEnergyDeriv (φ x)) = fun x ↦ (φ x) ^ 3 - φ x := by
        ext x; exact freeEnergyDeriv_def (φ x)
      rw [heq]; exact (hφ_cd.pow 3).sub hφ_cd
    exact hfe.sub (contDiff_const.mul
      (ContDiff.sum fun j _ ↦ contDiff_partial_top (contDiff_partial_top hφ_cd _) _))
  have hμ_tsupp : tsupport μ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hlap0 := (derivs_zero_of_eventuallyEq_const hzero).2
    exact hx (by dsimp only [μ]; rw [hzero.self_of_nhds, freeEnergyDeriv_def]; simp [hlap0])
  let P : R2 → ℝ := fun y ↦ (μ y * φ y - freeEnergy (φ y)) / (1 : ℝ) ^ 2 -
    (1 / 2 : ℝ) * ∑ j : Fin 2, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P :=
    (((hμ_cd.mul hφ_cd).sub (contDiff_freeEnergy.comp hφ_cd)).div_const _).sub
      (contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_partial_top hφ_cd _).pow 2))
  have hP_center : P squareCenter = 0 := by
    have hone : φ =ᶠ[𝓝 squareCenter] fun _ ↦ (1 : ℝ) := squareBump.eventuallyEq_one
    obtain ⟨hfdc, hlap0⟩ := derivs_zero_of_eventuallyEq_const hone
    have hμc : μ squareCenter = 0 := by
      dsimp only [μ]; rw [hone.self_of_nhds, freeEnergyDeriv_def]; simp [hlap0]
    dsimp only [P]; rw [hμc, hone.self_of_nhds, freeEnergy_def]; simp [hfdc]
  let qPt : R2 := euclid2EquivProd.symm (7 / 8, 1 / 2)
  have hq_not_tsupp : qPt ∉ tsupport φ := by
    rw [squareBump.tsupport_eq, Metric.mem_closedBall, not_le]
    have hle : ‖qPt 0 - squareCenter 0‖ ≤ dist qPt squareCenter := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (qPt - squareCenter) 0
    have hval : ‖qPt 0 - squareCenter 0‖ = 3 / 8 := by
      dsimp only [qPt]; rw [euclid2EquivProd_symm_apply]; norm_num [squareCenter]
    have hrOut : squareBump.rOut = 1 / 4 := rfl
    linarith
  have hP_q : P qPt = -1 / 4 := by
    have hzero : φ =ᶠ[𝓝 qPt] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hq_not_tsupp
    obtain ⟨hfdq, hlap0⟩ := derivs_zero_of_eventuallyEq_const hzero
    have hμq : μ qPt = 0 := by
      dsimp only [μ]; rw [hzero.self_of_nhds, freeEnergyDeriv_def]; simp [hlap0]
    dsimp only [P]; rw [hμq, hzero.self_of_nhds, freeEnergy_def]; simp [hfdq]; norm_num
  let g : ℝ → ℝ := fun s ↦ P (euclid2EquivProd.symm (s, 1 / 2))
  let g' : ℝ → ℝ := fun s ↦ fderiv ℝ P (euclid2EquivProd.symm (s, 1 / 2))
    (EuclideanSpace.single 0 (1 : ℝ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    hasDerivAt_slice_x0 (hP_cd.differentiable (by simp)) s (1 / 2)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (1 / 2 : ℝ) < 7 / 8)
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
  have hcenter : euclid2EquivProd.symm (1 / 2, 1 / 2) = squareCenter := by
    ext i; fin_cases i <;> rfl
  have hg_ne : g' t₀ ≠ 0 := by
    rw [hslope]
    change (P qPt - P (euclid2EquivProd.symm (1 / 2, 1 / 2))) / (7 / 8 - 1 / 2) ≠ 0
    rw [hcenter, hP_q, hP_center]; norm_num
  let x₀ : R2 := euclid2EquivProd.symm (t₀, 1 / 2)
  have hx₀_mem : x₀ ∈ sqSet := slice_mid_mem_unitSquare ht₀
  have hmod := strong_forcing_equivalence_mod_grad (Ω := unitSquare) (We := 1) (Cn := 1)
    one_ne_zero (hφ_cd.contDiffOn.of_le (by simp)) (hμ_cd.contDiffOn.of_le (by simp))
    hx₀_mem rfl 0
  refine ⟨φ, μ, hφ_cd, hμ_cd, squareBump.hasCompactSupport,
    squareBump.hasCompactSupport.of_isClosed_subset (isClosed_tsupport μ) hμ_tsupp,
    squareBump_tsupport_subset, hμ_tsupp.trans squareBump_tsupport_subset, fun _ ↦ rfl,
    x₀, hx₀_mem, fun heq ↦ hg_ne ?_⟩
  change fderiv ℝ (fun y ↦ (μ y * φ y - freeEnergy (φ y)) / (1 : ℝ) ^ 2 -
      (1 / 2 : ℝ) * ∑ j : Fin 2, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x₀
    (EuclideanSpace.single 0 (1 : ℝ)) = 0
  linarith

end Papers.arxiv_2009_06628
