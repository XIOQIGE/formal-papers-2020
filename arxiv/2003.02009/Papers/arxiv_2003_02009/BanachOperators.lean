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

public import Papers.arxiv_2003_02009.ContinuousOperators

/-!
# Banach-Space Continuous Multilinear $p$-Adic Hardy Operators

This module packages the weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ and its
dual operator $H^{p, m, *}_\psi$ as continuous multilinear maps (`ContinuousMultilinearMap ℝ`)
between the $p$-adic Herz Banach spaces $\dot{K}^{\alpha_i, P_i}_{Q_i}(\mathbb{Q}_p^n)$ and
Morrey-Herz Banach spaces $M\dot{K}^{\alpha_i, \lambda_i}_{P_i, Q_i}(\mathbb{Q}_p^n)$, together
with their a.e. evaluation formulas and operator norm upper bounds (`arXiv:2003.02009v1`,
Sections 2–3).

## Main declarations

* `Papers.arxiv_2003_02009.padicMultilinearHardyHomOp`: $H^{p, m}_\psi$ as a
  `ContinuousMultilinearMap ℝ` on homogeneous Herz Banach spaces.
* `Papers.arxiv_2003_02009.padicMultilinearHardyDualHomOp`: $H^{p, m, *}_\psi$ as a
  `ContinuousMultilinearMap ℝ` on homogeneous Herz Banach spaces.
* `Papers.arxiv_2003_02009.padicMultilinearHardyMorreyOp`: $H^{p, m}_\psi$ as a
  `ContinuousMultilinearMap ℝ` on homogeneous Morrey-Herz Banach spaces.
* `Papers.arxiv_2003_02009.padicMultilinearHardyDualMorreyOp`: $H^{p, m, *}_\psi$ as a
  `ContinuousMultilinearMap ℝ` on homogeneous Morrey-Herz Banach spaces.
* `Papers.arxiv_2003_02009.opNorm_padicMultilinearHardyHomOp_le`,
  `Papers.arxiv_2003_02009.opNorm_padicMultilinearHardyDualHomOp_le`,
  `Papers.arxiv_2003_02009.opNorm_padicMultilinearHardyMorreyOp_le`,
  `Papers.arxiv_2003_02009.opNorm_padicMultilinearHardyDualMorreyOp_le`: sharp operator norm
  upper bounds matching Eqs. (2.6), (2.4), (3.2), and (3.4).

## Source correspondence

* `main.tex`:
  - Section 2: Theorems 2.1 and 2.2, sufficiency and upper
    operator norm bounds
  - Section 3: Theorems 3.1 and 3.2, sufficiency and upper
    operator norm bounds
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section IntegrabilityAndUpdateHelpers

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- If an `AEMeasurable` extended function on $\mathbb{Q}_p^n$ ($n \ge 1$) has finite
$L^{Q_0}(S_k)$ seminorm on every sphere $S_k$, it is finite `padicVecHaar`-a.e. -/
theorem ae_lt_top_of_forall_sphere_eLpNorm_lt_top [NeZero n]
    {Q₀ : ℝ} (hQ₀ : 0 < Q₀) {H : (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hH : AEMeasurable H (padicVecHaar p n))
    (hsphere : ∀ k : ℤ,
      eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞) :
    ∀ᵐ x ∂(padicVecHaar p n), H x < ∞ := by
  have hQ₀_ne : ENNReal.ofReal Q₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hQ₀
  have hQ₀_top : ENNReal.ofReal Q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have h_ae_sphere : ∀ k : ℤ,
      ∀ᵐ x ∂((padicVecHaar p n).restrict (padicOriginSphere p n k)), H x < ∞ := by
    intro k
    have h1 : (∫⁻ x in padicOriginSphere p n k, H x ^ Q₀ ∂(padicVecHaar p n)) ^ (1 / Q₀) < ∞ := by
      have hk := hsphere k
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQ₀_ne hQ₀_top hH.restrict.aestronglyMeasurable,
        ENNReal.toReal_ofReal hQ₀.le] at hk
      simpa only [eNorm_eq_self] using hk
    have h2 : ∫⁻ x in padicOriginSphere p n k, H x ^ Q₀ ∂(padicVecHaar p n) < ∞ := by
      have h1' := ENNReal.rpow_lt_rpow h1 hQ₀
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hQ₀.ne', ENNReal.rpow_one,
        ENNReal.top_rpow_of_pos hQ₀] at h1'
    have h3 : ∀ᵐ x ∂((padicVecHaar p n).restrict (padicOriginSphere p n k)), H x ^ Q₀ < ∞ :=
      ae_lt_top' (hH.restrict.pow_const Q₀) h2.ne
    filter_upwards [h3] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hQ₀).mp hx
  have h_ae_union :
      ∀ᵐ x ∂((padicVecHaar p n).restrict (⋃ k : ℤ, padicOriginSphere p n k)), H x < ∞ :=
    (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr h_ae_sphere
  rwa [iUnion_padicOriginSphere_eq_compl_zero, restrict_compl_singleton] at h_ae_union

private lemma forall_sphere_eLpNorm_lt_top_of_padicHomHerzENorm_lt_top
    {α₀ : ℝ} {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀)
    {H : (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hfin : padicHomHerzENorm p n α₀ P₀ Q₀ H < ∞) (k : ℤ) :
    eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hw_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)
  have hle := (le_padicHomHerzENorm p n α₀ hP₀ Q₀ H k).trans_lt hfin
  have heq : eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)))⁻¹ *
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm H (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hw_pos.ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hw_pos.ne')) hle

private lemma forall_sphere_eLpNorm_lt_top_of_padicMorreyHerzENorm_lt_top
    {α₀ : ℝ} {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (lam₀ : ℝ)
    {H : (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hfin : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ H < ∞) (k : ℤ) :
    eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let c : ℝ≥0∞ :=
    ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * lam₀)) * ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀))
  have hc_pos : 0 < c := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
  have hc_top : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hle : c * eLpNorm H (ENNReal.ofReal Q₀)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ := by
    rw [mul_assoc]
    exact (le_padicMorreyHerzENorm p n α₀ hP₀ Q₀ lam₀ H k).trans_lt hfin
  have heq : eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      c⁻¹ * (c * eLpNorm H (ENNReal.ofReal Q₀)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]
  rw [heq]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc_pos.ne')) hle

private lemma padicHomHerzENorm_enorm_lt_top [NeZero n]
    {α P Q : ℝ} (f : PadicHomHerzSpace p n α P Q) :
    padicHomHerzENorm p n α P Q (fun y ↦ ‖f y‖ₑ) < ∞ :=
  (padicHomHerzENorm_mono_ae p n α P Q
    f.aestronglyMeasurable.eNorm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simp only [eNorm_eq_self, le_refl]) :
    padicHomHerzENorm p n α P Q (fun y ↦ ‖f y‖ₑ) ≤ padicHomHerzENorm p n α P Q f).trans_lt
    f.eNorm_lt_top

private lemma padicMorreyHerzENorm_enorm_lt_top [NeZero n]
    {α P Q lam : ℝ} (f : PadicMorreyHerzSpace p n α P Q lam) :
    padicMorreyHerzENorm p n α P Q lam (fun y ↦ ‖f y‖ₑ) < ∞ :=
  (padicMorreyHerzENorm_mono_ae p n α P Q lam
    f.aestronglyMeasurable.eNorm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simp only [eNorm_eq_self, le_refl]) :
    padicMorreyHerzENorm p n α P Q lam (fun y ↦ ‖f y‖ₑ) ≤
      padicMorreyHerzENorm p n α P Q lam f).trans_lt
    f.eNorm_lt_top

private lemma ae_integrable_padicMultilinearHardy_of_ae_lt_top
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) :
    ∀ᵐ x ∂(padicVecHaar p n),
      Integrable (fun t ↦ (∏ i : Fin m, f i (t i • x)) * (ψ t).toReal)
        (padicUnitsPowMeasure p m) := by
  have hprod := aestronglyMeasurable_hardyIntegrand_swap_real p n m hψ hf
  filter_upwards [hprod.prodMk_left, hfin] with x hx_meas hx_fin
  refine ⟨hx_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
  rw [eNorm_mul, enorm_finset_prod_real]
  exact mul_le_mul_right
    (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le) _

private lemma ae_integrable_padicMultilinearHardyDual_of_ae_lt_top
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n))
    (hfin : ∀ᵐ x ∂(padicVecHaar p n),
      padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) :
    ∀ᵐ x ∂(padicVecHaar p n),
      Integrable (fun t ↦
        (∏ i : Fin m, f i ((t i)⁻¹ • x) * (‖t i‖) ^ (-(n : ℝ))) * (ψ t).toReal)
        (padicUnitsPowMeasure p m) := by
  have hprod := aestronglyMeasurable_hardyDualIntegrand_swap_real p n m hψ hf
  filter_upwards [hprod.prodMk_left, hfin] with x hx_meas hx_fin
  refine ⟨hx_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hx_fin
  rw [eNorm_mul, enorm_finset_prod_real]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ ↦ ?_)
    (enorm_eq_ofReal_of_nonneg ENNReal.toReal_nonneg ▸ ENNReal.ofReal_toReal_le)
  rw [eNorm_mul]
  exact mul_le_mul_right (enorm_norm_rpow_neg_le p (t i) n) _

private lemma hardy_update_eq {E : Fin m → Type*} (coeFn : ∀ i, E i → (Fin n → ℚ_[p]) → ℝ)
    [DecidableEq (Fin m)] (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞)
    (f : Π i, E i) (i : Fin m) (g : E i) :
    padicMultilinearHardy p n m ψ
        (Function.update (fun k ↦ coeFn k (f k)) i (coeFn i g)) =
      padicMultilinearHardy p n m ψ (fun j ↦ coeFn j (Function.update f i g j)) := by
  ext x
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma hardyDual_update_eq {E : Fin m → Type*} (coeFn : ∀ i, E i → (Fin n → ℚ_[p]) → ℝ)
    [DecidableEq (Fin m)] (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞)
    (f : Π i, E i) (i : Fin m) (g : E i) :
    padicMultilinearHardyDual p n m ψ
        (Function.update (fun k ↦ coeFn k (f k)) i (coeFn i g)) =
      padicMultilinearHardyDual p n m ψ (fun j ↦ coeFn j (Function.update f i g j)) := by
  ext x
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma integrable_update_coe {E : Fin m → Type*} (coeFn : ∀ i, E i → (Fin n → ℚ_[p]) → ℝ)
    [DecidableEq (Fin m)] {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    {f : Π i, E i} {i : Fin m} {g : E i} {x : Fin n → ℚ_[p]}
    (h : Integrable (fun t ↦ (∏ j, coeFn j (Function.update f i g j) (t j • x)) * (ψ t).toReal)
      (padicUnitsPowMeasure p m)) :
    Integrable (fun t ↦
      (∏ j, Function.update (fun k ↦ coeFn k (f k)) i (coeFn i g) j (t j • x)) * (ψ t).toReal)
      (padicUnitsPowMeasure p m) :=
  h.congr (ae_of_all _ fun t ↦ by
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj])

private lemma integrable_dual_update_coe {E : Fin m → Type*}
    (coeFn : ∀ i, E i → (Fin n → ℚ_[p]) → ℝ) [DecidableEq (Fin m)] {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    {f : Π i, E i} {i : Fin m} {g : E i} {x : Fin n → ℚ_[p]}
    (h : Integrable (fun t ↦
      (∏ j, coeFn j (Function.update f i g j) ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) *
        (ψ t).toReal)
      (padicUnitsPowMeasure p m)) :
    Integrable (fun t ↦
      (∏ j, Function.update (fun k ↦ coeFn k (f k)) i (coeFn i g) j ((t j)⁻¹ • x) *
        (‖t j‖) ^ (-(n : ℝ))) * (ψ t).toReal)
      (padicUnitsPowMeasure p m) :=
  h.congr (ae_of_all _ fun t ↦ by
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj])

end IntegrabilityAndUpdateHelpers

section BanachSpaceHardyOperators

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ as a continuous multilinear
map
$$H^{p, m}_\psi : \prod_{i=1}^m \dot{K}^{\alpha_i, P_i}_{Q_i}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$$
(`main.tex` Theorem 2.1). -/
noncomputable def padicMultilinearHardyHomOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞) :
    ContinuousMultilinearMap ℝ (fun i : Fin m ↦ PadicHomHerzSpace p n (α i) (P i) (Q i))
      (PadicHomHerzSpace p n α₀ P₀ Q₀) :=
  let hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  let hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let hP_pos : ∀ i : Fin m, 0 < P i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hQ_pos : ∀ i : Fin m, 0 < Q i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hmem : ∀ f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i),
      MemPadicHomHerz p n α₀ P₀ Q₀
        (padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) :=
    fun f ↦ memPadicHomHerz_padicMultilinearHardy p n m hα Fact.out hP_pos hsumP Fact.out
      hQ_pos hsumQ hψ hW (fun i ↦ (f i).mem)
  MultilinearMap.mkContinuous
    { toFun := fun f ↦ PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos
        (padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) (hmem f)
      map_update_add' := fun f i g₁ g₂ ↦ by
        refine PadicHomHerzSpace.ext_ae ?_
        have hfin : ∀ g : PadicHomHerzSpace p n (α i) (P i) (Q i),
            ∀ᵐ x ∂(padicVecHaar p n),
              Integrable (fun t ↦
                (∏ j, ((Function.update f i g j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ) (t j • x)) * (ψ t).toReal)
                (padicUnitsPowMeasure p m) := fun g ↦
          ae_integrable_padicMultilinearHardy_of_ae_lt_top p n m hψ
            (fun j ↦ (Function.update f i g j).aestronglyMeasurable)
            (ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀_pos
              (aemeasurable_padicMultilinearHardyENorm p n m hψ
                (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
              (forall_sphere_eLpNorm_lt_top_of_padicHomHerzENorm_lt_top p n hP₀_pos
                (lt_of_le_of_lt
                  (padicHomHerzENorm_padicMultilinearHardyENorm_le p n m hα Fact.out hP_pos hsumP
                    Fact.out hQ_pos hsumQ hψ
                    (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
                  (ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun j _ ↦
                    padicHomHerzENorm_enorm_lt_top p n (Function.update f i g j))))))
        have hcongr :
            padicMultilinearHardy p n m ψ
                (fun j ↦ ((Function.update f i (g₁ + g₂) j :
                  PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardy p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i ((g₁ : (Fin n → ℚ_[p]) → ℝ) + (g₂ : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardy_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicHomHerzSpace.coeFn_add g₁ g₂
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (g₁ + g₂))),
          PadicHomHerzSpace.coeFn_add
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)))
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂))),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂)),
          hcongr, hfin g₁, hfin g₂] with x hL hR hR₁ hR₂ hcx hx₁ hx₂
        rw [hL, hR, Pi.add_apply, hR₁, hR₂, hcx,
          padicMultilinearHardy_update_add p n m
            (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) : (Fin n → ℚ_[p]) → ℝ))
            i g₁ g₂ x
            (integrable_update_coe p n m
              (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
              hx₁)
            (integrable_update_coe p n m
              (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
              hx₂),
          hardy_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₁,
          hardy_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₂]
      map_update_smul' := fun f i c g ↦ by
        refine PadicHomHerzSpace.ext_ae ?_
        have hcongr :
            padicMultilinearHardy p n m ψ
                (fun j ↦ ((Function.update f i (c • g) j :
                  PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardy p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i (c • (g : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardy_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicHomHerzSpace.coeFn_smul c g
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (c • g))),
          PadicHomHerzSpace.coeFn_smul c
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g))),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g)),
          hcongr] with x hL hR hR₁ hcx
        rw [hL, RingHom.id_apply, hR, Pi.smul_apply, smul_eq_mul, hR₁, hcx,
          padicMultilinearHardy_update_smul,
          hardy_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g] }
    (padicMultilinearHardyHomWeight p n m α Q ψ).toReal
    (fun f ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [PadicHomHerzSpace.norm_ofMem hP₀_pos hQ₀_pos]
      have hbound := padicHomHerzENorm_padicMultilinearHardy_le p n m hα Fact.out hP_pos hsumP
        Fact.out hQ_pos hsumQ hψ (fun i ↦ (f i).aestronglyMeasurable)
      have hfin_prod : (∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i)) ≠ ∞ :=
        (ENNReal.prod_lt_top fun i _ ↦ (f i).eNorm_lt_top).ne
      have htoReal : (padicMultilinearHardyHomWeight p n m α Q ψ *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i)).toReal =
          (padicMultilinearHardyHomWeight p n m α Q ψ).toReal * ∏ i : Fin m, ‖f i‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
        rfl
      rw [← htoReal]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hW.ne hfin_prod) hbound)

/-- Pointwise a.e. evaluation formula for `padicMultilinearHardyHomOp`. -/
theorem coeFn_padicMultilinearHardyHomOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞)
    (f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i)) :
    ((padicMultilinearHardyHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW f :
        PadicHomHerzSpace p n α₀ P₀ Q₀) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ)) := by
  dsimp only [padicMultilinearHardyHomOp, MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk]
  exact PadicHomHerzSpace.coeFn_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _

private lemma toReal_mul_prod_le_of_enorm_le {ι : Type*} [Fintype ι] {W : ℝ≥0∞} (hW : W ≠ ∞)
    {e : ι → ℝ≥0∞} (he : ∀ i, e i ≠ ∞) {lhs : ℝ≥0∞}
    (hle : lhs ≤ W * ∏ i : ι, e i) :
    lhs.toReal ≤ W.toReal * ∏ i : ι, (e i).toReal := by
  have hfin_prod : (∏ i : ι, e i) ≠ ∞ :=
    (ENNReal.prod_lt_top fun i _ ↦ lt_top_iff_ne_top.mpr (he i)).ne
  have htoReal : (W * ∏ i : ι, e i).toReal = W.toReal * ∏ i : ι, (e i).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  rw [← htoReal]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hW hfin_prod) hle

/-- Operator norm upper bound for `padicMultilinearHardyHomOp` (`main.tex`, Eq. (2.6)). -/
theorem opNorm_padicMultilinearHardyHomOp_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞) :
    ‖padicMultilinearHardyHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW‖ ≤
      (padicMultilinearHardyHomWeight p n m α Q ψ).toReal := by
  refine MultilinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg fun f ↦ ?_
  dsimp only [MultilinearMap.coe_mk]
  rw [PadicHomHerzSpace.norm_ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)]
  exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
    (padicHomHerzENorm_padicMultilinearHardy_le p n m hα Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumP Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumQ hψ (fun i ↦ (f i).aestronglyMeasurable))

/-- Pointwise norm bound for `padicMultilinearHardyHomOp` (`main.tex`, Eq. (2.5)). -/
theorem padicMultilinearHardyHomOp_apply_norm_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞)
    (f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i)) :
    ‖padicMultilinearHardyHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW f‖ ≤
      (padicMultilinearHardyHomWeight p n m α Q ψ).toReal * ∏ i : Fin m, ‖f i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_padicMultilinearHardyHomOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- The dual weighted multilinear $p$-adic Hardy operator $H^{p, m, *}_\psi$ as a continuous
multilinear map
$$H^{p, m, *}_\psi : \prod_{i=1}^m \dot{K}^{\alpha_i, P_i}_{Q_i}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$$
(`main.tex` Theorem 2.2). -/
noncomputable def padicMultilinearHardyDualHomOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞) :
    ContinuousMultilinearMap ℝ (fun i : Fin m ↦ PadicHomHerzSpace p n (α i) (P i) (Q i))
      (PadicHomHerzSpace p n α₀ P₀ Q₀) :=
  let hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  let hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let hP_pos : ∀ i : Fin m, 0 < P i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hQ_pos : ∀ i : Fin m, 0 < Q i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hmem : ∀ f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i),
      MemPadicHomHerz p n α₀ P₀ Q₀
        (padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) :=
    fun f ↦ memPadicHomHerz_padicMultilinearHardyDual p n m hα Fact.out hP_pos hsumP Fact.out
      hQ_pos hsumQ hψ hW (fun i ↦ (f i).mem)
  MultilinearMap.mkContinuous
    { toFun := fun f ↦ PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos
        (padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) (hmem f)
      map_update_add' := fun f i g₁ g₂ ↦ by
        refine PadicHomHerzSpace.ext_ae ?_
        have hfin : ∀ g : PadicHomHerzSpace p n (α i) (P i) (Q i),
            ∀ᵐ x ∂(padicVecHaar p n),
              Integrable (fun t ↦
                (∏ j, ((Function.update f i g j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ) ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) *
                  (ψ t).toReal)
                (padicUnitsPowMeasure p m) := fun g ↦
          ae_integrable_padicMultilinearHardyDual_of_ae_lt_top p n m hψ
            (fun j ↦ (Function.update f i g j).aestronglyMeasurable)
            (ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀_pos
              (aemeasurable_padicMultilinearHardyDualENorm p n m hψ
                (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
              (forall_sphere_eLpNorm_lt_top_of_padicHomHerzENorm_lt_top p n hP₀_pos
                (lt_of_le_of_lt
                  (padicHomHerzENorm_padicMultilinearHardyDualENorm_le p n m hα Fact.out hP_pos
                    hsumP Fact.out hQ_pos hsumQ hψ
                    (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
                  (ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun j _ ↦
                    padicHomHerzENorm_enorm_lt_top p n (Function.update f i g j))))))
        have hcongr :
            padicMultilinearHardyDual p n m ψ
                (fun j ↦ ((Function.update f i (g₁ + g₂) j :
                  PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardyDual p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i ((g₁ : (Fin n → ℚ_[p]) → ℝ) + (g₂ : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardyDual_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicHomHerzSpace.coeFn_add g₁ g₂
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (g₁ + g₂))),
          PadicHomHerzSpace.coeFn_add
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)))
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂))),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂)),
          hcongr, hfin g₁, hfin g₂] with x hL hR hR₁ hR₂ hcx hx₁ hx₂
        rw [hL, hR, Pi.add_apply, hR₁, hR₂, hcx,
          padicMultilinearHardyDual_update_add p n m
            (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) : (Fin n → ℚ_[p]) → ℝ))
            i g₁ g₂ x
            (integrable_dual_update_coe p n m
              (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
              hx₁)
            (integrable_dual_update_coe p n m
              (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
              hx₂),
          hardyDual_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₁,
          hardyDual_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₂]
      map_update_smul' := fun f i c g ↦ by
        refine PadicHomHerzSpace.ext_ae ?_
        have hcongr :
            padicMultilinearHardyDual p n m ψ
                (fun j ↦ ((Function.update f i (c • g) j :
                  PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardyDual p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicHomHerzSpace p n (α j) (P j) (Q j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i (c • (g : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardyDual_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicHomHerzSpace.coeFn_smul c g
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (c • g))),
          PadicHomHerzSpace.coeFn_smul c
            (PadicHomHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g))),
          PadicHomHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g)),
          hcongr] with x hL hR hR₁ hcx
        rw [hL, RingHom.id_apply, hR, Pi.smul_apply, smul_eq_mul, hR₁, hcx,
          padicMultilinearHardyDual_update_smul,
          hardyDual_update_eq p n m
            (fun j (h : PadicHomHerzSpace p n (α j) (P j) (Q j)) ↦ (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g] }
    (padicMultilinearHardyDualHomWeight p n m α Q ψ).toReal
    (fun f ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [PadicHomHerzSpace.norm_ofMem hP₀_pos hQ₀_pos]
      exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
        (padicHomHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out hP_pos hsumP
          Fact.out hQ_pos hsumQ hψ (fun i ↦ (f i).aestronglyMeasurable)))

/-- Pointwise a.e. evaluation formula for `padicMultilinearHardyDualHomOp`. -/
theorem coeFn_padicMultilinearHardyDualHomOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞)
    (f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i)) :
    ((padicMultilinearHardyDualHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW f :
        PadicHomHerzSpace p n α₀ P₀ Q₀) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ)) := by
  dsimp only [padicMultilinearHardyDualHomOp, MultilinearMap.coe_mkContinuous,
    MultilinearMap.coe_mk]
  exact PadicHomHerzSpace.coeFn_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _

/-- Operator norm upper bound for `padicMultilinearHardyDualHomOp` (`main.tex` Theorem 2.2). -/
theorem opNorm_padicMultilinearHardyDualHomOp_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞) :
    ‖padicMultilinearHardyDualHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW‖ ≤
      (padicMultilinearHardyDualHomWeight p n m α Q ψ).toReal := by
  refine MultilinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg fun f ↦ ?_
  dsimp only [MultilinearMap.coe_mk]
  rw [PadicHomHerzSpace.norm_ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)]
  exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
    (padicHomHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumP Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumQ hψ (fun i ↦ (f i).aestronglyMeasurable))

/-- Pointwise norm bound for `padicMultilinearHardyDualHomOp`. -/
theorem padicMultilinearHardyDualHomOp_apply_norm_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞)
    (f : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i)) :
    ‖padicMultilinearHardyDualHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW f‖ ≤
      (padicMultilinearHardyDualHomWeight p n m α Q ψ).toReal * ∏ i : Fin m, ‖f i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_padicMultilinearHardyDualHomOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- The weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ as a continuous multilinear
map
$$H^{p, m}_\psi : \prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_i}_{P_i, Q_i}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$$
(`main.tex` Theorem 3.1). -/
noncomputable def padicMultilinearHardyMorreyOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞) :
    ContinuousMultilinearMap ℝ (fun i : Fin m ↦ PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i))
      (PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) :=
  let hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  let hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let hP_pos : ∀ i : Fin m, 0 < P i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hQ_pos : ∀ i : Fin m, 0 < Q i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hmem : ∀ f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i),
      MemPadicMorreyHerz p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) :=
    fun f ↦ memPadicMorreyHerz_padicMultilinearHardy p n m hα Fact.out hP_pos hsumP Fact.out
      hQ_pos hsumQ hlam hψ hW (fun i ↦ (f i).mem)
  MultilinearMap.mkContinuous
    { toFun := fun f ↦ PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos
        (padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) (hmem f)
      map_update_add' := fun f i g₁ g₂ ↦ by
        refine PadicMorreyHerzSpace.ext_ae ?_
        have hfin : ∀ g : PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i),
            ∀ᵐ x ∂(padicVecHaar p n),
              Integrable (fun t ↦
                (∏ j, ((Function.update f i g j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ) (t j • x)) * (ψ t).toReal)
                (padicUnitsPowMeasure p m) := fun g ↦
          ae_integrable_padicMultilinearHardy_of_ae_lt_top p n m hψ
            (fun j ↦ (Function.update f i g j).aestronglyMeasurable)
            (ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀_pos
              (aemeasurable_padicMultilinearHardyENorm p n m hψ
                (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
              (forall_sphere_eLpNorm_lt_top_of_padicMorreyHerzENorm_lt_top p n hP₀_pos lam₀
                (lt_of_le_of_lt
                  (padicMorreyHerzENorm_padicMultilinearHardyENorm_le p n m hα Fact.out hP_pos
                    hsumP Fact.out hQ_pos hsumQ hlam hψ
                    (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
                  (ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun j _ ↦
                    padicMorreyHerzENorm_enorm_lt_top p n (Function.update f i g j))))))
        have hcongr :
            padicMultilinearHardy p n m ψ
                (fun j ↦ ((Function.update f i (g₁ + g₂) j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardy p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i ((g₁ : (Fin n → ℚ_[p]) → ℝ) + (g₂ : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardy_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicMorreyHerzSpace.coeFn_add g₁ g₂
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (g₁ + g₂))),
          PadicMorreyHerzSpace.coeFn_add
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)))
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂))),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂)),
          hcongr, hfin g₁, hfin g₂] with x hL hR hR₁ hR₂ hcx hx₁ hx₂
        rw [hL, hR, Pi.add_apply, hR₁, hR₂, hcx,
          padicMultilinearHardy_update_add p n m
            (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
              (Fin n → ℚ_[p]) → ℝ))
            i g₁ g₂ x
            (integrable_update_coe p n m
              (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
                (h : (Fin n → ℚ_[p]) → ℝ))
              hx₁)
            (integrable_update_coe p n m
              (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
                (h : (Fin n → ℚ_[p]) → ℝ))
              hx₂),
          hardy_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₁,
          hardy_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₂]
      map_update_smul' := fun f i c g ↦ by
        refine PadicMorreyHerzSpace.ext_ae ?_
        have hcongr :
            padicMultilinearHardy p n m ψ
                (fun j ↦ ((Function.update f i (c • g) j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardy p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i (c • (g : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardy_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicMorreyHerzSpace.coeFn_smul c g
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (c • g))),
          PadicMorreyHerzSpace.coeFn_smul c
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g))),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g)),
          hcongr] with x hL hR hR₁ hcx
        rw [hL, RingHom.id_apply, hR, Pi.smul_apply, smul_eq_mul, hR₁, hcx,
          padicMultilinearHardy_update_smul,
          hardy_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g] }
    (padicMultilinearHardyMorreyWeight p n m α Q lam ψ).toReal
    (fun f ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [PadicMorreyHerzSpace.norm_ofMem hP₀_pos hQ₀_pos]
      exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
        (padicMorreyHerzENorm_padicMultilinearHardy_le p n m hα Fact.out hP_pos hsumP
          Fact.out hQ_pos hsumQ hlam hψ (fun i ↦ (f i).aestronglyMeasurable)))

/-- Pointwise a.e. evaluation formula for `padicMultilinearHardyMorreyOp`. -/
theorem coeFn_padicMultilinearHardyMorreyOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞)
    (f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i)) :
    ((padicMultilinearHardyMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam ψ hψ hW f :
        PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardy p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ)) := by
  dsimp only [padicMultilinearHardyMorreyOp, MultilinearMap.coe_mkContinuous,
    MultilinearMap.coe_mk]
  exact PadicMorreyHerzSpace.coeFn_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _

/-- Operator norm upper bound for `padicMultilinearHardyMorreyOp` (`main.tex`, Eq. (3.2)). -/
theorem opNorm_padicMultilinearHardyMorreyOp_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞) :
    ‖padicMultilinearHardyMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam ψ hψ hW‖ ≤
      (padicMultilinearHardyMorreyWeight p n m α Q lam ψ).toReal := by
  refine MultilinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg fun f ↦ ?_
  dsimp only [MultilinearMap.coe_mk]
  rw [PadicMorreyHerzSpace.norm_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)]
  exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
    (padicMorreyHerzENorm_padicMultilinearHardy_le p n m hα Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumP Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumQ hlam hψ (fun i ↦ (f i).aestronglyMeasurable))

/-- Pointwise norm bound for `padicMultilinearHardyMorreyOp`. -/
theorem padicMultilinearHardyMorreyOp_apply_norm_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞)
    (f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i)) :
    ‖padicMultilinearHardyMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam ψ hψ hW f‖ ≤
      (padicMultilinearHardyMorreyWeight p n m α Q lam ψ).toReal * ∏ i : Fin m, ‖f i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_padicMultilinearHardyMorreyOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
        ψ hψ hW)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- The dual weighted multilinear $p$-adic Hardy operator $H^{p, m, *}_\psi$ as a continuous
multilinear map
$$H^{p, m, *}_\psi : \prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_i}_{P_i, Q_i}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$$
(`main.tex` Theorem 3.2). -/
noncomputable def padicMultilinearHardyDualMorreyOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞) :
    ContinuousMultilinearMap ℝ (fun i : Fin m ↦ PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i))
      (PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) :=
  let hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  let hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let hP_pos : ∀ i : Fin m, 0 < P i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hQ_pos : ∀ i : Fin m, 0 < Q i := fun _ ↦ zero_lt_one.trans_le Fact.out
  let hmem : ∀ f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i),
      MemPadicMorreyHerz p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) :=
    fun f ↦ memPadicMorreyHerz_padicMultilinearHardyDual p n m hα Fact.out hP_pos hsumP Fact.out
      hQ_pos hsumQ hlam hψ hW (fun i ↦ (f i).mem)
  MultilinearMap.mkContinuous
    { toFun := fun f ↦ PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos
        (padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ))) (hmem f)
      map_update_add' := fun f i g₁ g₂ ↦ by
        refine PadicMorreyHerzSpace.ext_ae ?_
        have hfin : ∀ g : PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i),
            ∀ᵐ x ∂(padicVecHaar p n),
              Integrable (fun t ↦
                (∏ j, ((Function.update f i g j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ) ((t j)⁻¹ • x) * (‖t j‖) ^ (-(n : ℝ))) *
                  (ψ t).toReal)
                (padicUnitsPowMeasure p m) := fun g ↦
          ae_integrable_padicMultilinearHardyDual_of_ae_lt_top p n m hψ
            (fun j ↦ (Function.update f i g j).aestronglyMeasurable)
            (ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀_pos
              (aemeasurable_padicMultilinearHardyDualENorm p n m hψ
                (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
              (forall_sphere_eLpNorm_lt_top_of_padicMorreyHerzENorm_lt_top p n hP₀_pos lam₀
                (lt_of_le_of_lt
                  (padicMorreyHerzENorm_padicMultilinearHardyDualENorm_le p n m hα Fact.out hP_pos
                    hsumP Fact.out hQ_pos hsumQ hlam hψ
                    (fun j ↦ (Function.update f i g j).aestronglyMeasurable.eNorm))
                  (ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun j _ ↦
                    padicMorreyHerzENorm_enorm_lt_top p n (Function.update f i g j))))))
        have hcongr :
            padicMultilinearHardyDual p n m ψ
                (fun j ↦ ((Function.update f i (g₁ + g₂) j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardyDual p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i ((g₁ : (Fin n → ℚ_[p]) → ℝ) + (g₂ : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardyDual_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicMorreyHerzSpace.coeFn_add g₁ g₂
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (g₁ + g₂))),
          PadicMorreyHerzSpace.coeFn_add
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)))
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂))),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₁)),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g₂)),
          hcongr, hfin g₁, hfin g₂] with x hL hR hR₁ hR₂ hcx hx₁ hx₂
        rw [hL, hR, Pi.add_apply, hR₁, hR₂, hcx,
          padicMultilinearHardyDual_update_add p n m
            (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
              (Fin n → ℚ_[p]) → ℝ))
            i g₁ g₂ x
            (integrable_dual_update_coe p n m
              (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
                (h : (Fin n → ℚ_[p]) → ℝ))
              hx₁)
            (integrable_dual_update_coe p n m
              (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
                (h : (Fin n → ℚ_[p]) → ℝ))
              hx₂),
          hardyDual_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₁,
          hardyDual_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g₂]
      map_update_smul' := fun f i c g ↦ by
        refine PadicMorreyHerzSpace.ext_ae ?_
        have hcongr :
            padicMultilinearHardyDual p n m ψ
                (fun j ↦ ((Function.update f i (c • g) j :
                  PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                  (Fin n → ℚ_[p]) → ℝ)) =ᵐ[padicVecHaar p n]
              padicMultilinearHardyDual p n m ψ
                (Function.update
                  (fun j ↦ ((f j : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) :
                    (Fin n → ℚ_[p]) → ℝ))
                  i (c • (g : (Fin n → ℚ_[p]) → ℝ))) := by
          refine padicMultilinearHardyDual_congr_ae p n m EventuallyEq.rfl fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hj
          · simpa only [Function.update_self] using PadicMorreyHerzSpace.coeFn_smul c g
          · simp only [Function.update_of_ne hj, EventuallyEq.rfl]
        filter_upwards [PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _
            (hmem (Function.update f i (c • g))),
          PadicMorreyHerzSpace.coeFn_smul c
            (PadicMorreyHerzSpace.ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g))),
          PadicMorreyHerzSpace.coeFn_ofMem hP₀_pos hQ₀_pos _ (hmem (Function.update f i g)),
          hcongr] with x hL hR hR₁ hcx
        rw [hL, RingHom.id_apply, hR, Pi.smul_apply, smul_eq_mul, hR₁, hcx,
          padicMultilinearHardyDual_update_smul,
          hardyDual_update_eq p n m
            (fun j (h : PadicMorreyHerzSpace p n (α j) (P j) (Q j) (lam j)) ↦
              (h : (Fin n → ℚ_[p]) → ℝ))
            ψ f i g] }
    (padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ).toReal
    (fun f ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [PadicMorreyHerzSpace.norm_ofMem hP₀_pos hQ₀_pos]
      exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
        (padicMorreyHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out hP_pos hsumP
          Fact.out hQ_pos hsumQ hlam hψ (fun i ↦ (f i).aestronglyMeasurable)))

/-- Pointwise a.e. evaluation formula for `padicMultilinearHardyDualMorreyOp`. -/
theorem coeFn_padicMultilinearHardyDualMorreyOp [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞)
    (f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i)) :
    ((padicMultilinearHardyDualMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
        ψ hψ hW f :
        PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n]
      padicMultilinearHardyDual p n m ψ (fun i ↦ (f i : (Fin n → ℚ_[p]) → ℝ)) := by
  dsimp only [padicMultilinearHardyDualMorreyOp, MultilinearMap.coe_mkContinuous,
    MultilinearMap.coe_mk]
  exact PadicMorreyHerzSpace.coeFn_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _

/-- Operator norm upper bound for `padicMultilinearHardyDualMorreyOp` (`main.tex`, Eq. (3.4)). -/
theorem opNorm_padicMultilinearHardyDualMorreyOp_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞) :
    ‖padicMultilinearHardyDualMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
        ψ hψ hW‖ ≤
      (padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ).toReal := by
  refine MultilinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg fun f ↦ ?_
  dsimp only [MultilinearMap.coe_mk]
  rw [PadicMorreyHerzSpace.norm_ofMem
    (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)]
  exact toReal_mul_prod_le_of_enorm_le hW.ne (fun i ↦ (f i).eNorm_ne_top)
    (padicMorreyHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumP Fact.out
      (fun _ ↦ zero_lt_one.trans_le Fact.out) hsumQ hlam hψ (fun i ↦ (f i).aestronglyMeasurable))

/-- Pointwise norm bound for `padicMultilinearHardyDualMorreyOp`. -/
theorem padicMultilinearHardyDualMorreyOp_apply_norm_le [NeZero n]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞)
    (f : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i)) :
    ‖padicMultilinearHardyDualMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
        ψ hψ hW f‖ ≤
      (padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ).toReal * ∏ i : Fin m, ‖f i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_padicMultilinearHardyDualMorreyOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam
        hlam ψ hψ hW)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

end BanachSpaceHardyOperators

end Papers.arxiv_2003_02009
