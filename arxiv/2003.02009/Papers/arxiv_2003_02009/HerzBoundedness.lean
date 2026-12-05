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

public import Papers.arxiv_2003_02009.TruncatedWeights

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundedness and Exact Operator Norms on Homogeneous $p$-Adic Herz Spaces

This module completes the proof of Theorems 2.1 and 2.2 of
`arXiv:2003.02009v1` for the weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ and its
dual operator $H^{p, m, *}_\psi$ on products of homogeneous $p$-adic Herz spaces
$\prod_{i=1}^m \dot{K}^{\alpha_i, P_i}_{Q_i}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$:

1. **Necessity of the weight conditions Eqs. (2.1) and (2.3)**:
   When $P_i = m P_0$ and $Q_i = m Q_0$, boundedness of $H^{p, m}_\psi$ (resp. $H^{p, m, *}_\psi$)
   implies $W_\psi^{\mathrm{Hom}} \le C < \infty$ (resp. $W_\psi^{\mathrm{Hom}, *} \le C < \infty$)
   via radial test functions `padicPowerTail` (resp. `padicPowerHead`), letting $\varepsilon \to
   0^+$, and taking the monotone supremum over truncated boxes `padicUnitsBox p m l` and height
   cutoffs `M`.
2. **Exact operator norm equalities**:
   $$\|H^{p, m}_\psi\|_{\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0} \to
     \dot{K}^{\alpha_0, P_0}_{Q_0}} = W_\psi^{\mathrm{Hom}}, \qquad
   \|H^{p, m, *}_\psi\|_{\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0} \to
     \dot{K}^{\alpha_0, P_0}_{Q_0}} = W_\psi^{\mathrm{Hom}, *}.$$
3. **If-and-only-if boundedness characterizations and $m = 1$ linear specializations**.

## Source correspondence

* `main.tex` (Section 2, lines 94–176):
  - Theorem 2.1: `padicMultilinearHardyHomOp`,
    `opNorm_padicMultilinearHardyHomOp_le`, `padicMultilinearHardyHomWeight_le_of_enorm_bound`,
    `opNorm_padicMultilinearHardyHomOp_eq`, `padicMultilinearHardy_hom_bounded_iff`
  - Theorem 2.2: `padicMultilinearHardyDualHomOp`,
    `opNorm_padicMultilinearHardyDualHomOp_le`,
    `padicMultilinearHardyDualHomWeight_le_of_enorm_bound`,
    `opNorm_padicMultilinearHardyDualHomOp_eq`, `padicMultilinearHardyDual_hom_bounded_iff`

## Formalization Notes

* In Theorem 2.2 (`main.tex` line 102), the converse sentence prints $H^{p, m}_\psi$ instead of
  $H^{p, m, *}_\psi$; `padicMultilinearHardyDualHomWeight_le_of_enorm_bound` and
  `padicMultilinearHardyDual_hom_bounded_iff` state the true converse for $H^{p, m, *}_\psi$;
  see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section Helpers

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma ennreal_mul_geom_rpow_lt_top {p a P₀ c : ℝ}
    (hp1 : 1 < p) (ha : 0 < a) (hP₀ : 0 < P₀) :
    ENNReal.ofReal c * (∑' k : ℕ, (ENNReal.ofReal (p ^ (-a))) ^ k) ^ (1 / P₀) < ∞ := by
  set r₀ : ℝ≥0∞ := ENNReal.ofReal (p ^ (-a))
  have hr₀_lt1 : r₀ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ha))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (tsum_geometric_lt_top.mpr hr₀_lt1).ne)

private lemma le_of_mul_le_mul_right_pos_lt_top {W B C : ℝ≥0∞}
    (hB_pos : 0 < B) (hB_top : B < ∞) (h : W * B ≤ C * B) : W ≤ C := by
  calc W = (W * B) * B⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hB_pos.ne' hB_top.ne, mul_one]
    _ ≤ (C * B) * B⁻¹ := by gcongr
    _ = C := by rw [mul_assoc, ENNReal.mul_inv_cancel hB_pos.ne' hB_top.ne, mul_one]

/-- The geometric-series Herz norm product of `padicPowerHead` is strictly positive and finite for
any $\varepsilon > 0$. -/
theorem prod_padicHomHerzENorm_padicPowerHead_pos_and_lt_top [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε) :
    0 < (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) ∧
      (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) < ∞ := by
  rw [prod_padicHomHerzENorm_padicPowerHead p n m α ε hP₀ hQ₀,
    ← prod_padicHomHerzENorm_padicPowerTail p n m α ε hP₀ hQ₀]
  exact prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top p n m α hP₀ hQ₀ hε

/-- Membership of `padicPowerTail p n (α i + n / (m * Q₀) + ε)` in
$\dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n)$ for $\varepsilon > 0$. -/
theorem memPadicHomHerz_padicPowerTail [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε) (i : Fin m) :
    MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
      (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [memPadicHomHerz_iff p n (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  refine ⟨aestronglyMeasurable_padicPowerTail p n _, ?_⟩
  rw [padicHomHerzENorm_padicPowerTail p n (α i) ε (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  exact ennreal_mul_geom_rpow_lt_top hp1 (by positivity) (mul_pos hm_pos hP₀)

/-- Membership of `padicPowerHead p n (α i + n / (m * Q₀) - ε)` in
$\dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n)$ for $\varepsilon > 0$. -/
theorem memPadicHomHerz_padicPowerHead [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε) (i : Fin m) :
    MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
      (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [memPadicHomHerz_iff p n (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  refine ⟨aestronglyMeasurable_padicPowerHead p n _, ?_⟩
  rw [padicHomHerzENorm_padicPowerHead p n (α i) ε (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  exact ennreal_mul_geom_rpow_lt_top hp1 (by positivity) (mul_pos hm_pos hP₀)

lemma sum_one_div_natCast_mul (m : ℕ) [NeZero m] (r : ℝ) :
    ∑ _ : Fin m, 1 / ((m : ℝ) * r) = 1 / r := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_one_div_eq_of_eq_natCast_mul (m : ℕ) [NeZero m] {P : Fin m → ℝ} (P₀ : ℝ)
    (hP : ∀ i : Fin m, P i = (m : ℝ) * P₀) :
    ∑ i : Fin m, 1 / P i = 1 / P₀ := by
  simp_rw [hP]
  exact sum_one_div_natCast_mul m P₀

lemma measurable_ennreal_nnnorm_rpow_prod (r : Fin m → ℝ) :
    Measurable fun t : Fin m → ℚ_[p] ↦ ∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (r i) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    ((ENNReal.continuous_coe.comp continuous_nnNorm).measurable.pow_const (r i)).comp
      (measurable_pi_apply i)

private lemma ae_lt_top_of_padicHomHerzENorm_lt_top [NeZero n]
    {α₀ P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {H : (Fin n → ℚ_[p]) → ℝ≥0∞} (hH : AEMeasurable H (padicVecHaar p n))
    (hfin : padicHomHerzENorm p n α₀ P₀ Q₀ H < ∞) :
    ∀ᵐ x ∂(padicVecHaar p n), H x < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀ hH fun k ↦ ?_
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

private lemma weight_le_of_trunc_eps_le {G : (Fin m → ℚ_[p]) → ℝ≥0∞} (hG : Measurable G)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ (l M : ℕ) {ε : ℝ}, 0 < ε →
      (∫⁻ t, G t * padicTruncWeight p m ψ l M t ∂(padicUnitsPowMeasure p m)) *
        ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) ≤ C) :
    ∫⁻ t, G t * ψ t ∂(padicUnitsPowMeasure p m) ≤ C := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [lintegral_padicUnitsPow_eq_iSup_trunc p m hG hψ]
  refine iSup_le fun l ↦ iSup_le fun M ↦ ?_
  set W_lm : ℝ≥0∞ := ∫⁻ t, G t * padicTruncWeight p m ψ l M t ∂(padicUnitsPowMeasure p m)
  have hcont : Continuous fun ε : ℝ ↦ (p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε)) :=
    continuous_const.rpow (continuous_const.mul (continuous_const.mul continuous_id))
      (fun _ ↦ Or.inl hp_pos.ne')
  have htend_real :
      Tendsto (fun N : ℕ ↦ (p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * (1 / ((N : ℝ) + 1)))))
        atTop (𝓝 1) := by
    have hlim : Tendsto (fun ε : ℝ ↦ (p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) (𝓝 0) (𝓝 1) := by
      simpa using hcont.tendsto 0
    simpa [Function.comp_def] using hlim.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_enn :
      Tendsto (fun N : ℕ ↦ W_lm *
          ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * (1 / ((N : ℝ) + 1))))))
        atTop (𝓝 (W_lm * 1)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inl one_ne_zero)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  rw [mul_one] at htend_enn
  exact le_of_tendsto htend_enn (Eventually.of_forall fun N ↦ hbound l M (by positivity))

end Helpers

section HomHerzTheorem21

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma trunc_homWeight_mul_eps_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i))
    (l M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (padicTruncWeight p m ψ l M) *
      ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) ≤ C := by
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε)
  let B : ℝ≥0∞ := ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)
  obtain ⟨hB_pos, hB_top⟩ := prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top p n m α hP₀ hQ₀ hε
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
  have hf_mem : ∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    memPadicHomHerz_padicPowerTail p n m α hP₀ hQ₀ hε
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerTail p n _)
  have hmono : padicHomHerzENorm p n α₀ P₀ Q₀
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc (ae_of_all _ fun x ↦ by
      rw [eNorm_eq_self]
      exact enorm_padicMultilinearHardy_trunc_le_enorm p n m hf_nn l M x)
  have hge := padicHomHerzENorm_padicMultilinearHardy_trunc_ge p n m hα hP₀ hQ₀ hε hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top
    (hge.trans (hmono.trans (hbound f hf_nn hf_mem)))

/-- **Theorem 2.1 (Necessity & Weight Bound, Lebesgue Form, `main.tex`, Eq. (2.7))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and $H^{p, m}_\psi$ is bounded with constant $C$ on nonnegative
functions in $\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}} \le C$. -/
theorem padicMultilinearHardyHomWeight_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ ≤ C := by
  rw [padicMultilinearHardyHomWeight_def]
  exact weight_le_of_trunc_eps_le p m
    (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀)))) hψ
    (trunc_homWeight_mul_eps_le_of_enorm_bound p n m hα hP₀ hQ₀ hψ hbound)

/-- **Theorem 2.1 (Necessity of Weight Finiteness, Lebesgue Form, `main.tex`, Eq. (2.1))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and $H^{p, m}_\psi$ is bounded on nonnegative functions in
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}} < \infty$. -/
theorem padicMultilinearHardyHomWeight_lt_top_of_enorm_bounded [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hbdd : ∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  exact (padicMultilinearHardyHomWeight_le_of_enorm_bound p n m hα hP₀ hQ₀ hψ hC).trans_lt
    ENNReal.ofReal_lt_top

/-- **Theorem 2.1 (Necessity & Weight Bound, Bochner Form, `main.tex`, Eqs. (2.1) & (2.7))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and the Bochner operator `padicMultilinearHardy p n m ψ` is a.e.
well-defined and bounded with constant $C$ on nonnegative functions in
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}} \le C$. -/
theorem padicMultilinearHardyHomWeight_le_of_bochner_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hwell : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ ≤ C := by
  rw [padicMultilinearHardyHomWeight_def]
  refine weight_le_of_trunc_eps_le p m
    (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀)))) hψ
    fun l M ε hε ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε)
  obtain ⟨hB_pos, hB_top⟩ := prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top p n m α hP₀ hQ₀ hε
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
    fun i ↦ aestronglyMeasurable_padicPowerTail p n _
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
  have hf_mem : ∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    memPadicHomHerz_padicPowerTail p n m α hP₀ hQ₀ hε
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hmono : padicHomHerzENorm p n α₀ P₀ Q₀
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc
      (ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        (hwell f hf_nn hf_mem) l M)
  have hge := padicHomHerzENorm_padicMultilinearHardy_trunc_ge p n m hα hP₀ hQ₀ hε hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top
    (hge.trans (hmono.trans (hbound f hf_nn hf_mem)))

/-- **Theorem 2.1 (Operator Norm Lower Bound, `main.tex`, Eq. (2.7))**:
When $P_i = m P_0$, $Q_i = m Q_0$, and $W_\psi^{\mathrm{Hom}} < \infty$, the Banach operator norm of
`padicMultilinearHardyHomOp` is at least $(W_\psi^{\mathrm{Hom}}).\mathrm{toReal}$. -/
theorem le_opNorm_padicMultilinearHardyHomOp [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞) :
    (padicMultilinearHardyHomWeight p n m α Q ψ).toReal ≤
      ‖padicMultilinearHardyHomOp p n m α₀ α hα
          P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
          Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
          ψ hψ hW‖ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let T := padicMultilinearHardyHomOp p n m α₀ α hα
    P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
    Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq) ψ hψ hW
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
    forall_box_lintegral_lt_top_of_homWeight p n m hW
  have hP_fun : P = fun _ ↦ (m : ℝ) * P₀ := funext hP_eq
  have hQ_fun : Q = fun _ ↦ (m : ℝ) * Q₀ := funext hQ_eq
  have hW_eq : padicMultilinearHardyHomWeight p n m α Q ψ =
      padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ := by rw [hQ_fun]
  have hW_le : padicMultilinearHardyHomWeight p n m α Q ψ ≤ ENNReal.ofReal ‖T‖ := by
    rw [hW_eq, padicMultilinearHardyHomWeight_def]
    refine weight_le_of_trunc_eps_le p m
      (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀)))) hψ
      fun l M ε hε ↦ ?_
    let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
      fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε)
    have hf_mem : ∀ i : Fin m, MemPadicHomHerz p n (α i) (P i) (Q i) (f i) := fun i ↦ by
      rw [hP_fun, hQ_fun]
      exact memPadicHomHerz_padicPowerTail p n m α hP₀_pos hQ₀_pos hε i
    let F : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i) := fun i ↦
      PadicHomHerzSpace.ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
        (f i) (hf_mem i)
    let B : ℝ≥0∞ :=
      ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)
    obtain ⟨hB_pos, hB_top⟩ :=
      prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top p n m α hP₀_pos hQ₀_pos hε
    have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
      fun i ↦ aestronglyMeasurable_padicPowerTail p n _
    have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
    have hae_fin : ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞ :=
      ae_padicMultilinearHardyENorm_padicPowerTail_lt_top p n m hbox _
    have hcongr_f : ∀ i : Fin m, (F i : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f i :=
      fun i ↦ PadicHomHerzSpace.coeFn_ofMem
        (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _
    have hae_le : ∀ᵐ x ∂(padicVecHaar p n),
        ‖padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
          ‖((T F : PadicHomHerzSpace p n α₀ P₀ Q₀) : (Fin n → ℚ_[p]) → ℝ) x‖ₑ := by
      have h1 := ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        hae_fin l M
      have h2 := padicMultilinearHardy_congr_ae p n m
        (EventuallyEq.rfl : ψ =ᵐ[padicUnitsPowMeasure p m] ψ) hcongr_f
      have h3 := coeFn_padicMultilinearHardyHomOp p n m α₀ α hα
        P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
        Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq) ψ hψ hW F
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [T]
      rw [hx3, hx2]
      exact hx1
    have hmeas_trunc : AEStronglyMeasurable
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
      aestronglyMeasurable_padicMultilinearHardy p n m
        (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
    have hnorm_le : padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
        ENNReal.ofReal ‖T‖ * B := by
      calc padicHomHerzENorm p n α₀ P₀ Q₀
            (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f)
        _ ≤ padicHomHerzENorm p n α₀ P₀ Q₀ (T F) :=
            padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc hae_le
        _ = ENNReal.ofReal ‖T F‖ := (PadicHomHerzSpace.enorm_eq_padicHomHerzENorm (T F)).symm
        _ ≤ ENNReal.ofReal (‖T‖ * ∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_le_ofReal (T.le_opNorm F)
        _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal (∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_mul (norm_nonneg T)
        _ = ENNReal.ofReal ‖T‖ * B := by
            congr 1
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [PadicHomHerzSpace.norm_ofMem
                (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out),
              ENNReal.ofReal_toReal (hf_mem i).2.ne, hP_fun, hQ_fun]
    have hge := padicHomHerzENorm_padicMultilinearHardy_trunc_ge p n m hα hP₀_pos hQ₀_pos hε hψ l M
    exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top (hge.trans hnorm_le)
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg T) hW_le

/-- **Theorem 2.1 (Exact Operator Norm Equality, `main.tex` Theorem 2.1 display)**:
When $P_i = m P_0$, $Q_i = m Q_0$, and $W_\psi^{\mathrm{Hom}} < \infty$, the operator norm of
$H^{p, m}_\psi : \prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ equals $W_\psi^{\mathrm{Hom}}$ exactly. -/
theorem opNorm_padicMultilinearHardyHomOp_eq [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞) :
    ‖padicMultilinearHardyHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW‖ =
      (padicMultilinearHardyHomWeight p n m α Q ψ).toReal :=
  le_antisymm
    (opNorm_padicMultilinearHardyHomOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW)
    (le_opNorm_padicMultilinearHardyHomOp p n m α₀ α hα P₀ P hP_eq Q₀ Q hQ_eq ψ hψ hW)

/-- **Theorem 2.1 (Complete Characterization on Homogeneous Herz Spaces, Lebesgue Form)**:
When $P_i = m P_0$ and $Q_i = m Q_0$ ($1 \le P_0, Q_0 < \infty$), $H^{p, m}_\psi$ is bounded
from $\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n)$ to
$\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ if and only if
$W_\psi^{\mathrm{Hom}} < \infty$. -/
theorem padicMultilinearHardy_enorm_hom_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) ↔
      padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨padicMultilinearHardyHomWeight_lt_top_of_enorm_bounded p n m hα hP₀_pos hQ₀_pos hψ,
    fun hW ↦ ⟨(padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ).toReal,
      fun f _ hf_mem ↦ ?_⟩⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  have hbound := padicHomHerzENorm_padicMultilinearHardyENorm_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm)
  have heq :
      (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (fun x ↦ ‖f i x‖ₑ)) =
      ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    Finset.prod_congr rfl fun i _ ↦
      padicHomHerzENorm_enorm p n (hf_mem i).aestronglyMeasurable
  rwa [heq] at hbound

/-- **Theorem 2.1 (Complete Characterization on Homogeneous Herz Spaces, Bochner Form)**:
When $P_i = m P_0$ and $Q_i = m Q_0$ ($1 \le P_0, Q_0 < \infty$), the Bochner operator
$H^{p, m}_\psi$ is a.e. well-defined and bounded on
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ if and only if
$W_\psi^{\mathrm{Hom}} < \infty$. -/
theorem padicMultilinearHardy_hom_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    ((∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
        ∀ᵐ x ∂(padicVecHaar p n),
          padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) ∧
      (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
        padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) ≤
          ENNReal.ofReal C *
            ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i))) ↔
      padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun ⟨hwell, C, hC⟩ ↦ (padicMultilinearHardyHomWeight_le_of_bochner_bound p n m hα
    hP₀_pos hQ₀_pos hψ hwell hC).trans_lt ENNReal.ofReal_lt_top, fun hW ↦ ?_⟩
  obtain ⟨C, hC⟩ := (padicMultilinearHardy_enorm_hom_bounded_iff p n m α₀ α hα P₀ Q₀ ψ hψ).mpr hW
  refine ⟨fun f hf_nn hf_mem ↦ ae_lt_top_of_padicHomHerzENorm_lt_top p n hP₀_pos hQ₀_pos
    (aemeasurable_padicMultilinearHardyENorm p n m hψ
      (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm))
    ((hC f hf_nn hf_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top fun i _ ↦ (hf_mem i).2))),
    (padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ).toReal,
    fun f _ hf_mem ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  exact padicHomHerzENorm_padicMultilinearHardy_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n)

end HomHerzTheorem21

section DualHomHerzTheorem22

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma trunc_dualHomWeight_mul_eps_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i))
    (l M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (padicTruncWeight p m ψ l M) *
      ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) ≤ C := by
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε)
  obtain ⟨hB_pos, hB_top⟩ := prod_padicHomHerzENorm_padicPowerHead_pos_and_lt_top p n m α hP₀ hQ₀ hε
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
  have hf_mem : ∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    memPadicHomHerz_padicPowerHead p n m α hP₀ hQ₀ hε
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerHead p n _)
  have hmono : padicHomHerzENorm p n α₀ P₀ Q₀
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc (ae_of_all _ fun x ↦ by
      rw [eNorm_eq_self]
      exact enorm_padicMultilinearHardyDual_trunc_le_enorm p n m hf_nn l M x)
  have hge := padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα hP₀ hQ₀ hε hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top
    (hge.trans (hmono.trans (hbound f hf_nn hf_mem)))

/-- **Theorem 2.2 (Necessity & Weight Bound, Lebesgue Form, `main.tex`, Eq. (2.3))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and $H^{p, m, *}_\psi$ is bounded with constant $C$ on nonnegative
functions in $\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}, *} \le C$. -/
theorem padicMultilinearHardyDualHomWeight_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ ≤ C := by
  rw [padicMultilinearHardyDualHomWeight_def]
  exact weight_le_of_trunc_eps_le p m
    (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ α i - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀)))) hψ
    (trunc_dualHomWeight_mul_eps_le_of_enorm_bound p n m hα hP₀ hQ₀ hψ hbound)

/-- **Theorem 2.2 (Necessity of Weight Finiteness, Lebesgue Form, `main.tex`, Eq. (2.3))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and $H^{p, m, *}_\psi$ is bounded on nonnegative functions in
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}, *} < \infty$. -/
theorem padicMultilinearHardyDualHomWeight_lt_top_of_enorm_bounded [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hbdd : ∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  exact (padicMultilinearHardyDualHomWeight_le_of_enorm_bound p n m hα hP₀ hQ₀ hψ hC).trans_lt
    ENNReal.ofReal_lt_top

/-- **Theorem 2.2 (Necessity & Weight Bound, Bochner Form, `main.tex`, Eq. (2.3))**:
If $P_i = m P_0$, $Q_i = m Q_0$, and the Bochner dual operator `padicMultilinearHardyDual p n m ψ`
is a.e. well-defined and bounded with constant $C$ on nonnegative functions in
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, then $W_\psi^{\mathrm{Hom}, *} \le C$. -/
theorem padicMultilinearHardyDualHomWeight_le_of_bochner_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hwell : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) ≤
        C * ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) :
    padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ ≤ C := by
  rw [padicMultilinearHardyDualHomWeight_def]
  refine weight_le_of_trunc_eps_le p m
    (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ α i - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀)))) hψ
    fun l M ε hε ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε)
  obtain ⟨hB_pos, hB_top⟩ := prod_padicHomHerzENorm_padicPowerHead_pos_and_lt_top p n m α hP₀ hQ₀ hε
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
    fun i ↦ aestronglyMeasurable_padicPowerHead p n _
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
  have hf_mem : ∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    memPadicHomHerz_padicPowerHead p n m α hP₀ hQ₀ hε
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hmono : padicHomHerzENorm p n α₀ P₀ Q₀
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc
      (ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        (hwell f hf_nn hf_mem) l M)
  have hge := padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα hP₀ hQ₀ hε hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top
    (hge.trans (hmono.trans (hbound f hf_nn hf_mem)))

/-- **Theorem 2.2 (Operator Norm Lower Bound)**:
When $P_i = m P_0$, $Q_i = m Q_0$, and $W_\psi^{\mathrm{Hom}, *} < \infty$, the Banach operator norm
of `padicMultilinearHardyDualHomOp` is at least $(W_\psi^{\mathrm{Hom}, *}).\mathrm{toReal}$. -/
theorem le_opNorm_padicMultilinearHardyDualHomOp [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞) :
    (padicMultilinearHardyDualHomWeight p n m α Q ψ).toReal ≤
      ‖padicMultilinearHardyDualHomOp p n m α₀ α hα
          P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
          Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
          ψ hψ hW‖ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let T := padicMultilinearHardyDualHomOp p n m α₀ α hα
    P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
    Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq) ψ hψ hW
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
    forall_box_lintegral_lt_top_of_dualHomWeight p n m hW
  have hP_fun : P = fun _ ↦ (m : ℝ) * P₀ := funext hP_eq
  have hQ_fun : Q = fun _ ↦ (m : ℝ) * Q₀ := funext hQ_eq
  have hW_eq : padicMultilinearHardyDualHomWeight p n m α Q ψ =
      padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ := by rw [hQ_fun]
  have hW_le : padicMultilinearHardyDualHomWeight p n m α Q ψ ≤ ENNReal.ofReal ‖T‖ := by
    rw [hW_eq, padicMultilinearHardyDualHomWeight_def]
    refine weight_le_of_trunc_eps_le p m
      (measurable_ennreal_nnnorm_rpow_prod p m (fun i ↦ α i - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀))))
      hψ fun l M ε hε ↦ ?_
    let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
      fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε)
    have hf_mem : ∀ i : Fin m, MemPadicHomHerz p n (α i) (P i) (Q i) (f i) := fun i ↦ by
      rw [hP_fun, hQ_fun]
      exact memPadicHomHerz_padicPowerHead p n m α hP₀_pos hQ₀_pos hε i
    let F : Π i : Fin m, PadicHomHerzSpace p n (α i) (P i) (Q i) := fun i ↦
      PadicHomHerzSpace.ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
        (f i) (hf_mem i)
    let B : ℝ≥0∞ :=
      ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)
    obtain ⟨hB_pos, hB_top⟩ :=
      prod_padicHomHerzENorm_padicPowerHead_pos_and_lt_top p n m α hP₀_pos hQ₀_pos hε
    have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
      fun i ↦ aestronglyMeasurable_padicPowerHead p n _
    have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
    have hae_fin : ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞ :=
      ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top p n m hbox _
    have hcongr_f : ∀ i : Fin m, (F i : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f i :=
      fun i ↦ PadicHomHerzSpace.coeFn_ofMem
        (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _
    have hae_le : ∀ᵐ x ∂(padicVecHaar p n),
        ‖padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
          ‖((T F : PadicHomHerzSpace p n α₀ P₀ Q₀) : (Fin n → ℚ_[p]) → ℝ) x‖ₑ := by
      have h1 := ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        hae_fin l M
      have h2 := padicMultilinearHardyDual_congr_ae p n m
        (EventuallyEq.rfl : ψ =ᵐ[padicUnitsPowMeasure p m] ψ) hcongr_f
      have h3 := coeFn_padicMultilinearHardyDualHomOp p n m α₀ α hα
        P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
        Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq) ψ hψ hW F
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [T]
      rw [hx3, hx2]
      exact hx1
    have hmeas_trunc : AEStronglyMeasurable
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
      aestronglyMeasurable_padicMultilinearHardyDual p n m
        (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
    have hnorm_le : padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
        ENNReal.ofReal ‖T‖ * B := by
      calc padicHomHerzENorm p n α₀ P₀ Q₀
            (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
        _ ≤ padicHomHerzENorm p n α₀ P₀ Q₀ (T F) :=
            padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_trunc hae_le
        _ = ENNReal.ofReal ‖T F‖ := (PadicHomHerzSpace.enorm_eq_padicHomHerzENorm (T F)).symm
        _ ≤ ENNReal.ofReal (‖T‖ * ∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_le_ofReal (T.le_opNorm F)
        _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal (∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_mul (norm_nonneg T)
        _ = ENNReal.ofReal ‖T‖ * B := by
            congr 1
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [PadicHomHerzSpace.norm_ofMem
                (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out),
              ENNReal.ofReal_toReal (hf_mem i).2.ne, hP_fun, hQ_fun]
    have hge :=
      padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα hP₀_pos hQ₀_pos hε hψ l M
    exact le_of_mul_le_mul_right_pos_lt_top hB_pos hB_top (hge.trans hnorm_le)
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg T) hW_le

/-- **Theorem 2.2 (Exact Operator Norm Equality, `main.tex` Theorem 2.2 display)**:
When $P_i = m P_0$, $Q_i = m Q_0$, and $W_\psi^{\mathrm{Hom}, *} < \infty$, the operator norm of
$H^{p, m, *}_\psi : \prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ equals $W_\psi^{\mathrm{Hom}, *}$ exactly. -/
theorem opNorm_padicMultilinearHardyDualHomOp_eq [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞) :
    ‖padicMultilinearHardyDualHomOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW‖ =
      (padicMultilinearHardyDualHomWeight p n m α Q ψ).toReal :=
  le_antisymm
    (opNorm_padicMultilinearHardyDualHomOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ ψ hψ hW)
    (le_opNorm_padicMultilinearHardyDualHomOp p n m α₀ α hα P₀ P hP_eq Q₀ Q hQ_eq ψ hψ hW)

/-- **Theorem 2.2 (Complete Characterization on Homogeneous Herz Spaces, Lebesgue Form)**:
When $P_i = m P_0$ and $Q_i = m Q_0$ ($1 \le P_0, Q_0 < \infty$), $H^{p, m, *}_\psi$ is bounded
from $\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n)$ to
$\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ if and only if
$W_\psi^{\mathrm{Hom}, *} < \infty$. -/
theorem padicMultilinearHardyDual_enorm_hom_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) ↔
      padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨padicMultilinearHardyDualHomWeight_lt_top_of_enorm_bounded p n m hα hP₀_pos hQ₀_pos hψ,
    fun hW ↦ ⟨(padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ).toReal,
      fun f _ hf_mem ↦ ?_⟩⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  have hbound := padicHomHerzENorm_padicMultilinearHardyDualENorm_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm)
  have heq :
      (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (fun x ↦ ‖f i x‖ₑ)) =
      ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i) :=
    Finset.prod_congr rfl fun i _ ↦
      padicHomHerzENorm_enorm p n (hf_mem i).aestronglyMeasurable
  rwa [heq] at hbound

/-- **Theorem 2.2 (Complete Characterization on Homogeneous Herz Spaces, Bochner Form)**:
When $P_i = m P_0$ and $Q_i = m Q_0$ ($1 \le P_0, Q_0 < \infty$), the Bochner dual operator
$H^{p, m, *}_\psi$ is a.e. well-defined and bounded on
$\prod_{i=1}^m \dot{K}^{\alpha_i, m P_0}_{m Q_0}(\mathbb{Q}_p^n) \to
\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ if and only if
$W_\psi^{\mathrm{Hom}, *} < \infty$. -/
theorem padicMultilinearHardyDual_hom_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    ((∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
        ∀ᵐ x ∂(padicVecHaar p n),
          padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) ∧
      (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicHomHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i)) →
        padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) ≤
          ENNReal.ofReal C *
            ∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (f i))) ↔
      padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun ⟨hwell, C, hC⟩ ↦ (padicMultilinearHardyDualHomWeight_le_of_bochner_bound p n m hα
    hP₀_pos hQ₀_pos hψ hwell hC).trans_lt ENNReal.ofReal_lt_top, fun hW ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    (padicMultilinearHardyDual_enorm_hom_bounded_iff p n m α₀ α hα P₀ Q₀ ψ hψ).mpr hW
  refine ⟨fun f hf_nn hf_mem ↦ ae_lt_top_of_padicHomHerzENorm_lt_top p n hP₀_pos hQ₀_pos
    (aemeasurable_padicMultilinearHardyDualENorm p n m hψ
      (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm))
    ((hC f hf_nn hf_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top fun i _ ↦ (hf_mem i).2))),
    (padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) ψ).toReal,
    fun f _ hf_mem ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  exact padicHomHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n)

/-- **Linear ($m = 1$) Specialization of Theorem 2.1 on Homogeneous Herz Spaces**:
For $m = 1$, $H^p_\psi$ is bounded on $\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ iff
$\int_{\mathbb{Z}_p^*} |t|_p^{-(\alpha_0 + n / Q_0)} \psi(t) \, dt < \infty$, with operator norm
equal to that integral. -/
theorem opNorm_padicWeightedHardyHomOp_eq [NeZero n]
    (α₀ P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : ℚ_[p] → ℝ≥0∞) (hψ : AEMeasurable (fun t : Fin 1 → ℚ_[p] ↦ ψ (t 0))
      (padicUnitsPowMeasure p 1))
    (hW : padicMultilinearHardyHomWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀)
      (fun t ↦ ψ (t 0)) < ∞) :
    ‖padicMultilinearHardyHomOp p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
        P₀ (fun _ ↦ P₀) (by simp)
        Q₀ (fun _ ↦ Q₀) (by simp)
        (fun t ↦ ψ (t 0)) hψ hW‖ =
      (padicMultilinearHardyHomWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀)
        (fun t ↦ ψ (t 0))).toReal :=
  opNorm_padicMultilinearHardyHomOp_eq p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
    P₀ (fun _ ↦ P₀) (fun _ ↦ by simp) (by simp)
    Q₀ (fun _ ↦ Q₀) (fun _ ↦ by simp) (by simp)
    (fun t ↦ ψ (t 0)) hψ hW

/-- **Linear ($m = 1$) Specialization of Theorem 2.2 on Homogeneous Herz Spaces**:
For $m = 1$, $H^{p, *}_\psi$ is bounded on $\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ iff
$\int_{\mathbb{Z}_p^*} |t|_p^{\alpha_0 - n (1 - 1 / Q_0)} \psi(t) \, dt < \infty$, with operator
norm equal to that integral. -/
theorem opNorm_padicWeightedHardyDualHomOp_eq [NeZero n]
    (α₀ P₀ Q₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)]
    (ψ : ℚ_[p] → ℝ≥0∞) (hψ : AEMeasurable (fun t : Fin 1 → ℚ_[p] ↦ ψ (t 0))
      (padicUnitsPowMeasure p 1))
    (hW : padicMultilinearHardyDualHomWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀)
      (fun t ↦ ψ (t 0)) < ∞) :
    ‖padicMultilinearHardyDualHomOp p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
        P₀ (fun _ ↦ P₀) (by simp)
        Q₀ (fun _ ↦ Q₀) (by simp)
        (fun t ↦ ψ (t 0)) hψ hW‖ =
      (padicMultilinearHardyDualHomWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀)
        (fun t ↦ ψ (t 0))).toReal :=
  opNorm_padicMultilinearHardyDualHomOp_eq p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
    P₀ (fun _ ↦ P₀) (fun _ ↦ by simp) (by simp)
    Q₀ (fun _ ↦ Q₀) (fun _ ↦ by simp) (by simp)
    (fun t ↦ ψ (t 0)) hψ hW

end DualHomHerzTheorem22

end Papers.arxiv_2003_02009
