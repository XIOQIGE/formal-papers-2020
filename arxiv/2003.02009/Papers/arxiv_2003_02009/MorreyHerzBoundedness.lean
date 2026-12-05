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

public import Papers.arxiv_2003_02009.HerzBoundedness

/-!
# Boundedness and Exact Operator Norms on Homogeneous $p$-Adic Morrey-Herz Spaces

This module completes the proof of Theorems 3.1 and 3.2 of
`arXiv:2003.02009v1` for the weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ and its
dual operator $H^{p, m, *}_\psi$ on products of homogeneous $p$-adic Morrey-Herz spaces
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_i}_{P_i, Q_i}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$:

1. **Necessity of the weight conditions Eqs. (3.1) and (3.3)**:
   When $P_i = m P_0$, $Q_i = m Q_0$, $\lambda_i = \lambda_0 / m$ ($\lambda_0 > 0$), and
   $\sum_{i=1}^m \alpha_i = \alpha_0$, boundedness of $H^{p, m}_\psi$ (resp. $H^{p, m, *}_\psi$)
   implies $W_\psi^{\mathrm{MH}} \le C < \infty$ (resp. $W_\psi^{\mathrm{MH}, *} \le C < \infty$)
   via radial power test functions `padicPowerTail` (resp. `padicPowerHead`) dominated by
   `padicPowerFn`, taking the monotone supremum over truncated boxes `padicUnitsBox p m l` and
   height cutoffs `M`.
2. **Exact operator norm equalities**:
   $$\|H^{p, m}_\psi\|_{\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0} \to
     M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}} = W_\psi^{\mathrm{MH}}, \qquad
   \|H^{p, m, *}_\psi\|_{\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0} \to
     M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}} = W_\psi^{\mathrm{MH}, *}.$$
3. **If-and-only-if boundedness characterizations and $m = 1$ linear specializations**.

## Source correspondence

* `main.tex` (Section 3, lines 177–285):
  - Theorem 3.1: `padicMultilinearHardyMorreyOp`,
    `opNorm_padicMultilinearHardyMorreyOp_le`,
    `padicMultilinearHardyMorreyWeight_le_of_enorm_bound`,
    `opNorm_padicMultilinearHardyMorreyOp_eq`, `padicMultilinearHardy_morrey_bounded_iff`
  - Theorem 3.2: `padicMultilinearHardyDualMorreyOp`,
    `opNorm_padicMultilinearHardyDualMorreyOp_le`,
    `padicMultilinearHardyDualMorreyWeight_le_of_enorm_bound`,
    `opNorm_padicMultilinearHardyDualMorreyOp_eq`, `padicMultilinearHardyDual_morrey_bounded_iff`

## Formalization Notes

* In Theorem 3.2 (`main.tex` lines 185–188), the source text prints $H^{p, m}_\psi$ in place of
  $H^{p, m, *}_\psi$ and omits the numerator `1` in `n(1- /q_1)`; the theorems here formalize the
  dual operator $H^{p, m, *}_\psi$ and the true exponent $\alpha_1 - \lambda_1 - n(1 - 1/q_1)$;
  see `README.md` (`## Formalization Notes`).
* Theorem 3.1 and 3.2 converses hold without assuming $\alpha_i = \alpha_0 / m$ (only
  $\sum_{i=1}^m \alpha_i = \alpha_0$ is needed), and the proof avoids splitting on
  $\alpha_i = \lambda_i$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section MorreyHelpers

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma ennreal_mul_geom_lam_lt_top {p a P₀ c : ℝ}
    (hp1 : 1 < p) (ha : 0 < a) (hP₀ : 0 < P₀) :
    ENNReal.ofReal c * (∑' r_idx : ℕ, (ENNReal.ofReal (p ^ (-a))) ^ r_idx) ^ (1 / P₀) < ∞ := by
  set r₀ : ℝ≥0∞ := ENNReal.ofReal (p ^ (-a))
  have hr₀_lt1 : r₀ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ha))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (tsum_geometric_lt_top.mpr hr₀_lt1).ne)

private lemma le_of_mul_le_mul_right_pos_lt_top' {W B C : ℝ≥0∞}
    (hB_pos : 0 < B) (hB_top : B < ∞) (h : W * B ≤ C * B) : W ≤ C := by
  calc W = (W * B) * B⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hB_pos.ne' hB_top.ne, mul_one]
    _ ≤ (C * B) * B⁻¹ := by gcongr
    _ = C := by rw [mul_assoc, ENNReal.mul_inv_cancel hB_pos.ne' hB_top.ne, mul_one]

/-- Sum of equal Morrey parameters $\lambda_i = \lambda_0 / m$ over $i \in \mathrm{Fin}\;m$. -/
theorem sum_eq_of_eq_div_natCast (m : ℕ) [NeZero m] {lam : Fin m → ℝ} (lam₀ : ℝ)
    (hlam : ∀ i : Fin m, lam i = lam₀ / m) :
    ∑ i : Fin m, lam i = lam₀ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [hlam, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

/-- Membership of `padicPowerFn p n (α i + n / (m * Q₀) - lam₀ / m)` in the homogeneous
$p$-adic Morrey-Herz space $M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n)$
for $n \ge 1$, $m \ge 1$, $P_0, Q_0, \lambda_0 > 0$. -/
theorem memPadicMorreyHerz_padicPowerFn [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    (i : Fin m) :
    MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
      (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [memPadicMorreyHerz_iff p n (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  refine ⟨aestronglyMeasurable_padicPowerFn p n _, ?_⟩
  rw [padicMorreyHerzENorm_padicPowerFn p n (α i) (lam₀ / m)
    (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  exact ennreal_mul_geom_lam_lt_top hp1 (by positivity) (mul_pos hm_pos hP₀)

/-- Membership of `padicPowerTail p n (α i + n / (m * Q₀) - lam₀ / m)` in the homogeneous
$p$-adic Morrey-Herz space $M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n)$
for $n \ge 1$, $m \ge 1$, $P_0, Q_0, \lambda_0 > 0$. -/
theorem memPadicMorreyHerz_padicPowerTail [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    (i : Fin m) :
    MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
      (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [memPadicMorreyHerz_iff p n (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  refine ⟨aestronglyMeasurable_padicPowerTail p n _, ?_⟩
  exact (padicMorreyHerzENorm_padicPowerTail_le p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
    (lam₀ / m) _).trans_lt (memPadicMorreyHerz_padicPowerFn p n m α hP₀ hQ₀ hlam₀ i).2

/-- Membership of `padicPowerHead p n (α i + n / (m * Q₀) - lam₀ / m)` in the homogeneous
$p$-adic Morrey-Herz space $M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n)$
for $n \ge 1$, $m \ge 1$, $P_0, Q_0, \lambda_0 > 0$. -/
theorem memPadicMorreyHerz_padicPowerHead [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    (i : Fin m) :
    MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
      (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [memPadicMorreyHerz_iff p n (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)]
  refine ⟨aestronglyMeasurable_padicPowerHead p n _, ?_⟩
  exact (padicMorreyHerzENorm_padicPowerHead_le p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
    (lam₀ / m) _).trans_lt (memPadicMorreyHerz_padicPowerFn p n m α hP₀ hQ₀ hlam₀ i).2

private lemma ae_lt_top_of_padicMorreyHerzENorm_lt_top [NeZero n]
    {α₀ P₀ Q₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (lam₀ : ℝ)
    {H : (Fin n → ℚ_[p]) → ℝ≥0∞} (hH : AEMeasurable H (padicVecHaar p n))
    (hfin : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ H < ∞) :
    ∀ᵐ x ∂(padicVecHaar p n), H x < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ae_lt_top_of_forall_sphere_eLpNorm_lt_top p n hQ₀ hH fun k ↦ ?_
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

private lemma weight_le_of_trunc_le {G : (Fin m → ℚ_[p]) → ℝ≥0∞} (hG : Measurable G)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ l M : ℕ,
      ∫⁻ t, G t * padicTruncWeight p m ψ l M t ∂(padicUnitsPowMeasure p m) ≤ C) :
    ∫⁻ t, G t * ψ t ∂(padicUnitsPowMeasure p m) ≤ C := by
  rw [lintegral_padicUnitsPow_eq_iSup_trunc p m hG hψ]
  exact iSup_le fun l ↦ iSup_le fun M ↦ hbound l M

private lemma prod_padicMorreyHerzENorm_padicPowerTail_le (m : ℕ)
    (α : Fin m → ℝ) (P₀ Q₀ lam₀ : ℝ) :
    (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) ≤
      ∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)) :=
  Finset.prod_le_prod fun _ _ ↦ padicMorreyHerzENorm_padicPowerTail_le p n _ _ _ _ _

private lemma prod_padicMorreyHerzENorm_padicPowerHead_le (m : ℕ)
    (α : Fin m → ℝ) (P₀ Q₀ lam₀ : ℝ) :
    (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) ≤
      ∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)) :=
  Finset.prod_le_prod fun _ _ ↦ padicMorreyHerzENorm_padicPowerHead_le p n _ _ _ _ _

end MorreyHelpers

section MorreyHerzTheorem31

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
extended weighted multilinear Hardy operator maps nonnegative inputs in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n)$ into
$M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ with constant $C$, then the
Morrey-Herz weight integral is at most $C$. -/
theorem padicMultilinearHardyMorreyWeight_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ ≤ C := by
  rw [padicMultilinearHardyMorreyWeight_def]
  refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
    (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) hψ fun l M ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
  obtain ⟨hB_pos, hB_top⟩ :=
    prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀ hQ₀ hlam₀
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
  have hf_mem :
      ∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    memPadicMorreyHerz_padicPowerTail p n m α hP₀ hQ₀ hlam₀
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerTail p n _)
  have hmono : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc (ae_of_all _ fun x ↦ by
      rw [eNorm_eq_self]
      exact enorm_padicMultilinearHardy_trunc_le_enorm p n m hf_nn l M x)
  have hfn_le := prod_padicMorreyHerzENorm_padicPowerTail_le p n m α P₀ Q₀ lam₀
  have hge :=
    padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge p n m hα lam₀ hP₀ hQ₀ hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top
    (hge.trans (hmono.trans ((hbound f hf_nn hf_mem).trans (by gcongr))))

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
extended weighted multilinear Hardy operator is bounded on nonnegative functions in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$, then the Morrey-Herz weight integral
is finite. -/
theorem padicMultilinearHardyMorreyWeight_lt_top_of_enorm_bounded [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hbdd : ∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ < ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  exact (padicMultilinearHardyMorreyWeight_le_of_enorm_bound p n m hα hP₀ hQ₀ hlam₀ hψ hC).trans_lt
    ENNReal.ofReal_lt_top

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
Bochner weighted multilinear Hardy operator is a.e. well-defined and bounded with constant $C$ on
nonnegative functions in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$, then the Morrey-Herz weight integral
is at most $C$. -/
theorem padicMultilinearHardyMorreyWeight_le_of_bochner_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hwell : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) ≤
        C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ ≤ C := by
  rw [padicMultilinearHardyMorreyWeight_def]
  refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
    (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) hψ fun l M ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
  obtain ⟨hB_pos, hB_top⟩ :=
    prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀ hQ₀ hlam₀
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
    fun i ↦ aestronglyMeasurable_padicPowerTail p n _
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
  have hf_mem :
      ∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    memPadicMorreyHerz_padicPowerTail p n m α hP₀ hQ₀ hlam₀
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hmono : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc
      (ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        (hwell f hf_nn hf_mem) l M)
  have hfn_le := prod_padicMorreyHerzENorm_padicPowerTail_le p n m α P₀ Q₀ lam₀
  have hge :=
    padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge p n m hα lam₀ hP₀ hQ₀ hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top
    (hge.trans (hmono.trans ((hbound f hf_nn hf_mem).trans (by gcongr))))

/-- When $n, m \ge 1$, $P_i = m P_0$, $Q_i = m Q_0$ ($1 \le P_0, Q_0$), $\lambda_i = \lambda_0 / m$
($\lambda_0 > 0$), $\sum_{i=1}^m \alpha_i = \alpha_0$, and the Morrey-Herz weight integral
$W_\psi^{\mathrm{MH}}$ is finite, the operator norm of `padicMultilinearHardyMorreyOp` is at least
$(W_\psi^{\mathrm{MH}}).\mathrm{toReal}$. -/
theorem le_opNorm_padicMultilinearHardyMorreyOp [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam₀ : 0 < lam₀)
    (hlam_eq : ∀ i : Fin m, lam i = lam₀ / m)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞) :
    (padicMultilinearHardyMorreyWeight p n m α Q lam ψ).toReal ≤
      ‖padicMultilinearHardyMorreyOp p n m α₀ α hα
          P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
          Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
          lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq)
          ψ hψ hW‖ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let T := padicMultilinearHardyMorreyOp p n m α₀ α hα
    P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
    Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
    lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq) ψ hψ hW
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
    forall_box_lintegral_lt_top_of_morreyWeight p n m hW
  have hP_fun : P = fun _ ↦ (m : ℝ) * P₀ := funext hP_eq
  have hQ_fun : Q = fun _ ↦ (m : ℝ) * Q₀ := funext hQ_eq
  have hlam_fun : lam = fun _ ↦ lam₀ / m := funext hlam_eq
  have hW_eq : padicMultilinearHardyMorreyWeight p n m α Q lam ψ =
      padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ := by
    rw [hQ_fun, hlam_fun]
  have hW_le : padicMultilinearHardyMorreyWeight p n m α Q lam ψ ≤ ENNReal.ofReal ‖T‖ := by
    rw [hW_eq, padicMultilinearHardyMorreyWeight_def]
    refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
      (fun i ↦ -(α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) hψ fun l M ↦ ?_
    let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
      fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
    have hf_mem : ∀ i : Fin m, MemPadicMorreyHerz p n (α i) (P i) (Q i) (lam i) (f i) :=
      fun i ↦ by
        rw [hP_fun, hQ_fun, hlam_fun]
        exact memPadicMorreyHerz_padicPowerTail p n m α hP₀_pos hQ₀_pos hlam₀ i
    let F : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i) := fun i ↦
      PadicMorreyHerzSpace.ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
        (f i) (hf_mem i)
    let B : ℝ≥0∞ := ∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
      (lam₀ / m) (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))
    obtain ⟨hB_pos, hB_top⟩ :=
      prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀_pos hQ₀_pos hlam₀
    have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
      fun i ↦ aestronglyMeasurable_padicPowerTail p n _
    have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p n _ x
    have hae_fin : ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞ :=
      ae_padicMultilinearHardyENorm_padicPowerTail_lt_top p n m hbox _
    have hcongr_f : ∀ i : Fin m, (F i : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f i :=
      fun i ↦ PadicMorreyHerzSpace.coeFn_ofMem
        (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _
    have hae_le : ∀ᵐ x ∂(padicVecHaar p n),
        ‖padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
          ‖((T F : PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) : (Fin n → ℚ_[p]) → ℝ) x‖ₑ := by
      have h1 := ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        hae_fin l M
      have h2 := padicMultilinearHardy_congr_ae p n m
        (EventuallyEq.rfl : ψ =ᵐ[padicUnitsPowMeasure p m] ψ) hcongr_f
      have h3 := coeFn_padicMultilinearHardyMorreyOp p n m α₀ α hα
        P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
        Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
        lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq) ψ hψ hW F
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [T]
      rw [hx3, hx2]
      exact hx1
    have hmeas_trunc : AEStronglyMeasurable
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
      aestronglyMeasurable_padicMultilinearHardy p n m
        (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
    have hnorm_le : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) ≤
        ENNReal.ofReal ‖T‖ * B := by
      calc padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
            (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f)
        _ ≤ padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (T F) :=
            padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc hae_le
        _ = ENNReal.ofReal ‖T F‖ :=
            (PadicMorreyHerzSpace.enorm_eq_padicMorreyHerzENorm (T F)).symm
        _ ≤ ENNReal.ofReal (‖T‖ * ∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_le_ofReal (T.le_opNorm F)
        _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal (∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_mul (norm_nonneg T)
        _ ≤ ENNReal.ofReal ‖T‖ * B := by
            gcongr
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
            refine Finset.prod_le_prod fun i _ ↦ ?_
            rw [PadicMorreyHerzSpace.norm_ofMem
                (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out),
              ENNReal.ofReal_toReal (hf_mem i).2.ne, hP_fun, hQ_fun, hlam_fun]
            exact padicMorreyHerzENorm_padicPowerTail_le p n _ _ _ _ _
    have hge :=
      padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge p n m hα lam₀ hP₀_pos hQ₀_pos hψ l M
    exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top (hge.trans hnorm_le)
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg T) hW_le

/-- Exact operator norm equality for the weighted multilinear $p$-adic Hardy operator on
homogeneous $p$-adic Morrey-Herz spaces when $n, m \ge 1$, $1 \le P_0, Q_0$, $\lambda_0 > 0$,
$P_i = m P_0$, $Q_i = m Q_0$, $\lambda_i = \lambda_0 / m$, $\sum_{i=1}^m \alpha_i = \alpha_0$, and
the Morrey-Herz weight integral $W_\psi^{\mathrm{MH}}$ is finite. -/
theorem opNorm_padicMultilinearHardyMorreyOp_eq [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam₀ : 0 < lam₀)
    (hlam_eq : ∀ i : Fin m, lam i = lam₀ / m)
    (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞) :
    ‖padicMultilinearHardyMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam ψ hψ hW‖ =
      (padicMultilinearHardyMorreyWeight p n m α Q lam ψ).toReal :=
  le_antisymm
    (opNorm_padicMultilinearHardyMorreyOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
      ψ hψ hW)
    (le_opNorm_padicMultilinearHardyMorreyOp p n m α₀ α hα P₀ P hP_eq Q₀ Q hQ_eq lam₀ lam hlam₀
      hlam_eq ψ hψ hW)

/-- Complete boundedness characterization on homogeneous $p$-adic Morrey-Herz spaces in extended
Lebesgue form when $n, m \ge 1$, $1 \le P_0, Q_0 < \infty$, $\lambda_0 > 0$,
$\sum_{i=1}^m \alpha_i = \alpha_0$, $P_i = m P_0$, $Q_i = m Q_0$, and $\lambda_i = \lambda_0 / m$.
-/
theorem padicMultilinearHardy_enorm_morrey_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) ↔
      padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (fun _ ↦ lam₀ / m) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨padicMultilinearHardyMorreyWeight_lt_top_of_enorm_bounded p n m hα hP₀_pos hQ₀_pos hlam₀
    hψ, fun hW ↦ ⟨(padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) ψ).toReal, fun f _ hf_mem ↦ ?_⟩⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  have hbound := padicMorreyHerzENorm_padicMultilinearHardyENorm_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀)
    (sum_eq_of_eq_div_natCast m lam₀ fun _ ↦ rfl) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm)
  have heq :
      (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (fun x ↦ ‖f i x‖ₑ)) =
      ∏ i : Fin m,
        padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    Finset.prod_congr rfl fun i _ ↦
      padicMorreyHerzENorm_enorm p n (hf_mem i).aestronglyMeasurable
  rwa [heq] at hbound

/-- Complete boundedness characterization on homogeneous $p$-adic Morrey-Herz spaces in Bochner
form when $n, m \ge 1$, $1 \le P_0, Q_0 < \infty$, $\lambda_0 > 0$,
$\sum_{i=1}^m \alpha_i = \alpha_0$, $P_i = m P_0$, $Q_i = m Q_0$, and $\lambda_i = \lambda_0 / m$.
-/
theorem padicMultilinearHardy_morrey_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    ((∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
        ∀ᵐ x ∂(padicVecHaar p n),
          padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) ∧
      (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
        padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) ≤
          ENNReal.ofReal C * ∏ i : Fin m,
            padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i))) ↔
      padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (fun _ ↦ lam₀ / m) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun ⟨hwell, C, hC⟩ ↦ (padicMultilinearHardyMorreyWeight_le_of_bochner_bound p n m hα
    hP₀_pos hQ₀_pos hlam₀ hψ hwell hC).trans_lt ENNReal.ofReal_lt_top, fun hW ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    (padicMultilinearHardy_enorm_morrey_bounded_iff p n m α₀ α hα P₀ Q₀ lam₀ hlam₀ ψ hψ).mpr hW
  refine ⟨fun f hf_nn hf_mem ↦ ae_lt_top_of_padicMorreyHerzENorm_lt_top p n hP₀_pos hQ₀_pos lam₀
    (aemeasurable_padicMultilinearHardyENorm p n m hψ
      (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm))
    ((hC f hf_nn hf_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top fun i _ ↦ (hf_mem i).2))),
    (padicMultilinearHardyMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) ψ).toReal,
    fun f _ hf_mem ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  exact padicMorreyHerzENorm_padicMultilinearHardy_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀)
    (sum_eq_of_eq_div_natCast m lam₀ fun _ ↦ rfl) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n)

end MorreyHerzTheorem31

section DualMorreyHerzTheorem32

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
extended dual weighted multilinear Hardy operator maps nonnegative inputs in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n)$ into
$M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ with constant $C$, then the
dual Morrey-Herz weight integral is at most $C$. -/
theorem padicMultilinearHardyDualMorreyWeight_le_of_enorm_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ ≤
      C := by
  rw [padicMultilinearHardyDualMorreyWeight_def]
  refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
    (fun i ↦ α i - lam₀ / m - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀)))) hψ fun l M ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
  obtain ⟨hB_pos, hB_top⟩ :=
    prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀ hQ₀ hlam₀
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
  have hf_mem :
      ∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    memPadicMorreyHerz_padicPowerHead p n m α hP₀ hQ₀ hlam₀
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerHead p n _)
  have hmono : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc (ae_of_all _ fun x ↦ by
      rw [eNorm_eq_self]
      exact enorm_padicMultilinearHardyDual_trunc_le_enorm p n m hf_nn l M x)
  have hfn_le := prod_padicMorreyHerzENorm_padicPowerHead_le p n m α P₀ Q₀ lam₀
  have hge :=
    padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα lam₀ hP₀ hQ₀ hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top
    (hge.trans (hmono.trans ((hbound f hf_nn hf_mem).trans (by gcongr))))

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
extended dual weighted multilinear Hardy operator is bounded on nonnegative functions in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$, then the dual Morrey-Herz weight
integral is finite. -/
theorem padicMultilinearHardyDualMorreyWeight_lt_top_of_enorm_bounded [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hbdd : ∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) ψ < ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  exact (padicMultilinearHardyDualMorreyWeight_le_of_enorm_bound p n m hα hP₀ hQ₀ hlam₀
    hψ hC).trans_lt ENNReal.ofReal_lt_top

/-- If $n, m \ge 1$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_0, Q_0, \lambda_0 > 0$, and the
Bochner dual weighted multilinear Hardy operator is a.e. well-defined and bounded with constant $C$
on nonnegative functions in
$\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_0 / m}_{m P_0, m Q_0}(\mathbb{Q}_p^n) \to
M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$, then the dual Morrey-Herz weight
integral is at most $C$. -/
theorem padicMultilinearHardyDualMorreyWeight_le_of_bochner_bound [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hwell : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞)
    {C : ℝ≥0∞}
    (hbound : ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) ≤
        C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) :
    padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀) (fun _ ↦ lam₀ / m) ψ ≤
      C := by
  rw [padicMultilinearHardyDualMorreyWeight_def]
  refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
    (fun i ↦ α i - lam₀ / m - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀)))) hψ fun l M ↦ ?_
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
  obtain ⟨hB_pos, hB_top⟩ :=
    prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀ hQ₀ hlam₀
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
    fun i ↦ aestronglyMeasurable_padicPowerHead p n _
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
  have hf_mem :
      ∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    memPadicMorreyHerz_padicPowerHead p n m α hP₀ hQ₀ hlam₀
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
  have hmono : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc
      (ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        (hwell f hf_nn hf_mem) l M)
  have hfn_le := prod_padicMorreyHerzENorm_padicPowerHead_le p n m α P₀ Q₀ lam₀
  have hge :=
    padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα lam₀ hP₀ hQ₀ hψ l M
  exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top
    (hge.trans (hmono.trans ((hbound f hf_nn hf_mem).trans (by gcongr))))

/-- When $n, m \ge 1$, $P_i = m P_0$, $Q_i = m Q_0$ ($1 \le P_0, Q_0$), $\lambda_i = \lambda_0 / m$
($\lambda_0 > 0$), $\sum_{i=1}^m \alpha_i = \alpha_0$, and the dual Morrey-Herz weight integral
$W_\psi^{\mathrm{MH}, *}$ is finite, the operator norm of `padicMultilinearHardyDualMorreyOp` is
at least $(W_\psi^{\mathrm{MH}, *}).\mathrm{toReal}$. -/
theorem le_opNorm_padicMultilinearHardyDualMorreyOp [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam₀ : 0 < lam₀)
    (hlam_eq : ∀ i : Fin m, lam i = lam₀ / m)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞) :
    (padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ).toReal ≤
      ‖padicMultilinearHardyDualMorreyOp p n m α₀ α hα
          P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
          Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
          lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq)
          ψ hψ hW‖ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  let T := padicMultilinearHardyDualMorreyOp p n m α₀ α hα
    P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
    Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
    lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq) ψ hψ hW
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p m k, ψ t ∂(padicUnitsPowMeasure p m) < ∞ :=
    forall_box_lintegral_lt_top_of_dualMorreyWeight p n m hW
  have hP_fun : P = fun _ ↦ (m : ℝ) * P₀ := funext hP_eq
  have hQ_fun : Q = fun _ ↦ (m : ℝ) * Q₀ := funext hQ_eq
  have hlam_fun : lam = fun _ ↦ lam₀ / m := funext hlam_eq
  have hW_eq : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ =
      padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (fun _ ↦ lam₀ / m) ψ := by
    rw [hQ_fun, hlam_fun]
  have hW_le : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ ≤ ENNReal.ofReal ‖T‖ := by
    rw [hW_eq, padicMultilinearHardyDualMorreyWeight_def]
    refine weight_le_of_trunc_le p m (measurable_ennreal_nnnorm_rpow_prod p m
      (fun i ↦ α i - lam₀ / m - (n : ℝ) * (1 - 1 / ((m : ℝ) * Q₀)))) hψ fun l M ↦ ?_
    let f : Fin m → (Fin n → ℚ_[p]) → ℝ :=
      fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m)
    have hf_mem : ∀ i : Fin m, MemPadicMorreyHerz p n (α i) (P i) (Q i) (lam i) (f i) :=
      fun i ↦ by
        rw [hP_fun, hQ_fun, hlam_fun]
        exact memPadicMorreyHerz_padicPowerHead p n m α hP₀_pos hQ₀_pos hlam₀ i
    let F : Π i : Fin m, PadicMorreyHerzSpace p n (α i) (P i) (Q i) (lam i) := fun i ↦
      PadicMorreyHerzSpace.ofMem (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
        (f i) (hf_mem i)
    let B : ℝ≥0∞ := ∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
      (lam₀ / m) (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))
    obtain ⟨hB_pos, hB_top⟩ :=
      prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p n m α hP₀_pos hQ₀_pos hlam₀
    have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p n) :=
      fun i ↦ aestronglyMeasurable_padicPowerHead p n _
    have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p n _ x
    have hae_fin : ∀ᵐ x ∂(padicVecHaar p n),
        padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞ :=
      ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top p n m hbox _
    have hcongr_f : ∀ i : Fin m, (F i : (Fin n → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p n] f i :=
      fun i ↦ PadicMorreyHerzSpace.coeFn_ofMem
        (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out) _ _
    have hae_le : ∀ᵐ x ∂(padicVecHaar p n),
        ‖padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x‖ₑ ≤
          ‖((T F : PadicMorreyHerzSpace p n α₀ P₀ Q₀ lam₀) : (Fin n → ℚ_[p]) → ℝ) x‖ₑ := by
      have h1 := ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p n m hψ hf_meas hf_nn
        hae_fin l M
      have h2 := padicMultilinearHardyDual_congr_ae p n m
        (EventuallyEq.rfl : ψ =ᵐ[padicUnitsPowMeasure p m] ψ) hcongr_f
      have h3 := coeFn_padicMultilinearHardyDualMorreyOp p n m α₀ α hα
        P₀ P (sum_one_div_eq_of_eq_natCast_mul m P₀ hP_eq)
        Q₀ Q (sum_one_div_eq_of_eq_natCast_mul m Q₀ hQ_eq)
        lam₀ lam (sum_eq_of_eq_div_natCast m lam₀ hlam_eq) ψ hψ hW F
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [T]
      rw [hx3, hx2]
      exact hx1
    have hmeas_trunc : AEStronglyMeasurable
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
      aestronglyMeasurable_padicMultilinearHardyDual p n m
        (aemeasurable_padicTruncWeight p m hψ l M) hf_meas
    have hnorm_le : padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) ≤
        ENNReal.ofReal ‖T‖ * B := by
      calc padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
            (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
        _ ≤ padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (T F) :=
            padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_trunc hae_le
        _ = ENNReal.ofReal ‖T F‖ :=
            (PadicMorreyHerzSpace.enorm_eq_padicMorreyHerzENorm (T F)).symm
        _ ≤ ENNReal.ofReal (‖T‖ * ∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_le_ofReal (T.le_opNorm F)
        _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal (∏ i : Fin m, ‖F i‖) :=
            ENNReal.ofReal_mul (norm_nonneg T)
        _ ≤ ENNReal.ofReal ‖T‖ * B := by
            gcongr
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
            refine Finset.prod_le_prod fun i _ ↦ ?_
            rw [PadicMorreyHerzSpace.norm_ofMem
                (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out),
              ENNReal.ofReal_toReal (hf_mem i).2.ne, hP_fun, hQ_fun, hlam_fun]
            exact padicMorreyHerzENorm_padicPowerHead_le p n _ _ _ _ _
    have hge :=
      padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge p n m hα lam₀ hP₀_pos hQ₀_pos hψ l M
    exact le_of_mul_le_mul_right_pos_lt_top' hB_pos hB_top (hge.trans hnorm_le)
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg T) hW_le

/-- Exact operator norm equality for the dual weighted multilinear $p$-adic Hardy operator on
homogeneous $p$-adic Morrey-Herz spaces when $n, m \ge 1$, $1 \le P_0, Q_0$, $\lambda_0 > 0$,
$P_i = m P_0$, $Q_i = m Q_0$, $\lambda_i = \lambda_0 / m$, $\sum_{i=1}^m \alpha_i = \alpha_0$, and
the dual Morrey-Herz weight integral $W_\psi^{\mathrm{MH}, *}$ is finite. -/
theorem opNorm_padicMultilinearHardyDualMorreyOp_eq [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ : ℝ) (P : Fin m → ℝ) [Fact (1 ≤ P₀)] [∀ i, Fact (1 ≤ P i)]
    (hP_eq : ∀ i : Fin m, P i = (m : ℝ) * P₀)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (Q₀ : ℝ) (Q : Fin m → ℝ) [Fact (1 ≤ Q₀)] [∀ i, Fact (1 ≤ Q i)]
    (hQ_eq : ∀ i : Fin m, Q i = (m : ℝ) * Q₀)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    (lam₀ : ℝ) (lam : Fin m → ℝ) (hlam₀ : 0 < lam₀)
    (hlam_eq : ∀ i : Fin m, lam i = lam₀ / m)
    (hlam : ∑ i : Fin m, lam i = lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞) :
    ‖padicMultilinearHardyDualMorreyOp p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam hlam
        ψ hψ hW‖ =
      (padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ).toReal :=
  le_antisymm
    (opNorm_padicMultilinearHardyDualMorreyOp_le p n m α₀ α hα P₀ P hsumP Q₀ Q hsumQ lam₀ lam
      hlam ψ hψ hW)
    (le_opNorm_padicMultilinearHardyDualMorreyOp p n m α₀ α hα P₀ P hP_eq Q₀ Q hQ_eq lam₀ lam
      hlam₀ hlam_eq ψ hψ hW)

/-- Complete boundedness characterization for the dual operator on homogeneous $p$-adic
Morrey-Herz spaces in extended Lebesgue form when $n, m \ge 1$, $1 \le P_0, Q_0 < \infty$,
$\lambda_0 > 0$, $\sum_{i=1}^m \alpha_i = \alpha_0$, $P_i = m P_0$, $Q_i = m Q_0$, and
$\lambda_i = \lambda_0 / m$. -/
theorem padicMultilinearHardyDual_enorm_morrey_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
      (∀ i x, 0 ≤ f i x) →
      (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
        (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) ≤
        ENNReal.ofReal C * ∏ i : Fin m,
          padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) ↔
      padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (fun _ ↦ lam₀ / m) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨padicMultilinearHardyDualMorreyWeight_lt_top_of_enorm_bounded p n m hα hP₀_pos hQ₀_pos
    hlam₀ hψ, fun hW ↦ ⟨(padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) ψ).toReal, fun f _ hf_mem ↦ ?_⟩⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  have hbound := padicMorreyHerzENorm_padicMultilinearHardyDualENorm_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀)
    (sum_eq_of_eq_div_natCast m lam₀ fun _ ↦ rfl) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm)
  have heq :
      (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (fun x ↦ ‖f i x‖ₑ)) =
      ∏ i : Fin m,
        padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i) :=
    Finset.prod_congr rfl fun i _ ↦
      padicMorreyHerzENorm_enorm p n (hf_mem i).aestronglyMeasurable
  rwa [heq] at hbound

/-- Complete boundedness characterization for the dual operator on homogeneous $p$-adic
Morrey-Herz spaces in Bochner form when $n, m \ge 1$, $1 \le P_0, Q_0 < \infty$, $\lambda_0 > 0$,
$\sum_{i=1}^m \alpha_i = \alpha_0$, $P_i = m P_0$, $Q_i = m Q_0$, and $\lambda_i = \lambda_0 / m$.
-/
theorem padicMultilinearHardyDual_morrey_bounded_iff [NeZero n] (m : ℕ) [NeZero m]
    (α₀ : ℝ) (α : Fin m → ℝ) (hα : ∑ i : Fin m, α i = α₀)
    (P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    ((∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
        ∀ᵐ x ∂(padicVecHaar p n),
          padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ) x < ∞) ∧
      (∃ C : ℝ, ∀ f : Fin m → (Fin n → ℚ_[p]) → ℝ,
        (∀ i x, 0 ≤ f i x) →
        (∀ i, MemPadicMorreyHerz p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i)) →
        padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) ≤
          ENNReal.ofReal C * ∏ i : Fin m,
            padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m) (f i))) ↔
      padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
        (fun _ ↦ lam₀ / m) ψ < ∞ := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le Fact.out
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le Fact.out
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun ⟨hwell, C, hC⟩ ↦ (padicMultilinearHardyDualMorreyWeight_le_of_bochner_bound p n m hα
    hP₀_pos hQ₀_pos hlam₀ hψ hwell hC).trans_lt ENNReal.ofReal_lt_top, fun hW ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    (padicMultilinearHardyDual_enorm_morrey_bounded_iff p n m α₀ α hα P₀ Q₀ lam₀ hlam₀
      ψ hψ).mpr hW
  refine ⟨fun f hf_nn hf_mem ↦ ae_lt_top_of_padicMorreyHerzENorm_lt_top p n hP₀_pos hQ₀_pos lam₀
    (aemeasurable_padicMultilinearHardyDualENorm p n m hψ
      (fun i ↦ (hf_mem i).aestronglyMeasurable p n |>.eNorm))
    ((hC f hf_nn hf_mem).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top fun i _ ↦ (hf_mem i).2))),
    (padicMultilinearHardyDualMorreyWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (fun _ ↦ lam₀ / m) ψ).toReal,
    fun f _ hf_mem ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hW.ne]
  exact padicMorreyHerzENorm_padicMultilinearHardyDual_le p n m hα Fact.out
    (fun _ ↦ mul_pos hm_pos hP₀_pos) (sum_one_div_natCast_mul m P₀) Fact.out
    (fun _ ↦ mul_pos hm_pos hQ₀_pos) (sum_one_div_natCast_mul m Q₀)
    (sum_eq_of_eq_div_natCast m lam₀ fun _ ↦ rfl) hψ
    (fun i ↦ (hf_mem i).aestronglyMeasurable p n)

/-- Linear ($m = 1$) exact operator norm for the weighted $p$-adic Hardy operator on homogeneous
$p$-adic Morrey-Herz spaces $M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ when
$n \ge 1$, $1 \le P_0, Q_0$, $\lambda_0 > 0$, and
$\int_{\mathbb{Z}_p^*} |t|_p^{-(\alpha_0 + n / Q_0 - \lambda_0)} \psi(t) \, dt < \infty$. -/
theorem opNorm_padicWeightedHardyMorreyOp_eq [NeZero n]
    (α₀ P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : ℚ_[p] → ℝ≥0∞) (hψ : AEMeasurable (fun t : Fin 1 → ℚ_[p] ↦ ψ (t 0))
      (padicUnitsPowMeasure p 1))
    (hW : padicMultilinearHardyMorreyWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀) (fun _ ↦ lam₀)
      (fun t ↦ ψ (t 0)) < ∞) :
    ‖padicMultilinearHardyMorreyOp p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
        P₀ (fun _ ↦ P₀) (by simp)
        Q₀ (fun _ ↦ Q₀) (by simp)
        lam₀ (fun _ ↦ lam₀) (by simp)
        (fun t ↦ ψ (t 0)) hψ hW‖ =
      (padicMultilinearHardyMorreyWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀) (fun _ ↦ lam₀)
        (fun t ↦ ψ (t 0))).toReal :=
  opNorm_padicMultilinearHardyMorreyOp_eq p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
    P₀ (fun _ ↦ P₀) (fun _ ↦ by simp) (by simp)
    Q₀ (fun _ ↦ Q₀) (fun _ ↦ by simp) (by simp)
    lam₀ (fun _ ↦ lam₀) hlam₀ (fun _ ↦ by simp) (by simp)
    (fun t ↦ ψ (t 0)) hψ hW

/-- Linear ($m = 1$) exact operator norm for the dual weighted $p$-adic Hardy operator on
homogeneous $p$-adic Morrey-Herz spaces
$M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ when $n \ge 1$, $1 \le P_0, Q_0$,
$\lambda_0 > 0$, and
$\int_{\mathbb{Z}_p^*} |t|_p^{\alpha_0 - \lambda_0 - n (1 - 1 / Q_0)} \psi(t) \, dt < \infty$. -/
theorem opNorm_padicWeightedHardyDualMorreyOp_eq [NeZero n]
    (α₀ P₀ Q₀ lam₀ : ℝ) [Fact (1 ≤ P₀)] [Fact (1 ≤ Q₀)] (hlam₀ : 0 < lam₀)
    (ψ : ℚ_[p] → ℝ≥0∞) (hψ : AEMeasurable (fun t : Fin 1 → ℚ_[p] ↦ ψ (t 0))
      (padicUnitsPowMeasure p 1))
    (hW : padicMultilinearHardyDualMorreyWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀) (fun _ ↦ lam₀)
      (fun t ↦ ψ (t 0)) < ∞) :
    ‖padicMultilinearHardyDualMorreyOp p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
        P₀ (fun _ ↦ P₀) (by simp)
        Q₀ (fun _ ↦ Q₀) (by simp)
        lam₀ (fun _ ↦ lam₀) (by simp)
        (fun t ↦ ψ (t 0)) hψ hW‖ =
      (padicMultilinearHardyDualMorreyWeight p n 1 (fun _ ↦ α₀) (fun _ ↦ Q₀) (fun _ ↦ lam₀)
        (fun t ↦ ψ (t 0))).toReal :=
  opNorm_padicMultilinearHardyDualMorreyOp_eq p n 1 α₀ (fun _ ↦ α₀) (Fin.sum_univ_one _)
    P₀ (fun _ ↦ P₀) (fun _ ↦ by simp) (by simp)
    Q₀ (fun _ ↦ Q₀) (fun _ ↦ by simp) (by simp)
    lam₀ (fun _ ↦ lam₀) hlam₀ (fun _ ↦ by simp) (by simp)
    (fun t ↦ ψ (t 0)) hψ hW

end DualMorreyHerzTheorem32

end Papers.arxiv_2003_02009
