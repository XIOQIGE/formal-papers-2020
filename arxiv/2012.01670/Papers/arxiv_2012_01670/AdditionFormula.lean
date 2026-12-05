module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theta Function Addition Formula and Weierstrass $\wp$ Applications

This module formalizes Section 4 (excluding Winquist's identity, see `WinquistAddition.lean`) of
Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta functions I*
(`arXiv:2012.01670`) in Lean under standard Lean axioms:

1. **Theta Function Addition Formula**: for entire functions $F, G : \mathbb{C} \to \mathbb{C}$
   satisfying $F(z) = F(z + \pi) = q e^{(4z + 2\alpha)i} F(z + \pi\tau)$ and
   $G(z) = G(z + \pi) = q e^{(4z + 2\alpha)i} G(z + \pi\tau)$, there exists a constant $C$
   independent of $x, y \in \mathbb{C}$ such that
   $F(x) G(y) - G(x) F(y) = C\,\theta_1(x + y + \alpha \mid \tau)\,\theta_1(x - y \mid \tau)$
   for all $\alpha \in \mathbb{C}$ (including $\alpha \in \Lambda$), together with the quotient
   form, Kronecker decomposition intermediate formulas, the explicit evaluation
   $C = (F(x) G(-x) - G(x) F(-x)) / (\theta_1(2x \mid \tau)\,\theta_1(\alpha \mid \tau))$, and a
   counterexample refuting the printed exponent $q e^{(2\alpha + 4)iz}$.
2. **Weierstrass $\wp$ Function Applications**: the local expansion
   $\wp(z \mid \tau) = z^{-2} + O(z^2)$ near $z = 0$ on canonical Mathlib
   `(piPeriodPair τ hτ).weierstrassP`, the three-parameter $\theta_1^2 \wp$ addition formula, and
   the classical Weierstrass $\wp(x \mid \tau) - \wp(y \mid \tau)$ addition formula.
3. **Five-Variable and Four-Theta Addition Formulas**: Theorem 4.3, the Weierstrass three-term
   identity, and the $\theta_3$-$\theta_4$ four-theta addition formula (Eq. (4.11)).

## Main declarations

- `Papers.arxiv_2012_01670.eq_zero_of_mul_theta1_eq_zero`,
  `Papers.arxiv_2012_01670.eq_zero_of_mem_periodLattice_of_quasiPeriodic`,
  `Papers.arxiv_2012_01670.entire_div_theta1`: entire quotient by $\theta_1(\cdot \mid \tau)$
  and quasi-periodic lattice-vanishing helpers.
- `Papers.arxiv_2012_01670.theta_addition_kronecker_decomposition`,
  `Papers.arxiv_2012_01670.theta_addition_formula_mul_theta1_alpha`,
  `Papers.arxiv_2012_01670.theta_addition_formula_poly`,
  `Papers.arxiv_2012_01670.theta_addition_formula`,
  `Papers.arxiv_2012_01670.theta_addition_formula_const_eq`,
  `Papers.arxiv_2012_01670.theta_addition_formula_printed_counterexample`.
- `Papers.arxiv_2012_01670.isBigO_weierstrassP_sub_one_div_sq`,
  `Papers.arxiv_2012_01670.tendsto_theta1_sq_mul_weierstrassP_zero`,
  `Papers.arxiv_2012_01670.weierstrassP_theta1_addition_poly`,
  `Papers.arxiv_2012_01670.weierstrassP_theta1_addition`,
  `Papers.arxiv_2012_01670.weierstrassP_sub_weierstrassP_eq`.
- `Papers.arxiv_2012_01670.theta1_five_var_addition`,
  `Papers.arxiv_2012_01670.theta1_weierstrass_three_term`,
  `Papers.arxiv_2012_01670.theta3_theta4_addition`,
  `Papers.arxiv_2012_01670.theta3_theta4_addition_zero`.

## Source correspondence

- `main.tex`, Section 4:
  - Theorem (, --, lines 540--577):
    `theta_addition_kronecker_decomposition`, `theta_addition_formula_mul_theta1_alpha`,
    `theta_addition_formula_poly`, `theta_addition_formula`, `theta_addition_formula_const_eq`,
    `theta_addition_formula_printed_counterexample`.
  - Weierstrass $\wp$ properties and Theorem (, ,
    , lines 578--606): `isBigO_weierstrassP_sub_one_div_sq`,
    `tendsto_theta1_sq_mul_weierstrassP_zero`, `weierstrassP_theta1_addition_poly`,
    `weierstrassP_theta1_addition`.
  - Equations (, , lines 607--616):
    `isBigO_weierstrassP_sub_one_div_sq`, `weierstrassP_sub_weierstrassP_eq`.
  - Theorem (, , , lines 617--643):
    `theta1_five_var_addition`, `theta1_weierstrass_three_term`, `theta3_theta4_addition`,
    `theta3_theta4_addition_zero`.

## Formalization Notes

- In Theorem 4.1 (, Eq. , lines 543--544 of `arXiv:2012.01670`),
  the quasi-period functional equations are printed as $F(z) = F(z + \pi) = q e^{(2\alpha + 4)iz}
  F(z + \pi\tau)$ (and likewise for $G$) with $z$ and $\alpha$ transposed in the exponent; the
  intended functional equations are $F(z) = F(z + \pi) = q e^{(4z + 2\alpha)i} F(z + \pi\tau)$, as
  confirmed by the proof on line 554 ($f(z + \pi\tau) = e^{-2\alpha i} f(z)$ for
  $f(z) = F(z) / (\theta_1(z - x \mid \tau)\,\theta_1(z + x \mid \tau))$) and the applications in
  Theorems 4.2, 4.3, and 4.4. At $\tau = i, \alpha = 1$, the entire functions
  $F(z) = e^{iz}\,\theta_1(z \mid i)\,\theta_1(z - \pi/6 \mid i)\,\theta_1(z - \pi/3 \mid i)$ and
  $G(z) = e^{iz}\,\theta_1(z - \pi/4 \mid i)^2\,\theta_1(z \mid i)$ satisfy the printed
  equations $H(z) = H(z + \pi) = q e^{(2\alpha + 4)iz} H(z + \pi i)$ for all $z \in \mathbb{C}$,
  yet no constant $C$ satisfies Eq., as proved in
  `theta_addition_formula_printed_counterexample`.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Analytical Helpers for Entire Extensions and Identity Principle -/

private lemma hasDerivAt_theta1_add (c w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z ↦ theta1 (z + c) τ) (deriv (fun u ↦ theta1 u τ) (w + c)) w := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z + c) 1 w := by simpa using (hasDerivAt_id w).add_const c
  simpa only [Function.comp_def, mul_one] using
    (differentiable_theta1 hτ (w + c)).hasDerivAt.comp w h1

private lemma diff_theta1_add (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ ↦ theta1 (z + c) τ) :=
  (differentiable_theta1 hτ).comp (differentiable_id.add (differentiable_const c))

private lemma diff_theta1_sub (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ ↦ theta1 (z - c) τ) :=
  (differentiable_theta1 hτ).comp (differentiable_id.sub (differentiable_const c))

private lemma diff_theta1_const_sub (c : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ ↦ theta1 (c - z) τ) :=
  (differentiable_theta1 hτ).comp ((differentiable_const c).sub differentiable_id)

private lemma eq_zero_of_entire_mul_eq_zero {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfg : ∀ z : ℂ, f z * g z = 0) {w₀ : ℂ} (hg0 : g w₀ ≠ 0) : ∀ z : ℂ, f z = 0 := by
  have hev : ∀ᶠ z in 𝓝 w₀, f z = 0 := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne hg0] with z hgz
    exact (mul_eq_zero.mp (hfg z)).resolve_right hgz
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  exact fun z ↦ han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ w₀) (hev.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ z)

/-- If an entire function $f$ satisfies $f(z)\,\theta_1(z \mid \tau) = 0$ identically for
$\mathrm{Im}\,\tau > 0$, then $f$ vanishes everywhere on $\mathbb{C}$. -/
theorem eq_zero_of_mul_theta1_eq_zero {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hf : Differentiable ℂ f) (hprod : ∀ z : ℂ, f z * theta1 z τ = 0) : ∀ z : ℂ, f z = 0 := by
  have hnz : theta1 (0 + Real.pi / 2) τ ≠ 0 := by
    rw [theta1_add_pi_div_two_all]; exact theta2_zero_ne_zero hτ
  exact eq_zero_of_entire_mul_eq_zero hf (differentiable_theta1 hτ) hprod hnz

/-- Propagation of vanishing across $\Lambda = \mathbb{Z}\pi + \mathbb{Z}\pi\tau$ under nonzero
quasi-periodic shift multipliers. -/
theorem eq_zero_of_mem_periodLattice_of_quasiPeriodic {D : ℂ → ℂ} {τ : ℂ}
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hpi : ∀ z : ℂ, D z = c₁ * D (z + Real.pi))
    (htau : ∀ z : ℂ, D z = c₂ z * D (z + Real.pi * τ))
    {a : ℂ} (hDa : D a = 0) {x : ℂ} (hxa : x - a ∈ periodLattice τ) : D x = 0 := by
  have step : ∀ {ω : ℂ} {c : ℂ → ℂ}, (∀ z, c z ≠ 0) → (∀ z, D z = c z * D (z + ω)) →
      ∀ (z : ℂ) (m : ℤ), D (z + (m : ℂ) * ω) = 0 ↔ D z = 0 := by
    intro ω c hc hsh z m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * ω = (z + ((k : ℤ) : ℂ) * ω) + ω by push_cast; ring,
        ← mul_eq_zero_iff_left (hc _), ← hsh, ih]
    | pred k ih =>
      set m' : ℤ := -(k : ℤ) - 1
      have hm1 : (z + (m' : ℂ) * ω) + ω = z + ((-(k : ℤ) : ℤ) : ℂ) * ω := by
        dsimp [m']; push_cast; ring
      rw [hsh (z + (m' : ℂ) * ω), hm1, mul_eq_zero_iff_left (hc _), ih]
  obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hxa
  have hx_eq : x = (a + (m : ℂ) * Real.pi) + (n : ℂ) * (Real.pi * τ) := by linear_combination hmn
  rw [hx_eq, step hc₂ htau, step (fun _ ↦ hc₁) hpi, hDa]

private lemma exists_theta1_add_mul_sub_ne_zero (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ z : ℂ, theta1 (z + u) τ * theta1 (z - u) τ ≠ 0 := by
  have hpi2 : (Real.pi : ℂ) / 2 ∉ periodLattice τ := fun hmem ↦ by
    have h0 := (theta1_eq_zero_iff (0 + Real.pi / 2) hτ).mpr (by simpa using hmem)
    rw [theta1_add_pi_div_two_all] at h0; exact theta2_zero_ne_zero hτ h0
  have hpi4 : (Real.pi : ℂ) / 4 ∉ periodLattice τ := fun hmem ↦
    hpi2 (by simpa [show (Real.pi : ℂ) / 4 + Real.pi / 4 = Real.pi / 2 by ring] using
      (periodLattice τ).add_mem hmem hmem)
  by_cases h1 : 2 * u + Real.pi / 4 ∈ periodLattice τ
  · refine ⟨u + Real.pi / 2, mul_ne_zero ?_ ?_⟩
    · rw [show u + Real.pi / 2 + u = 2 * u + Real.pi / 2 by ring]
      exact mt (theta1_eq_zero_iff _ hτ).mp fun hmem ↦ hpi4 <| by
        simpa [show (2 * u + Real.pi / 2) - (2 * u + Real.pi / 4) = Real.pi / 4 by ring] using
          (periodLattice τ).sub_mem hmem h1
    · rw [show u + Real.pi / 2 - u = Real.pi / 2 by ring]
      exact mt (theta1_eq_zero_iff _ hτ).mp hpi2
  · refine ⟨u + Real.pi / 4, mul_ne_zero ?_ ?_⟩
    · rw [show u + Real.pi / 4 + u = 2 * u + Real.pi / 4 by ring]
      exact mt (theta1_eq_zero_iff _ hτ).mp h1
    · rw [show u + Real.pi / 4 - u = Real.pi / 4 by ring]
      exact mt (theta1_eq_zero_iff _ hτ).mp hpi4

private lemma toMeromorphicNFOn_eq_of_analyticAt {f : ℂ → ℂ}
    (hf_mero : MeromorphicOn f Set.univ) {z : ℂ} (hfz : AnalyticAt ℂ f z) :
    toMeromorphicNFOn f Set.univ z = f z :=
  (((toMeromorphicNFAt_eq_self.mpr hfz.meromorphicNFAt).symm.eventuallyEq).trans
    (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf_mero (Set.mem_univ z)).symm).eq_of_nhds.symm

private lemma toMeromorphicNFOn_shift_mul {d : ℂ → ℂ} (hd : MeromorphicOn d Set.univ)
    (hr_diff : Differentiable ℂ (toMeromorphicNFOn d Set.univ)) {c : ℂ → ℂ}
    (hc : Continuous c) {ω : ℂ}
    (hshift : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ c z * d (z + ω)) (z₀ : ℂ) :
    toMeromorphicNFOn d Set.univ z₀ = c z₀ * toMeromorphicNFOn d Set.univ (z₀ + ω) := by
  have ht_add : Filter.Tendsto (fun z : ℂ ↦ z + ω) (nhdsWithin z₀ {z₀}ᶜ)
      (nhdsWithin (z₀ + ω) {z₀ + ω}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.add continuous_const).tendsto z₀ |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz h
    exact hz (add_right_cancel h)
  have heq : toMeromorphicNFOn d Set.univ =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
      fun z ↦ c z * toMeromorphicNFOn d Set.univ (z + ω) := by
    filter_upwards [hd.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀),
      ht_add.eventually (hd.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z₀ + ω))),
      hshift z₀] with z h1 h2 hs
    rw [h1, hs, h2]
  have ht1 : Filter.Tendsto (toMeromorphicNFOn d Set.univ) (nhdsWithin z₀ {z₀}ᶜ)
      (nhds (toMeromorphicNFOn d Set.univ z₀)) :=
    hr_diff.continuous.tendsto z₀ |>.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (fun z ↦ c z * toMeromorphicNFOn d Set.univ (z + ω))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds (c z₀ * toMeromorphicNFOn d Set.univ (z₀ + ω))) :=
    (hc.mul (hr_diff.continuous.comp (continuous_id.add continuous_const))).tendsto z₀
      |>.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)

private lemma meromorphicOrderAt_ge_one_of_analyticAt_zero {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (h0 : f w = 0) : (1 : WithTop ℤ) ≤ meromorphicOrderAt f w := by
  rw [hf.meromorphicOrderAt_eq]
  have hne : analyticOrderAt f w ≠ 0 := mt hf.analyticOrderAt_eq_zero.mp (not_not.mpr h0)
  rcases eq_or_ne (analyticOrderAt f w) ⊤ with htop | hntop
  · simp [htop]
  · lift analyticOrderAt f w to ℕ using hntop with k hk
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne (by simp [hk0])
    simpa using hk1

/-- Removing the simple lattice zeros of $\theta_1(\cdot \mid \tau)$ from an entire function $N$
vanishing on $\Lambda$: `toMeromorphicNFOn (fun z ↦ N z / theta1 z τ) Set.univ` is entire,
satisfies $Q(z)\,\theta_1(z \mid \tau) = N(z)$ everywhere, and has value
$N'(0) / \theta_1'(0 \mid \tau)$ at $z = 0$. -/
theorem entire_div_theta1 {N : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hN : Differentiable ℂ N) (hN_lat : ∀ ω ∈ periodLattice τ, N ω = 0) :
    Differentiable ℂ (toMeromorphicNFOn (fun z ↦ N z / theta1 z τ) Set.univ) ∧
      (∀ z : ℂ, toMeromorphicNFOn (fun z ↦ N z / theta1 z τ) Set.univ z * theta1 z τ = N z) ∧
      toMeromorphicNFOn (fun z ↦ N z / theta1 z τ) Set.univ 0 =
        deriv N 0 / deriv (fun w ↦ theta1 w τ) 0 := by
  let f : ℂ → ℂ := fun z ↦ N z / theta1 z τ
  have hf_mero : MeromorphicOn f Set.univ := fun w _ ↦
    (hN.analyticAt w).meromorphicAt.div ((differentiable_theta1 hτ).analyticAt w).meromorphicAt
  have hf_ord : ∀ w : ℂ, 0 ≤ meromorphicOrderAt f w := fun w ↦ by
    by_cases hw : w ∈ periodLattice τ
    · have hord := TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero
        (hN.analyticAt w).meromorphicAt ((differentiable_theta1 hτ).analyticAt w)
        ((theta1_eq_zero_iff w hτ).mpr hw) (deriv_theta1_ne_zero_of_mem_periodLattice hτ hw)
      have hN_pos := meromorphicOrderAt_ge_one_of_analyticAt_zero (hN.analyticAt w) (hN_lat w hw)
      dsimp only [f]; rw [hord]
      rcases eq_or_ne (meromorphicOrderAt N w) ⊤ with htop | hntop
      · simp [htop]
      · lift meromorphicOrderAt N w to ℤ using hntop with k hk
        have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hN_pos : (1 : WithTop ℤ) ≤ k)
        change (0 : WithTop ℤ) ≤ ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ))
        have hsub : ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ)) = (((k - 1 : ℤ) : WithTop ℤ)) := rfl
        rw [hsub, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
    · exact ((hN.analyticAt w).div ((differentiable_theta1 hτ).analyticAt w)
        (mt (theta1_eq_zero_iff w hτ).mp hw)).meromorphicOrderAt_nonneg
  have hQ_diff : Differentiable ℂ (toMeromorphicNFOn f Set.univ) :=
    differentiable_toMeromorphicNFOn_of_order_nonneg hf_mero hf_ord
  have hQ_mul : ∀ z : ℂ, toMeromorphicNFOn f Set.univ z * theta1 z τ = N z := fun z ↦ by
    by_cases hz : z ∈ periodLattice τ
    · rw [(theta1_eq_zero_iff z hτ).mpr hz, mul_zero, hN_lat z hz]
    · have hθz : theta1 z τ ≠ 0 := mt (theta1_eq_zero_iff z hτ).mp hz
      rw [toMeromorphicNFOn_eq_of_analyticAt hf_mero
        ((hN.analyticAt z).div ((differentiable_theta1 hτ).analyticAt z) hθz)]
      exact div_mul_cancel₀ _ hθz
  have hQ_zero : toMeromorphicNFOn f Set.univ 0 = deriv N 0 / deriv (fun w ↦ theta1 w τ) 0 := by
    have hN0 : N 0 = 0 := hN_lat 0 (periodLattice τ).zero_mem
    have h1 := (hasDerivAt_iff_tendsto_slope.mp (hN 0).hasDerivAt).div
      (hasDerivAt_iff_tendsto_slope.mp ((differentiable_theta1 hτ) 0).hasDerivAt)
      (deriv_theta1_zero_ne_zero hτ)
    have h2 : Filter.Tendsto (toMeromorphicNFOn f Set.univ) (nhdsWithin 0 {0}ᶜ)
        (nhds (toMeromorphicNFOn f Set.univ 0)) :=
      hQ_diff.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hθ_ne : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, theta1 z τ ≠ 0 := by
      have hne_top : meromorphicOrderAt (fun z ↦ theta1 z τ) 0 ≠ ⊤ := by
        intro htop
        have han : AnalyticOnNhd ℂ (fun z ↦ theta1 z τ) Set.univ :=
          fun z _ ↦ (differentiable_theta1 hτ).analyticAt z
        rw [meromorphicOrderAt_eq_top_iff] at htop
        have hzero : theta1 (0 + Real.pi / 2) τ = 0 :=
          (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
            (Set.mem_univ (0 : ℂ)) htop.frequently) (Set.mem_univ (0 + Real.pi / 2))
        rw [theta1_add_pi_div_two_all] at hzero
        exact theta2_zero_ne_zero hτ hzero
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        ((differentiable_theta1 hτ).analyticAt 0).meromorphicAt).mp hne_top
    have heq : toMeromorphicNFOn f Set.univ =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun z ↦ slope N 0 z / slope (fun w ↦ theta1 w τ) 0 z := by
      filter_upwards [self_mem_nhdsWithin, hθ_ne] with z (hz : z ≠ 0) hθz
      simp only [slope_def_field, sub_zero, hN0, theta1_zero, div_div_div_cancel_right₀ hz]
      rw [← hQ_mul z, mul_div_cancel_right₀ _ hθz]
    exact tendsto_nhds_unique h2 (h1.congr' heq.symm)
  exact ⟨hQ_diff, hQ_mul, hQ_zero⟩

/-! ### 2. Theta Function Addition Formula (Theorem 4.1) and Erratum Counterexample -/

private lemma theta1_shifted_pair_mul_tau (z u w τ : ℂ) (hτ : 0 < τ.im) :
    theta1 (z + u + w) τ * theta1 (z - u) τ =
      qParam τ * Complex.exp ((4 * z + 2 * w) * Complex.I) *
        (theta1 (z + Real.pi * τ + u + w) τ * theta1 (z + Real.pi * τ - u) τ) := by
  have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z + u + w) hτ
  have h2 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z - u) hτ
  rw [show z + u + w + Real.pi * τ = z + Real.pi * τ + u + w by ring] at h1
  rw [show z - u + Real.pi * τ = z + Real.pi * τ - u by ring] at h2
  rw [h1, h2]
  have hq : qPow τ (1 / 2) * qPow τ (1 / 2) = qParam τ := by
    rw [← qPow_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, qPow_one]
  have he : Complex.exp (2 * Complex.I * (z + u + w)) * Complex.exp (2 * Complex.I * (z - u)) =
      Complex.exp ((4 * z + 2 * w) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  calc (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * (z + u + w)) *
          theta1 (z + Real.pi * τ + u + w) τ) *
        (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * (z - u)) *
          theta1 (z + Real.pi * τ - u) τ)
      = (qPow τ (1 / 2) * qPow τ (1 / 2)) *
          (Complex.exp (2 * Complex.I * (z + u + w)) * Complex.exp (2 * Complex.I * (z - u))) *
          (theta1 (z + Real.pi * τ + u + w) τ * theta1 (z + Real.pi * τ - u) τ) := by ring
    _ = _ := by rw [hq, he]

private lemma theta1_two_mul_pair_mul_tau {z x τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (z - x) τ * theta1 (z + x) τ =
      qParam τ * Complex.exp (4 * Complex.I * z) *
        (theta1 (z + Real.pi * τ - x) τ * theta1 (z + Real.pi * τ + x) τ) := by
  have h := theta1_shifted_pair_mul_tau z x 0 τ hτ
  simp only [add_zero, mul_zero] at h
  rw [mul_comm (theta1 (z - x) τ), mul_comm (theta1 (z + Real.pi * τ - x) τ), h]
  congr 2; ring

private lemma theta1_two_mul_pair_zero_family {x τ : ℂ} (hτ : 0 < τ.im)
    (h2x : theta1 (2 * x) τ ≠ 0) :
    let H : ℂ → ℂ := fun z ↦ theta1 (z - x) τ * theta1 (z + x) τ
    (∀ w : ℂ, H w = 0 → deriv H w ≠ 0) ∧ IsCompleteModPeriodZeroFamily τ H ![x, -x] := by
  intro H
  have h2x_lat : 2 * x ∉ periodLattice τ := mt (theta1_eq_zero_iff (2 * x) hτ).mpr h2x
  have hH_zero : ∀ w : ℂ, H w = 0 ↔ w - x ∈ periodLattice τ ∨ w + x ∈ periodLattice τ :=
    fun w ↦ by simp only [H, mul_eq_zero, theta1_eq_zero_iff _ hτ]
  have hH_deriv : ∀ w : ℂ, deriv H w =
      deriv (fun u ↦ theta1 u τ) (w - x) * theta1 (w + x) τ +
        theta1 (w - x) τ * deriv (fun u ↦ theta1 u τ) (w + x) := fun w ↦
    ((hasDerivAt_theta1_sub x w hτ).mul (hasDerivAt_theta1_add x w hτ)).deriv
  have hH_simple : ∀ w : ℂ, H w = 0 → deriv H w ≠ 0 := fun w hw ↦ by
    rcases (hH_zero w).mp hw with hsub | hadd
    · have hne : w + x ∉ periodLattice τ := fun hadd ↦ h2x_lat <| by
        simpa [show (w + x) - (w - x) = 2 * x by ring] using (periodLattice τ).sub_mem hadd hsub
      rw [hH_deriv w, (theta1_eq_zero_iff (w - x) hτ).mpr hsub, zero_mul, add_zero]
      exact mul_ne_zero (deriv_theta1_ne_zero_of_mem_periodLattice hτ hsub)
        (mt (theta1_eq_zero_iff (w + x) hτ).mp hne)
    · have hne : w - x ∉ periodLattice τ := fun hsub ↦ h2x_lat <| by
        simpa [show (w + x) - (w - x) = 2 * x by ring] using (periodLattice τ).sub_mem hadd hsub
      rw [hH_deriv w, (theta1_eq_zero_iff (w + x) hτ).mpr hadd, mul_zero, zero_add]
      exact mul_ne_zero (mt (theta1_eq_zero_iff (w - x) hτ).mp hne)
        (deriv_theta1_ne_zero_of_mem_periodLattice hτ hadd)
  refine ⟨hH_simple, ⟨fun k ↦ by fin_cases k <;> simp [H], fun i j hij hmod ↦ ?_, fun w hw ↦ ?_⟩⟩
  · rw [ModPeriodEquiv_iff] at hmod
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h2x_lat (by simpa [show x - -x = 2 * x by ring] using hmod)
    · have hn := (periodLattice τ).neg_mem hmod
      exact h2x_lat (by simpa [show -(-x - x) = 2 * x by ring] using hn)
    · exact absurd rfl hij
  · rcases (hH_zero w).mp hw with hsub | hadd
    · exact ⟨0, by simpa [ModPeriodEquiv_iff] using hsub⟩
    · exact ⟨1, by simpa [ModPeriodEquiv_iff, sub_neg_eq_add] using hadd⟩

/-- Intermediate Kronecker-decomposition formula in Liu's proof of Theorem 4.1
(`main.tex`, lines 555--563): for an entire function $F$ satisfying
$F(z) = F(z + \pi) = q e^{(4z + 2\alpha)i} F(z + \pi\tau)$, whenever $\theta_1(2x \mid \tau) \ne 0$,
$\theta_1(z - x \mid \tau) \ne 0$, and $\theta_1(z + x \mid \tau) \ne 0$,
$$\frac{F(z)\,\theta_1(2x \mid \tau)\,\theta_1(\alpha \mid \tau)}
       {\theta_1(z - x \mid \tau)\,\theta_1(z + x \mid \tau)} =
  F(x)\,\frac{\theta_1(z + \alpha - x \mid \tau)}{\theta_1(z - x \mid \tau)} -
  F(-x)\,\frac{\theta_1(z + \alpha + x \mid \tau)}{\theta_1(z + x \mid \tau)}.$$ -/
theorem theta_addition_kronecker_decomposition {F : ℂ → ℂ} {α τ : ℂ} (hτ : 0 < τ.im)
    (hF : Differentiable ℂ F)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * F (z + Real.pi * τ))
    {x z : ℂ} (h2x : theta1 (2 * x) τ ≠ 0)
    (hz_sub : theta1 (z - x) τ ≠ 0) (hz_add : theta1 (z + x) τ ≠ 0) :
    F z * theta1 (2 * x) τ * theta1 α τ / (theta1 (z - x) τ * theta1 (z + x) τ) =
      F x * (theta1 (z + α - x) τ / theta1 (z - x) τ) -
        F (-x) * (theta1 (z + α + x) τ / theta1 (z + x) τ) := by
  let H : ℂ → ℂ := fun w ↦ theta1 (w - x) τ * theta1 (w + x) τ
  have hH_diff : Differentiable ℂ H := (diff_theta1_sub x hτ).mul (diff_theta1_add x hτ)
  have hH_pi : ∀ w : ℂ, H w = H (w + Real.pi) := fun w ↦ by
    dsimp only [H]
    rw [show w + Real.pi - x = (w - x) + Real.pi by ring,
      show w + Real.pi + x = (w + x) + Real.pi by ring, theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  obtain ⟨hH_simple, hH_fam⟩ := theta1_two_mul_pair_zero_family hτ h2x
  have hdec := theta1_quotient_decomposition_general (G := H) hτ hF hH_diff one_ne_zero
    (fun w ↦ mul_ne_zero (qParam_ne_zero τ) (Complex.exp_ne_zero _))
    (fun w ↦ by simpa using hF_pi w)
    (fun w ↦ by
      rw [hF_tau w, show (4 * w + 2 * α) * Complex.I = 4 * Complex.I * w + 2 * Complex.I * α by
        ring, Complex.exp_add]; ring)
    (fun w ↦ by simpa using hH_pi w)
    (fun w ↦ theta1_two_mul_pair_mul_tau hτ) hH_simple hH_fam (mul_ne_zero hz_sub hz_add)
  rw [Fin.sum_univ_two] at hdec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdec
  have hd_x : deriv H x = deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ := by
    have h := ((hasDerivAt_theta1_sub x x hτ).mul (hasDerivAt_theta1_add x x hτ)).deriv
    change deriv H x = _ at h; rw [h]; simp [two_mul]
  have hd_nx : deriv H (-x) = -deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ := by
    have h := ((hasDerivAt_theta1_sub x (-x) hτ).mul (hasDerivAt_theta1_add x (-x) hτ)).deriv
    change deriv H (-x) = _ at h; rw [h]
    simp [show -x - x = -(2 * x) by ring, mul_comm]
  rw [hd_x, hd_nx, show z - -x = z + x by ring, show z + α - -x = z + α + x by ring] at hdec
  have hd0 : deriv (fun u ↦ theta1 u τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hmul := congrArg (fun u ↦ u * (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ)) hdec
  rw [div_mul_eq_mul_div,
    show F z * theta1 α τ * (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ) =
      deriv (fun u ↦ theta1 u τ) 0 * (F z * theta1 (2 * x) τ * theta1 α τ) by ring,
    show deriv (fun u ↦ theta1 u τ) 0 * H z =
      deriv (fun u ↦ theta1 u τ) 0 * (theta1 (z - x) τ * theta1 (z + x) τ) by rfl,
    mul_div_mul_left _ _ hd0, add_mul] at hmul
  have hc : deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ ≠ 0 := mul_ne_zero hd0 h2x
  have ht1 : F x * theta1 (z + α - x) τ /
        (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ * theta1 (z - x) τ) *
        (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ) =
      F x * (theta1 (z + α - x) τ / theta1 (z - x) τ) := by
    rw [div_mul_eq_mul_div,
      show deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ * theta1 (z - x) τ =
        theta1 (z - x) τ * (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ) by ring,
      mul_div_mul_right _ _ hc, mul_div_assoc]
  have ht2 : F (-x) * theta1 (z + α + x) τ /
        (-deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ * theta1 (z + x) τ) *
        (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ) =
      -(F (-x) * (theta1 (z + α + x) τ / theta1 (z + x) τ)) := by
    rw [div_mul_eq_mul_div,
      show -deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ * theta1 (z + x) τ =
        (-theta1 (z + x) τ) * (deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * x) τ) by ring,
      mul_div_mul_right _ _ hc, div_neg, mul_div_assoc]
  rw [ht1, ht2, ← sub_eq_add_neg] at hmul
  exact hmul

/-- Elimination identity in Liu's proof of Theorem 4.1 (`main.tex`,
lines 564--571): for entire functions $F, G$ satisfying repaired Eq. (4.1), whenever
$\theta_1(2x \mid \tau) \ne 0$,
$$(F(x) G(y) - G(x) F(y))\,\theta_1(\alpha \mid \tau) =
  \frac{F(x) G(-x) - G(x) F(-x)}{\theta_1(2x \mid \tau)}\,
  \theta_1(x + y + \alpha \mid \tau)\,\theta_1(x - y \mid \tau).$$ -/
theorem theta_addition_formula_mul_theta1_alpha {F G : ℂ → ℂ} {α τ : ℂ} (hτ : 0 < τ.im)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * G (z + Real.pi * τ))
    {x : ℂ} (h2x : theta1 (2 * x) τ ≠ 0) (y : ℂ) :
    (F x * G y - G x * F y) * theta1 α τ =
      ((F x * G (-x) - G x * F (-x)) / theta1 (2 * x) τ) *
        theta1 (x + y + α) τ * theta1 (x - y) τ := by
  have hpoint : ∀ z : ℂ, theta1 (z - x) τ ≠ 0 → theta1 (z + x) τ ≠ 0 →
      (F x * G z - G x * F z) * theta1 α τ =
        ((F x * G (-x) - G x * F (-x)) / theta1 (2 * x) τ) *
          theta1 (x + z + α) τ * theta1 (x - z) τ := fun z hz_sub hz_add ↦ by
    have hF_dec := theta_addition_kronecker_decomposition hτ hF hF_pi hF_tau h2x hz_sub hz_add
    have hG_dec := theta_addition_kronecker_decomposition hτ hG hG_pi hG_tau h2x hz_sub hz_add
    have hcomb := congrArg₂ (· - ·) (congrArg (G x * ·) hF_dec) (congrArg (F x * ·) hG_dec)
    rw [show G x * (F x * (theta1 (z + α - x) τ / theta1 (z - x) τ) -
          F (-x) * (theta1 (z + α + x) τ / theta1 (z + x) τ)) -
        F x * (G x * (theta1 (z + α - x) τ / theta1 (z - x) τ) -
          G (-x) * (theta1 (z + α + x) τ / theta1 (z + x) τ)) =
        (F x * G (-x) - G x * F (-x)) * (theta1 (z + α + x) τ / theta1 (z + x) τ) by ring,
      show G x * (F z * theta1 (2 * x) τ * theta1 α τ / (theta1 (z - x) τ * theta1 (z + x) τ)) -
        F x * (G z * theta1 (2 * x) τ * theta1 α τ / (theta1 (z - x) τ * theta1 (z + x) τ)) =
        -((F x * G z - G x * F z) * theta1 α τ * theta1 (2 * x) τ) /
          (theta1 (z - x) τ * theta1 (z + x) τ) by ring] at hcomb
    have hmul := congrArg (· * (theta1 (z - x) τ * theta1 (z + x) τ)) hcomb
    rw [div_mul_cancel₀ _ (mul_ne_zero hz_sub hz_add),
      show (F x * G (-x) - G x * F (-x)) * (theta1 (z + α + x) τ / theta1 (z + x) τ) *
        (theta1 (z - x) τ * theta1 (z + x) τ) =
        (F x * G (-x) - G x * F (-x)) * theta1 (z + α + x) τ * theta1 (z - x) τ by
        field_simp [hz_add],
      show theta1 (z - x) τ = -theta1 (x - z) τ by rw [show z - x = -(x - z) by ring, theta1_neg],
      show theta1 (z + α + x) τ = theta1 (x + z + α) τ by congr 1; ring] at hmul
    apply mul_right_cancel₀ h2x
    calc (F x * G z - G x * F z) * theta1 α τ * theta1 (2 * x) τ
        = (F x * G (-x) - G x * F (-x)) * theta1 (x + z + α) τ * theta1 (x - z) τ := by
          linear_combination -hmul
      _ = ((F x * G (-x) - G x * F (-x)) / theta1 (2 * x) τ) *
            theta1 (x + z + α) τ * theta1 (x - z) τ * theta1 (2 * x) τ := by
          have hc := div_mul_cancel₀ (F x * G (-x) - G x * F (-x)) h2x
          linear_combination -theta1 (x + z + α) τ * theta1 (x - z) τ * hc
  obtain ⟨w₀, hw₀⟩ := exists_theta1_add_mul_sub_ne_zero x hτ
  have hprod : ∀ z : ℂ,
      ((F x * G z - G x * F z) * theta1 α τ -
        ((F x * G (-x) - G x * F (-x)) / theta1 (2 * x) τ) *
          theta1 (x + z + α) τ * theta1 (x - z) τ) *
        (theta1 (z + x) τ * theta1 (z - x) τ) = 0 := fun z ↦ by
    by_cases hz1 : theta1 (z - x) τ = 0
    · simp [hz1]
    · by_cases hz2 : theta1 (z + x) τ = 0
      · simp [hz2]
      · simp [hpoint z hz1 hz2]
  have hd_l : Differentiable ℂ (fun z ↦ (F x * G z - G x * F z) * theta1 α τ -
      ((F x * G (-x) - G x * F (-x)) / theta1 (2 * x) τ) *
        theta1 (x + z + α) τ * theta1 (x - z) τ) :=
    ((((differentiable_const (F x)).mul hG).sub ((differentiable_const (G x)).mul hF)).mul
      (differentiable_const _)).sub
      (((differentiable_const _).mul ((differentiable_theta1 hτ).comp
        (((differentiable_const x).add differentiable_id).add (differentiable_const α)))).mul
        (diff_theta1_const_sub x hτ))
  exact sub_eq_zero.mp (eq_zero_of_entire_mul_eq_zero hd_l
    ((diff_theta1_add x hτ).mul (diff_theta1_sub x hτ)) hprod hw₀ y)

private lemma theta_addition_fixed_y_const {F G : ℂ → ℂ} {α τ y : ℂ} (hτ : 0 < τ.im)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * G (z + Real.pi * τ))
    (hy : 2 * y + α ∉ periodLattice τ) :
    ∃ Cy : ℂ, ∀ x : ℂ,
      F x * G y - G x * F y = Cy * theta1 (x + y + α) τ * theta1 (x - y) τ := by
  let D : ℂ → ℂ := fun x ↦ F x * G y - G x * F y
  let P : ℂ → ℂ := fun x ↦ theta1 (x + y + α) τ * theta1 (x - y) τ
  have hD_diff : Differentiable ℂ D :=
    (hF.mul (differentiable_const _)).sub (hG.mul (differentiable_const _))
  have hD_pi : ∀ x : ℂ, D x = D (x + Real.pi) := fun x ↦ by
    dsimp only [D]; rw [← hF_pi x, ← hG_pi x]
  have hD_tau : ∀ x : ℂ, D x =
      (qParam τ * Complex.exp ((4 * x + 2 * α) * Complex.I)) * D (x + Real.pi * τ) := fun x ↦ by
    dsimp only [D]; rw [hF_tau x, hG_tau x]; ring
  have hP_pi : ∀ x : ℂ, P x = P (x + Real.pi) := fun x ↦ by
    dsimp only [P]
    rw [show x + Real.pi + y + α = (x + y + α) + Real.pi by ring,
      show x + Real.pi - y = (x - y) + Real.pi by ring, theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  have hc₂ : ∀ x : ℂ, qParam τ * Complex.exp ((4 * x + 2 * α) * Complex.I) ≠ 0 :=
    fun x ↦ mul_ne_zero (qParam_ne_zero τ) (Complex.exp_ne_zero _)
  have hP_zero : ∀ w : ℂ, P w = 0 ↔ w + y + α ∈ periodLattice τ ∨ w - y ∈ periodLattice τ :=
    fun w ↦ by simp only [P, mul_eq_zero, theta1_eq_zero_iff _ hτ]
  have hP_deriv : ∀ w : ℂ, deriv P w =
      deriv (fun u ↦ theta1 u τ) (w + y + α) * theta1 (w - y) τ +
        theta1 (w + y + α) τ * deriv (fun u ↦ theta1 u τ) (w - y) := fun w ↦ by
    have hd1 : HasDerivAt (fun z ↦ theta1 (z + y + α) τ)
        (deriv (fun u ↦ theta1 u τ) (w + y + α)) w := by
      have h := hasDerivAt_theta1_add (y + α) w hτ
      rw [show w + (y + α) = w + y + α by ring] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by ring_nf)
    exact (hd1.mul (hasDerivAt_theta1_sub y w hτ)).deriv
  have hP_simple : ∀ w : ℂ, P w = 0 → deriv P w ≠ 0 := fun w hw ↦ by
    rcases (hP_zero w).mp hw with h1 | h2
    · have h2_ne : w - y ∉ periodLattice τ := fun h2 ↦ hy <| by
        simpa [show (w + y + α) - (w - y) = 2 * y + α by ring] using (periodLattice τ).sub_mem h1 h2
      rw [hP_deriv w, (theta1_eq_zero_iff (w + y + α) hτ).mpr h1, zero_mul, add_zero]
      exact mul_ne_zero (deriv_theta1_ne_zero_of_mem_periodLattice hτ h1)
        (mt (theta1_eq_zero_iff (w - y) hτ).mp h2_ne)
    · have h1_ne : w + y + α ∉ periodLattice τ := fun h1 ↦ hy <| by
        simpa [show (w + y + α) - (w - y) = 2 * y + α by ring] using (periodLattice τ).sub_mem h1 h2
      rw [hP_deriv w, (theta1_eq_zero_iff (w - y) hτ).mpr h2, mul_zero, zero_add]
      exact mul_ne_zero (mt (theta1_eq_zero_iff (w + y + α) hτ).mp h1_ne)
        (deriv_theta1_ne_zero_of_mem_periodLattice hτ h2)
  let a : Fin 2 → ℂ := ![-y - α, y]
  have ha0 : a 0 = -y - α := rfl
  have ha1 : a 1 = y := rfl
  have ha_fam : IsCompleteModPeriodZeroFamily τ P a := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [ha0, ha1, P, show -y - α + y + α = 0 by ring],
      fun i j hij hmod ↦ ?_, fun w hw ↦ ?_⟩
    · rw [ModPeriodEquiv_iff] at hmod
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hn := (periodLattice τ).neg_mem hmod
        exact hy (by simpa [ha0, ha1, show -(-y - α - y) = 2 * y + α by ring] using hn)
      · exact hy (by simpa [ha0, ha1, show y - (-y - α) = 2 * y + α by ring] using hmod)
      · exact absurd rfl hij
    · rcases (hP_zero w).mp hw with h1 | h2
      · refine ⟨0, ?_⟩
        rw [ha0]; simpa [ModPeriodEquiv_iff, show w - (-y - α) = w + y + α by ring] using h1
      · exact ⟨1, by rw [ha1]; simpa [ModPeriodEquiv_iff] using h2⟩
  have hP_diff : Differentiable ℂ P :=
    ((differentiable_theta1 hτ).comp
      ((differentiable_id.add (differentiable_const y)).add (differentiable_const α))).mul
      (diff_theta1_sub y hτ)
  obtain ⟨⟨Cy, hquot⟩, hres_sum⟩ := elliptic_quotient_decomposition (F := D) (G := P) hτ
    hD_diff hP_diff one_ne_zero hc₂ (fun w ↦ by simpa using hD_pi w) hD_tau
    (fun w ↦ by simpa using hP_pi w) (fun w ↦ theta1_shifted_pair_mul_tau w y α τ hτ)
    hP_simple ha_fam
  rw [Fin.sum_univ_two, ha0, ha1] at hres_sum
  simp_rw [Fin.sum_univ_two, ha0, ha1] at hquot
  have hDy : D y = 0 := by dsimp only [D]; ring
  have hD_pole : D (-y - α) = 0 := by
    rw [hDy, zero_div, add_zero] at hres_sum
    exact (div_eq_zero_iff.mp hres_sum).resolve_right (hP_simple (-y - α) (ha0 ▸ ha_fam.1 0))
  refine ⟨Cy, fun x ↦ ?_⟩
  suffices h : D x = Cy * P x by
    dsimp only [D, P] at h; linear_combination h
  by_cases hPx : P x = 0
  · rw [hPx, mul_zero]
    rcases (hP_zero x).mp hPx with h1 | h2
    · exact eq_zero_of_mem_periodLattice_of_quasiPeriodic one_ne_zero hc₂
        (fun w ↦ by simpa using hD_pi w) hD_tau hD_pole
        (by simpa [show x - (-y - α) = x + y + α by ring] using h1)
    · exact eq_zero_of_mem_periodLattice_of_quasiPeriodic one_ne_zero hc₂
        (fun w ↦ by simpa using hD_pi w) hD_tau hDy h2
  · have hq := hquot x hPx
    rw [hD_pole, hDy, zero_div, zero_div, zero_mul, zero_mul, add_zero, add_zero] at hq
    exact (div_eq_iff hPx).mp hq

/-- **Theorem 4.1 (Polynomial Addition Formula for Theta Functions, Eqs. (4.3)/(4.5))**:
for $\mathrm{Im}\,\tau > 0$, any $\alpha \in \mathbb{C}$ (including $\alpha \in \Lambda$), and any
two entire functions $F, G : \mathbb{C} \to \mathbb{C}$ satisfying the repaired functional
equations
$$F(z) = F(z + \pi) = q e^{(4z + 2\alpha)i} F(z + \pi\tau), \qquad
  G(z) = G(z + \pi) = q e^{(4z + 2\alpha)i} G(z + \pi\tau),$$
there exists a constant $C \in \mathbb{C}$ independent of $x$ and $y$ such that
$$F(x) G(y) - G(x) F(y) = C\,\theta_1(x + y + \alpha \mid \tau)\,\theta_1(x - y \mid \tau)$$
for all $x, y \in \mathbb{C}$. -/
theorem theta_addition_formula_poly {F G : ℂ → ℂ} {α τ : ℂ} (hτ : 0 < τ.im)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * G (z + Real.pi * τ)) :
    ∃ C : ℂ, ∀ x y : ℂ,
      F x * G y - G x * F y = C * theta1 (x + y + α) τ * theta1 (x - y) τ := by
  have hexists_y₀ : ∃ y₀ : ℂ, 2 * y₀ + α ∉ periodLattice τ := by
    by_cases h0 : α ∈ periodLattice τ
    · refine ⟨Real.pi / 4, fun hmem ↦ ?_⟩
      have hdiff := (periodLattice τ).sub_mem hmem h0
      rw [show (2 * ((Real.pi : ℂ) / 4) + α) - α = 0 + Real.pi / 2 by ring] at hdiff
      have hθ := (theta1_eq_zero_iff (0 + Real.pi / 2) hτ).mpr hdiff
      rw [theta1_add_pi_div_two_all] at hθ; exact theta2_zero_ne_zero hτ hθ
    · exact ⟨0, by simpa using h0⟩
  obtain ⟨y₀, hy₀⟩ := hexists_y₀
  obtain ⟨C, hC_y₀⟩ := theta_addition_fixed_y_const hτ hF hG hF_pi hF_tau hG_pi hG_tau hy₀
  refine ⟨C, fun x y ↦ ?_⟩
  let K : ℂ → ℂ := fun z ↦ theta1 (2 * z + α) τ * theta1 (z + y₀ + α) τ * theta1 (z - y₀) τ
  have hd_k1 : Differentiable ℂ (fun z ↦ theta1 (2 * z + α) τ) :=
    (differentiable_theta1 hτ).comp
      (((differentiable_const 2).mul differentiable_id).add (differentiable_const α))
  have hd_k2 : Differentiable ℂ (fun z ↦ theta1 (z + y₀ + α) τ) :=
    (differentiable_theta1 hτ).comp
      ((differentiable_id.add (differentiable_const y₀)).add (differentiable_const α))
  have hK_diff : Differentiable ℂ K := (hd_k1.mul hd_k2).mul (diff_theta1_sub y₀ hτ)
  have hK_nontriv : ∃ w₀ : ℂ, K w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h12 := eq_zero_of_entire_mul_eq_zero (hd_k1.mul hd_k2) (diff_theta1_sub y₀ hτ) hall (by
      rw [show y₀ + Real.pi / 2 - y₀ = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
      exact theta2_zero_ne_zero hτ)
    have h1 := eq_zero_of_entire_mul_eq_zero hd_k1 hd_k2 h12 (by
      rw [show -y₀ - α + Real.pi / 2 + y₀ + α = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
      exact theta2_zero_ne_zero hτ)
    have h0 := h1 ((Real.pi / 2 - α) / 2)
    rw [show 2 * ((Real.pi / 2 - α) / 2) + α = 0 + Real.pi / 2 by ring,
      theta1_add_pi_div_two_all] at h0
    exact theta2_zero_ne_zero hτ h0
  obtain ⟨w₀, hw₀⟩ := hK_nontriv
  have hprod : ∀ z : ℂ,
      ((F x * G z - G x * F z) - C * theta1 (x + z + α) τ * theta1 (x - z) τ) * K z = 0 := by
    intro z
    by_cases hKz : K z = 0
    · rw [hKz, mul_zero]
    · have h2z_lat : 2 * z + α ∉ periodLattice τ := fun hmem ↦ hKz <| by
        dsimp only [K]; rw [(theta1_eq_zero_iff (2 * z + α) hτ).mpr hmem, zero_mul, zero_mul]
      obtain ⟨Cz, hCz⟩ := theta_addition_fixed_y_const hτ hF hG hF_pi hF_tau hG_pi hG_tau h2z_lat
      have h2 := hC_y₀ z
      rw [show F z * G y₀ - G z * F y₀ = -(F y₀ * G z - G y₀ * F z) by ring, hCz y₀,
        show y₀ + z + α = z + y₀ + α by ring, show y₀ - z = -(z - y₀) by ring, theta1_neg] at h2
      have hdiff_c : (Cz - C) * (theta1 (z + y₀ + α) τ * theta1 (z - y₀) τ) = 0 := by
        linear_combination h2
      have hne12 : theta1 (z + y₀ + α) τ * theta1 (z - y₀) τ ≠ 0 := fun h0 ↦ hKz <| by
        dsimp only [K]; rw [mul_assoc, h0, mul_zero]
      rw [hCz x, sub_eq_zero.mp ((mul_eq_zero.mp hdiff_c).resolve_right hne12), sub_self, zero_mul]
  have hd_lhs : Differentiable ℂ (fun z ↦
      (F x * G z - G x * F z) - C * theta1 (x + z + α) τ * theta1 (x - z) τ) :=
    (((differentiable_const (F x)).mul hG).sub ((differentiable_const (G x)).mul hF)).sub
      (((differentiable_const C).mul ((differentiable_theta1 hτ).comp
        (((differentiable_const x).add differentiable_id).add (differentiable_const α)))).mul
        (diff_theta1_const_sub x hτ))
  exact sub_eq_zero.mp (eq_zero_of_entire_mul_eq_zero hd_lhs hK_diff hprod hw₀ y)

/-- **Theorem 4.1 (Quotient Form, Eq. (4.2))**: for $\mathrm{Im}\,\tau > 0$ and entire functions
$F, G : \mathbb{C} \to \mathbb{C}$ satisfying repaired Eq. (4.1), there exists a constant
$C \in \mathbb{C}$ independent of $x$ and $y$ such that whenever $G(x) \ne 0$ and $G(y) \ne 0$,
$$\frac{F(x)}{G(x)} - \frac{F(y)}{G(y)} =
  C\,\frac{\theta_1(x + y + \alpha \mid \tau)\,\theta_1(x - y \mid \tau)}{G(x) G(y)}.$$ -/
theorem theta_addition_formula {F G : ℂ → ℂ} {α τ : ℂ} (hτ : 0 < τ.im)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * α) * Complex.I) * G (z + Real.pi * τ)) :
    ∃ C : ℂ, ∀ x y : ℂ, G x ≠ 0 → G y ≠ 0 →
      F x / G x - F y / G y =
        C * (theta1 (x + y + α) τ * theta1 (x - y) τ / (G x * G y)) := by
  obtain ⟨C, hC⟩ := theta_addition_formula_poly hτ hF hG hF_pi hF_tau hG_pi hG_tau
  exact ⟨C, fun x y hGx hGy ↦ by rw [div_sub_div _ _ hGx hGy, hC x y]; ring⟩

/-- **Explicit Constant Formula (Eq. (4.4))**: if
$F(x) G(y) - G(x) F(y) = C\,\theta_1(x + y + \alpha \mid \tau)\,\theta_1(x - y \mid \tau)$ holds
for all $x, y \in \mathbb{C}$, then at every $x \in \mathbb{C}$ with $\theta_1(2x \mid \tau) \ne 0$
and $\theta_1(\alpha \mid \tau) \ne 0$,
$$C = \frac{F(x) G(-x) - G(x) F(-x)}{\theta_1(2x \mid \tau)\,\theta_1(\alpha \mid \tau)}.$$ -/
theorem theta_addition_formula_const_eq {F G : ℂ → ℂ} {α τ C : ℂ}
    (hC : ∀ x y : ℂ, F x * G y - G x * F y = C * theta1 (x + y + α) τ * theta1 (x - y) τ)
    {x : ℂ} (h2x : theta1 (2 * x) τ ≠ 0) (hα : theta1 α τ ≠ 0) :
    C = (F x * G (-x) - G x * F (-x)) / (theta1 (2 * x) τ * theta1 α τ) := by
  have h := hC x (-x)
  rw [show x + -x + α = α by ring, show x - -x = 2 * x by ring] at h
  rw [eq_div_iff (mul_ne_zero h2x hα), h]; ring

private lemma theta1_I_ne_zero_of_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.pi) :
    theta1 (r : ℂ) Complex.I ≠ 0 := by
  intro h0
  obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp
    ((theta1_eq_zero_iff (r : ℂ) (by simp : 0 < Complex.I.im)).mp h0)
  have him := congrArg Complex.im hmn
  simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, add_zero,
    zero_mul, mul_one] at him
  have hnr : ((n : ℂ) * Real.pi).re = (n : ℝ) * Real.pi := by simp
  rw [hnr] at him
  have hn : n = 0 := Int.cast_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (n : ℝ) * Real.pi = 0)).resolve_right Real.pi_ne_zero)
  rw [hn] at hmn
  have hre : r = (m : ℝ) * Real.pi := by exact_mod_cast (by simpa using hmn : (r : ℂ) = m * Real.pi)
  have hm_pos : (0 : ℤ) < m := by
    exact_mod_cast (mul_pos_iff_of_pos_right Real.pi_pos).mp (hre ▸ hr0)
  have hm_lt : m < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * Real.pi < 1 * Real.pi)
      Real.pi_pos.le
  omega

private lemma counterexample_triple_props {a b c : ℂ} (hsum : a + b + c = Real.pi / 2) :
    let H : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.I * w) * theta1 (w - a) Complex.I *
        theta1 (w - b) Complex.I * theta1 (w - c) Complex.I
    Differentiable ℂ H ∧ (∀ z : ℂ, H z = H (z + Real.pi)) ∧
      (∀ z : ℂ, H z =
        qParam Complex.I * Complex.exp (6 * Complex.I * z) * H (z + Real.pi * Complex.I)) := by
  intro H
  have hI : 0 < Complex.I.im := by simp
  refine ⟨(((Complex.differentiable_exp.comp
      ((differentiable_const Complex.I).mul differentiable_id)).mul (diff_theta1_sub a hI)).mul
      (diff_theta1_sub b hI)).mul (diff_theta1_sub c hI), fun z ↦ ?_, fun z ↦ ?_⟩
  · dsimp only [H]
    have hexp : Complex.exp (Complex.I * (z + Real.pi)) = -Complex.exp (Complex.I * z) := by
      rw [show Complex.I * (z + Real.pi) = Complex.I * z + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp, show z + Real.pi - a = (z - a) + Real.pi by ring,
      show z + Real.pi - b = (z - b) + Real.pi by ring,
      show z + Real.pi - c = (z - c) + Real.pi by ring,
      theta1_add_pi _ hI, theta1_add_pi _ hI, theta1_add_pi _ hI]
    ring
  · dsimp only [H]
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z - a) hI
    have h2 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z - b) hI
    have h3 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (z - c) hI
    rw [show z - a + Real.pi * Complex.I = z + Real.pi * Complex.I - a by ring] at h1
    rw [show z - b + Real.pi * Complex.I = z + Real.pi * Complex.I - b by ring] at h2
    rw [show z - c + Real.pi * Complex.I = z + Real.pi * Complex.I - c by ring] at h3
    rw [h1, h2, h3]
    have hq : qPow Complex.I (1 / 2) * qPow Complex.I (1 / 2) * qPow Complex.I (1 / 2) =
        qParam Complex.I * Complex.exp (Complex.I * (Real.pi * Complex.I)) := by
      rw [← qPow_add, ← qPow_add, qParam_def, qPow_def, ← Complex.exp_add]; congr 1; ring
    have he : Complex.exp (Complex.I * z) *
          (Complex.exp (2 * Complex.I * (z - a)) * Complex.exp (2 * Complex.I * (z - b)) *
            Complex.exp (2 * Complex.I * (z - c))) =
        -Complex.exp (6 * Complex.I * z) * Complex.exp (Complex.I * (z + Real.pi * Complex.I)) *
          Complex.exp (-Complex.I * (Real.pi * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      have harg : Complex.I * z +
            (2 * Complex.I * (z - a) + 2 * Complex.I * (z - b) + 2 * Complex.I * (z - c)) =
          -(Real.pi * Complex.I) + (6 * Complex.I * z + Complex.I * (z + Real.pi * Complex.I) +
            -Complex.I * (Real.pi * Complex.I)) := by
        have hs : 2 * Complex.I * (a + b + c) = Real.pi * Complex.I := by rw [hsum]; ring
        linear_combination -hs
      rw [harg, Complex.exp_add, Complex.exp_neg_pi_mul_I, Complex.exp_add, Complex.exp_add]; ring
    calc Complex.exp (Complex.I * z) *
          (-qPow Complex.I (1 / 2) * Complex.exp (2 * Complex.I * (z - a)) *
            theta1 (z + Real.pi * Complex.I - a) Complex.I) *
          (-qPow Complex.I (1 / 2) * Complex.exp (2 * Complex.I * (z - b)) *
            theta1 (z + Real.pi * Complex.I - b) Complex.I) *
          (-qPow Complex.I (1 / 2) * Complex.exp (2 * Complex.I * (z - c)) *
            theta1 (z + Real.pi * Complex.I - c) Complex.I)
        = -(qPow Complex.I (1 / 2) * qPow Complex.I (1 / 2) * qPow Complex.I (1 / 2)) *
            (Complex.exp (Complex.I * z) *
              (Complex.exp (2 * Complex.I * (z - a)) * Complex.exp (2 * Complex.I * (z - b)) *
                Complex.exp (2 * Complex.I * (z - c)))) *
            (theta1 (z + Real.pi * Complex.I - a) Complex.I *
              theta1 (z + Real.pi * Complex.I - b) Complex.I *
              theta1 (z + Real.pi * Complex.I - c) Complex.I) := by ring
      _ = qParam Complex.I * Complex.exp (6 * Complex.I * z) *
            (Complex.exp (Complex.I * (z + Real.pi * Complex.I)) *
              theta1 (z + Real.pi * Complex.I - a) Complex.I *
              theta1 (z + Real.pi * Complex.I - b) Complex.I *
              theta1 (z + Real.pi * Complex.I - c) Complex.I) *
            (Complex.exp (Complex.I * (Real.pi * Complex.I)) *
              Complex.exp (-Complex.I * (Real.pi * Complex.I))) := by rw [hq, he]; ring
      _ = _ := by rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]

/-- **Source Erratum Counterexample for Printed Theorem 4.1 (Eqs. (4.1)–(4.2))**:
at $\tau = i$ and $\alpha = 1$, there exist entire functions $F, G : \mathbb{C} \to \mathbb{C}$
satisfying the printed quasi-period functional equations
$$F(z) = F(z + \pi) = q e^{(2\alpha + 4)iz} F(z + \pi\tau), \qquad
  G(z) = G(z + \pi) = q e^{(2\alpha + 4)iz} G(z + \pi\tau)$$
for all $z \in \mathbb{C}$, for which no constant $C \in \mathbb{C}$ satisfies Eq. (4.2) at all
$x, y \in \mathbb{C}$ with $G(x) \ne 0$ and $G(y) \ne 0$. -/
theorem theta_addition_formula_printed_counterexample :
    ∃ (τ α : ℂ), 0 < τ.im ∧
      ∃ F G : ℂ → ℂ,
        Differentiable ℂ F ∧ Differentiable ℂ G ∧
        (∀ z : ℂ, F z = F (z + Real.pi)) ∧
        (∀ z : ℂ, F z =
          qParam τ * Complex.exp ((2 * α + 4) * Complex.I * z) * F (z + Real.pi * τ)) ∧
        (∀ z : ℂ, G z = G (z + Real.pi)) ∧
        (∀ z : ℂ, G z =
          qParam τ * Complex.exp ((2 * α + 4) * Complex.I * z) * G (z + Real.pi * τ)) ∧
        ¬ ∃ C : ℂ, ∀ x y : ℂ, G x ≠ 0 → G y ≠ 0 →
          F x / G x - F y / G y =
            C * (theta1 (x + y + α) τ * theta1 (x - y) τ / (G x * G y)) := by
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * z) * theta1 (z - 0) Complex.I *
      theta1 (z - Real.pi / 6) Complex.I * theta1 (z - Real.pi / 3) Complex.I
  let G : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * z) * theta1 (z - Real.pi / 4) Complex.I *
      theta1 (z - Real.pi / 4) Complex.I * theta1 (z - 0) Complex.I
  obtain ⟨hF_diff, hF_pi, hF_tau⟩ :=
    counterexample_triple_props (a := 0) (b := Real.pi / 6) (c := Real.pi / 3) (by ring)
  obtain ⟨hG_diff, hG_pi, hG_tau⟩ :=
    counterexample_triple_props (a := Real.pi / 4) (b := Real.pi / 4) (c := 0) (by ring)
  refine ⟨Complex.I, 1, by simp, F, G, hF_diff, hG_diff, hF_pi,
    fun z ↦ by
      rw [show (2 * (1 : ℂ) + 4) * Complex.I * z = 6 * Complex.I * z by ring]; exact hF_tau z,
    hG_pi,
    fun z ↦ by
      rw [show (2 * (1 : ℂ) + 4) * Complex.I * z = 6 * Complex.I * z by ring]; exact hG_tau z,
    ?_⟩
  rintro ⟨C, hC⟩
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi12 : theta1 (((Real.pi / 12 : ℝ) : ℂ)) Complex.I ≠ 0 :=
    theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
  have hpi6 : theta1 (((Real.pi / 6 : ℝ) : ℂ)) Complex.I ≠ 0 :=
    theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
  have hpi4 : theta1 (((Real.pi / 4 : ℝ) : ℂ)) Complex.I ≠ 0 :=
    theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
  have hpi3_ne : theta1 (((Real.pi / 3 : ℝ) : ℂ)) Complex.I ≠ 0 :=
    theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
  have hpi2 : theta1 (((Real.pi / 2 : ℝ) : ℂ)) Complex.I ≠ 0 :=
    theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
  have hG_pi6 : G (Real.pi / 6) ≠ 0 := by
    dsimp only [G]
    have h1 : theta1 ((Real.pi : ℂ) / 6 - Real.pi / 4) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 6 - Real.pi / 4 = -(((Real.pi / 12 : ℝ) : ℂ)) by push_cast; ring,
        theta1_neg, neg_ne_zero]; exact hpi12
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1) h1)
      (by simpa using hpi6)
  have hG_pi3 : G (Real.pi / 3) ≠ 0 := by
    dsimp only [G]
    have h1 : theta1 ((Real.pi : ℂ) / 3 - Real.pi / 4) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 3 - Real.pi / 4 = ((Real.pi / 12 : ℝ) : ℂ) by push_cast; ring]
      exact hpi12
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1) h1)
      (by simpa using hpi3_ne)
  have hG_pi2 : G (Real.pi / 2) ≠ 0 := by
    dsimp only [G]
    have h1 : theta1 ((Real.pi : ℂ) / 2 - Real.pi / 4) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 2 - Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring]
      exact hpi4
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1) h1)
      (by simpa using hpi2)
  have hF_pi6 : F (Real.pi / 6) = 0 := by simp [F]
  have hF_pi3 : F (Real.pi / 3) = 0 := by simp [F]
  have hF_pi2 : F (Real.pi / 2) ≠ 0 := by
    dsimp only [F]
    have h2 : theta1 ((Real.pi : ℂ) / 2 - Real.pi / 6) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 2 - Real.pi / 6 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring]
      exact hpi3_ne
    have h3 : theta1 ((Real.pi : ℂ) / 2 - Real.pi / 3) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 2 - Real.pi / 3 = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring]
      exact hpi6
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simpa using hpi2)) h2) h3
  have hC1 := hC (Real.pi / 6) (Real.pi / 3) hG_pi6 hG_pi3
  rw [hF_pi6, hF_pi3, zero_div, zero_div, sub_self] at hC1
  have hC0 : C = 0 := by
    have hnum1 : theta1 ((Real.pi : ℂ) / 6 + Real.pi / 3 + 1) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 6 + Real.pi / 3 + 1 = ((Real.pi / 2 + 1 : ℝ) : ℂ) by push_cast; ring]
      exact theta1_I_ne_zero_of_Ioo (by linarith) (by linarith)
    have hnum2 : theta1 ((Real.pi : ℂ) / 6 - Real.pi / 3) Complex.I ≠ 0 := by
      rw [show (Real.pi : ℂ) / 6 - Real.pi / 3 = -(((Real.pi / 6 : ℝ) : ℂ)) by push_cast; ring,
        theta1_neg, neg_ne_zero]; exact hpi6
    exact (mul_eq_zero.mp hC1.symm).resolve_right
      (div_ne_zero (mul_ne_zero hnum1 hnum2) (mul_ne_zero hG_pi6 hG_pi3))
  have hC2 := hC (Real.pi / 2) (Real.pi / 6) hG_pi2 hG_pi6
  rw [hC0, zero_mul, hF_pi6, zero_div, sub_zero] at hC2
  exact div_ne_zero hF_pi2 hG_pi2 hC2

/-! ### 3. Weierstrass $\wp$ Laurent Expansion, Theorem 4.2, and Eq. (4.9) -/

private lemma weierstrassP_add_pi (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (piPeriodPair τ hτ).weierstrassP (z + Real.pi) = (piPeriodPair τ hτ).weierstrassP z :=
  (piPeriodPair τ hτ).weierstrassP_add_coe z
    ⟨Real.pi, (piPeriodPair_ω₂ τ hτ) ▸ (piPeriodPair τ hτ).ω₂_mem_lattice⟩

private lemma weierstrassP_add_pi_mul_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (piPeriodPair τ hτ).weierstrassP (z + Real.pi * τ) = (piPeriodPair τ hτ).weierstrassP z :=
  (piPeriodPair τ hτ).weierstrassP_add_coe z
    ⟨Real.pi * τ, (piPeriodPair_ω₁ τ hτ) ▸ (piPeriodPair τ hτ).ω₁_mem_lattice⟩

private lemma weierstrassP_quad_remainder {τ : ℂ} (hτ : 0 < τ.im) :
    let L := piPeriodPair τ hτ
    let g₂ : ℂ → ℂ := dslope (dslope (L.weierstrassPExcept 0) 0) 0
    DifferentiableOn ℂ g₂ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
      ∀ z : ℂ, L.weierstrassP z - 1 / z ^ 2 = z ^ 2 * g₂ z := by
  intro L g₂
  let f : ℂ → ℂ := L.weierstrassPExcept 0
  have U_mem : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    L.compl_lattice_sdiff_singleton_mem_nhds 0
  refine ⟨(Complex.differentiableOn_dslope U_mem).mpr
      ((Complex.differentiableOn_dslope U_mem).mpr (L.differentiableOn_weierstrassPExcept 0)),
    fun z ↦ ?_⟩
  have heq_f : L.weierstrassP z - 1 / z ^ 2 = f z := by
    have hdef := L.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, zero_sub] at hdef
    linear_combination -hdef
  have hdslope_mul : ∀ (h : ℂ → ℂ) (w : ℂ), w * dslope h 0 w = h w - h 0 := fun h w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · simp [dslope_of_ne h hw, slope_def_field, mul_div_cancel₀ _ hw]
  have hf0 : f 0 = 0 := L.weierstrassPExcept_zero 0
  have h1 : z * dslope f 0 z = f z := by rw [hdslope_mul f z, hf0, sub_zero]
  have hg10 : dslope f 0 0 = 0 := by
    rw [dslope_same]
    exact (L.deriv_weierstrassPExcept_same 0).trans L.derivWeierstrassPExcept_zero_zero
  have h2 : z * g₂ z = dslope f 0 z := by
    change z * dslope (dslope f 0) 0 z = dslope f 0 z
    rw [hdslope_mul (dslope f 0) z, hg10, sub_zero]
  rw [heq_f]; linear_combination -h1 - z * h2

/-- **Laurent Expansion of $\wp(z \mid \tau)$ at $z = 0$ (Eq. (4.8))**: for $\mathrm{Im}\,\tau > 0$,
$\wp(z \mid \tau) - z^{-2} = O(z^2)$ as $z \to 0$. -/
theorem isBigO_weierstrassP_sub_one_div_sq {τ : ℂ} (hτ : 0 < τ.im) :
    (fun z : ℂ ↦ (piPeriodPair τ hτ).weierstrassP z - 1 / z ^ 2) =O[𝓝 0]
      fun z : ℂ ↦ z ^ 2 := by
  let L := piPeriodPair τ hτ
  let g₂ : ℂ → ℂ := dslope (dslope (L.weierstrassPExcept 0) 0) 0
  obtain ⟨hg₂_diff, hfac⟩ := weierstrassP_quad_remainder hτ
  have hg₂_cont : ContinuousAt g₂ 0 :=
    (hg₂_diff.differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt
  have hmul : (fun z : ℂ ↦ z ^ 2 * g₂ z) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 2 * 1 :=
    (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ 2) (𝓝 0)).mul
      (hg₂_cont.norm.isBoundedUnder_le.isBigO_one ℂ)
  refine (Asymptotics.isBigO_congr ?_ .rfl).mp (by simpa only [mul_one] using hmul)
  exact Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hfac z]

/-- Removable singularity limit $\lim_{u \to 0} \theta_1(u \mid \tau)^2 \wp(u \mid \tau) =
\theta_1'(0 \mid \tau)^2$ (`main.tex`, line 611). -/
theorem tendsto_theta1_sq_mul_weierstrassP_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Filter.Tendsto (fun u : ℂ ↦ theta1 u τ ^ 2 * (piPeriodPair τ hτ).weierstrassP u)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (fun w ↦ theta1 w τ) 0 ^ 2)) := by
  obtain ⟨g₁, hg₁_diff, hθ_fac⟩ := exists_differentiable_theta1_sub_linear hτ
  let L := piPeriodPair τ hτ
  let g₂ : ℂ → ℂ := dslope (dslope (L.weierstrassPExcept 0) 0) 0
  obtain ⟨hg₂_diff, hwp_fac⟩ := weierstrassP_quad_remainder hτ
  set d₀ : ℂ := deriv (fun w ↦ theta1 w τ) 0
  let Φ : ℂ → ℂ := fun u ↦ (d₀ + u ^ 2 * g₁ u) ^ 2 * (1 + u ^ 4 * g₂ u)
  have hΦ_cont : ContinuousAt Φ 0 :=
    ((continuousAt_const.add ((continuous_pow 2).continuousAt.mul
      hg₁_diff.continuous.continuousAt)).pow 2).mul
      (continuousAt_const.add ((continuous_pow 4).continuousAt.mul
        (hg₂_diff.differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt))
  have heq : (fun u : ℂ ↦ theta1 u τ ^ 2 * L.weierstrassP u) =ᶠ[nhdsWithin 0 {0}ᶜ] Φ := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    have hwp : L.weierstrassP u = 1 / u ^ 2 + u ^ 2 * g₂ u := by linear_combination hwp_fac u
    rw [hθ_fac u, hwp]; dsimp only [Φ]; field_simp [hu]
  have hlim := (hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  rwa [show Φ 0 = d₀ ^ 2 by simp [Φ]] at hlim

private lemma entire_theta1_sq_mul_weierstrassP {τ : ℂ} (hτ : 0 < τ.im) :
    let F := toMeromorphicNFOn
      (fun z ↦ theta1 z τ ^ 2 * (piPeriodPair τ hτ).weierstrassP z) Set.univ
    Differentiable ℂ F ∧
      (∀ z : ℂ, z ∉ periodLattice τ →
        F z = theta1 z τ ^ 2 * (piPeriodPair τ hτ).weierstrassP z) ∧
      F 0 = deriv (fun w ↦ theta1 w τ) 0 ^ 2 ∧
      (∀ z : ℂ, F z = F (z + Real.pi)) ∧
      (∀ z : ℂ, F z =
        qParam τ * Complex.exp ((4 * z + 2 * 0) * Complex.I) * F (z + Real.pi * τ)) := by
  intro F
  let L := piPeriodPair τ hτ
  let f₀ : ℂ → ℂ := fun z ↦ theta1 z τ ^ 2 * L.weierstrassP z
  have hf₀_mero : MeromorphicOn f₀ Set.univ := fun w _ ↦
    (((differentiable_theta1 hτ).analyticAt w).pow 2).meromorphicAt.mul
      (L.meromorphic_weierstrassP w)
  have hf₀_ord : ∀ w : ℂ, 0 ≤ meromorphicOrderAt f₀ w := fun w ↦ by
    by_cases hw : w ∈ periodLattice τ
    · have hθ_an : AnalyticAt ℂ (fun z ↦ theta1 z τ ^ 2) w :=
        ((differentiable_theta1 hτ).analyticAt w).pow 2
      have h1 := meromorphicOrderAt_ge_one_of_analyticAt_zero
        ((differentiable_theta1 hτ).analyticAt w) ((theta1_eq_zero_iff w hτ).mpr hw)
      have hθ_ord : ((2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ theta1 z τ ^ 2) w := by
        rw [show (fun z ↦ theta1 z τ ^ 2) = (fun z ↦ theta1 z τ) ^ 2 from rfl,
          meromorphicOrderAt_pow ((differentiable_theta1 hτ).analyticAt w).meromorphicAt]
        rcases eq_or_ne (meromorphicOrderAt (fun z ↦ theta1 z τ) w) ⊤ with htop | hntop
        · simp [htop]
        · lift meromorphicOrderAt (fun z ↦ theta1 z τ) w to ℤ using hntop with k hk
          have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ h1 : (1 : WithTop ℤ) ≤ k)
          change ((2 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) * k : WithTop ℤ)
          rw [← WithTop.coe_mul, WithTop.coe_le_coe]; omega
      have hmul_fn : f₀ = (fun z ↦ theta1 z τ ^ 2) * L.weierstrassP := rfl
      rw [hmul_fn, meromorphicOrderAt_mul hθ_an.meromorphicAt (L.meromorphic_weierstrassP w),
        L.order_weierstrassP w ((mem_piPeriodPair_lattice_iff hτ).mpr hw)]
      rcases eq_or_ne (meromorphicOrderAt (fun z ↦ theta1 z τ ^ 2) w) ⊤ with htop | hntop
      · simp [htop]
      · lift meromorphicOrderAt (fun z ↦ theta1 z τ ^ 2) w to ℤ using hntop with k hk
        have hk2 : (2 : ℤ) ≤ k := WithTop.coe_le_coe.mp (hk ▸ hθ_ord)
        change (0 : WithTop ℤ) ≤ ((k : WithTop ℤ) + ((-2 : ℤ) : WithTop ℤ))
        have hadd : ((k : WithTop ℤ) + ((-2 : ℤ) : WithTop ℤ)) = (((k + -2 : ℤ) : WithTop ℤ)) := rfl
        rw [hadd, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
    · exact ((((differentiable_theta1 hτ).analyticAt w).pow 2).mul
        (L.analyticOnNhd_weierstrassP w
          (mt (mem_piPeriodPair_lattice_iff hτ).mp hw))).meromorphicOrderAt_nonneg
  have hF_diff : Differentiable ℂ F :=
    differentiable_toMeromorphicNFOn_of_order_nonneg hf₀_mero hf₀_ord
  refine ⟨hF_diff, fun z hz ↦ toMeromorphicNFOn_eq_of_analyticAt hf₀_mero
      ((((differentiable_theta1 hτ).analyticAt z).pow 2).mul
        (L.analyticOnNhd_weierstrassP z (mt (mem_piPeriodPair_lattice_iff hτ).mp hz))),
    tendsto_nhds_unique (hF_diff.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      ((tendsto_theta1_sq_mul_weierstrassP_zero hτ).congr'
        (hf₀_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ 0)).symm),
    fun z ↦ ?_, fun z ↦ ?_⟩
  · have hsh : ∀ z₀ : ℂ, f₀ =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun w ↦ (1 : ℂ) * f₀ (w + Real.pi) := by
      intro z₀; filter_upwards with w; dsimp only [f₀, L]
      rw [theta1_add_pi w hτ, weierstrassP_add_pi w hτ]; ring
    simpa [one_mul] using toMeromorphicNFOn_shift_mul hf₀_mero hF_diff continuous_const hsh z
  · let c : ℂ → ℂ := fun w ↦ qParam τ * Complex.exp ((4 * w + 2 * 0) * Complex.I)
    have hc : Continuous c := continuous_const.mul (Complex.continuous_exp.comp
      (((continuous_const.mul continuous_id).add continuous_const).mul continuous_const))
    have hsh : ∀ z₀ : ℂ, f₀ =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun w ↦ c w * f₀ (w + Real.pi * τ) := by
      intro z₀; filter_upwards with w; dsimp only [f₀, c, L]
      rw [weierstrassP_add_pi_mul_tau w hτ]
      conv_lhs => rw [theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w hτ]
      have hq : qPow τ (1 / 2) * qPow τ (1 / 2) = qParam τ := by
        rw [← qPow_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, qPow_one]
      have he : Complex.exp (2 * Complex.I * w) * Complex.exp (2 * Complex.I * w) =
          Complex.exp ((4 * w + 2 * 0) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
      calc (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w) * theta1 (w + Real.pi * τ) τ) ^ 2 *
            (piPeriodPair τ hτ).weierstrassP w
          = (qPow τ (1 / 2) * qPow τ (1 / 2)) *
              (Complex.exp (2 * Complex.I * w) * Complex.exp (2 * Complex.I * w)) *
              (theta1 (w + Real.pi * τ) τ ^ 2 * (piPeriodPair τ hτ).weierstrassP w) := by ring
        _ = _ := by rw [hq, he]
    exact toMeromorphicNFOn_shift_mul hf₀_mero hF_diff hc hsh z

/-- **Theorem 4.2 (Polynomial Form)**: for $\mathrm{Im}\,\tau > 0$ and $x, y, u \notin \Lambda$,
$$\theta_1(x \mid \tau)^2 \wp(x \mid \tau)\,\theta_1(y - u \mid \tau)\,\theta_1(y + u \mid \tau) -
  \theta_1(x - u \mid \tau)\,\theta_1(x + u \mid \tau)\,\theta_1(y \mid \tau)^2 \wp(y \mid \tau)$$
$$= -\theta_1(u \mid \tau)^2 \wp(u \mid \tau)\,
  \theta_1(x + y \mid \tau)\,\theta_1(x - y \mid \tau).$$ -/
theorem weierstrassP_theta1_addition_poly {x y u τ : ℂ} (hτ : 0 < τ.im)
    (hx : x ∉ periodLattice τ) (hy : y ∉ periodLattice τ) (hu : u ∉ periodLattice τ) :
    theta1 x τ ^ 2 * (piPeriodPair τ hτ).weierstrassP x *
        (theta1 (y - u) τ * theta1 (y + u) τ) -
      (theta1 (x - u) τ * theta1 (x + u) τ) *
        (theta1 y τ ^ 2 * (piPeriodPair τ hτ).weierstrassP y) =
      -(theta1 u τ ^ 2 * (piPeriodPair τ hτ).weierstrassP u) *
        theta1 (x + y) τ * theta1 (x - y) τ := by
  let F := toMeromorphicNFOn
    (fun z ↦ theta1 z τ ^ 2 * (piPeriodPair τ hτ).weierstrassP z) Set.univ
  obtain ⟨hF_diff, hF_out, _, hF_pi, hF_tau⟩ := entire_theta1_sq_mul_weierstrassP hτ
  let G : ℂ → ℂ := fun z ↦ theta1 (z - u) τ * theta1 (z + u) τ
  have hG_diff : Differentiable ℂ G := (diff_theta1_sub u hτ).mul (diff_theta1_add u hτ)
  have hG_pi : ∀ z : ℂ, G z = G (z + Real.pi) := fun z ↦ by
    dsimp only [G]
    rw [show z + Real.pi - u = (z - u) + Real.pi by ring,
      show z + Real.pi + u = (z + u) + Real.pi by ring, theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  have hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * 0) * Complex.I) * G (z + Real.pi * τ) := fun z ↦ by
    have h := theta1_two_mul_pair_mul_tau (z := z) (x := u) hτ
    dsimp only [G]; rw [h]; congr 2; ring
  obtain ⟨C, hC⟩ :=
    theta_addition_formula_poly (α := 0) hτ hF_diff hG_diff hF_pi hF_tau hG_pi hG_tau
  have hC_val : C = -F u := by
    obtain ⟨w₀, hw₀⟩ := exists_theta1_add_mul_sub_ne_zero u hτ
    have hprod : ∀ z : ℂ, (C - (-F u)) * (theta1 (z + u) τ * theta1 (z - u) τ) = 0 := fun z ↦ by
      have hz := hC z u
      have hGu : G u = 0 := by simp [G]
      rw [hGu, mul_zero, zero_sub, add_zero] at hz
      change -(theta1 (z - u) τ * theta1 (z + u) τ * F u) =
        C * theta1 (z + u) τ * theta1 (z - u) τ at hz
      linear_combination -hz
    exact sub_eq_zero.mp (eq_zero_of_entire_mul_eq_zero (differentiable_const _)
      ((diff_theta1_add u hτ).mul (diff_theta1_sub u hτ)) hprod hw₀ 0)
  have hxy := hC x y
  rw [hC_val, add_zero] at hxy
  dsimp only [F, G] at hxy
  rw [hF_out x hx, hF_out y hy, hF_out u hu] at hxy
  exact hxy

/-- **Theorem 4.2**: for $\mathrm{Im}\,\tau > 0$ and
$x, y, u \notin \Lambda$ with $\theta_1(x \pm u \mid \tau) \ne 0$ and
$\theta_1(y \pm u \mid \tau) \ne 0$,
$$\frac{\theta_1(x \mid \tau)^2 \wp(x \mid \tau)}
       {\theta_1(x - u \mid \tau)\,\theta_1(x + u \mid \tau)} -
  \frac{\theta_1(y \mid \tau)^2 \wp(y \mid \tau)}
       {\theta_1(y - u \mid \tau)\,\theta_1(y + u \mid \tau)}$$
$$= -\frac{\theta_1(u \mid \tau)^2\,\theta_1(x + y \mid \tau)\,
           \theta_1(x - y \mid \tau)\,\wp(u \mid \tau)}
          {\theta_1(x - u \mid \tau)\,\theta_1(x + u \mid \tau)\,
           \theta_1(y - u \mid \tau)\,\theta_1(y + u \mid \tau)}.$$ -/
theorem weierstrassP_theta1_addition {x y u τ : ℂ} (hτ : 0 < τ.im)
    (hx : x ∉ periodLattice τ) (hy : y ∉ periodLattice τ) (hu : u ∉ periodLattice τ)
    (hxu_sub : theta1 (x - u) τ ≠ 0) (hxu_add : theta1 (x + u) τ ≠ 0)
    (hyu_sub : theta1 (y - u) τ ≠ 0) (hyu_add : theta1 (y + u) τ ≠ 0) :
    theta1 x τ ^ 2 * (piPeriodPair τ hτ).weierstrassP x /
        (theta1 (x - u) τ * theta1 (x + u) τ) -
      theta1 y τ ^ 2 * (piPeriodPair τ hτ).weierstrassP y /
        (theta1 (y - u) τ * theta1 (y + u) τ) =
      -(theta1 u τ ^ 2 * theta1 (x + y) τ * theta1 (x - y) τ *
          (piPeriodPair τ hτ).weierstrassP u /
        (theta1 (x - u) τ * theta1 (x + u) τ * theta1 (y - u) τ * theta1 (y + u) τ)) := by
  rw [div_sub_div _ _ (mul_ne_zero hxu_sub hxu_add) (mul_ne_zero hyu_sub hyu_add),
    weierstrassP_theta1_addition_poly hτ hx hy hu]
  field_simp [hxu_sub, hxu_add, hyu_sub, hyu_add]

/-- **Addition Formula for the Weierstrass $\wp$ Function (Eq. (4.9))**: for
$\mathrm{Im}\,\tau > 0$ and $x, y \notin \Lambda$,
$$\wp(x \mid \tau) - \wp(y \mid \tau) =
  -\theta_1'(0 \mid \tau)^2\,\frac{\theta_1(x + y \mid \tau)\,\theta_1(x - y \mid \tau)}
  {\theta_1(x \mid \tau)^2\,\theta_1(y \mid \tau)^2}.$$ -/
theorem weierstrassP_sub_weierstrassP_eq {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : x ∉ periodLattice τ) (hy : y ∉ periodLattice τ) :
    (piPeriodPair τ hτ).weierstrassP x - (piPeriodPair τ hτ).weierstrassP y =
      -deriv (fun w ↦ theta1 w τ) 0 ^ 2 *
        (theta1 (x + y) τ * theta1 (x - y) τ / (theta1 x τ ^ 2 * theta1 y τ ^ 2)) := by
  obtain ⟨hF_diff, hF_out, hF0, hF_pi, hF_tau⟩ := entire_theta1_sq_mul_weierstrassP hτ
  let G : ℂ → ℂ := fun z ↦ theta1 z τ ^ 2
  have hG_diff : Differentiable ℂ G := (differentiable_theta1 hτ).pow 2
  have hG_pi : ∀ z : ℂ, G z = G (z + Real.pi) := fun z ↦ by
    dsimp only [G]; rw [theta1_add_pi z hτ]; ring
  have hG_tau : ∀ z : ℂ, G z =
      qParam τ * Complex.exp ((4 * z + 2 * 0) * Complex.I) * G (z + Real.pi * τ) := fun z ↦ by
    have h := theta1_two_mul_pair_mul_tau (z := z) (x := 0) hτ
    simp only [sub_zero, add_zero, ← sq] at h
    dsimp only [G]; rw [h]; congr 2; ring
  obtain ⟨C, hC⟩ :=
    theta_addition_formula_poly (α := 0) hτ hF_diff hG_diff hF_pi hF_tau hG_pi hG_tau
  have hx_ne : theta1 x τ ≠ 0 := mt (theta1_eq_zero_iff x hτ).mp hx
  have hy_ne : theta1 y τ ≠ 0 := mt (theta1_eq_zero_iff y hτ).mp hy
  have hC_val : C = -deriv (fun w ↦ theta1 w τ) 0 ^ 2 := by
    have h0 := hC x 0
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, mul_zero, zero_sub, add_zero, add_zero, sub_zero, hF0] at h0
    dsimp only [G] at h0
    apply mul_right_cancel₀ (pow_ne_zero 2 hx_ne)
    linear_combination -h0
  have hxy := hC x y
  rw [hC_val, add_zero, hF_out x hx, hF_out y hy] at hxy
  dsimp only [G] at hxy
  have hden : theta1 x τ ^ 2 * theta1 y τ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx_ne) (pow_ne_zero 2 hy_ne)
  rw [div_eq_mul_inv, ← mul_assoc]
  apply mul_right_cancel₀ hden
  calc ((piPeriodPair τ hτ).weierstrassP x - (piPeriodPair τ hτ).weierstrassP y) *
        (theta1 x τ ^ 2 * theta1 y τ ^ 2)
      = -deriv (fun w ↦ theta1 w τ) 0 ^ 2 * theta1 (x + y) τ * theta1 (x - y) τ := by
        linear_combination hxy
    _ = -deriv (fun w ↦ theta1 w τ) 0 ^ 2 * (theta1 (x + y) τ * theta1 (x - y) τ) *
          (theta1 x τ ^ 2 * theta1 y τ ^ 2)⁻¹ * (theta1 x τ ^ 2 * theta1 y τ ^ 2) := by
        rw [mul_assoc _ _ (theta1 x τ ^ 2 * theta1 y τ ^ 2), inv_mul_cancel₀ hden, mul_one]; ring

/-! ### 4. Five-Variable Theta Addition and Four-Theta Identities (Theorem 4.3, Eq. (4.11)) -/

/-- **Theorem 4.3**: for $\mathrm{Im}\,\tau > 0$ and
all $x, y, u, v, w \in \mathbb{C}$,
$$\theta_1(x + u + w \mid \tau)\,\theta_1(x - u \mid \tau)\,
  \theta_1(y + v + w \mid \tau)\,\theta_1(y - v \mid \tau) -
  \theta_1(y + u + w \mid \tau)\,\theta_1(y - u \mid \tau)\,
  \theta_1(x + v + w \mid \tau)\,\theta_1(x - v \mid \tau)$$
$$= \theta_1(x - y \mid \tau)\,\theta_1(x + y + w \mid \tau)\,
  \theta_1(u + v + w \mid \tau)\,\theta_1(u - v \mid \tau).$$ -/
theorem theta1_five_var_addition (x y u v w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (x + u + w) τ * theta1 (x - u) τ * theta1 (y + v + w) τ * theta1 (y - v) τ -
      theta1 (y + u + w) τ * theta1 (y - u) τ * theta1 (x + v + w) τ * theta1 (x - v) τ =
      theta1 (x - y) τ * theta1 (x + y + w) τ * theta1 (u + v + w) τ * theta1 (u - v) τ := by
  let F : ℂ → ℂ := fun z ↦ theta1 (z + u + w) τ * theta1 (z - u) τ
  let G : ℂ → ℂ := fun z ↦ theta1 (z + v + w) τ * theta1 (z - v) τ
  have hF_diff : Differentiable ℂ F :=
    ((differentiable_theta1 hτ).comp
      ((differentiable_id.add (differentiable_const u)).add (differentiable_const w))).mul
      (diff_theta1_sub u hτ)
  have hG_diff : Differentiable ℂ G :=
    ((differentiable_theta1 hτ).comp
      ((differentiable_id.add (differentiable_const v)).add (differentiable_const w))).mul
      (diff_theta1_sub v hτ)
  have hF_pi : ∀ z : ℂ, F z = F (z + Real.pi) := fun z ↦ by
    dsimp only [F]
    rw [show z + Real.pi + u + w = (z + u + w) + Real.pi by ring,
      show z + Real.pi - u = (z - u) + Real.pi by ring, theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  have hG_pi : ∀ z : ℂ, G z = G (z + Real.pi) := fun z ↦ by
    dsimp only [G]
    rw [show z + Real.pi + v + w = (z + v + w) + Real.pi by ring,
      show z + Real.pi - v = (z - v) + Real.pi by ring, theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  obtain ⟨C, hC⟩ := theta_addition_formula_poly (α := w) hτ hF_diff hG_diff hF_pi
    (fun z ↦ theta1_shifted_pair_mul_tau z u w τ hτ) hG_pi
    (fun z ↦ theta1_shifted_pair_mul_tau z v w τ hτ)
  have hC_val : C = theta1 (u + v + w) τ * theta1 (u - v) τ := by
    obtain ⟨z₀, hz₀⟩ := exists_theta1_add_mul_sub_ne_zero (v + w / 2) hτ
    have hK_nz : G (z₀ - w / 2) ≠ 0 := by
      dsimp only [G]
      rw [show z₀ - w / 2 + v + w = z₀ + (v + w / 2) by ring,
        show z₀ - w / 2 - v = z₀ - (v + w / 2) by ring]
      exact hz₀
    have hprod : ∀ z : ℂ, (C - theta1 (u + v + w) τ * theta1 (u - v) τ) * G z = 0 := fun z ↦ by
      have hz := hC z v
      have hGv : G v = 0 := by simp [G]
      have hFv : F v = -theta1 (u + v + w) τ * theta1 (u - v) τ := by
        dsimp only [F]
        rw [show v + u + w = u + v + w by ring, show v - u = -(u - v) by ring, theta1_neg]; ring
      rw [hGv, mul_zero, zero_sub, hFv] at hz
      linear_combination -hz
    exact sub_eq_zero.mp
      (eq_zero_of_entire_mul_eq_zero (differentiable_const _) hG_diff hprod hK_nz 0)
  have hxy := hC x y
  rw [hC_val] at hxy; dsimp only [F, G] at hxy; linear_combination hxy

/-- **Weierstrass Three-Term Theta Identity (`w = 0` specialization of Theorem 4.3, line 631)**:
for $\mathrm{Im}\,\tau > 0$ and all $x, y, u, v \in \mathbb{C}$,
$$\theta_1(x + u \mid \tau)\,\theta_1(x - u \mid \tau)\,
  \theta_1(y + v \mid \tau)\,\theta_1(y - v \mid \tau) -
  \theta_1(y + u \mid \tau)\,\theta_1(y - u \mid \tau)\,
  \theta_1(x + v \mid \tau)\,\theta_1(x - v \mid \tau)$$
$$= \theta_1(x - y \mid \tau)\,\theta_1(x + y \mid \tau)\,
  \theta_1(u + v \mid \tau)\,\theta_1(u - v \mid \tau).$$ -/
theorem theta1_weierstrass_three_term (x y u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (x + u) τ * theta1 (x - u) τ * theta1 (y + v) τ * theta1 (y - v) τ -
      theta1 (y + u) τ * theta1 (y - u) τ * theta1 (x + v) τ * theta1 (x - v) τ =
      theta1 (x - y) τ * theta1 (x + y) τ * theta1 (u + v) τ * theta1 (u - v) τ := by
  simpa using theta1_five_var_addition x y u v 0 hτ

/-- **Four-Theta Addition Formula (Eq. (4.11), )**: for $\mathrm{Im}\,\tau > 0$
and all $x, y, u, v, w \in \mathbb{C}$,
$$\theta_3(y + u + w \mid \tau)\,\theta_3(y - u \mid \tau)\,
  \theta_4(x + v + w \mid \tau)\,\theta_4(x - v \mid \tau) -
  \theta_3(x + u + w \mid \tau)\,\theta_3(x - u \mid \tau)\,
  \theta_4(y + v + w \mid \tau)\,\theta_4(y - v \mid \tau)$$
$$= \theta_1(x - y \mid \tau)\,\theta_1(x + y + w \mid \tau)\,
  \theta_2(u + v + w \mid \tau)\,\theta_2(u - v \mid \tau).$$ -/
theorem theta3_theta4_addition (x y u v w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (y + u + w) τ * theta3 (y - u) τ * theta4 (x + v + w) τ * theta4 (x - v) τ -
      theta3 (x + u + w) τ * theta3 (x - u) τ * theta4 (y + v + w) τ * theta4 (y - v) τ =
      theta1 (x - y) τ * theta1 (x + y + w) τ * theta2 (u + v + w) τ * theta2 (u - v) τ := by
  let ω₃ : ℂ := (Real.pi + Real.pi * τ) / 2
  let ω₄ : ℂ := Real.pi * τ / 2
  have h := theta1_five_var_addition x y (u + ω₃) (v + ω₄) w hτ
  rw [show x + (u + ω₃) + w = (x + u + w) + ω₃ by ring, show x - (u + ω₃) = (x - u) - ω₃ by ring,
    show y + (v + ω₄) + w = (y + v + w) + ω₄ by ring, show y - (v + ω₄) = (y - v) - ω₄ by ring,
    show y + (u + ω₃) + w = (y + u + w) + ω₃ by ring, show y - (u + ω₃) = (y - u) - ω₃ by ring,
    show x + (v + ω₄) + w = (x + v + w) + ω₄ by ring, show x - (v + ω₄) = (x - v) - ω₄ by ring,
    show (u + ω₃) + (v + ω₄) + w = (u + v + w) + Real.pi * τ + Real.pi / 2 by
      dsimp only [ω₃, ω₄]; ring,
    show (u + ω₃) - (v + ω₄) = (u - v) + Real.pi / 2 by dsimp only [ω₃, ω₄]; ring,
    theta1_add_pi_add_pi_mul_tau_div_two (x + u + w) hτ,
    theta1_sub_pi_add_pi_mul_tau_div_two (x - u) hτ,
    theta1_add_pi_mul_tau_div_two (y + v + w) hτ, theta1_sub_pi_mul_tau_div_two (y - v) hτ,
    theta1_add_pi_add_pi_mul_tau_div_two (y + u + w) hτ,
    theta1_sub_pi_add_pi_mul_tau_div_two (y - u) hτ,
    theta1_add_pi_mul_tau_div_two (x + v + w) hτ, theta1_sub_pi_mul_tau_div_two (x - v) hτ,
    theta1_add_pi_div_two_all ((u + v + w) + Real.pi * τ) τ,
    theta2_add_pi_mul_tau (u + v + w) hτ, theta1_add_pi_div_two_all (u - v) τ] at h
  have hq : qPow τ (-1 / 8) * qPow τ (-1 / 8) * qPow τ (-1 / 8) * qPow τ (-1 / 8) =
      qPow τ (-1 / 2) := by rw [← qPow_add, ← qPow_add, ← qPow_add]; congr 1; norm_num
  have hI2 : Complex.I * (-Complex.I) = 1 := by simp
  have hterm : ∀ a b : ℂ,
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * (a + u + w)) * theta3 (a + u + w) τ) *
        (-qPow τ (-1 / 8) * Complex.exp (Complex.I * (a - u)) * theta3 (a - u) τ) *
        (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * (b + v + w)) *
          theta4 (b + v + w) τ) *
        (-Complex.I * qPow τ (-1 / 8) * Complex.exp (Complex.I * (b - v)) * theta4 (b - v) τ) =
      -(qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * (u + v + w))) *
        (theta3 (a + u + w) τ * theta3 (a - u) τ * theta4 (b + v + w) τ * theta4 (b - v) τ) := by
    intro a b
    have he : Complex.exp (-Complex.I * (a + u + w)) * Complex.exp (Complex.I * (a - u)) *
        Complex.exp (-Complex.I * (b + v + w)) * Complex.exp (Complex.I * (b - v)) =
        Complex.exp (-2 * Complex.I * (u + v + w)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc _ = -(qPow τ (-1 / 8) * qPow τ (-1 / 8) * qPow τ (-1 / 8) * qPow τ (-1 / 8)) *
              (Complex.exp (-Complex.I * (a + u + w)) * Complex.exp (Complex.I * (a - u)) *
                Complex.exp (-Complex.I * (b + v + w)) * Complex.exp (Complex.I * (b - v))) *
              (Complex.I * (-Complex.I)) *
              (theta3 (a + u + w) τ * theta3 (a - u) τ *
                theta4 (b + v + w) τ * theta4 (b - v) τ) := by ring
      _ = _ := by rw [hq, he, hI2]; ring
  rw [hterm x y, hterm y x] at h
  apply mul_left_cancel₀ (mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _))
  linear_combination h

/-- **`w = 0` Specialization of Eq. (4.11) (`main.tex`, line 641)**:
for $\mathrm{Im}\,\tau > 0$ and all $x, y, u, v \in \mathbb{C}$,
$$\theta_3(y + u \mid \tau)\,\theta_3(y - u \mid \tau)\,
  \theta_4(x + v \mid \tau)\,\theta_4(x - v \mid \tau) -
  \theta_3(x + u \mid \tau)\,\theta_3(x - u \mid \tau)\,
  \theta_4(y + v \mid \tau)\,\theta_4(y - v \mid \tau)$$
$$= \theta_1(x - y \mid \tau)\,\theta_1(x + y \mid \tau)\,
  \theta_2(u + v \mid \tau)\,\theta_2(u - v \mid \tau).$$ -/
theorem theta3_theta4_addition_zero (x y u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (y + u) τ * theta3 (y - u) τ * theta4 (x + v) τ * theta4 (x - v) τ -
      theta3 (x + u) τ * theta3 (x - u) τ * theta4 (y + v) τ * theta4 (y - v) τ =
      theta1 (x - y) τ * theta1 (x + y) τ * theta2 (u + v) τ * theta2 (u - v) τ := by
  simpa using theta3_theta4_addition x y u v 0 hτ

end Papers.arxiv_2012_01670
