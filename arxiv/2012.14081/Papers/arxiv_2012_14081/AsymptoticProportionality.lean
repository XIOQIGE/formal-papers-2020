module
/- Source paper attribution (adapted work):
   Adapted from Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and
   Francisco Louzada, "Objective Bayesian analysis for the differential entropy of the Gamma
   distribution", arXiv:2012.14081 (v1), https://arxiv.org/abs/2012.14081. Copyright © 2020 the
   authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5 disclaimer of warranties). This file is an AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the authors or licensor is implied. -/

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Asymptotic Proportionality, Improper Integral Comparison, and Gamma Kernel Asymptotics

This module formalizes the extended-real asymptotic proportionality calculus and the special
function and sample-ratio asymptotics from Section 3 of Eduardo Ramos, Osafu A. Egbon, Pedro L.
Ramos, Francisco A. Rodrigues, and Francisco Louzada, *Objective Bayesian analysis for the
differential entropy of the Gamma distribution* (`arXiv:2012.14081v1`).

Given an extended-real limit point $a \in \overline{\mathbb{R}}$ and strictly positive functions
$g, h : U \to (0, \infty)$ on $U \subseteq \mathbb{R}$, `AsymptoticPropAt U a g h` expresses
that $g(x) / h(x)$ converges to a strictly positive finite limit along the punctured filter of $U$
at $a$. For continuous strictly positive functions on an open extended-real interval $(a, b)$ and
any interior split point $c \in (a, b)$, `integralPropOn_erealIoo_left` and
`integralPropOn_erealIoo_right` establish two-sided positive linear bounds between the
Lebesgue integrals of $g$ and $h$ on $(a, c)$ and $(c, b)$, yielding equivalence of improper
integrability at both endpoints. We then establish the $0^+$ and $+\infty$ asymptotics of the
Gamma-product kernel $\Gamma(n w) / \Gamma(w)^n$, the posterior-mean logarithmic majorant
`gammaMeanMajorant`, and the sample arithmetic-geometric mean logarithmic gap
`gammaSampleLogGap`.

## Main declarations

* `erealIoo`, `erealPuncturedFilter`: open intervals `(a, b) ⊆ ℝ` with endpoints in
  `EReal` and punctured neighborhood filters on `U ⊆ ℝ` at `a : EReal`.
* `AsymptoticPropAt`: asymptotic proportionality $g(x) \propto_{x \to a} h(x)$ of strictly
  positive functions on `U ⊆ ℝ` at `a : EReal`, closed under reflexivity, symmetry, transitivity,
  products, quotients, real powers, square roots, positive scalar multiples, and domain restriction.
* `IntegralPropOn`, `integralPropOn_erealIoo_left`,
  `integralPropOn_erealIoo_right`,
  `integrableOn_Ioo_zero_one_iff_of_asymptoticPropAt`,
  `integrableOn_Ioi_one_iff_of_asymptoticPropAt`: two-sided Lebesgue integral
  proportionality and improper-integrability equivalence on extended-real subintervals.
* `tendsto_mul_Gamma_nhdsGT_zero`, `tendsto_neg_mul_digamma_nhdsGT_zero`,
  `tendsto_mul_log_Gamma_nhdsGT_zero`, `tendsto_digamma_div_log_atTop`,
  `tendsto_log_Gamma_div_mul_log_add_one_atTop`,
  `asymptoticPropAt_gamma_mul_div_pow_zero`, `asymptoticPropAt_gamma_mul_div_pow_top`:
  endpoint limits of $\Gamma$, $\psi$, and $\log \Gamma$, and asymptotic proportionality of
  $\Gamma(n w) / \Gamma(w)^n$ at $0^+$ and $+\infty$.
* `gammaMeanMajorant`,
  `asymptoticPropAt_gammaMeanMajorant_zero`,
  `asymptoticPropAt_gammaMeanMajorant_top`,
  `asymptoticPropAt_gammaMeanMajorant_abs_log_top`,
  `asymptoticPropAt_gammaMeanMajorant_Ioi_one_top`: positivity, continuity, and
  endpoint asymptotics of the posterior-mean majorant $\delta_2(w)$.
* `gammaSampleLogGap`, `gammaSampleLogGap_pos`,
  `prod_rpow_div_sum_rpow_eq`,
  `asymptoticPropAt_prod_rpow_div_sum_rpow_zero`: strict positivity of the sample
  AM-GM logarithmic gap $q$ for positive samples with at least two distinct observations and exact
  exponential-power factorization of $(\prod_i x_i^w) / (\sum_i x_i)^{n w}$.

## Source correspondence

* `main.tex` (`arXiv:2012.14081v1`, Section 3):
  - `\label{def31}`: `AsymptoticPropAt`, `asymptoticPropAt_iff`.
  - `\label{prop32}`: `IntegralPropOn`, `integralPropOn_erealIoo_left`,
    `integralPropOn_erealIoo_right`.
  - `\label{theo33}` (kernel and sample-gap asymptotics):
    `asymptoticPropAt_gamma_mul_div_pow_zero`, `asymptoticPropAt_gamma_mul_div_pow_top`,
    `gammaSampleLogGap`, `gammaSampleLogGap_pos`,
    `prod_rpow_div_sum_rpow_eq`,
    `asymptoticPropAt_prod_rpow_div_sum_rpow_zero`.
  - `\label{theo34}` (majorant $\delta_2$ asymptotics):
    `gammaMeanMajorant`,
    `asymptoticPropAt_gammaMeanMajorant_zero`,
    `tendsto_gammaMeanMajorant_div_mul_log_add_one_atTop`,
    `asymptoticPropAt_gammaMeanMajorant_top`,
    `asymptoticPropAt_gammaMeanMajorant_abs_log_top`,
    `asymptoticPropAt_gammaMeanMajorant_Ioi_one_top`.

## Formalization Notes

None in Definition 3.1 or Proposition 3.2. In the asymptotic comparison of $\delta_2(w)$ with
$w (\log w + 1)$ as $w \to \infty$ (`\label{theo34}`, line 301 of `main.tex`), the text restricts to
$w \ge 1$ where $w (\log w + 1) > 0$; accordingly `asymptoticPropAt_gammaMeanMajorant_top` is stated
on `(exp (-1), ∞)` (the maximal open ray in `(0, ∞)` where `w * (log w + 1) > 0`), alongside
`asymptoticPropAt_gammaMeanMajorant_abs_log_top` on `(0, ∞)` and
`asymptoticPropAt_gammaMeanMajorant_Ioi_one_top` on `(1, ∞)`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2012_14081

open Real MeasureTheory
open Real (rpow_pos_of_pos continuousAt_rpow_const sqrt_pos continuous_sqrt
  differentiableAt_Gamma Gamma_one Gamma_add_one polygamma_zero contDiffAt_polygamma
  digamma_apply_add_one continuousAt_log continuous_mul_log exp_pos log_exp log_le_log
  abs_digamma_sub_log_le tendsto_log_atTop log_nonneg binetMu binetMu_pos
  binetMu_lt_inv_twelve_mul log_Gamma_eq_binetMu Gamma_pos_of_pos rpow_natCast)

/-! ### Extended-real open intervals and punctured neighborhood filters -/

/-- The open real interval `(a, b) = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}` with endpoints
`a, b : EReal`. -/
def erealIoo (a b : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

/-- Definitional unfolding of `erealIoo`. -/
theorem erealIoo_def (a b : EReal) :
    erealIoo a b = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
  rfl

@[simp, grind =]
theorem mem_erealIoo {a b : EReal} {x : ℝ} :
    x ∈ erealIoo a b ↔ a < (x : EReal) ∧ (x : EReal) < b := by
  rfl

@[simp]
theorem erealIoo_coe_coe (a b : ℝ) : erealIoo a b = Set.Ioo a b := by
  ext x
  simp [erealIoo_def]

@[simp]
theorem erealIoo_coe_top (a : ℝ) : erealIoo a ⊤ = Set.Ioi a := by
  ext x
  simp [erealIoo_def, EReal.coe_lt_top]

@[simp]
theorem erealIoo_bot_coe (b : ℝ) : erealIoo ⊥ b = Set.Iio b := by
  ext x
  simp [erealIoo_def, EReal.bot_lt_coe]

@[simp]
theorem erealIoo_bot_top : erealIoo ⊥ ⊤ = Set.univ := by
  ext x
  simp [erealIoo_def, EReal.bot_lt_coe, EReal.coe_lt_top]

/-- Every extended-real open interval `erealIoo a b` is open in `ℝ`. -/
theorem isOpen_erealIoo (a b : EReal) : IsOpen (erealIoo a b) :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

/-- Every extended-real open interval `erealIoo a b` is measurable in `ℝ`. -/
theorem measurableSet_erealIoo (a b : EReal) : MeasurableSet (erealIoo a b) :=
  (isOpen_erealIoo a b).measurableSet

/-- The punctured neighborhood filter on `U ⊆ ℝ` approaching an extended-real point `a : EReal`,
defined by pulling back `𝓝[(↑) '' U \ {a}] a` along `(↑) : ℝ → EReal`. -/
noncomputable def erealPuncturedFilter (U : Set ℝ) (a : EReal) : Filter ℝ :=
  Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[(fun x : ℝ ↦ (x : EReal)) '' U \ {a}] a)

/-- Definitional unfolding of `erealPuncturedFilter`. -/
theorem erealPuncturedFilter_def (U : Set ℝ) (a : EReal) :
    erealPuncturedFilter U a =
      Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[(fun x : ℝ ↦ (x : EReal)) '' U \ {a}] a) := by
  rfl

private theorem mem_erealPuncturedFilter_self (U : Set ℝ) (a : EReal) :
    U ∈ erealPuncturedFilter U a := by
  rw [erealPuncturedFilter_def]
  refine Filter.mem_of_superset (Filter.preimage_mem_comap self_mem_nhdsWithin) ?_
  rintro x ⟨⟨y, hy, hyx⟩, _⟩
  rwa [EReal.coe_injective hyx] at hy

private theorem erealPuncturedFilter_coe_eq (U : Set ℝ) (r : ℝ) :
    erealPuncturedFilter U (r : EReal) = 𝓝[U \ {r}] r := by
  rw [erealPuncturedFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    ← EReal.isEmbedding_coe.isInducing.nhds_eq_comap]
  have hpre : (fun x : ℝ ↦ (x : EReal)) ⁻¹' ((fun x : ℝ ↦ (x : EReal)) '' U \ {(r : EReal)}) =
      U \ {r} := by
    ext x
    simp [EReal.coe_eq_coe_iff]
  rw [hpre, nhdsWithin]

/-- At a finite real left endpoint `r`, the punctured filter on `Set.Ioi r` is `𝓝[>] r`. -/
theorem erealPuncturedFilter_Ioi_coe (r : ℝ) :
    erealPuncturedFilter (Set.Ioi r) (r : EReal) = 𝓝[>] r := by
  rw [erealPuncturedFilter_coe_eq]
  have hdiff : Set.Ioi r \ {r} = Set.Ioi r := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hx ↦ hx.ne'
  rw [hdiff]

/-- At a finite left endpoint `r < b`, the punctured filter on `erealIoo r b` is `𝓝[>] r`. -/
theorem erealPuncturedFilter_erealIoo_left_coe {r : ℝ} {b : EReal} (hrb : (r : EReal) < b) :
    erealPuncturedFilter (erealIoo r b) (r : EReal) = 𝓝[>] r := by
  rw [erealPuncturedFilter_coe_eq]
  have hdiff : erealIoo r b \ {r} = Set.Ioi r ∩ {x : ℝ | (x : EReal) < b} := by
    ext x
    simp only [Set.mem_sdiff, mem_erealIoo, EReal.coe_lt_coe_iff, mem_singleton_iff,
      mem_inter_iff, mem_Ioi, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h1.ne'⟩⟩
  have hnhds : {x : ℝ | (x : EReal) < b} ∈ 𝓝 r :=
    (isOpen_Iio.preimage continuous_coe_real_ereal).mem_nhds hrb
  rw [hdiff, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hnhds)]

/-- At a finite right endpoint `a < s`, the punctured filter on `erealIoo a s` is `𝓝[<] s`. -/
theorem erealPuncturedFilter_erealIoo_right_coe {a : EReal} {s : ℝ} (has : a < (s : EReal)) :
    erealPuncturedFilter (erealIoo a s) (s : EReal) = 𝓝[<] s := by
  rw [erealPuncturedFilter_coe_eq]
  have hdiff : erealIoo a s \ {s} = Set.Iio s ∩ {x : ℝ | a < (x : EReal)} := by
    ext x
    simp only [Set.mem_sdiff, mem_erealIoo, EReal.coe_lt_coe_iff, mem_singleton_iff,
      mem_inter_iff, mem_Iio, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h1, h2⟩, h2.ne⟩⟩
  have hnhds : {x : ℝ | a < (x : EReal)} ∈ 𝓝 s :=
    (isOpen_Ioi.preimage continuous_coe_real_ereal).mem_nhds has
  rw [hdiff, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hnhds)]

/-- At `⊤`, the punctured filter on `erealIoo a ⊤` (`a < ⊤`) is `Filter.atTop`. -/
theorem erealPuncturedFilter_erealIoo_top {a : EReal} (ha : a < ⊤) :
    erealPuncturedFilter (erealIoo a ⊤) ⊤ = Filter.atTop := by
  rw [erealPuncturedFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal]
  have hcomap_top : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊤ : EReal)) = Filter.atTop := by
    have h1 : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[≠] (⊤ : EReal)) = Filter.atTop := by
      rw [EReal.nhdsWithin_top]
      exact Filter.comap_map EReal.coe_injective
    have h2 : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[≠] (⊤ : EReal)) =
        Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊤ : EReal)) := by
      rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal]
      have huniv : (fun x : ℝ ↦ (x : EReal)) ⁻¹' {(⊤ : EReal)}ᶜ = Set.univ := by
        ext x
        simp [EReal.coe_ne_top]
      rw [huniv, Filter.principal_univ, inf_top_eq]
    exact h2.symm.trans h1
  have hpre : (fun x : ℝ ↦ (x : EReal)) ⁻¹'
      ((fun x : ℝ ↦ (x : EReal)) '' erealIoo a ⊤ \ {⊤}) = erealIoo a ⊤ := by
    ext x
    simp [EReal.coe_eq_coe_iff, EReal.coe_ne_top]
  have hmem : erealIoo a ⊤ ∈ (Filter.atTop : Filter ℝ) := by
    induction a using EReal.rec with
    | bot => simp
    | coe r =>
      rw [erealIoo_coe_top]
      exact eventually_gt_atTop r
    | top => exact absurd ha (lt_irrefl ⊤)
  rw [hcomap_top, hpre, inf_of_le_left (le_principal_iff.mpr hmem)]

/-- At `⊥`, the punctured filter on `erealIoo ⊥ b` (`⊥ < b`) is `Filter.atBot`. -/
theorem erealPuncturedFilter_erealIoo_bot {b : EReal} (hb : ⊥ < b) :
    erealPuncturedFilter (erealIoo ⊥ b) ⊥ = Filter.atBot := by
  rw [erealPuncturedFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal]
  have hcomap_bot : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊥ : EReal)) = Filter.atBot := by
    have h1 : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[≠] (⊥ : EReal)) = Filter.atBot := by
      rw [EReal.nhdsWithin_bot]
      exact Filter.comap_map EReal.coe_injective
    have h2 : Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝[≠] (⊥ : EReal)) =
        Filter.comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊥ : EReal)) := by
      rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal]
      have huniv : (fun x : ℝ ↦ (x : EReal)) ⁻¹' {(⊥ : EReal)}ᶜ = Set.univ := by
        ext x
        simp [EReal.coe_ne_bot]
      rw [huniv, Filter.principal_univ, inf_top_eq]
    exact h2.symm.trans h1
  have hpre : (fun x : ℝ ↦ (x : EReal)) ⁻¹'
      ((fun x : ℝ ↦ (x : EReal)) '' erealIoo ⊥ b \ {⊥}) = erealIoo ⊥ b := by
    ext x
    simp [EReal.coe_eq_coe_iff, EReal.coe_ne_bot]
  have hmem : erealIoo ⊥ b ∈ (Filter.atBot : Filter ℝ) := by
    induction b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl ⊥)
    | coe s =>
      rw [erealIoo_bot_coe]
      exact eventually_lt_atBot s
    | top => simp
  rw [hcomap_bot, hpre, inf_of_le_left (le_principal_iff.mpr hmem)]

@[simp]
theorem erealPuncturedFilter_Ioi_zero :
    erealPuncturedFilter (Set.Ioi 0) 0 = 𝓝[>] 0 := by
  simpa [EReal.coe_zero] using erealPuncturedFilter_Ioi_coe 0

@[simp]
theorem erealPuncturedFilter_Ioi_top (r : ℝ) :
    erealPuncturedFilter (Set.Ioi r) ⊤ = Filter.atTop := by
  rw [← erealIoo_coe_top r]
  exact erealPuncturedFilter_erealIoo_top (EReal.coe_lt_top r)

/-! ### Asymptotic proportionality at an extended-real point -/

/-- Asymptotic proportionality $g(x) \propto_{x \to a} h(x)$ of functions `g, h : ℝ → ℝ` on
`U ⊆ ℝ` approaching `a : EReal`: both `g` and `h` are strictly positive on `U` and `g x / h x`
tends to a strictly positive real constant along `erealPuncturedFilter U a`. -/
def AsymptoticPropAt (U : Set ℝ) (a : EReal) (g h : ℝ → ℝ) : Prop :=
  (∀ x ∈ U, 0 < g x) ∧ (∀ x ∈ U, 0 < h x) ∧
    ∃ c > (0 : ℝ), Filter.Tendsto (fun x ↦ g x / h x) (erealPuncturedFilter U a) (𝓝 c)

/-- Definitional unfolding of `AsymptoticPropAt`. -/
theorem asymptoticPropAt_def (U : Set ℝ) (a : EReal) (g h : ℝ → ℝ) :
    AsymptoticPropAt U a g h =
      ((∀ x ∈ U, 0 < g x) ∧ (∀ x ∈ U, 0 < h x) ∧
        ∃ c > (0 : ℝ), Filter.Tendsto (fun x ↦ g x / h x) (erealPuncturedFilter U a) (𝓝 c)) := by
  rfl

@[simp, grind =]
theorem asymptoticPropAt_iff {U : Set ℝ} {a : EReal} {g h : ℝ → ℝ} :
    AsymptoticPropAt U a g h ↔
      (∀ x ∈ U, 0 < g x) ∧ (∀ x ∈ U, 0 < h x) ∧
        ∃ c > (0 : ℝ), Filter.Tendsto (fun x ↦ g x / h x) (erealPuncturedFilter U a) (𝓝 c) := by
  rfl

/-- Any function strictly positive on `U` is asymptotically proportional to itself at `a`. -/
theorem AsymptoticPropAt.refl {U : Set ℝ} {a : EReal} {g : ℝ → ℝ} (hg : ∀ x ∈ U, 0 < g x) :
    AsymptoticPropAt U a g g := by
  refine ⟨hg, hg, 1, zero_lt_one, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_erealPuncturedFilter_self U a] with x hx
  exact (div_self (hg x hx).ne').symm

/-- Symmetry of asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.symm {U : Set ℝ} {a : EReal} {g h : ℝ → ℝ}
    (hasymp : AsymptoticPropAt U a g h) :
    AsymptoticPropAt U a h g := by
  rcases hasymp with ⟨hg, hh, c, hc, hlim⟩
  exact ⟨hh, hg, c⁻¹, inv_pos.mpr hc, (hlim.inv₀ hc.ne').congr fun x ↦ inv_div (g x) (h x)⟩

/-- Transitivity of asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.trans {U : Set ℝ} {a : EReal} {f g h : ℝ → ℝ}
    (hfg : AsymptoticPropAt U a f g) (hgh : AsymptoticPropAt U a g h) :
    AsymptoticPropAt U a f h := by
  rcases hfg with ⟨hf, hg, c₁, hc₁, hlim₁⟩
  rcases hgh with ⟨_, hh, c₂, hc₂, hlim₂⟩
  refine ⟨hf, hh, c₁ * c₂, mul_pos hc₁ hc₂, (hlim₁.mul hlim₂).congr' ?_⟩
  filter_upwards [mem_erealPuncturedFilter_self U a] with x hx
  exact div_mul_div_cancel₀ (hg x hx).ne'

/-- Pointwise multiplication preserves asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.mul {U : Set ℝ} {a : EReal} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    (hasymp₁ : AsymptoticPropAt U a g₁ h₁) (hasymp₂ : AsymptoticPropAt U a g₂ h₂) :
    AsymptoticPropAt U a (fun x ↦ g₁ x * g₂ x) (fun x ↦ h₁ x * h₂ x) := by
  rcases hasymp₁ with ⟨hg₁, hh₁, c₁, hc₁, hlim₁⟩
  rcases hasymp₂ with ⟨hg₂, hh₂, c₂, hc₂, hlim₂⟩
  refine ⟨fun x hx ↦ mul_pos (hg₁ x hx) (hg₂ x hx), fun x hx ↦ mul_pos (hh₁ x hx) (hh₂ x hx),
    c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  exact (hlim₁.mul hlim₂).congr fun x ↦ (mul_div_mul_comm (g₁ x) (g₂ x) (h₁ x) (h₂ x)).symm

/-- Pointwise division preserves asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.div {U : Set ℝ} {a : EReal} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    (hasymp₁ : AsymptoticPropAt U a g₁ h₁) (hasymp₂ : AsymptoticPropAt U a g₂ h₂) :
    AsymptoticPropAt U a (fun x ↦ g₁ x / g₂ x) (fun x ↦ h₁ x / h₂ x) := by
  rcases hasymp₁ with ⟨hg₁, hh₁, c₁, hc₁, hlim₁⟩
  rcases hasymp₂ with ⟨hg₂, hh₂, c₂, hc₂, hlim₂⟩
  refine ⟨fun x hx ↦ div_pos (hg₁ x hx) (hg₂ x hx), fun x hx ↦ div_pos (hh₁ x hx) (hh₂ x hx),
    c₁ / c₂, div_pos hc₁ hc₂, ?_⟩
  exact (hlim₁.div hlim₂ hc₂.ne').congr fun x ↦ by
    simp only [Pi.div_apply, div_div_div_comm]

/-- Raising to any real power `p : ℝ` preserves asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.rpow {U : Set ℝ} {a : EReal} {g h : ℝ → ℝ}
    (hasymp : AsymptoticPropAt U a g h) (p : ℝ) :
    AsymptoticPropAt U a (fun x ↦ g x ^ p) (fun x ↦ h x ^ p) := by
  rcases hasymp with ⟨hg, hh, c, hc, hlim⟩
  refine ⟨fun x hx ↦ rpow_pos_of_pos (hg x hx) p, fun x hx ↦ rpow_pos_of_pos (hh x hx) p,
    c ^ p, rpow_pos_of_pos hc p, ?_⟩
  have hcont := (continuousAt_rpow_const c p (Or.inl hc.ne')).tendsto.comp hlim
  refine hcont.congr' ?_
  filter_upwards [mem_erealPuncturedFilter_self U a] with x hx
  exact div_rpow (hg x hx).le (hh x hx).le p

/-- Pointwise square root preserves asymptotic proportionality on `U` at `a`. -/
theorem AsymptoticPropAt.sqrt {U : Set ℝ} {a : EReal} {g h : ℝ → ℝ}
    (hasymp : AsymptoticPropAt U a g h) :
    AsymptoticPropAt U a (fun x ↦ Real.sqrt (g x)) (fun x ↦ Real.sqrt (h x)) := by
  rcases hasymp with ⟨hg, hh, c, hc, hlim⟩
  refine ⟨fun x hx ↦ sqrt_pos.mpr (hg x hx), fun x hx ↦ sqrt_pos.mpr (hh x hx),
    Real.sqrt c, sqrt_pos.mpr hc, ?_⟩
  refine (continuous_sqrt.continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [mem_erealPuncturedFilter_self U a] with x hx
  exact sqrt_div (hg x hx).le (h x)

/-- Multiplying by a positive constant `k > 0` preserves asymptotic proportionality on `U` at `a`.
-/
theorem AsymptoticPropAt.const_mul {U : Set ℝ} {a : EReal} {g h : ℝ → ℝ} {k : ℝ}
    (hasymp : AsymptoticPropAt U a g h) (hk : 0 < k) :
    AsymptoticPropAt U a (fun x ↦ k * g x) h := by
  rcases hasymp with ⟨hg, hh, c, hc, hlim⟩
  refine ⟨fun x hx ↦ mul_pos hk (hg x hx), hh, k * c, mul_pos hk hc, ?_⟩
  exact (hlim.const_mul k).congr fun x ↦ (mul_div_assoc k (g x) (h x)).symm

/-- Restricting to a subset `V ⊆ U` preserves asymptotic proportionality at `a`. -/
theorem AsymptoticPropAt.mono_set {U V : Set ℝ} {a : EReal} {g h : ℝ → ℝ}
    (hasymp : AsymptoticPropAt U a g h) (hVU : V ⊆ U) :
    AsymptoticPropAt V a g h := by
  rcases hasymp with ⟨hg, hh, c, hc, hlim⟩
  refine ⟨fun x hx ↦ hg x (hVU hx), fun x hx ↦ hh x (hVU hx), c, hc, hlim.mono_left ?_⟩
  exact Filter.comap_mono (nhdsWithin_mono _ (Set.sdiff_subset_sdiff_left (Set.image_mono hVU)))

/-- Constructor for `AsymptoticPropAt (Set.Ioi 0) 0 g h` from a positive limit along `𝓝[>] 0`.
-/
theorem asymptoticPropAt_Ioi_zero_of_tendsto {g h : ℝ → ℝ} {c : ℝ}
    (hg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g x) (hh : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) (hc : 0 < c)
    (hlim : Filter.Tendsto (fun x ↦ g x / h x) (𝓝[>] 0) (𝓝 c)) :
    AsymptoticPropAt (Set.Ioi 0) 0 g h := by
  refine ⟨hg, hh, c, hc, ?_⟩
  rwa [erealPuncturedFilter_Ioi_zero]

/-- Constructor for `AsymptoticPropAt (Set.Ioi r) ⊤ g h` from a positive limit along
`Filter.atTop`. -/
theorem asymptoticPropAt_Ioi_top_of_tendsto {r : ℝ} {g h : ℝ → ℝ} {c : ℝ}
    (hg : ∀ x ∈ Set.Ioi r, 0 < g x) (hh : ∀ x ∈ Set.Ioi r, 0 < h x) (hc : 0 < c)
    (hlim : Filter.Tendsto (fun x ↦ g x / h x) Filter.atTop (𝓝 c)) :
    AsymptoticPropAt (Set.Ioi r) ⊤ g h := by
  refine ⟨hg, hh, c, hc, ?_⟩
  rwa [erealPuncturedFilter_Ioi_top]


/-! ### Improper integral proportionality and comparison on extended-real intervals -/

/-- Two-sided Lebesgue integral proportionality of strictly positive functions `g, h : ℝ → ℝ` on
`s ⊆ ℝ`: there exist constants `c₁, c₂ > 0` bounding `∫⁻ t in s, ENNReal.ofReal (g t)` below and
above by multiples of `∫⁻ t in s, ENNReal.ofReal (h t)`. -/
def IntegralPropOn (s : Set ℝ) (g h : ℝ → ℝ) : Prop :=
  (∀ x ∈ s, 0 < g x) ∧ (∀ x ∈ s, 0 < h x) ∧
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (ENNReal.ofReal c₁ * ∫⁻ t in s, ENNReal.ofReal (h t) ≤
        ∫⁻ t in s, ENNReal.ofReal (g t)) ∧
      (∫⁻ t in s, ENNReal.ofReal (g t) ≤
        ENNReal.ofReal c₂ * ∫⁻ t in s, ENNReal.ofReal (h t))

/-- Definitional unfolding of `IntegralPropOn`. -/
theorem integralPropOn_def (s : Set ℝ) (g h : ℝ → ℝ) :
    IntegralPropOn s g h =
      ((∀ x ∈ s, 0 < g x) ∧ (∀ x ∈ s, 0 < h x) ∧
        ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
          (ENNReal.ofReal c₁ * ∫⁻ t in s, ENNReal.ofReal (h t) ≤
            ∫⁻ t in s, ENNReal.ofReal (g t)) ∧
          (∫⁻ t in s, ENNReal.ofReal (g t) ≤
            ENNReal.ofReal c₂ * ∫⁻ t in s, ENNReal.ofReal (h t))) := by
  rfl

@[simp, grind =]
theorem integralPropOn_iff {s : Set ℝ} {g h : ℝ → ℝ} :
    IntegralPropOn s g h ↔
      (∀ x ∈ s, 0 < g x) ∧ (∀ x ∈ s, 0 < h x) ∧
        ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
          (ENNReal.ofReal c₁ * ∫⁻ t in s, ENNReal.ofReal (h t) ≤
            ∫⁻ t in s, ENNReal.ofReal (g t)) ∧
          (∫⁻ t in s, ENNReal.ofReal (g t) ≤
            ENNReal.ofReal c₂ * ∫⁻ t in s, ENNReal.ofReal (h t)) := by
  rfl

/-- Symmetry of `IntegralPropOn`. -/
theorem IntegralPropOn.symm {s : Set ℝ} {g h : ℝ → ℝ} (hprop : IntegralPropOn s g h) :
    IntegralPropOn s h g := by
  rcases hprop with ⟨hg, hh, c₁, hc₁, c₂, hc₂, hle₁, hle₂⟩
  refine ⟨hh, hg, c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, ?_, ?_⟩
  · have hmul : ENNReal.ofReal c₂⁻¹ * ENNReal.ofReal c₂ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₂.le), inv_mul_cancel₀ hc₂.ne', ENNReal.ofReal_one]
    calc
      ENNReal.ofReal c₂⁻¹ * ∫⁻ t in s, ENNReal.ofReal (g t)
        ≤ ENNReal.ofReal c₂⁻¹ * (ENNReal.ofReal c₂ * ∫⁻ t in s, ENNReal.ofReal (h t)) := by
          gcongr
      _ = (ENNReal.ofReal c₂⁻¹ * ENNReal.ofReal c₂) * ∫⁻ t in s, ENNReal.ofReal (h t) :=
          (mul_assoc _ _ _).symm
      _ = ∫⁻ t in s, ENNReal.ofReal (h t) := by rw [hmul, one_mul]
  · have hmul : ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal c₁ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le), inv_mul_cancel₀ hc₁.ne', ENNReal.ofReal_one]
    calc
      ∫⁻ t in s, ENNReal.ofReal (h t)
        = (ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal c₁) * ∫⁻ t in s, ENNReal.ofReal (h t) := by
          rw [hmul, one_mul]
      _ = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * ∫⁻ t in s, ENNReal.ofReal (h t)) :=
          mul_assoc _ _ _
      _ ≤ ENNReal.ofReal c₁⁻¹ * ∫⁻ t in s, ENNReal.ofReal (g t) := by
          gcongr

/-- Transitivity of `IntegralPropOn`. -/
theorem IntegralPropOn.trans {s : Set ℝ} {f g h : ℝ → ℝ}
    (hfg : IntegralPropOn s f g) (hgh : IntegralPropOn s g h) :
    IntegralPropOn s f h := by
  rcases hfg with ⟨hf, _, a₁, ha₁, a₂, ha₂, hfg₁, hfg₂⟩
  rcases hgh with ⟨_, hh, b₁, hb₁, b₂, hb₂, hgh₁, hgh₂⟩
  refine ⟨hf, hh, a₁ * b₁, mul_pos ha₁ hb₁, a₂ * b₂, mul_pos ha₂ hb₂, ?_, ?_⟩
  · rw [ENNReal.ofReal_mul ha₁.le, mul_assoc]
    exact (by gcongr : ENNReal.ofReal a₁ * (ENNReal.ofReal b₁ * _) ≤ _).trans hfg₁
  · rw [ENNReal.ofReal_mul ha₂.le, mul_assoc]
    exact hfg₂.trans (by gcongr)

private theorem setLIntegral_enorm_eq_of_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, 0 < f x) :
    (∫⁻ t in s, ‖f t‖ₑ) = ∫⁻ t in s, ENNReal.ofReal (f t) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hf t ht)]

/-- On a measurable set `s ⊆ ℝ`, `IntegralPropOn s g h` implies equivalence of
`IntegrableOn g s` and `IntegrableOn h s` for a.e. strongly measurable `g` and `h`. -/
theorem IntegralPropOn.integrableOn_iff {s : Set ℝ} {g h : ℝ → ℝ}
    (hprop : IntegralPropOn s g h) (hs : MeasurableSet s)
    (hg : AEStronglyMeasurable g (volume.restrict s))
    (hh : AEStronglyMeasurable h (volume.restrict s)) :
    IntegrableOn g s ↔ IntegrableOn h s := by
  rcases hprop with ⟨hg_pos, hh_pos, c₁, hc₁, c₂, _, hle₁, hle₂⟩
  have hIg := setLIntegral_enorm_eq_of_pos hs hg_pos
  have hIh := setLIntegral_enorm_eq_of_pos hs hh_pos
  refine ⟨fun hg_int ↦ ⟨hh, ?_⟩, fun hh_int ↦ ⟨hg, ?_⟩⟩
  · rw [HasFiniteIntegral, hIh]
    have hfin : (∫⁻ t in s, ENNReal.ofReal (g t)) < ⊤ := by
      simpa only [HasFiniteIntegral, hIg] using hg_int.2
    have hmul_lt : ENNReal.ofReal c₁ * (∫⁻ t in s, ENNReal.ofReal (h t)) < ⊤ :=
      hle₁.trans_lt hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  · rw [HasFiniteIntegral, hIg]
    have hfin : (∫⁻ t in s, ENNReal.ofReal (h t)) < ⊤ := by
      simpa only [HasFiniteIntegral, hIh] using hh_int.2
    exact hle₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Under `IntegralPropOn s g h`, if `s` is a nonempty open subset of `ℝ` and `g` is
integrable on `s`, then `0 < ∫ t in s, g t`. -/
theorem IntegralPropOn.setIntegral_pos {s : Set ℝ} {g h : ℝ → ℝ}
    (hprop : IntegralPropOn s g h) (hs_open : IsOpen s) (hs_ne : s.Nonempty)
    (hg_int : IntegrableOn g s) :
    0 < ∫ t in s, g t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support g ∩ s = s :=
      Set.inter_eq_right.mpr fun t ht ↦ (hprop.1 t ht).ne'
    rw [hsupp]
    exact hs_open.measure_pos volume hs_ne
  · filter_upwards [ae_restrict_mem hs_open.measurableSet] with t ht
    exact (hprop.1 t ht).le
  · exact hg_int

private theorem exists_pos_bounds_on_Icc {u v : ℝ} (huv : u ≤ v) {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Icc u v)) (hq_pos : ∀ x ∈ Set.Icc u v, 0 < q x) :
    ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ Set.Icc u v, m ≤ q x ∧ q x ≤ M := by
  have hne : (Set.Icc u v).Nonempty := Set.nonempty_Icc.mpr huv
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hq_cont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hq_cont
  exact ⟨q xmin, hq_pos xmin hxmin_mem, q xmax, hq_pos xmax hxmax_mem,
    fun x hx ↦ ⟨hxmin hx, hxmax hx⟩⟩

private theorem integralPropOn_of_ratio_bounds {s : Set ℝ} {g h : ℝ → ℝ}
    (hs : MeasurableSet s) (hg_pos : ∀ x ∈ s, 0 < g x) (hh_pos : ∀ x ∈ s, 0 < h x)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ x ∈ s, c₁ ≤ g x / h x ∧ g x / h x ≤ c₂) :
    IntegralPropOn s g h := by
  refine ⟨hg_pos, hh_pos, c₁, hc₁, c₂, hc₂, ?_, ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul hc₁.le]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (hh_pos t ht)).mp (hbounds t ht).1)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul hc₂.le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hh_pos t ht)).mp (hbounds t ht).2)

/-- Left-endpoint improper integral comparison: if `g, h` are continuous and strictly positive on
`erealIoo a b` with `g x / h x` converging to a positive limit as `x → a`, then for every
`c ∈ erealIoo a b`, their integrals on `erealIoo a c` are proportional. -/
theorem integralPropOn_erealIoo_left {a b : EReal} {c : ℝ} {g h : ℝ → ℝ}
    (hc : c ∈ erealIoo a b)
    (hg_cont : ContinuousOn g (erealIoo a b))
    (hh_cont : ContinuousOn h (erealIoo a b))
    (hasymp : AsymptoticPropAt (erealIoo a b) a g h) :
    IntegralPropOn (erealIoo a c) g h := by
  rcases hc with ⟨hac, hcb⟩
  rcases hasymp with ⟨hg_pos, hh_pos, L, hL, hlim⟩
  have hsub : erealIoo a c ⊆ erealIoo a b := fun x hx ↦ ⟨hx.1, hx.2.trans hcb⟩
  let q : ℝ → ℝ := fun x ↦ g x / h x
  have hq_cont : ContinuousOn q (erealIoo a b) :=
    hg_cont.div hh_cont fun x hx ↦ (hh_pos x hx).ne'
  have hq_pos : ∀ x ∈ erealIoo a b, 0 < q x :=
    fun x hx ↦ div_pos (hg_pos x hx) (hh_pos x hx)
  have hIoo_nhds : Set.Ioo (L / 2) (3 * L / 2) ∈ 𝓝 L :=
    Ioo_mem_nhds (by linarith) (by linarith)
  induction a using EReal.rec with
  | bot =>
    rw [erealPuncturedFilter_erealIoo_bot (hac.trans hcb)] at hlim
    obtain ⟨d₀, hd₀⟩ := Filter.mem_atBot_sets.mp (hlim hIoo_nhds)
    let d := min d₀ c
    have hdc : d ≤ c := min_le_right d₀ c
    have hIcc_sub : Set.Icc d c ⊆ erealIoo ⊥ b := fun x hx ↦
      ⟨EReal.bot_lt_coe x, (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hcb⟩
    obtain ⟨m, hm, M, _, hIcc⟩ := exists_pos_bounds_on_Icc hdc (hq_cont.mono hIcc_sub)
      (fun x hx ↦ hq_pos x (hIcc_sub hx))
    refine integralPropOn_of_ratio_bounds (measurableSet_erealIoo ⊥ c)
      (fun x hx ↦ hg_pos x (hsub hx)) (fun x hx ↦ hh_pos x (hsub hx))
      (min (L / 2) m) (max (3 * L / 2) M)
      (lt_min (half_pos hL) hm) (lt_max_of_lt_left (by positivity : 0 < 3 * L / 2)) ?_
    intro x hx
    have hxc : x < c := by simpa using hx
    by_cases hxd : x ≤ d
    · obtain ⟨h1, h2⟩ := hd₀ x (hxd.trans (min_le_left d₀ c))
      exact ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hIcc x ⟨le_of_not_ge hxd, hxc.le⟩
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
  | coe r =>
    have hrc : r < c := EReal.coe_lt_coe_iff.mp hac
    rw [erealPuncturedFilter_erealIoo_left_coe (hac.trans hcb)] at hlim
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim hIoo_nhds)
    let d := min (r + ε / 2) c
    have hrd : r < d := lt_min (by linarith) hrc
    have hdc : d ≤ c := min_le_right _ _
    have hIcc_sub : Set.Icc d c ⊆ erealIoo r b := fun x hx ↦
      ⟨EReal.coe_lt_coe_iff.mpr (hrd.trans_le hx.1),
        (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hcb⟩
    obtain ⟨m, hm, M, _, hIcc⟩ := exists_pos_bounds_on_Icc hdc (hq_cont.mono hIcc_sub)
      (fun x hx ↦ hq_pos x (hIcc_sub hx))
    refine integralPropOn_of_ratio_bounds (measurableSet_erealIoo r c)
      (fun x hx ↦ hg_pos x (hsub hx)) (fun x hx ↦ hh_pos x (hsub hx))
      (min (L / 2) m) (max (3 * L / 2) M)
      (lt_min (half_pos hL) hm) (lt_max_of_lt_left (by positivity : 0 < 3 * L / 2)) ?_
    intro x hx
    obtain ⟨hrx, hxc⟩ : r < x ∧ x < c := by simpa using hx
    by_cases hxd : x < d
    · have hmem_ball : x ∈ Metric.ball r ε ∩ Set.Ioi r := by
        refine ⟨Metric.mem_ball.mpr ?_, hrx⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrx)]
        linarith [hxd.trans_le (min_le_left (r + ε / 2) c)]
      obtain ⟨h1, h2⟩ := hball hmem_ball
      exact ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hIcc x ⟨le_of_not_gt hxd, hxc.le⟩
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
  | top => exact absurd hac not_top_lt

/-- Right-endpoint improper integral comparison: if `g, h` are continuous and strictly positive on
`erealIoo a b` with `g x / h x` converging to a positive limit as `x → b`, then for every
`c ∈ erealIoo a b`, their integrals on `erealIoo c b` are proportional. -/
theorem integralPropOn_erealIoo_right {a b : EReal} {c : ℝ} {g h : ℝ → ℝ}
    (hc : c ∈ erealIoo a b)
    (hg_cont : ContinuousOn g (erealIoo a b))
    (hh_cont : ContinuousOn h (erealIoo a b))
    (hasymp : AsymptoticPropAt (erealIoo a b) b g h) :
    IntegralPropOn (erealIoo c b) g h := by
  rcases hc with ⟨hac, hcb⟩
  rcases hasymp with ⟨hg_pos, hh_pos, L, hL, hlim⟩
  have hsub : erealIoo c b ⊆ erealIoo a b := fun x hx ↦ ⟨hac.trans hx.1, hx.2⟩
  let q : ℝ → ℝ := fun x ↦ g x / h x
  have hq_cont : ContinuousOn q (erealIoo a b) :=
    hg_cont.div hh_cont fun x hx ↦ (hh_pos x hx).ne'
  have hq_pos : ∀ x ∈ erealIoo a b, 0 < q x :=
    fun x hx ↦ div_pos (hg_pos x hx) (hh_pos x hx)
  have hIoo_nhds : Set.Ioo (L / 2) (3 * L / 2) ∈ 𝓝 L :=
    Ioo_mem_nhds (by linarith) (by linarith)
  induction b using EReal.rec with
  | bot => exact absurd hcb not_lt_bot
  | coe s =>
    have hcs : c < s := EReal.coe_lt_coe_iff.mp hcb
    rw [erealPuncturedFilter_erealIoo_right_coe (hac.trans hcb)] at hlim
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim hIoo_nhds)
    let d := max c (s - ε / 2)
    have hcd : c ≤ d := le_max_left _ _
    have hds : d < s := max_lt hcs (by linarith)
    have hIcc_sub : Set.Icc c d ⊆ erealIoo a s := fun x hx ↦
      ⟨hac.trans_le (EReal.coe_le_coe_iff.mpr hx.1),
        EReal.coe_lt_coe_iff.mpr (hx.2.trans_lt hds)⟩
    obtain ⟨m, hm, M, _, hIcc⟩ := exists_pos_bounds_on_Icc hcd (hq_cont.mono hIcc_sub)
      (fun x hx ↦ hq_pos x (hIcc_sub hx))
    refine integralPropOn_of_ratio_bounds (measurableSet_erealIoo c s)
      (fun x hx ↦ hg_pos x (hsub hx)) (fun x hx ↦ hh_pos x (hsub hx))
      (min (L / 2) m) (max (3 * L / 2) M)
      (lt_min (half_pos hL) hm) (lt_max_of_lt_left (by positivity : 0 < 3 * L / 2)) ?_
    intro x hx
    obtain ⟨hcx, hxs⟩ : c < x ∧ x < s := by simpa using hx
    by_cases hdx : d < x
    · have hmem_ball : x ∈ Metric.ball s ε ∩ Set.Iio s := by
        refine ⟨Metric.mem_ball.mpr ?_, hxs⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxs)]
        linarith [(le_max_right c (s - ε / 2)).trans_lt hdx]
      obtain ⟨h1, h2⟩ := hball hmem_ball
      exact ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hIcc x ⟨hcx.le, le_of_not_gt hdx⟩
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
  | top =>
    rw [erealPuncturedFilter_erealIoo_top (hac.trans hcb)] at hlim
    obtain ⟨d₀, hd₀⟩ := Filter.mem_atTop_sets.mp (hlim hIoo_nhds)
    let d := max c d₀
    have hcd : c ≤ d := le_max_left c d₀
    have hIcc_sub : Set.Icc c d ⊆ erealIoo a ⊤ := fun x hx ↦
      ⟨hac.trans_le (EReal.coe_le_coe_iff.mpr hx.1), EReal.coe_lt_top x⟩
    obtain ⟨m, hm, M, _, hIcc⟩ := exists_pos_bounds_on_Icc hcd (hq_cont.mono hIcc_sub)
      (fun x hx ↦ hq_pos x (hIcc_sub hx))
    refine integralPropOn_of_ratio_bounds (measurableSet_erealIoo c ⊤)
      (fun x hx ↦ hg_pos x (hsub hx)) (fun x hx ↦ hh_pos x (hsub hx))
      (min (L / 2) m) (max (3 * L / 2) M)
      (lt_min (half_pos hL) hm) (lt_max_of_lt_left (by positivity : 0 < 3 * L / 2)) ?_
    intro x hx
    have hcx : c < x := by simpa using hx
    by_cases hdx : d ≤ x
    · obtain ⟨h1, h2⟩ := hd₀ x ((le_max_right c d₀).trans hdx)
      exact ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hIcc x ⟨hcx.le, le_of_not_ge hdx⟩
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

/-- If `g, h` are continuous on `(0, ∞)` and asymptotically proportional at `0⁺`, then
`IntegrableOn g (Set.Ioo 0 1) ↔ IntegrableOn h (Set.Ioo 0 1)`. -/
theorem integrableOn_Ioo_zero_one_iff_of_asymptoticPropAt {g h : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hasymp : AsymptoticPropAt (Set.Ioi 0) 0 g h) :
    IntegrableOn g (Set.Ioo 0 1) ↔ IntegrableOn h (Set.Ioo 0 1) := by
  have h1 : (1 : ℝ) ∈ erealIoo ((0 : ℝ) : EReal) ⊤ := by
    rw [erealIoo_coe_top]
    exact zero_lt_one
  have hg_cont' : ContinuousOn g (erealIoo ((0 : ℝ) : EReal) ⊤) := by
    rwa [erealIoo_coe_top]
  have hh_cont' : ContinuousOn h (erealIoo ((0 : ℝ) : EReal) ⊤) := by
    rwa [erealIoo_coe_top]
  have hasymp' :
      AsymptoticPropAt (erealIoo ((0 : ℝ) : EReal) ⊤) ((0 : ℝ) : EReal) g h := by
    rwa [erealIoo_coe_top, EReal.coe_zero]
  have hprop := integralPropOn_erealIoo_left h1 hg_cont' hh_cont' hasymp'
  rw [erealIoo_coe_coe] at hprop
  exact hprop.integrableOn_iff measurableSet_Ioo
    ((hg_cont.mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    ((hh_cont.mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)

/-- If `r < 1` and `g, h` are continuous on `(r, ∞)` and asymptotically proportional at `⊤`, then
`IntegrableOn g (Set.Ioi 1) ↔ IntegrableOn h (Set.Ioi 1)`. -/
theorem integrableOn_Ioi_one_iff_of_asymptoticPropAt_Ioi {r : ℝ} {g h : ℝ → ℝ} (hr : r < 1)
    (hg_cont : ContinuousOn g (Set.Ioi r)) (hh_cont : ContinuousOn h (Set.Ioi r))
    (hasymp : AsymptoticPropAt (Set.Ioi r) ⊤ g h) :
    IntegrableOn g (Set.Ioi 1) ↔ IntegrableOn h (Set.Ioi 1) := by
  have h1 : (1 : ℝ) ∈ erealIoo (r : EReal) ⊤ := by
    rwa [erealIoo_coe_top]
  have hg_cont' : ContinuousOn g (erealIoo (r : EReal) ⊤) := by
    rwa [erealIoo_coe_top]
  have hh_cont' : ContinuousOn h (erealIoo (r : EReal) ⊤) := by
    rwa [erealIoo_coe_top]
  have hasymp' : AsymptoticPropAt (erealIoo (r : EReal) ⊤) ⊤ g h := by
    rwa [erealIoo_coe_top]
  have hprop := integralPropOn_erealIoo_right h1 hg_cont' hh_cont' hasymp'
  rw [erealIoo_coe_top] at hprop
  exact hprop.integrableOn_iff measurableSet_Ioi
    ((hg_cont.mono (Set.Ioi_subset_Ioi hr.le)).aestronglyMeasurable measurableSet_Ioi)
    ((hh_cont.mono (Set.Ioi_subset_Ioi hr.le)).aestronglyMeasurable measurableSet_Ioi)

/-- If `g, h` are continuous on `(0, ∞)` and asymptotically proportional at `⊤`, then
`IntegrableOn g (Set.Ioi 1) ↔ IntegrableOn h (Set.Ioi 1)`. -/
theorem integrableOn_Ioi_one_iff_of_asymptoticPropAt {g h : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hasymp : AsymptoticPropAt (Set.Ioi 0) ⊤ g h) :
    IntegrableOn g (Set.Ioi 1) ↔ IntegrableOn h (Set.Ioi 1) :=
  integrableOn_Ioi_one_iff_of_asymptoticPropAt_Ioi zero_lt_one hg_cont hh_cont hasymp


/-! ### Gamma, digamma, and log-Gamma endpoint asymptotics -/

private theorem ne_neg_nat_of_pos {w : ℝ} (hw : 0 < w) (m : ℕ) : w ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_nat_ne_zero_of_pos {w : ℝ} (hw : 0 < w) (m : ℕ) : w + m ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Right-hand residue limit `lim_{w → 0⁺} w * Γ(w) = 1`. -/
theorem tendsto_mul_Gamma_nhdsGT_zero :
    Filter.Tendsto (fun w : ℝ ↦ w * Real.Gamma w) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun w : ℝ ↦ Real.Gamma (w + 1)) 0 := by
    have h1 : ContinuousAt Real.Gamma 1 :=
      (differentiableAt_Gamma (ne_neg_nat_of_pos one_pos)).continuousAt
    exact h1.comp_of_eq (by fun_prop : ContinuousAt (fun w : ℝ ↦ w + 1) 0) (zero_add 1)
  have hlim : Filter.Tendsto (fun w : ℝ ↦ Real.Gamma (w + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [zero_add, Gamma_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  exact Gamma_add_one hw.ne'

/-- Right-hand pole limit `lim_{w → 0⁺} (-w * ψ(w)) = 1`. -/
theorem tendsto_neg_mul_digamma_nhdsGT_zero :
    Filter.Tendsto (fun w : ℝ ↦ -w * Real.digamma w) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun w : ℝ ↦ 1 - w * Real.digamma (w + 1)) 0 := by
    have hdig : ContinuousAt Real.digamma 1 := by
      simpa only [funext polygamma_zero] using
        (contDiffAt_polygamma 0 (add_nat_ne_zero_of_pos one_pos)).continuousAt
    have hcomp : ContinuousAt (fun w : ℝ ↦ Real.digamma (w + 1)) 0 :=
      hdig.comp_of_eq (by fun_prop : ContinuousAt (fun w : ℝ ↦ w + 1) 0) (zero_add 1)
    exact continuousAt_const.sub (continuousAt_id.mul hcomp)
  have hlim : Filter.Tendsto (fun w : ℝ ↦ 1 - w * Real.digamma (w + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  rw [digamma_apply_add_one (ne_neg_nat_of_pos hw)]
  field_simp [hw.ne']
  ring

/-- Right-hand logarithmic limit `lim_{w → 0⁺} w * log (Γ(w)) = 0`. -/
theorem tendsto_mul_log_Gamma_nhdsGT_zero :
    Filter.Tendsto (fun w : ℝ ↦ w * Real.log (Real.Gamma w)) (𝓝[>] 0) (𝓝 0) := by
  have hcont1 : ContinuousAt (fun w : ℝ ↦ w * Real.log (Real.Gamma (w + 1))) 0 := by
    have h1 : ContinuousAt Real.Gamma 1 :=
      (differentiableAt_Gamma (ne_neg_nat_of_pos one_pos)).continuousAt
    have hΓ1 : ContinuousAt (fun w : ℝ ↦ Real.Gamma (w + 1)) 0 :=
      h1.comp_of_eq (by fun_prop : ContinuousAt (fun w : ℝ ↦ w + 1) 0) (zero_add 1)
    have hlog : ContinuousAt (fun w : ℝ ↦ Real.log (Real.Gamma (w + 1))) 0 :=
      (continuousAt_log (by simp [Gamma_one])).comp hΓ1
    exact continuousAt_id.mul hlog
  have hlim1 : Filter.Tendsto (fun w : ℝ ↦ w * Real.log (Real.Gamma (w + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Gamma_one] using hcont1.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Filter.Tendsto (fun w : ℝ ↦ w * Real.log w) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (by simpa using hlim1.sub hlim2 :
      Filter.Tendsto (fun w : ℝ ↦ w * Real.log (Real.Gamma (w + 1)) - w * Real.log w)
        (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  rw [Gamma_add_one hw.ne', log_mul hw.ne' (Gamma_pos_of_pos hw).ne']
  ring

/-- Large-argument logarithmic equivalence `lim_{w → ∞} ψ(w) / log w = 1`. -/
theorem tendsto_digamma_div_log_atTop :
    Filter.Tendsto (fun w : ℝ ↦ Real.digamma w / Real.log w) Filter.atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Filter.Tendsto (fun w : ℝ ↦ 1 / w) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with w hw
  have hw_pos : 0 < w := (exp_pos 1).trans_le hw
  have hlog_ge : 1 ≤ Real.log w := by
    simpa [log_exp] using log_le_log (exp_pos 1) hw
  have hlog_pos : 0 < Real.log w := zero_lt_one.trans_le hlog_ge
  rw [Real.norm_eq_abs, div_sub_one hlog_pos.ne', abs_div, abs_of_pos hlog_pos]
  calc
    |Real.digamma w - Real.log w| / Real.log w
      ≤ (1 / w) / Real.log w := div_le_div_of_nonneg_right (abs_digamma_sub_log_le hw_pos)
          hlog_pos.le
    _ ≤ (1 / w) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog_ge
    _ = 1 / w := div_one _

/-- Large-argument Stirling limit `lim_{w → ∞} log (Γ(w)) / (w * (log w + 1)) = 1`. -/
theorem tendsto_log_Gamma_div_mul_log_add_one_atTop :
    Filter.Tendsto (fun w : ℝ ↦ Real.log (Real.Gamma w) / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 1 / 2 + |Real.log (2 * Real.pi)| / 2 + 1
  have hmaj : Filter.Tendsto (fun w : ℝ ↦ 2 / (Real.log w + 1) + C / w) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_log_atTop.atTop_add tendsto_const_nhds)).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  have hw_pos : 0 < w := zero_lt_one.trans_le hw
  have hlog_nn : 0 ≤ Real.log w := log_nonneg hw
  have hlog1_ge : 1 ≤ Real.log w + 1 := by linarith
  have hden_pos : 0 < w * (Real.log w + 1) := by positivity
  have hmu_pos : 0 < binetMu w := binetMu_pos hw_pos
  have hmu_le : binetMu w ≤ 1 := by
    have hlt := binetMu_lt_inv_twelve_mul hw_pos
    have h12 : (1 : ℝ) / (12 * w) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hlt.le.trans h12
  rw [Real.norm_eq_abs, div_sub_one hden_pos.ne', log_Gamma_eq_binetMu hw_pos, abs_div,
    abs_of_pos hden_pos]
  have hnum : |((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + binetMu w) -
        w * (Real.log w + 1)| ≤ 2 * w + C * (Real.log w + 1) := by
    have hrew : ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + binetMu w) -
        w * (Real.log w + 1) =
        -(2 * w) - (1 / 2) * Real.log w + Real.log (2 * Real.pi) / 2 + binetMu w := by ring
    rw [hrew, abs_le]
    dsimp only [C]
    have habs_pi := le_abs_self (Real.log (2 * Real.pi))
    have hneg_pi := neg_abs_le (Real.log (2 * Real.pi))
    have hpi_log_nn : 0 ≤ |Real.log (2 * Real.pi)| * Real.log w :=
      mul_nonneg (abs_nonneg _) hlog_nn
    constructor <;> linarith
  calc
    |((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + binetMu w) -
        w * (Real.log w + 1)| / (w * (Real.log w + 1))
      ≤ (2 * w + C * (Real.log w + 1)) / (w * (Real.log w + 1)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 2 / (Real.log w + 1) + C / w := by
        field_simp [hw_pos.ne', (zero_lt_one.trans_le hlog1_ge).ne']

private theorem tendsto_const_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun w : ℝ ↦ a * w) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((by fun_prop : Continuous fun w : ℝ ↦ a * w).tendsto 0).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    exact mul_pos ha hw

/-- Right-hand asymptotic proportionality `(Γ(n * w) / Γ(w)^n) ∝_{w → 0⁺} w^(n - 1)` for `1 ≤ n`. -/
theorem asymptoticPropAt_gamma_mul_div_pow_zero {n : ℕ} (hn : 1 ≤ n) :
    AsymptoticPropAt (Set.Ioi 0) 0
      (fun w ↦ Real.Gamma (n * w) / Real.Gamma w ^ n)
      (fun w ↦ w ^ ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun w (hw : 0 < w) ↦ div_pos (Gamma_pos_of_pos (mul_pos hn_pos hw))
      (pow_pos (Gamma_pos_of_pos hw) n))
    (fun w (hw : 0 < w) ↦ rpow_pos_of_pos hw _)
    (div_pos one_pos hn_pos : 0 < 1 / (n : ℝ)) ?_
  have hnum : Filter.Tendsto (fun w : ℝ ↦ ((n : ℝ) * w) * Real.Gamma ((n : ℝ) * w))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_mul_Gamma_nhdsGT_zero.comp (tendsto_const_mul_nhdsGT_zero hn_pos)
  have hden : Filter.Tendsto (fun w : ℝ ↦ (n : ℝ) * (w * Real.Gamma w) ^ n)
      (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa using (tendsto_mul_Gamma_nhdsGT_zero.pow n).const_mul (n : ℝ)
  refine (hnum.div hden hn_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [Pi.div_apply, hsub, rpow_natCast, mul_pow]
  have hpow : w ^ n = w * w ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow]
  have hΓ : Real.Gamma w ^ n ≠ 0 := pow_ne_zero n (Gamma_pos_of_pos hw).ne'
  have hwp : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw.ne'
  field_simp [hn_pos.ne', hw.ne', hΓ, hwp]

private theorem tendsto_binetMu_atTop : Filter.Tendsto binetMu Filter.atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)) :
      Filter.Tendsto (fun w : ℝ ↦ 1 / (12 * w)) Filter.atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw using (binetMu_pos hw).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw using (binetMu_lt_inv_twelve_mul hw).le

/-- Large-argument asymptotic proportionality
`(Γ(n * w) / Γ(w)^n) ∝_{w → ∞} n^(n * w) * w^((n - 1) / 2)` for `1 ≤ n`. -/
theorem asymptoticPropAt_gamma_mul_div_pow_top {n : ℕ} (hn : 1 ≤ n) :
    AsymptoticPropAt (Set.Ioi 0) ⊤
      (fun w ↦ Real.Gamma (n * w) / Real.Gamma w ^ n)
      (fun w ↦ (n : ℝ) ^ ((n : ℝ) * w) * w ^ (((n : ℝ) - 1) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let C : ℝ := -Real.log n / 2 + ((1 - (n : ℝ)) / 2) * Real.log (2 * Real.pi)
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun w (hw : 0 < w) ↦ div_pos (Gamma_pos_of_pos (mul_pos hn_pos hw))
      (pow_pos (Gamma_pos_of_pos hw) n))
    (fun w (hw : 0 < w) ↦ mul_pos (rpow_pos_of_pos hn_pos _) (rpow_pos_of_pos hw _))
    (exp_pos C) ?_
  have hmu1 : Filter.Tendsto (fun w : ℝ ↦ binetMu ((n : ℝ) * w)) Filter.atTop (𝓝 0) :=
    tendsto_binetMu_atTop.comp (tendsto_id.const_mul_atTop hn_pos)
  have hexp_arg : Filter.Tendsto
      (fun w : ℝ ↦ C + binetMu ((n : ℝ) * w) - (n : ℝ) * binetMu w) Filter.atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds.add hmu1).sub (tendsto_binetMu_atTop.const_mul (n : ℝ))
  refine (continuous_exp.tendsto C |>.comp hexp_arg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hnw : 0 < (n : ℝ) * w := mul_pos hn_pos hw
  have hg_pos : 0 < Real.Gamma (n * w) / Real.Gamma w ^ n :=
    div_pos (Gamma_pos_of_pos hnw) (pow_pos (Gamma_pos_of_pos hw) n)
  have hh_pos : 0 < (n : ℝ) ^ ((n : ℝ) * w) * w ^ (((n : ℝ) - 1) / 2) :=
    mul_pos (rpow_pos_of_pos hn_pos _) (rpow_pos_of_pos hw _)
  rw [Function.comp_apply, ← exp_log (div_pos hg_pos hh_pos)]
  congr 1
  rw [log_div hg_pos.ne' hh_pos.ne',
    log_div (Gamma_pos_of_pos hnw).ne' (pow_pos (Gamma_pos_of_pos hw) n).ne',
    log_pow, log_mul (rpow_pos_of_pos hn_pos _).ne' (rpow_pos_of_pos hw _).ne',
    log_rpow hn_pos, log_rpow hw, log_Gamma_eq_binetMu hnw, log_Gamma_eq_binetMu hw,
    log_mul hn_pos.ne' hw.ne']
  dsimp only [C]
  ring


/-! ### Posterior-mean logarithmic majorant `δ₂` and sample AM-GM logarithmic gap `q` -/

/-- The posterior-mean logarithmic majorant
`δ₂(w) = |ψ(n * w)| + |log Γ(w)| + (1 + w) * |ψ(w)| + w + |log S|` bounding
`|ψ(n * w) - log (δ₁(w) * S)|` on `w > 0`. -/
noncomputable def gammaMeanMajorant (n : ℕ) (S w : ℝ) : ℝ :=
  |Real.digamma (n * w)| + |Real.log (Real.Gamma w)| + (1 + w) * |Real.digamma w| + w + |Real.log S|

/-- Definitional unfolding of `gammaMeanMajorant`. -/
theorem gammaMeanMajorant_def (n : ℕ) (S w : ℝ) :
    gammaMeanMajorant n S w =
      |Real.digamma (n * w)| + |Real.log (Real.Gamma w)| +
        (1 + w) * |Real.digamma w| + w + |Real.log S| := by
  rfl

/-- Strict positivity `0 < gammaMeanMajorant n S w` for every `w > 0`. -/
theorem gammaMeanMajorant_pos {n : ℕ} {S w : ℝ} (hw : 0 < w) :
    0 < gammaMeanMajorant n S w := by
  rw [gammaMeanMajorant_def]
  have h1 : 0 ≤ |Real.digamma (n * w)| := abs_nonneg _
  have h2 : 0 ≤ |Real.log (Real.Gamma w)| := abs_nonneg _
  have h3 : 0 ≤ (1 + w) * |Real.digamma w| := mul_nonneg (by linarith) (abs_nonneg _)
  have h4 : 0 ≤ |Real.log S| := abs_nonneg _
  linarith

/-- Continuity of `gammaMeanMajorant n S` on `(0, ∞)`. -/
theorem continuousOn_gammaMeanMajorant (n : ℕ) (S : ℝ) :
    ContinuousOn (gammaMeanMajorant n S) (Set.Ioi 0) := by
  rw [funext (gammaMeanMajorant_def n S)]
  have hdig : ContinuousOn Real.digamma (Set.Ioi 0) := by
    simpa only [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
  have hdig_nw : ContinuousOn (fun w : ℝ ↦ |Real.digamma (n * w)|) (Set.Ioi 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using continuousOn_const
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact continuous_abs.comp_continuousOn
        (hdig.comp (by fun_prop : ContinuousOn (fun w : ℝ ↦ (n : ℝ) * w) (Set.Ioi 0))
          fun w (hw : 0 < w) ↦ mul_pos hn_pos hw)
  have hlogΓ : ContinuousOn (fun w : ℝ ↦ |Real.log (Real.Gamma w)|) (Set.Ioi 0) := by
    refine continuous_abs.comp_continuousOn (ContinuousOn.log ?_ fun w hw ↦
      (Real.Gamma_pos_of_pos hw).ne')
    intro w (hw : 0 < w)
    exact (Real.differentiableAt_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]))
      |>.continuousAt.continuousWithinAt
  have hterm3 : ContinuousOn (fun w : ℝ ↦ (1 + w) * |Real.digamma w|) (Set.Ioi 0) :=
    (by fun_prop : ContinuousOn (fun w : ℝ ↦ 1 + w) (Set.Ioi 0)).mul
      (continuous_abs.comp_continuousOn hdig)
  exact (((hdig_nw.add hlogΓ).add hterm3).add continuousOn_id).add continuousOn_const

/-- Right-hand asymptotic proportionality `gammaMeanMajorant n S w ∝_{w → 0⁺} w⁻¹` for `1 ≤ n`. -/
theorem asymptoticPropAt_gammaMeanMajorant_zero {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    AsymptoticPropAt (Set.Ioi 0) 0 (gammaMeanMajorant n S) (fun w ↦ w⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun _ hw ↦ gammaMeanMajorant_pos hw)
    (fun _ (hw : 0 < _) ↦ inv_pos.mpr hw)
    (by positivity : 0 < 1 / (n : ℝ) + 1) ?_
  have h1 : Filter.Tendsto (fun w : ℝ ↦ (1 / (n : ℝ)) * |-((n : ℝ) * w) * Real.digamma (n * w)|)
      (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) := by
    have hcomp : Filter.Tendsto (fun w : ℝ ↦ -((n : ℝ) * w) * Real.digamma ((n : ℝ) * w))
        (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_neg_mul_digamma_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((by fun_prop : Continuous fun w : ℝ ↦ (n : ℝ) * w).tendsto 0).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w) using mul_pos hn_pos hw
    simpa [Function.comp_def] using
      ((continuous_abs.tendsto (1 : ℝ)).comp hcomp).const_mul (1 / (n : ℝ))
  have h2 : Filter.Tendsto (fun w : ℝ ↦ |w * Real.log (Real.Gamma w)|) (𝓝[>] 0) (𝓝 0) := by
    have habs0 : ContinuousAt (abs : ℝ → ℝ) 0 := continuous_abs.continuousAt
    simpa only [Function.comp_def, abs_zero] using
      habs0.tendsto.comp tendsto_mul_log_Gamma_nhdsGT_zero
  have h3 : Filter.Tendsto (fun w : ℝ ↦ (1 + w) * |-w * Real.digamma w|) (𝓝[>] 0) (𝓝 1) := by
    have hw1 : Filter.Tendsto (fun w : ℝ ↦ 1 + w) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun w : ℝ ↦ 1 + w).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hdig : Filter.Tendsto (fun w : ℝ ↦ |-w * Real.digamma w|) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, abs_one] using
        (continuous_abs.tendsto (1 : ℝ)).comp tendsto_neg_mul_digamma_nhdsGT_zero
    simpa using hw1.mul hdig
  have h4 : Filter.Tendsto (fun w : ℝ ↦ w ^ 2 + w * |Real.log S|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ ↦ w ^ 2 + w * |Real.log S|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum : Filter.Tendsto
      (fun w : ℝ ↦ (1 / (n : ℝ)) * |-((n : ℝ) * w) * Real.digamma (n * w)| +
        |w * Real.log (Real.Gamma w)| + (1 + w) * |-w * Real.digamma w| +
        (w ^ 2 + w * |Real.log S|))
      (𝓝[>] 0) (𝓝 (1 / (n : ℝ) + 1)) := by
    simpa using ((h1.add h2).add h3).add h4
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  rw [gammaMeanMajorant_def, div_inv_eq_mul]
  have habs_nw : |Real.digamma (n * w)| * w =
      (1 / (n : ℝ)) * |-((n : ℝ) * w) * Real.digamma (n * w)| := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (mul_pos hn_pos hw)]
    field_simp [hn_pos.ne']
  have habs_log : |Real.log (Real.Gamma w)| * w = |w * Real.log (Real.Gamma w)| := by
    rw [abs_mul, abs_of_pos hw, mul_comm]
  have habs_w : |Real.digamma w| * w = |-w * Real.digamma w| := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos hw, mul_comm]
  rw [← habs_nw, ← habs_log, ← habs_w]
  ring

/-- Large-argument limit `lim_{w → ∞} gammaMeanMajorant n S w / (w * (log w + 1)) = 2` for `1 ≤ n`.
-/
theorem tendsto_gammaMeanMajorant_div_mul_log_add_one_atTop {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    Filter.Tendsto (fun w ↦ gammaMeanMajorant n S w / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Filter.Tendsto (fun w : ℝ ↦ |Real.digamma (n * w)| / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id :
        Filter.Tendsto (fun w : ℝ ↦ (Real.log n + 2) / w) Filter.atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      have hlog1 : 0 < Real.log w + 1 := by linarith [Real.log_nonneg hw]
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      have hw_pos : 0 < w := zero_lt_one.trans_le hw
      have hnw_pos : 0 < (n : ℝ) * w := mul_pos hn_pos hw_pos
      have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg hw
      have hlog1 : 1 ≤ Real.log w + 1 := by linarith
      have hden_pos : 0 < w * (Real.log w + 1) := by positivity
      have hlog_n_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have hdig_bd : |Real.digamma (n * w)| ≤ (Real.log n + 2) * (Real.log w + 1) := by
        have habs := Real.abs_digamma_sub_log_le hnw_pos
        have htri : |Real.digamma (n * w)| ≤ |Real.digamma (n * w) - Real.log (n * w)| +
            |Real.log (n * w)| := by
          simpa using abs_add_le (Real.digamma (n * w) - Real.log (n * w)) (Real.log (n * w))
        have hinv : 1 / ((n : ℝ) * w) ≤ 1 := by
          rw [div_le_iff₀ hnw_pos]
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have hlog_nw : |Real.log (n * w)| = Real.log n + Real.log w := by
          rw [Real.log_mul hn_pos.ne' hw_pos.ne', abs_of_nonneg (by linarith)]
        nlinarith
      calc
        |Real.digamma (n * w)| / (w * (Real.log w + 1))
          ≤ ((Real.log n + 2) * (Real.log w + 1)) / (w * (Real.log w + 1)) :=
            div_le_div_of_nonneg_right hdig_bd hden_pos.le
        _ = (Real.log n + 2) / w := by
            field_simp [hw_pos.ne', (zero_lt_one.trans_le hlog1).ne']
  have h2 : Filter.Tendsto (fun w : ℝ ↦ |Real.log (Real.Gamma w)| / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 1) := by
    have h := (continuous_abs.tendsto (1 : ℝ)).comp tendsto_log_Gamma_div_mul_log_add_one_atTop
    rw [abs_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    have hden_pos : 0 < w * (Real.log w + 1) :=
      mul_pos (zero_lt_one.trans_le hw) (by linarith [Real.log_nonneg hw])
    rw [Function.comp_apply, abs_div, abs_of_pos hden_pos]
  have h3 : Filter.Tendsto (fun w : ℝ ↦ (1 + w) * |Real.digamma w| / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 1) := by
    have h1w : Filter.Tendsto (fun w : ℝ ↦ 1 + w⁻¹) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hlog_rat : Filter.Tendsto (fun w : ℝ ↦ (1 + (Real.log w)⁻¹)⁻¹) Filter.atTop (𝓝 1) := by
      have hinv : Filter.Tendsto (fun w : ℝ ↦ 1 + (Real.log w)⁻¹) Filter.atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
      simpa using hinv.inv₀ one_ne_zero
    have hdig : Filter.Tendsto (fun w : ℝ ↦ |Real.digamma w / Real.log w|) Filter.atTop (𝓝 1) := by
      simpa only [Function.comp_def, abs_one] using
        (continuous_abs.tendsto (1 : ℝ)).comp tendsto_digamma_div_log_atTop
    refine (by simpa using (h1w.mul hlog_rat).mul hdig :
        Filter.Tendsto
          (fun w : ℝ ↦ (1 + w⁻¹) * (1 + (Real.log w)⁻¹)⁻¹ * |Real.digamma w / Real.log w|)
          Filter.atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans hw
    have hlog_pos : 0 < Real.log w := Real.log_pos hw
    have hlog1_pos : 0 < Real.log w + 1 := by linarith
    rw [abs_div, abs_of_pos hlog_pos]
    field_simp [hw_pos.ne', hlog_pos.ne', hlog1_pos.ne',
      (show 1 + (Real.log w)⁻¹ ≠ 0 by positivity)]
    ring
  have h4 : Filter.Tendsto (fun w : ℝ ↦ (w + |Real.log S|) / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 0) := by
    have ha : Filter.Tendsto (fun w : ℝ ↦ 1 / (Real.log w + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds)
    have hb : Filter.Tendsto (fun w : ℝ ↦ |Real.log S| / (w * (Real.log w + 1)))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_id.atTop_mul_atTop₀ (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds))
    refine (by simpa using ha.add hb :
        Filter.Tendsto (fun w : ℝ ↦ 1 / (Real.log w + 1) + |Real.log S| / (w * (Real.log w + 1)))
          Filter.atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans_le hw
    have hlog1_pos : 0 < Real.log w + 1 := by linarith [Real.log_nonneg hw]
    field_simp [hw_pos.ne', hlog1_pos.ne']
  have hsum4 : Filter.Tendsto
      (fun w : ℝ ↦ |Real.digamma (n * w)| / (w * (Real.log w + 1)) +
        |Real.log (Real.Gamma w)| / (w * (Real.log w + 1)) +
        (1 + w) * |Real.digamma w| / (w * (Real.log w + 1)) +
        (w + |Real.log S|) / (w * (Real.log w + 1)))
      Filter.atTop (𝓝 2) := by
    have hval : (0 : ℝ) + 1 + 1 + 0 = 2 := by norm_num
    rw [← hval]
    exact ((h1.add h2).add h3).add h4
  refine hsum4.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w _
  rw [gammaMeanMajorant_def]
  ring

/-- Large-argument asymptotic proportionality
`gammaMeanMajorant n S w ∝_{w → ∞} w * (log w + 1)` on `(exp (-1), ∞)` for `1 ≤ n`. -/
theorem asymptoticPropAt_gammaMeanMajorant_top {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    AsymptoticPropAt (Set.Ioi (Real.exp (-1))) ⊤
      (gammaMeanMajorant n S) (fun w ↦ w * (Real.log w + 1)) := by
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun w (hw : Real.exp (-1) < w) ↦ gammaMeanMajorant_pos ((Real.exp_pos (-1)).trans hw))
    (fun w (hw : Real.exp (-1) < w) ↦ ?_) (by norm_num : (0 : ℝ) < 2)
    (tendsto_gammaMeanMajorant_div_mul_log_add_one_atTop hn S)
  have hw_pos : 0 < w := (Real.exp_pos (-1)).trans hw
  have hlog : -1 < Real.log w := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) hw
  exact mul_pos hw_pos (by linarith)

/-- Large-argument asymptotic proportionality
`gammaMeanMajorant n S w ∝_{w → ∞} w * (|log w| + 1)` on the entire positive half-line `(0, ∞)`
for `1 ≤ n`. -/
theorem asymptoticPropAt_gammaMeanMajorant_abs_log_top {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    AsymptoticPropAt (Set.Ioi 0) ⊤
      (gammaMeanMajorant n S) (fun w ↦ w * (|Real.log w| + 1)) := by
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun _ hw ↦ gammaMeanMajorant_pos hw)
    (fun w (hw : 0 < w) ↦ mul_pos hw (by positivity))
    (by norm_num : (0 : ℝ) < 2) ?_
  refine (tendsto_gammaMeanMajorant_div_mul_log_add_one_atTop hn S).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  rw [abs_of_nonneg (Real.log_nonneg hw)]

/-- Large-argument asymptotic proportionality `gammaMeanMajorant n S w ∝_{w → ∞} w * log w` on
`(1, ∞)` for `1 ≤ n`. -/
theorem asymptoticPropAt_gammaMeanMajorant_Ioi_one_top {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    AsymptoticPropAt (Set.Ioi 1) ⊤
      (gammaMeanMajorant n S) (fun w ↦ w * Real.log w) := by
  refine asymptoticPropAt_Ioi_top_of_tendsto
    (fun w (hw : 1 < w) ↦ gammaMeanMajorant_pos (zero_lt_one.trans hw))
    (fun w (hw : 1 < w) ↦ mul_pos (zero_lt_one.trans hw) (Real.log_pos hw))
    (by norm_num : (0 : ℝ) < 2) ?_
  have hrat : Filter.Tendsto (fun w : ℝ ↦ 1 + (Real.log w)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  refine (by simpa using (tendsto_gammaMeanMajorant_div_mul_log_add_one_atTop hn S).mul hrat :
      Filter.Tendsto
        (fun w : ℝ ↦ (gammaMeanMajorant n S w / (w * (Real.log w + 1))) * (1 + (Real.log w)⁻¹))
        Filter.atTop (𝓝 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
  have hw_pos : 0 < w := zero_lt_one.trans hw
  have hlog_pos : 0 < Real.log w := Real.log_pos hw
  have hlog1_pos : 0 < Real.log w + 1 := by linarith
  field_simp [hw_pos.ne', hlog_pos.ne', hlog1_pos.ne']

/-- The sample arithmetic-geometric mean logarithmic gap
`q(x) = log (((∑ i, x i) / n) / (∏ i, x i) ^ (1 / n))`. -/
noncomputable def gammaSampleLogGap {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.log (((∑ i, x i) / (n : ℝ)) / (∏ i, x i) ^ (1 / (n : ℝ)))

/-- Definitional unfolding of `gammaSampleLogGap`. -/
theorem gammaSampleLogGap_def {n : ℕ} (x : Fin n → ℝ) :
    gammaSampleLogGap x = Real.log (((∑ i, x i) / (n : ℝ)) / (∏ i, x i) ^ (1 / (n : ℝ))) := by
  rfl

private theorem sum_inv_smul_log_eq {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) • Real.log (x i) =
      Real.log ((∏ i, x i) ^ (1 / (n : ℝ))) ∧
    Real.log (∑ i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) • x i) =
      Real.log ((∑ i, x i) / (n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx_pos i
    rw [Real.log_rpow hprod_pos, Real.log_prod fun i _ ↦ (hx_pos i).ne', Finset.mul_sum]
    rfl
  · congr 1
    simp only [smul_eq_mul, ← Finset.mul_sum]
    ring

/-- Nonnegativity `0 ≤ gammaSampleLogGap x` for any strictly positive sample `x`. -/
theorem gammaSampleLogGap_nonneg {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) :
    0 ≤ gammaSampleLogGap x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gammaSampleLogGap_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact Finset.univ_nonempty
    have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun _ _ ↦ by positivity : ∀ _ ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ))
      (by simp [hn_pos.ne']) (fun i _ ↦ hx_pos i)
    obtain ⟨hlhs, hrhs⟩ := sum_inv_smul_log_eq hx_pos
    rw [hlhs, hrhs] at hjensen
    have ham_pos : 0 < (∑ i, x i) / (n : ℝ) :=
      div_pos (Finset.sum_pos (fun i _ ↦ hx_pos i) hne) hn_pos
    have hgm_pos : 0 < (∏ i, x i) ^ (1 / (n : ℝ)) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hx_pos i) _
    rw [gammaSampleLogGap_def, Real.log_div ham_pos.ne' hgm_pos.ne']
    linarith

/-- Strict positivity `0 < gammaSampleLogGap x` for any strictly positive sample `x` with at least
two distinct observations (`∃ i j, x i ≠ x j`). -/
theorem gammaSampleLogGap_pos {n : ℕ} {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    0 < gammaSampleLogGap x := by
  obtain ⟨i₀, j₀, hij⟩ := hx_distinct
  have hn : 0 < n := Fin.pos i₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hjensen := strictConcaveOn_log_Ioi.lt_map_sum
    (fun _ _ ↦ by positivity : ∀ _ ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < 1 / (n : ℝ))
    (by simp [hn_pos.ne']) (fun i _ ↦ hx_pos i)
    ⟨i₀, Finset.mem_univ i₀, j₀, Finset.mem_univ j₀, hij⟩
  obtain ⟨hlhs, hrhs⟩ := sum_inv_smul_log_eq hx_pos
  rw [hlhs, hrhs] at hjensen
  have ham_pos : 0 < (∑ i, x i) / (n : ℝ) :=
    div_pos (Finset.sum_pos (fun i _ ↦ hx_pos i) hne) hn_pos
  have hgm_pos : 0 < (∏ i, x i) ^ (1 / (n : ℝ)) :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hx_pos i) _
  rw [gammaSampleLogGap_def, Real.log_div ham_pos.ne' hgm_pos.ne']
  linarith

/-- Exact exponential-power factorization
`(∏ i, x i ^ w) / (∑ i, x i) ^ (n * w) = exp (-n * gammaSampleLogGap x * w) * n ^ (-n * w)`
for `1 ≤ n` and strictly positive `x`. -/
theorem prod_rpow_div_sum_rpow_eq {n : ℕ} {x : Fin n → ℝ} (hn : 1 ≤ n)
    (hx_pos : ∀ i, 0 < x i) (w : ℝ) :
    (∏ i, x i ^ w) / (∑ i, x i) ^ ((n : ℝ) * w) =
      Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.univ_nonempty
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx_pos i) hne
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx_pos i
  have hprod_w_pos : 0 < ∏ i, x i ^ w := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx_pos i) w
  have hlhs_pos : 0 < (∏ i, x i ^ w) / (∑ i, x i) ^ ((n : ℝ) * w) :=
    div_pos hprod_w_pos (Real.rpow_pos_of_pos hsum_pos _)
  have hrhs_pos : 0 < Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)
  apply Real.log_injOn_pos hlhs_pos hrhs_pos
  have ham_pos : 0 < (∑ i, x i) / (n : ℝ) := div_pos hsum_pos hn_pos
  have hgm_pos : 0 < (∏ i, x i) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hprod_pos _
  rw [Real.log_div hprod_w_pos.ne' (Real.rpow_pos_of_pos hsum_pos _).ne',
    Real.log_rpow hsum_pos, Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hx_pos i) w).ne',
    Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hx_pos i) w,
    ← Finset.mul_sum, ← Real.log_prod fun i _ ↦ (hx_pos i).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn_pos _).ne',
    Real.log_exp, Real.log_rpow hn_pos, gammaSampleLogGap_def,
    Real.log_div ham_pos.ne' hgm_pos.ne', Real.log_div hsum_pos.ne' hn_pos.ne',
    Real.log_rpow hprod_pos]
  field_simp [hn_pos.ne']
  ring

/-- Right-hand asymptotic proportionality
`(∏ i, x i ^ w) / (∑ i, x i) ^ (n * w) ∝_{w → 0⁺} 1` for `1 ≤ n` and strictly positive `x`. -/
theorem asymptoticPropAt_prod_rpow_div_sum_rpow_zero {n : ℕ} {x : Fin n → ℝ} (hn : 1 ≤ n)
    (hx_pos : ∀ i, 0 < x i) :
    AsymptoticPropAt (Set.Ioi 0) 0
      (fun w ↦ (∏ i, x i ^ w) / (∑ i, x i) ^ ((n : ℝ) * w))
      (fun _ ↦ 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine asymptoticPropAt_Ioi_zero_of_tendsto
    (fun w _ ↦ ?_) (fun _ _ ↦ zero_lt_one) zero_lt_one ?_
  · rw [prod_rpow_div_sum_rpow_eq hn hx_pos w]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)
  · have hcont : ContinuousAt
        (fun w : ℝ ↦ Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w)) 0 :=
      (by fun_prop :
          ContinuousAt (fun w : ℝ ↦ Real.exp (-(n : ℝ) * gammaSampleLogGap x * w)) 0).mul
        ((Real.continuousAt_const_rpow hn_pos.ne').comp
          (by fun_prop : ContinuousAt (fun w : ℝ ↦ -(n : ℝ) * w) 0))
    have hlim : Filter.Tendsto
        (fun w : ℝ ↦ Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr fun w ↦ by rw [div_one, prod_rpow_div_sum_rpow_eq hn hx_pos w]

end Papers.arxiv_2012_14081
