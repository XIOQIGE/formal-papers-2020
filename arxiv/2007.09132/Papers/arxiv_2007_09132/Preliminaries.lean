module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Preliminaries and Solution Concepts for Atangana–Baleanu–Caputo FDEs (`arXiv:2007.09132v1`)

Formalizes Section 2 (Definitions 2.1–2.3 and Lemmas 2.1–2.2) together with the local, Volterra,
extremal, and global solution predicates for Kishor D. Kucche and Sagar T. Sutar, *Analysis of
Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*,
`arXiv:2007.09132v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2007_09132.SobolevH`,
  `Papers.arxiv_2007_09132.sobolevH_def`,
  `Papers.arxiv_2007_09132.sobolevHOneToW1p`,
  `Papers.arxiv_2007_09132.MemSobolevH1Icc`,
  `Papers.arxiv_2007_09132.memSobolevH1Icc_iff_absolutelyContinuousOnInterval`,
  `Papers.arxiv_2007_09132.MemSobolevH1Icc.absolutelyContinuousOnInterval`: canonical Sobolev
  space $H^p(\Omega) = W^{p, 2}(\Omega)$ on `TauCeti.Wkp`, its bounded linear
  $H^1(\Omega) \to W^{1, 2}(\Omega)$ identification, and the compact-interval continuous
  $H^1(a, b)$ carrier built on `TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` and its
  characterization via `AbsolutelyContinuousOnInterval` with $L^2$ classical derivative, alongside
  algebraic, lattice (`abs`), `ContDiffOn`, `LipschitzOnWith`, and `DifferentiableOn` closure
  lemmas.
- `Papers.arxiv_2007_09132.IsABNormalization`,
  `Papers.arxiv_2007_09132.isABNormalization_const_one`,
  `Papers.arxiv_2007_09132.MemSobolevH1Icc.continuousOn_atanganaBaleanuCaputoDeriv`,
  `Papers.arxiv_2007_09132.atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero`:
  Atangana–Baleanu normalization predicate, continuity of the ABC fractional derivative on $[a, b]$,
  and left inversion on `MemSobolevH1Icc 0 T`.
- `Papers.arxiv_2007_09132.abCaputo_prabhakar_counterexample_beta_one`,
  `Papers.arxiv_2007_09132.abCaputo_complex_prabhakar_counterexample_beta_one`,
  `Papers.arxiv_2007_09132.abCaputo_prabhakar_counterexample_arbitrary_lambda`,
  `Papers.arxiv_2007_09132.atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero`,
  `Papers.arxiv_2007_09132.atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero`,
  `Papers.arxiv_2007_09132.atanganaBaleanuRLDeriv_rpow_prabhakar_zero`,
  `Papers.arxiv_2007_09132.memSobolevH1Icc_rpow_prabhakar_zero`: counterexamples to the
  unrestricted Prabhakar parameter-shift formula and sharp repaired Caputo (on the closed
  interval $0 \le \tau$), Riemann–Liouville, and $H^1(0, T)$ regularity theorems at the matched
  kernel rate $\lambda = -\alpha / (1 - \alpha)$.
- `Papers.arxiv_2007_09132.IsABCFDESolutionOn`,
  `Papers.arxiv_2007_09132.IsABVolterraSolutionOn`,
  `Papers.arxiv_2007_09132.IsMaximalABCFDESolutionOn`,
  `Papers.arxiv_2007_09132.IsMinimalABCFDESolutionOn`,
  `Papers.arxiv_2007_09132.IsExtremalABCFDESolutionOn`,
  `Papers.arxiv_2007_09132.IsGlobalABCFDESolution`,
  `Papers.arxiv_2007_09132.IsGlobalMaximalABCFDESolution`: solution predicates for initial value
  problems, equivalent Volterra equations, extremal solutions, and global solutions on
  $[0, \infty)$.

## Source correspondence

* `main.tex`:
  - Section 1, Equations (1.1)–(1.2) (lines 79–84):
    `IsABCFDESolutionOn`, `isABCFDESolutionOn_def`, `isABCFDESolutionOn_iff`,
    `IsABCFDESolutionOn.mono`, `IsABCFDESolutionOn.congr`.
  - Section 2, Definition 2.1 (lines 92–95): `SobolevH`, `sobolevH_def`, `sobolevHOneToW1p`
    (for an open subset $\Omega \subseteq \mathbb{R}$ and integer differentiability order
    $p \in \mathbb{N}$, $H^p(\Omega) = W^{p, 2}(\Omega)$ is `TauCeti.Wkp volume Ω 2 p`, with
    bounded linear identification `sobolevHOneToW1p : SobolevH Ω 1 →L[ℝ] TauCeti.W1p volume Ω 2`
    at order $p = 1$), together with continuous interval representatives in
    $H^1(a, b) \cap C([a, b])$ modeled by `MemSobolevH1Icc`, `memSobolevH1Icc_def`,
    `memSobolevH1Icc_iff`, `MemSobolevH1Icc.continuousOn`,
    `memSobolevH1Icc_iff_absolutelyContinuousOnInterval`,
    `MemSobolevH1Icc.absolutelyContinuousOnInterval`, `MemSobolevH1Icc.memLp_deriv`,
    `MemSobolevH1Icc.intervalIntegrable_deriv`, `MemSobolevH1Icc.mono`, `MemSobolevH1Icc.congr`,
    `memSobolevH1Icc_const`, `memSobolevH1Icc_zero`, `MemSobolevH1Icc.neg`,
    `MemSobolevH1Icc.const_smul`, `MemSobolevH1Icc.const_mul`, `MemSobolevH1Icc.add`,
    `MemSobolevH1Icc.sub`, `MemSobolevH1Icc.abs`, `memSobolevH1Icc_of_contDiffOn`,
    `memSobolevH1Icc_of_lipschitzOnWith`, and `memSobolevH1Icc_of_differentiableOn`.
  - Section 2, Definition 2.2 (lines 96–113): `IsABNormalization`, `isABNormalization_def`,
    `isABNormalization_iff`, `IsABNormalization.pos`, `isABNormalization_const_one`,
    `MeasureTheory.atanganaBaleanuCaputoDeriv`, `MeasureTheory.atanganaBaleanuIntegral`,
    `Real.mittagLefflerOne`, `MeasureTheory.riemannLiouvilleIntegral`, and
    `MemSobolevH1Icc.continuousOn_atanganaBaleanuCaputoDeriv`.
  - Section 2, Lemma 2.1 (lines 114–118):
    `atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero`.
  - Section 2, Definition 2.3 and Equation (lines 121–134): `Complex.prabhakar`, `Real.prabhakar`,
    `Complex.prabhakar_one_gamma`, `Real.prabhakar_one_gamma`, `Complex.mittagLefflerOne_def`, and
    `Real.mittagLefflerOne_def`.
  - Section 2, Lemma 2.2 (lines 135–140):
    `abCaputo_prabhakar_counterexample_beta_one`,
    `abCaputo_complex_prabhakar_counterexample_beta_one`,
    `abCaputo_prabhakar_counterexample_arbitrary_lambda`,
    `atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero` (closed-interval domain $0 \le \tau$),
    `atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero` (closed-interval domain $0 \le \tau$),
    `atanganaBaleanuRLDeriv_rpow_prabhakar_zero`, and `memSobolevH1Icc_rpow_prabhakar_zero`.
  - Section 5, Lemma 5.1 (lines 420–425) and Theorem 5.4 (lines 551–553):
    `IsABVolterraSolutionOn`, `isABVolterraSolutionOn_def`,
    `isABVolterraSolutionOn_iff`, `IsABVolterraSolutionOn.mono`, `IsABVolterraSolutionOn.congr`,
    `IsMaximalABCFDESolutionOn`, `isMaximalABCFDESolutionOn_def`, `isMaximalABCFDESolutionOn_iff`,
    `IsMinimalABCFDESolutionOn`, `isMinimalABCFDESolutionOn_def`, `isMinimalABCFDESolutionOn_iff`,
    `IsExtremalABCFDESolutionOn`, `isExtremalABCFDESolutionOn_def`,
    `isExtremalABCFDESolutionOn_iff`.
  - Section 6, Theorems 6.1–6.2 (lines 627–680):
    `IsGlobalABCFDESolution`, `isGlobalABCFDESolution_def`, `isGlobalABCFDESolution_iff`,
    `IsGlobalABCFDESolution.isABCFDESolutionOn_of_nonneg`, `IsGlobalMaximalABCFDESolution`,
    `isGlobalMaximalABCFDESolution_def`, `isGlobalMaximalABCFDESolution_iff`.

## Formalization notes

1. **Definition 2.1 order parameter** (lines 92–95): the paper writes $p \in [1, \infty)$ for the
   Sobolev space $H^p(\Omega) = \{f \in L^2(\Omega) : D^\beta f \in L^2(\Omega) \text{ for all }
   |\beta| \le p\}$ with integer derivative index $\beta$. For integer order $p \in \mathbb{N}$ on
   open $\Omega \subseteq \mathbb{R}$, this is `SobolevH Ω p` (`TauCeti.Wkp volume Ω 2 p`), and
   only $H^1(0, T)$ (`TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2`) is used in Definition 2.2 and
   subsequent sections.
2. **Statement discrepancies in Lemma 2.2 (lines 135–140)**: the paper states
   ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha [\tau^{\beta - 1}
   \mathbb{E}_{\alpha, \beta}^\sigma(\lambda \tau^\alpha)] = \frac{B(\alpha)}{1 - \alpha}
   \tau^{\beta - 1} \mathbb{E}_{\alpha, \beta}^{1 + \sigma}(\lambda \tau^\alpha)$ for all
   $0 < \alpha < 1$ and $\beta, \sigma, \lambda \in \mathbb{C}$ with $\mathrm{Re}(\beta) > 0$:
   - *Boundary vanishing requirement ($\mathrm{Re}(\beta) > 1$ for Caputo)*: at $\beta = 1$,
     $\sigma = 0$, $\lambda = 0$, the smooth function $\omega(\tau) = \tau^{1 - 1}
     \mathbb{E}_{\alpha, 1}^0(0 \cdot \tau^\alpha) = 1$ lies in $H^1(0, T) \cap C([0, T])$ and has
     ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = 0$ on $[0, T]$, whereas the stated
     right-hand side equals $B(\alpha) / (1 - \alpha) > 0$
     (`abCaputo_prabhakar_counterexample_beta_one`,
     `abCaputo_complex_prabhakar_counterexample_beta_one`). The $\mathrm{Re}(\beta) > 0$ range holds
     for the Riemann–Liouville operator `atanganaBaleanuRLDeriv` at the matched rate
     (`atanganaBaleanuRLDeriv_rpow_prabhakar_zero`), whereas the Caputo operator requires
     $\mathrm{Re}(\beta) > 1$ on $0 \le \tau$ (`atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero`,
     `atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero`), and $H^1(0, T)$ membership requires
     $\beta > 3 / 2$ (`memSobolevH1Icc_rpow_prabhakar_zero`).
   - *Matched kernel rate ($\lambda = -\alpha / (1 - \alpha)$)*: even for $\beta = 2 > 1$ and
     $\sigma = 0$, taking $\lambda = 0$ gives $\omega(\tau) = \tau$, for which
     ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = \frac{B(\alpha)}{1 - \alpha} \tau
     E_{\alpha, 2}\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr) < \frac{B(\alpha)}{1 - \alpha}
     \tau$ for every $\tau \in (0, T]$ (`abCaputo_prabhakar_counterexample_arbitrary_lambda`).
-/

@[expose] public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Interval $H^1$ Sobolev Carrier `MemSobolevH1Icc` and Ergonomic API -/

/-- Canonical Sobolev space $H^p(\Omega) = W^{p, 2}(\Omega)$ on an open subset
$\Omega \subseteq \mathbb{R}$ for integer differentiability order $p \in \mathbb{N}$
(Definition 2.1). -/
abbrev SobolevH (Ω : Opens ℝ) (p : ℕ) : Type :=
  TauCeti.Wkp volume Ω 2 p

/-- Definitional unfolding of `Papers.arxiv_2007_09132.SobolevH`. -/
lemma sobolevH_def (Ω : Opens ℝ) (p : ℕ) :
    SobolevH Ω p = TauCeti.Wkp volume Ω 2 p := rfl

/-- Canonical bounded linear identification of `SobolevH Ω 1` ($H^1(\Omega)$) with
`TauCeti.W1p volume Ω 2`. -/
noncomputable def sobolevHOneToW1p (Ω : Opens ℝ) : SobolevH Ω 1 →L[ℝ] TauCeti.W1p volume Ω 2 :=
  TauCeti.Wkp.firstOrderL (Omega := Ω) 0

section SobolevH1Icc

local instance instIsFiniteMeasureIoo {a b : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Membership of $\omega : \mathbb{R} \to \mathbb{R}$ in $H^1(a, b) \cap C([a, b])$: $\omega$ is
continuous on $[a, b]$ and represents an element of the first-order Sobolev space
`TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` almost everywhere on $(a, b)$. For an open subset
$\Omega \subseteq \mathbb{R}$ and integer order $p \in \mathbb{N}$, $H^p(\Omega)$ is canonically
`TauCeti.Wkp volume Ω 2 p` (at order $1$, `TauCeti.W1p volume Ω 2`). -/
def MemSobolevH1Icc (a b : ℝ) (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Icc a b) ∧
    ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] ω

/-- Definitional unfolding of `Papers.arxiv_2007_09132.MemSobolevH1Icc`. -/
lemma memSobolevH1Icc_def (a b : ℝ) (ω : ℝ → ℝ) :
    MemSobolevH1Icc a b ω =
      (ContinuousOn ω (Icc a b) ∧
        ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] ω) := rfl

@[simp, grind =] theorem memSobolevH1Icc_iff {a b : ℝ} {ω : ℝ → ℝ} :
    MemSobolevH1Icc a b ω ↔
      ContinuousOn ω (Icc a b) ∧
        ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] ω := Iff.rfl

/-- Every `MemSobolevH1Icc a b ω` function is continuous on `[a, b]`. -/
theorem MemSobolevH1Icc.continuousOn {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) :
    ContinuousOn ω (Icc a b) := h.1

private lemma memSobolevH1Icc_of_ge {a b : ℝ} {ω : ℝ → ℝ} (hba : b ≤ a)
    (hcont : ContinuousOn ω (Icc a b)) : MemSobolevH1Icc a b ω := by
  rw [memSobolevH1Icc_iff]
  refine ⟨hcont, 0, ?_⟩
  have hzero : volume.restrict (Ioo a b) = (0 : Measure ℝ) := by
    rw [Ioo_eq_empty hba.not_gt, Measure.restrict_empty]
  rw [hzero]
  simp [Filter.EventuallyEq, ae_zero]

/-- On a nondegenerate interval $a < b$, $\omega \in H^1(a, b) \cap C([a, b])$ if and only if
$\omega$ is absolutely continuous on $[a, b]$ and its classical derivative belongs to
$L^2(a, b)$. -/
theorem memSobolevH1Icc_iff_absolutelyContinuousOnInterval {a b : ℝ} {ω : ℝ → ℝ} (hab : a < b) :
    MemSobolevH1Icc a b ω ↔
      AbsolutelyContinuousOnInterval ω a b ∧ MemLp (deriv ω) 2 (volume.restrict (Ioo a b)) := by
  let ωExt : ℝ → ℝ := fun t ↦ ω (projIcc a b hab.le t)
  have hExt_eq : EqOn ωExt ω (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht
    simp [ωExt, projIcc_of_mem hab.le ht]
  have hExt_deriv : EqOn (deriv ωExt) (deriv ω) (Ioo a b) := fun t ht ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp [ωExt, projIcc_of_mem hab.le (Ioo_subset_Icc_self hs)]
  constructor
  · rintro ⟨hcont, u, hu⟩
    let w : C(Icc a b, ℝ) := ⟨fun t ↦ ω t, hcont.domRestrict⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL hab u = w := by
      refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hab u w).mpr ?_
      filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      change TauCeti.W1p.value u t = ω (projIcc a b hab.le t)
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
      exact ht
    have hmem : w ∈ Set.range (TauCeti.W1p.intervalRepresentativeL (p := 2) hab) := ⟨u, hrep⟩
    obtain ⟨hac_ext, hd_ext⟩ :=
      (TauCeti.W1p.mem_range_intervalRepresentativeL_iff (p := 2) hab w).mp hmem
    refine ⟨hac_ext.congr hExt_eq, hd_ext.ae_eq ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hExt_deriv ht
  · rintro ⟨hac, hd⟩
    rw [memSobolevH1Icc_iff]
    have hcont : ContinuousOn ω (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hac.continuousOn
    obtain ⟨u, hu, -⟩ := hac.exists_w1p_value_gradient_ae_eq (p := 2) hd
    exact ⟨hcont, u, hu⟩

/-- For $a \le b$, every `MemSobolevH1Icc a b ω` function is absolutely continuous on $[a, b]$. -/
theorem MemSobolevH1Icc.absolutelyContinuousOnInterval {a b : ℝ} {ω : ℝ → ℝ}
    (h : MemSobolevH1Icc a b ω) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval ω a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine (LipschitzWith.const (ω a)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
      fun t ht ↦ ?_
    rw [uIcc_self, mem_singleton_iff] at ht
    rw [ht]
  · exact ((memSobolevH1Icc_iff_absolutelyContinuousOnInterval hlt).mp h).1

/-- The classical derivative of a `MemSobolevH1Icc a b ω` function lies in $L^2(a, b)$. -/
theorem MemSobolevH1Icc.memLp_deriv {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) :
    MemLp (deriv ω) 2 (volume.restrict (Ioo a b)) := by
  rcases le_or_gt b a with hba | hab
  · have hzero : volume.restrict (Ioo a b) = (0 : Measure ℝ) := by
      rw [Ioo_eq_empty hba.not_gt, Measure.restrict_empty]
    rw [hzero]
    exact (MemLp.zero' (p := 2) (μ := (0 : Measure ℝ))).ae_eq
      (by simp [Filter.EventuallyEq, ae_zero])
  · exact ((memSobolevH1Icc_iff_absolutelyContinuousOnInterval hab).mp h).2

/-- For $a \le b$, the classical derivative of a `MemSobolevH1Icc a b ω` function is interval
integrable on $[a, b]$. -/
theorem MemSobolevH1Icc.intervalIntegrable_deriv {a b : ℝ} {ω : ℝ → ℝ}
    (h : MemSobolevH1Icc a b ω) (hab : a ≤ b) :
    IntervalIntegrable (deriv ω) volume a b :=
  (h.absolutelyContinuousOnInterval hab).intervalIntegrable_deriv_of_finiteDimensional

/-- Subinterval monotonicity of `MemSobolevH1Icc`. -/
theorem MemSobolevH1Icc.mono {a b c d : ℝ} {ω : ℝ → ℝ}
    (h : MemSobolevH1Icc a b ω) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    MemSobolevH1Icc c d ω := by
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · exact memSobolevH1Icc_of_ge le_rfl (by rw [Icc_self]; exact continuousOn_singleton _ _)
  · have hab_lt : a < b := hac.trans_lt (hcd_lt.trans_le hdb)
    obtain ⟨hac_ab, hd_ab⟩ := (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hab_lt).mp h
    have hsub : uIcc c d ⊆ uIcc a b := by
      rw [uIcc_of_le hcd_lt.le, uIcc_of_le hab_lt.le]
      exact Icc_subset_Icc hac hdb
    exact (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hcd_lt).mpr
      ⟨hac_ab.mono hsub, hd_ab.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)⟩

/-- `MemSobolevH1Icc a b ω` depends only on the values of `ω` on `[a, b]`. -/
theorem MemSobolevH1Icc.congr {a b : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h : MemSobolevH1Icc a b ω₁) (heq : EqOn ω₁ ω₂ (Icc a b)) :
    MemSobolevH1Icc a b ω₂ := by
  obtain ⟨hcont, u, hu⟩ := h
  refine ⟨hcont.congr heq.symm, u, hu.trans ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact heq (Ioo_subset_Icc_self ht)

/-- Constant functions belong to `MemSobolevH1Icc a b`. -/
theorem memSobolevH1Icc_const (a b c : ℝ) : MemSobolevH1Icc a b (fun _ ↦ c) := by
  refine ⟨continuousOn_const, TauCeti.W1p.const c, ?_⟩
  rw [TauCeti.W1p.value_const]
  exact Lp.coeFn_const 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) c

/-- The zero function belongs to `MemSobolevH1Icc a b`. -/
theorem memSobolevH1Icc_zero (a b : ℝ) : MemSobolevH1Icc a b 0 :=
  memSobolevH1Icc_const a b 0

/-- Negation preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.neg {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) :
    MemSobolevH1Icc a b (-ω) := by
  obtain ⟨hcont, u, hu⟩ := h
  refine ⟨hcont.neg, -u, ?_⟩
  rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
  exact (Lp.coeFn_neg (TauCeti.W1p.value u)).trans hu.neg

/-- Scalar multiplication preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.const_smul {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) (c : ℝ) :
    MemSobolevH1Icc a b (c • ω) := by
  obtain ⟨hcont, u, hu⟩ := h
  refine ⟨hcont.const_smul c, c • u, ?_⟩
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  exact (Lp.coeFn_smul c (TauCeti.W1p.value u)).trans (hu.const_smul c)

/-- Pointwise left multiplication by a constant preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.const_mul {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) (c : ℝ) :
    MemSobolevH1Icc a b (fun t ↦ c * ω t) :=
  h.const_smul c

/-- Addition preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.add {a b : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h₁ : MemSobolevH1Icc a b ω₁) (h₂ : MemSobolevH1Icc a b ω₂) :
    MemSobolevH1Icc a b (ω₁ + ω₂) := by
  obtain ⟨hc₁, u₁, hu₁⟩ := h₁
  obtain ⟨hc₂, u₂, hu₂⟩ := h₂
  refine ⟨hc₁.add hc₂, u₁ + u₂, ?_⟩
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  exact (Lp.coeFn_add (TauCeti.W1p.value u₁) (TauCeti.W1p.value u₂)).trans (hu₁.add hu₂)

/-- Subtraction preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.sub {a b : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h₁ : MemSobolevH1Icc a b ω₁) (h₂ : MemSobolevH1Icc a b ω₂) :
    MemSobolevH1Icc a b (ω₁ - ω₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

private lemma norm_deriv_abs_le_of_differentiableAt {ω : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ ω t) :
    ‖deriv (fun s ↦ |ω s|) t‖ ≤ ‖deriv ω t‖ := by
  rcases lt_trichotomy (ω t) 0 with hlt | hzero | hgt
  · have hev : (fun s ↦ |ω s|) =ᶠ[𝓝 t] -ω := by
      filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      exact abs_of_neg hs
    rw [hev.deriv_eq, deriv.neg, norm_neg]
  · have hmin : IsLocalMin (fun s ↦ |ω s|) t := by
      filter_upwards with s
      simp [hzero]
    rw [hmin.deriv_eq_zero, norm_zero]
    exact norm_nonneg _
  · have hev : (fun s ↦ |ω s|) =ᶠ[𝓝 t] ω := by
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      exact abs_of_pos hs
    rw [hev.deriv_eq]

/-- Pointwise absolute value preserves `MemSobolevH1Icc a b`. -/
theorem MemSobolevH1Icc.abs {a b : ℝ} {ω : ℝ → ℝ} (h : MemSobolevH1Icc a b ω) :
    MemSobolevH1Icc a b (fun t ↦ |ω t|) := by
  rcases le_or_gt b a with hba | hab
  · exact memSobolevH1Icc_of_ge hba (continuous_abs.comp_continuousOn h.continuousOn)
  · obtain ⟨hac, hd⟩ := (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hab).mp h
    have hac_abs : AbsolutelyContinuousOnInterval (fun t ↦ |ω t|) a b := by
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hac
    have hd_abs : MemLp (deriv (fun t ↦ |ω t|)) 2 (volume.restrict (Ioo a b)) := by
      refine hd.of_le (measurable_deriv _).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hac.ae_differentiableAt] with t ht hmem
      have hsub : Ioo a b ⊆ uIcc a b := Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hab.le])
      exact norm_deriv_abs_le_of_differentiableAt (ht (hsub hmem))
    exact (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hab).mpr ⟨hac_abs, hd_abs⟩

/-- Every differentiable function on $[a, b]$ ($a \le b$) whose derivative lies in $L^2(a, b)$
belongs to `MemSobolevH1Icc a b`. -/
theorem memSobolevH1Icc_of_differentiableOn {a b : ℝ} {ω : ℝ → ℝ}
    (hω : DifferentiableOn ℝ ω (Icc a b)) (hab : a ≤ b)
    (hd : MemLp (deriv ω) 2 (volume.restrict (Ioo a b))) :
    MemSobolevH1Icc a b ω := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact memSobolevH1Icc_of_ge le_rfl hω.continuousOn
  · have hcont : ContinuousOn ω (uIcc a b) := by
      simpa only [uIcc_of_le hab] using hω.continuousOn
    have hint : IntervalIntegrable (deriv ω) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hd.integrable one_le_two)
    have hac : AbsolutelyContinuousOnInterval ω a b := by
      refine hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun t ht ↦ ?_) hint
      rw [min_eq_left hab, max_eq_right hab, sdiff_empty] at ht
      exact ((hω t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    exact (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hlt).mpr ⟨hac, hd⟩

/-- Every $C^1$ function on $[a, b]$ ($a \le b$) belongs to `MemSobolevH1Icc a b`. -/
theorem memSobolevH1Icc_of_contDiffOn {a b : ℝ} {ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω (Icc a b)) (hab : a ≤ b) :
    MemSobolevH1Icc a b ω := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact memSobolevH1Icc_of_ge le_rfl hω.continuousOn
  · have hd_cont : ContinuousOn (derivWithin ω (Icc a b)) (Icc a b) :=
      hω.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hd_mem : MemLp (derivWithin ω (Icc a b)) 2 (volume.restrict (Ioo a b)) :=
      hd_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    have hd : MemLp (deriv ω) 2 (volume.restrict (Ioo a b)) := by
      refine hd_mem.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    exact memSobolevH1Icc_of_differentiableOn (hω.differentiableOn one_ne_zero) hab hd

/-- Every Lipschitz function on $[a, b]$ ($a \le b$) belongs to `MemSobolevH1Icc a b`. -/
theorem memSobolevH1Icc_of_lipschitzOnWith {a b : ℝ} {K : ℝ≥0} {ω : ℝ → ℝ}
    (hω : LipschitzOnWith K ω (Icc a b)) (hab : a ≤ b) :
    MemSobolevH1Icc a b ω := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact memSobolevH1Icc_of_ge le_rfl hω.continuousOn
  · have hac : AbsolutelyContinuousOnInterval ω a b := by
      have hω_u : LipschitzOnWith K ω (uIcc a b) := by rwa [uIcc_of_le hab]
      exact hω_u.absolutelyContinuousOnInterval
    have hd : MemLp (deriv ω) 2 (volume.restrict (Ioo a b)) := by
      refine (memLp_const (c := (K : ℝ))).of_le (measurable_deriv ω).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hω).trans
        (le_abs_self (K : ℝ))
    exact (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hlt).mpr ⟨hac, hd⟩

end SobolevH1Icc

/-! ### Part 2: Normalization Functions, ABC Derivative Continuity, and Left Inversion -/

section NormalizationAndInversion

/-- Normalization function predicate for Atangana–Baleanu fractional operators: $B(\alpha) > 0$
for all $\alpha \in [0, 1]$ with endpoint values $B(0) = 1$ and $B(1) = 1$. -/
def IsABNormalization (B : ℝ → ℝ) : Prop :=
  (∀ α ∈ Icc (0 : ℝ) 1, 0 < B α) ∧ B 0 = 1 ∧ B 1 = 1

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsABNormalization`. -/
lemma isABNormalization_def (B : ℝ → ℝ) :
    IsABNormalization B = ((∀ α ∈ Icc (0 : ℝ) 1, 0 < B α) ∧ B 0 = 1 ∧ B 1 = 1) := rfl

@[simp, grind =] theorem isABNormalization_iff {B : ℝ → ℝ} :
    IsABNormalization B ↔ (∀ α ∈ Icc (0 : ℝ) 1, 0 < B α) ∧ B 0 = 1 ∧ B 1 = 1 := Iff.rfl

/-- Strict positivity of an Atangana–Baleanu normalization function on $[0, 1]$. -/
theorem IsABNormalization.pos {B : ℝ → ℝ} (hB : IsABNormalization B) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 0 < B α :=
  hB.1 α ⟨hα0, hα1⟩

/-- The unit constant function $B(\alpha) = 1$ is an Atangana–Baleanu normalization function. -/
theorem isABNormalization_const_one : IsABNormalization (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ zero_lt_one, rfl, rfl⟩

/-- For $\alpha > 0$ and $a \le b$, the Atangana–Baleanu–Caputo fractional derivative of any
`MemSobolevH1Icc a b` function is continuous on $[a, b]$. -/
theorem MemSobolevH1Icc.continuousOn_atanganaBaleanuCaputoDeriv
    {B α a b : ℝ} {ω : ℝ → ℝ} (hω : MemSobolevH1Icc a b ω) (hα : 0 < α) (hab : a ≤ b) :
    ContinuousOn (atanganaBaleanuCaputoDeriv B α a ω) (Icc a b) :=
  continuousOn_atanganaBaleanuCaputoDeriv_of_absolutelyContinuousOnInterval hα hab
    (hω.absolutelyContinuousOnInterval hab)

/-- Left inversion of the Atangana–Baleanu–Caputo fractional derivative by the Atangana–Baleanu
fractional integral anchored at $0$ on `MemSobolevH1Icc 0 T`: for $0 < \alpha < 1$,
$B(\alpha) \ne 0$, $\omega \in H^1(0, T) \cap C([0, T])$, and $\tau \in [0, T]$,
$({}^{\mathrm{AB}}_0 I_\tau^\alpha ({}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega))(\tau) =
\omega(\tau) - \omega(0)$. -/
theorem atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero
    {B : ℝ → ℝ} {α T τ : ℝ} {ω : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B α ≠ 0) (hω : MemSobolevH1Icc 0 T ω)
    (hτ : τ ∈ Icc 0 T) :
    atanganaBaleanuIntegral (B α) α 0 (atanganaBaleanuCaputoDeriv (B α) α 0 ω) τ =
      ω τ - ω 0 :=
  atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv hα0 hα1 hB hτ.1
    ((hω.mono le_rfl hτ.1 hτ.2).absolutelyContinuousOnInterval hτ.1)

end NormalizationAndInversion

/-! ### Part 3: Prabhakar Parameter-Shift Counterexamples and Repaired Action Theorems -/

section PrabhakarAction

/-- Real counterexample to the unrestricted Prabhakar parameter-shift formula at
$(\beta, \sigma, \lambda) = (1, 0, 0)$ ($\mathrm{Re}(\beta) = 1 > 0$): for $T > 0$,
$0 < \alpha < 1$, and any normalization function $B$, the smooth function
$\omega(\tau) = \tau^{1 - 1} E_{\alpha, 1}^0(0 \cdot \tau^\alpha)$ equals $1$ everywhere, lies in
`MemSobolevH1Icc 0 T`, yet ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) \ne
\frac{B(\alpha)}{1 - \alpha} \tau^{1 - 1} E_{\alpha, 1}^{1 + 0}(0 \cdot \tau^\alpha)$ at every
point of $[0, T]$ (and in particular on the nonempty open interval $(0, T)$). -/
theorem abCaputo_prabhakar_counterexample_beta_one
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : IsABNormalization B) :
    let ω : ℝ → ℝ := fun τ ↦ τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 0 (0 * τ ^ α)
    (∀ τ, ω τ = 1) ∧
      MemSobolevH1Icc 0 T ω ∧
      (∀ τ ∈ Icc 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ ≠
          (B α / (1 - α)) * (τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 (1 + 0) (0 * τ ^ α))) ∧
      ¬ ∀ τ ∈ Ioo 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ =
          (B α / (1 - α)) * (τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 (1 + 0) (0 * τ ^ α)) := by
  dsimp only
  have hω_eq : ∀ τ : ℝ, τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 0 (0 * τ ^ α) = 1 := fun τ ↦ by
    rw [sub_self, Real.rpow_zero, zero_mul, Real.prabhakar_zero, Real.Gamma_one, inv_one, one_mul]
  have hω_fun : (fun τ : ℝ ↦ τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 0 (0 * τ ^ α)) =
      fun _ ↦ 1 := funext hω_eq
  have hBpos : 0 < B α := hB.pos hα0.le hα1.le
  have hne : ∀ τ ∈ Icc 0 T,
      atanganaBaleanuCaputoDeriv (B α) α 0
        (fun s ↦ s ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 0 (0 * s ^ α)) τ ≠
        (B α / (1 - α)) * (τ ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 (1 + 0) (0 * τ ^ α)) := by
    intro τ _
    rw [hω_fun, sub_self, Real.rpow_zero, zero_mul, Real.prabhakar_zero, Real.Gamma_one, inv_one,
      one_mul, mul_one]
    exact atanganaBaleanuCaputoDeriv_const_one_ne hBpos.ne' hα1.ne
  refine ⟨hω_eq, hω_fun ▸ memSobolevH1Icc_const 0 T 1, hne, fun hall ↦ ?_⟩
  exact hne (T / 2) ⟨by linarith, by linarith⟩ (hall (T / 2) ⟨by linarith, by linarith⟩)

/-- Complex counterexample to the unrestricted Prabhakar parameter-shift formula at
$(\beta, \sigma, \lambda) = (1, 0, 0)$ ($\mathrm{Re}(\beta) = 1 > 0$): for $T > 0$,
$0 < \alpha < 1$, and any normalization function $B$, the smooth function
$\omega(\tau) = \tau^{1 - 1} E_{\alpha, 1}^0(0 \cdot \tau^\alpha) = 1$ violates the shift identity
at every point of $[0, T]$ (and on $(0, T)$). -/
theorem abCaputo_complex_prabhakar_counterexample_beta_one
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : IsABNormalization B) :
    let ω : ℝ → ℂ := fun τ ↦
      (τ : ℂ) ^ ((1 : ℂ) - 1) * Complex.prabhakar (α : ℂ) 1 0 (0 * (τ : ℂ) ^ (α : ℂ))
    (∀ τ, ω τ = 1) ∧
      ContDiffOn ℝ 1 ω (Icc 0 T) ∧
      (∀ τ ∈ Icc 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ ≠
          (B α / (1 - α)) •
            ((τ : ℂ) ^ ((1 : ℂ) - 1) *
              Complex.prabhakar (α : ℂ) 1 (1 + 0) (0 * (τ : ℂ) ^ (α : ℂ)))) ∧
      ¬ ∀ τ ∈ Ioo 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ =
          (B α / (1 - α)) •
            ((τ : ℂ) ^ ((1 : ℂ) - 1) *
              Complex.prabhakar (α : ℂ) 1 (1 + 0) (0 * (τ : ℂ) ^ (α : ℂ))) := by
  dsimp only
  have hω_eq : ∀ τ : ℝ,
      (τ : ℂ) ^ ((1 : ℂ) - 1) * Complex.prabhakar (α : ℂ) 1 0 (0 * (τ : ℂ) ^ (α : ℂ)) = 1 :=
    fun τ ↦ by
      rw [sub_self, Complex.cpow_zero, zero_mul, Complex.prabhakar_zero, Complex.Gamma_one,
        inv_one, one_mul]
  have hω_fun : (fun τ : ℝ ↦
      (τ : ℂ) ^ ((1 : ℂ) - 1) * Complex.prabhakar (α : ℂ) 1 0 (0 * (τ : ℂ) ^ (α : ℂ))) =
      fun _ ↦ 1 := funext hω_eq
  have hBpos : 0 < B α := hB.pos hα0.le hα1.le
  have hne : ∀ τ ∈ Icc 0 T,
      atanganaBaleanuCaputoDeriv (B α) α 0
        (fun s : ℝ ↦ (s : ℂ) ^ ((1 : ℂ) - 1) *
          Complex.prabhakar (α : ℂ) 1 0 (0 * (s : ℂ) ^ (α : ℂ))) τ ≠
        (B α / (1 - α)) • ((τ : ℂ) ^ ((1 : ℂ) - 1) *
          Complex.prabhakar (α : ℂ) 1 (1 + 0) (0 * (τ : ℂ) ^ (α : ℂ))) := by
    intro τ _
    rw [hω_fun, atanganaBaleanuCaputoDeriv_const, sub_self, Complex.cpow_zero, zero_mul,
      Complex.prabhakar_zero, Complex.Gamma_one, inv_one, one_mul, Complex.real_smul, mul_one]
    exact (Complex.ofReal_ne_zero.mpr (div_pos hBpos (sub_pos.mpr hα1)).ne').symm
  refine ⟨hω_eq, hω_fun ▸ contDiffOn_const, hne, fun hall ↦ ?_⟩
  exact hne (T / 2) ⟨by linarith, by linarith⟩ (hall (T / 2) ⟨by linarith, by linarith⟩)

/-- Counterexample showing that even for $\beta = 2 > 1$ ($\sigma = 0$), the Prabhakar
parameter-shift formula fails when $\lambda \ne -\alpha / (1 - \alpha)$: at $\lambda = 0$,
$\omega(\tau) = \tau^{2 - 1} E_{\alpha, 2}^0(0 \cdot \tau^\alpha) = \tau$ belongs to
`MemSobolevH1Icc 0 T`, yet ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) \ne
\frac{B(\alpha)}{1 - \alpha} \tau^{2 - 1} E_{\alpha, 2}^{1 + 0}(0 \cdot \tau^\alpha)$ at every
$\tau \in (0, T]$ (and therefore fails on $[0, T]$ for every $T > 0$). -/
theorem abCaputo_prabhakar_counterexample_arbitrary_lambda
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : IsABNormalization B) :
    let ω : ℝ → ℝ := fun τ ↦ τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 0 (0 * τ ^ α)
    (∀ τ, ω τ = τ) ∧
      MemSobolevH1Icc 0 T ω ∧
      (∀ τ ∈ Ioc 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ ≠
          (B α / (1 - α)) * (τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 (1 + 0) (0 * τ ^ α))) ∧
      ¬ ∀ τ ∈ Icc 0 T,
        atanganaBaleanuCaputoDeriv (B α) α 0 ω τ =
          (B α / (1 - α)) * (τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 (1 + 0) (0 * τ ^ α)) := by
  dsimp only
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hω_eq : ∀ τ : ℝ, τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 0 (0 * τ ^ α) = τ := fun τ ↦ by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, zero_mul, Real.prabhakar_zero, hG2,
      inv_one, mul_one]
  have hω_fun : (fun τ : ℝ ↦ τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 0 (0 * τ ^ α)) =
      fun τ ↦ τ := funext hω_eq
  have hBpos : 0 < B α := hB.pos hα0.le hα1.le
  have hne : ∀ τ ∈ Ioc 0 T,
      atanganaBaleanuCaputoDeriv (B α) α 0
        (fun s ↦ s ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 0 (0 * s ^ α)) τ ≠
        (B α / (1 - α)) * (τ ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 (1 + 0) (0 * τ ^ α)) := by
    intro τ hτ
    have hlt := atanganaBaleanuCaputoDeriv_sub_lt_mul (B := B α) (a := 0) (x := τ)
      hα0 hα1 hBpos hτ.1
    simp only [sub_zero] at hlt
    rw [hω_fun, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, zero_mul, Real.prabhakar_zero,
      hG2, inv_one, mul_one]
    exact hlt.ne
  refine ⟨hω_eq, hω_fun ▸ memSobolevH1Icc_of_contDiffOn contDiffOn_id hT.le, hne, fun hall ↦ ?_⟩
  exact hne T ⟨hT, le_rfl⟩ (hall T ⟨hT.le, le_rfl⟩)

/-- Repaired real Atangana–Baleanu–Caputo Prabhakar parameter-shift identity at the matched kernel
rate $\lambda = -\alpha / (1 - \alpha)$: for $\alpha > 0$ (in particular $0 < \alpha < 1$),
$\beta > 1$, $\sigma \in \mathbb{R}$, and $\tau \ge 0$,
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \bigl[\tau^{\beta - 1} E_{\alpha, \beta}^\sigma
\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)\bigr] = \frac{B}{1 - \alpha} \tau^{\beta - 1}
E_{\alpha, \beta}^{1 + \sigma}\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)$. -/
theorem atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero
    {B α β σ τ : ℝ} (hα : 0 < α) (hβ : 1 < β) (hτ : 0 ≤ τ) :
    atanganaBaleanuCaputoDeriv B α 0
      (fun s : ℝ ↦ s ^ (β - 1) * Real.prabhakar α β σ (-(α / (1 - α)) * s ^ α)) τ =
      (B / (1 - α)) * (τ ^ (β - 1) * Real.prabhakar α β (1 + σ) (-(α / (1 - α)) * τ ^ α)) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · have hβ0 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
    rw [atanganaBaleanuCaputoDeriv_same, Real.zero_rpow hβ0, zero_mul, mul_zero]
  · have hker := atanganaBaleanuCaputoDeriv_prabhakarKernel_sub (B := B) (α := α) (β := β) (σ := σ)
      (a := 0) (x := τ) hα hβ hpos
    simpa only [sub_zero, Real.prabhakarKernel_def] using hker

/-- Repaired complex Atangana–Baleanu–Caputo Prabhakar parameter-shift identity at the matched
kernel rate $\lambda = -\alpha / (1 - \alpha)$: for $\alpha > 0$ (in particular $0 < \alpha < 1$),
$\mathrm{Re}(\beta) > 1$, $\sigma \in \mathbb{C}$, and $\tau \ge 0$,
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \bigl[\tau^{\beta - 1} E_{\alpha, \beta}^\sigma
\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)\bigr] = \frac{B}{1 - \alpha} \tau^{\beta - 1}
E_{\alpha, \beta}^{1 + \sigma}\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)$. -/
theorem atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero
    {B α τ : ℝ} {β σ : ℂ} (hα : 0 < α) (hβ : 1 < β.re) (hτ : 0 ≤ τ) :
    atanganaBaleanuCaputoDeriv B α 0
      (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.prabhakar (α : ℂ) β σ (-((α : ℂ) / (1 - (α : ℂ))) * (s : ℂ) ^ (α : ℂ))) τ =
      (B / (1 - α)) • ((τ : ℂ) ^ (β - 1) *
        Complex.prabhakar (α : ℂ) β (1 + σ) (-((α : ℂ) / (1 - (α : ℂ))) * (τ : ℂ) ^ (α : ℂ))) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · have hβ0 : β - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hβ)
    rw [atanganaBaleanuCaputoDeriv_same, Complex.ofReal_zero, Complex.zero_cpow hβ0, zero_mul,
      smul_zero]
  · have hker := atanganaBaleanuCaputoDeriv_complex_prabhakarKernel_sub (B := B) (α := α) (β := β)
      (σ := σ) (a := 0) (x := τ) hα hβ hpos
    have hcast : ((-(α / (1 - α)) : ℝ) : ℂ) = -((α : ℂ) / (1 - (α : ℂ))) := by push_cast; ring
    simpa only [sub_zero, Complex.prabhakarKernel_def, hcast] using hker

/-- Riemann–Liouville Atangana–Baleanu Prabhakar parameter-shift identity at the matched kernel
rate $\lambda = -\alpha / (1 - \alpha)$, valid across the full range $\beta > 0$: for $\alpha > 0$
(in particular $0 < \alpha < 1$), $\beta > 0$, $\sigma \in \mathbb{R}$, and $\tau > 0$,
${}^{\mathrm{ABR}}_0 \mathcal{D}_\tau^\alpha \bigl[\tau^{\beta - 1} E_{\alpha, \beta}^\sigma
\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)\bigr] = \frac{B}{1 - \alpha} \tau^{\beta - 1}
E_{\alpha, \beta}^{1 + \sigma}\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)$. -/
theorem atanganaBaleanuRLDeriv_rpow_prabhakar_zero
    {B α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    atanganaBaleanuRLDeriv B α 0
      (fun s : ℝ ↦ s ^ (β - 1) * Real.prabhakar α β σ (-(α / (1 - α)) * s ^ α)) τ =
      (B / (1 - α)) * (τ ^ (β - 1) * Real.prabhakar α β (1 + σ) (-(α / (1 - α)) * τ ^ α)) := by
  have hker := atanganaBaleanuRLDeriv_prabhakarKernel_sub (B := B) (α := α) (β := β) (σ := σ)
    (a := 0) (x := τ) hα hβ hτ
  simpa only [sub_zero, Real.prabhakarKernel_def] using hker

/-- For $\alpha > 0$, $\beta > 3 / 2$, $\sigma \in \mathbb{R}$, and $T \ge 0$, the causal Prabhakar
function $\tau \mapsto \mathbf{1}_{(0, \infty)}(\tau) \tau^{\beta - 1} E_{\alpha, \beta}^\sigma
\bigl(-\frac{\alpha}{1 - \alpha} \tau^\alpha\bigr)$ belongs to `MemSobolevH1Icc 0 T`. -/
theorem memSobolevH1Icc_rpow_prabhakar_zero
    {α β T : ℝ} (hα : 0 < α) (hβ : 3 / 2 < β) (hT : 0 ≤ T) (σ : ℝ) :
    MemSobolevH1Icc 0 T (fun τ ↦
      if 0 < τ then τ ^ (β - 1) * Real.prabhakar α β σ (-(α / (1 - α)) * τ ^ α) else 0) := by
  let w : ℝ := -(α / (1 - α))
  let φ : ℝ → ℝ := Real.prabhakarKernel α β w σ
  let φ' : ℝ → ℝ := Real.prabhakarKernel α (β - 1) w σ
  have h_eq : EqOn φ (fun τ ↦
      if 0 < τ then τ ^ (β - 1) * Real.prabhakar α β σ (w * τ ^ α) else 0) (Icc 0 T) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · simp [φ, Real.prabhakarKernel_zero_of_one_lt (by linarith : 1 < β)]
    · simp [φ, hpos, Real.prabhakarKernel_def]
  refine (MemSobolevH1Icc.congr ?_ h_eq)
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact memSobolevH1Icc_of_ge le_rfl (by rw [Icc_self]; exact continuousOn_singleton _ _)
  · have hpow_sq : IntegrableOn (fun t : ℝ ↦ (t ^ (β - 2)) ^ 2) (Ioo 0 T) := by
      have hr : IntegrableOn (fun t : ℝ ↦ t ^ ((β - 2) * 2)) (Ioo 0 T) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine hr.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [Real.rpow_mul ht.1.le, Real.rpow_two]
    have hpow_l2 : MemLp (fun t : ℝ ↦ t ^ (β - 2)) 2 (volume.restrict (Ioo 0 T)) :=
      (memLp_two_iff_integrable_sq
        (measurable_id.pow_const (β - 2)).aestronglyMeasurable).mpr hpow_sq
    have hg_cont : ContinuousOn (fun t : ℝ ↦ Real.prabhakar α (β - 1) σ (w * t ^ α)) (Icc 0 T) :=
      ((Real.contDiff_prabhakar hα (β - 1) σ).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hφ'_meas : AEStronglyMeasurable φ' (volume.restrict (Ioo 0 T)) :=
      ((Real.continuousOn_prabhakarKernel_Ioi hα (β - 1) w σ).mono
        (fun _ ht ↦ ht.1 : Ioo 0 T ⊆ Ioi 0)).aestronglyMeasurable measurableSet_Ioo
    have hφ'_l2 : MemLp φ' 2 (volume.restrict (Ioo 0 T)) := by
      refine (hpow_l2.const_mul M).of_le hφ'_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [φ']
      rw [Real.prabhakarKernel_def, show β - 1 - 1 = β - 2 by ring, norm_mul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, norm_mul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, mul_comm (‖M‖)]
      exact mul_le_mul_of_nonneg_left
        ((hM t (Ioo_subset_Icc_self ht)).trans (le_abs_self M))
        (Real.rpow_pos_of_pos ht.1 (β - 2)).le
    have hd_l2 : MemLp (deriv φ) 2 (volume.restrict (Ioo 0 T)) := by
      refine hφ'_l2.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (Real.hasDerivAt_prabhakarKernel_of_pos hα β w σ ht.1).deriv.symm
    have hac : AbsolutelyContinuousOnInterval φ 0 T := by
      have hcont : ContinuousOn φ (uIcc 0 T) := by
        rw [uIcc_of_le hT_pos.le]
        exact (Real.continuousOn_prabhakarKernel_Ici hα (by linarith) w σ).mono
          fun t ht ↦ ht.1
      have hint : IntervalIntegrable φ' volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).mpr (hφ'_l2.integrable one_le_two)
      refine hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun t ht ↦ ?_) hint
      rw [min_eq_left hT_pos.le, max_eq_right hT_pos.le, sdiff_empty] at ht
      exact Real.hasDerivAt_prabhakarKernel_of_pos hα β w σ ht.1
    exact (memSobolevH1Icc_iff_absolutelyContinuousOnInterval hT_pos).mpr ⟨hac, hd_l2⟩

end PrabhakarAction

/-! ### Part 4: Local, Volterra, Extremal, and Global Solution Predicates -/

section SolutionPredicates

/-- Solution on $[0, T]$ of the Atangana–Baleanu–Caputo fractional initial value problem
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = f(\tau, \omega(\tau))$ for
$\tau \in [0, T]$ with initial condition $\omega(0) = \omega_0$ and regularity
$\omega \in H^1(0, T) \cap C([0, T])$. -/
def IsABCFDESolutionOn (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) : Prop :=
  MemSobolevH1Icc 0 T ω ∧
    (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 ω τ = f τ (ω τ)) ∧
    ω 0 = ω₀

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsABCFDESolutionOn`. -/
lemma isABCFDESolutionOn_def (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) :
    IsABCFDESolutionOn B α T f ω₀ ω =
      (MemSobolevH1Icc 0 T ω ∧
        (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 ω τ = f τ (ω τ)) ∧
        ω 0 = ω₀) := rfl

@[simp, grind =] theorem isABCFDESolutionOn_iff
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ} :
    IsABCFDESolutionOn B α T f ω₀ ω ↔
      MemSobolevH1Icc 0 T ω ∧
        (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 ω τ = f τ (ω τ)) ∧
        ω 0 = ω₀ := Iff.rfl

/-- Restriction of an `IsABCFDESolutionOn` from $[0, T_2]$ to $[0, T_1]$ ($0 \le T_1 \le T_2$). -/
theorem IsABCFDESolutionOn.mono {B : ℝ → ℝ} {α T₁ T₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α T₂ f ω₀ ω) (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsABCFDESolutionOn B α T₁ f ω₀ ω :=
  ⟨h.1.mono le_rfl hT₁ hT₁₂, fun τ hτ ↦ h.2.1 τ ⟨hτ.1, hτ.2.trans hT₁₂⟩, h.2.2⟩

/-- `IsABCFDESolutionOn` on $[0, T]$ ($T \ge 0$) depends only on values on $[0, T]$. -/
theorem IsABCFDESolutionOn.congr {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α T f ω₀ ω₁) (hT : 0 ≤ T) (heq : EqOn ω₁ ω₂ (Icc 0 T)) :
    IsABCFDESolutionOn B α T f ω₀ ω₂ :=
  ⟨h.1.congr heq, fun τ hτ ↦ by
      rw [← atanganaBaleanuCaputoDeriv_congr_Icc heq hτ, ← heq hτ]
      exact h.2.1 τ hτ,
    (heq ⟨le_rfl, hT⟩).symm.trans h.2.2⟩

/-- Continuous solution on $[0, T]$ of the Atangana–Baleanu Volterra fractional integral equation
$\omega(\tau) = \omega_0 + ({}^{\mathrm{AB}}_0 I_\tau^\alpha f(\cdot, \omega(\cdot)))(\tau)$. -/
def IsABVolterraSolutionOn (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Icc 0 T) ∧
    ∀ τ ∈ Icc 0 T, ω τ = ω₀ + atanganaBaleanuIntegral (B α) α 0 (fun σ ↦ f σ (ω σ)) τ

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsABVolterraSolutionOn`. -/
lemma isABVolterraSolutionOn_def (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) :
    IsABVolterraSolutionOn B α T f ω₀ ω =
      (ContinuousOn ω (Icc 0 T) ∧
        ∀ τ ∈ Icc 0 T, ω τ = ω₀ + atanganaBaleanuIntegral (B α) α 0 (fun σ ↦ f σ (ω σ)) τ) := rfl

@[simp, grind =] theorem isABVolterraSolutionOn_iff
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ} :
    IsABVolterraSolutionOn B α T f ω₀ ω ↔
      ContinuousOn ω (Icc 0 T) ∧
        ∀ τ ∈ Icc 0 T, ω τ = ω₀ + atanganaBaleanuIntegral (B α) α 0 (fun σ ↦ f σ (ω σ)) τ :=
  Iff.rfl

/-- Restriction of an `IsABVolterraSolutionOn` from $[0, T_2]$ to $[0, T_1]$ ($T_1 \le T_2$). -/
theorem IsABVolterraSolutionOn.mono {B : ℝ → ℝ} {α T₁ T₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (h : IsABVolterraSolutionOn B α T₂ f ω₀ ω) (hT₁₂ : T₁ ≤ T₂) :
    IsABVolterraSolutionOn B α T₁ f ω₀ ω :=
  ⟨h.1.mono (Icc_subset_Icc_right hT₁₂), fun τ hτ ↦ h.2 τ ⟨hτ.1, hτ.2.trans hT₁₂⟩⟩

/-- `IsABVolterraSolutionOn` on $[0, T]$ depends only on values on $[0, T]$. -/
theorem IsABVolterraSolutionOn.congr
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h : IsABVolterraSolutionOn B α T f ω₀ ω₁) (heq : EqOn ω₁ ω₂ (Icc 0 T)) :
    IsABVolterraSolutionOn B α T f ω₀ ω₂ :=
  ⟨h.1.congr heq.symm, fun τ hτ ↦ by
    have hf_eq : EqOn (fun σ ↦ f σ (ω₁ σ)) (fun σ ↦ f σ (ω₂ σ)) (Icc 0 T) :=
      fun σ hσ ↦ congrArg (f σ) (heq hσ)
    rw [← heq hτ, ← atanganaBaleanuIntegral_congr_Icc hf_eq hτ]
    exact h.2 τ hτ⟩

/-- Maximal solution on $[0, T]$ of the Atangana–Baleanu–Caputo initial value problem: $\eta$ is a
solution on $[0, T]$ dominating every solution $\omega$ with the same initial value pointwise on
$[0, T]$. -/
def IsMaximalABCFDESolutionOn (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η : ℝ → ℝ) : Prop :=
  IsABCFDESolutionOn B α T f ω₀ η ∧
    ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ω τ ≤ η τ

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsMaximalABCFDESolutionOn`. -/
lemma isMaximalABCFDESolutionOn_def
    (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η : ℝ → ℝ) :
    IsMaximalABCFDESolutionOn B α T f ω₀ η =
      (IsABCFDESolutionOn B α T f ω₀ η ∧
        ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ω τ ≤ η τ) := rfl

@[simp, grind =] theorem isMaximalABCFDESolutionOn_iff
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {η : ℝ → ℝ} :
    IsMaximalABCFDESolutionOn B α T f ω₀ η ↔
      IsABCFDESolutionOn B α T f ω₀ η ∧
        ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ω τ ≤ η τ := Iff.rfl

/-- Minimal solution on $[0, T]$ of the Atangana–Baleanu–Caputo initial value problem: $\xi$ is a
solution on $[0, T]$ minorizing every solution $\omega$ with the same initial value pointwise on
$[0, T]$. -/
def IsMinimalABCFDESolutionOn (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ξ : ℝ → ℝ) : Prop :=
  IsABCFDESolutionOn B α T f ω₀ ξ ∧
    ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ξ τ ≤ ω τ

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsMinimalABCFDESolutionOn`. -/
lemma isMinimalABCFDESolutionOn_def
    (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ξ : ℝ → ℝ) :
    IsMinimalABCFDESolutionOn B α T f ω₀ ξ =
      (IsABCFDESolutionOn B α T f ω₀ ξ ∧
        ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ξ τ ≤ ω τ) := rfl

@[simp, grind =] theorem isMinimalABCFDESolutionOn_iff
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ξ : ℝ → ℝ} :
    IsMinimalABCFDESolutionOn B α T f ω₀ ξ ↔
      IsABCFDESolutionOn B α T f ω₀ ξ ∧
        ∀ ω, IsABCFDESolutionOn B α T f ω₀ ω → ∀ τ ∈ Icc 0 T, ξ τ ≤ ω τ := Iff.rfl

/-- Pair $(\eta, \xi)$ of maximal and minimal (extremal) solutions on $[0, T]$ of the
Atangana–Baleanu–Caputo initial value problem. -/
def IsExtremalABCFDESolutionOn
    (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η ξ : ℝ → ℝ) : Prop :=
  IsMaximalABCFDESolutionOn B α T f ω₀ η ∧ IsMinimalABCFDESolutionOn B α T f ω₀ ξ

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsExtremalABCFDESolutionOn`. -/
lemma isExtremalABCFDESolutionOn_def
    (B : ℝ → ℝ) (α T : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η ξ : ℝ → ℝ) :
    IsExtremalABCFDESolutionOn B α T f ω₀ η ξ =
      (IsMaximalABCFDESolutionOn B α T f ω₀ η ∧ IsMinimalABCFDESolutionOn B α T f ω₀ ξ) := rfl

@[simp, grind =] theorem isExtremalABCFDESolutionOn_iff
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {η ξ : ℝ → ℝ} :
    IsExtremalABCFDESolutionOn B α T f ω₀ η ξ ↔
      IsMaximalABCFDESolutionOn B α T f ω₀ η ∧ IsMinimalABCFDESolutionOn B α T f ω₀ ξ := Iff.rfl

/-- Global solution on $[0, \infty)$ of the Atangana–Baleanu–Caputo initial value problem: a
function $\omega : \mathbb{R} \to \mathbb{R}$ solving the initial value problem on $[0, T]$ for
every finite horizon $T > 0$. -/
def IsGlobalABCFDESolution (B : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ T > 0, IsABCFDESolutionOn B α T f ω₀ ω

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsGlobalABCFDESolution`. -/
lemma isGlobalABCFDESolution_def (B : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (ω : ℝ → ℝ) :
    IsGlobalABCFDESolution B α f ω₀ ω = (∀ T > 0, IsABCFDESolutionOn B α T f ω₀ ω) := rfl

@[simp, grind =] theorem isGlobalABCFDESolution_iff
    {B : ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ} :
    IsGlobalABCFDESolution B α f ω₀ ω ↔ ∀ T > 0, IsABCFDESolutionOn B α T f ω₀ ω := Iff.rfl

/-- Every global solution restricts to an `IsABCFDESolutionOn` on $[0, T]$ for all $T \ge 0$. -/
theorem IsGlobalABCFDESolution.isABCFDESolutionOn_of_nonneg
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (h : IsGlobalABCFDESolution B α f ω₀ ω) (hT : 0 ≤ T) :
    IsABCFDESolutionOn B α T f ω₀ ω := by
  rcases eq_or_lt_of_le hT with rfl | hpos
  · exact (h 1 zero_lt_one).mono le_rfl zero_le_one
  · exact h T hpos

/-- Global maximal solution on $[0, \infty)$ of the Atangana–Baleanu–Caputo initial value problem:
$\eta$ is a global solution dominating every global solution $\omega$ with the same initial value
for all $\tau \ge 0$. -/
def IsGlobalMaximalABCFDESolution (B : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η : ℝ → ℝ) : Prop :=
  IsGlobalABCFDESolution B α f ω₀ η ∧
    ∀ ω, IsGlobalABCFDESolution B α f ω₀ ω → ∀ τ ≥ 0, ω τ ≤ η τ

/-- Definitional unfolding of `Papers.arxiv_2007_09132.IsGlobalMaximalABCFDESolution`. -/
lemma isGlobalMaximalABCFDESolution_def
    (B : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ω₀ : ℝ) (η : ℝ → ℝ) :
    IsGlobalMaximalABCFDESolution B α f ω₀ η =
      (IsGlobalABCFDESolution B α f ω₀ η ∧
        ∀ ω, IsGlobalABCFDESolution B α f ω₀ ω → ∀ τ ≥ 0, ω τ ≤ η τ) := rfl

@[simp, grind =] theorem isGlobalMaximalABCFDESolution_iff
    {B : ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {η : ℝ → ℝ} :
    IsGlobalMaximalABCFDESolution B α f ω₀ η ↔
      IsGlobalABCFDESolution B α f ω₀ η ∧
        ∀ ω, IsGlobalABCFDESolution B α f ω₀ ω → ∀ τ ≥ 0, ω τ ≤ η τ := Iff.rfl

end SolutionPredicates

end Papers.arxiv_2007_09132
