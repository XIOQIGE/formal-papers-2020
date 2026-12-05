module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_11402.ClosedFormSymmetries
public import Papers.arxiv_2011_11402.DarbouxEigenfunctions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Darboux Symmetry Construction and Linearized NLS Solutions (`arXiv:2011.11402`, §3.2)

Formalization of §3.2 (lines 484–656 of `akhm_instability_last_03Dec.tex`, P. G. Grinevich and
P. M. Santini, *"The linear and nonlinear instability of the Akhmediev breather"*,
`arXiv:2011.11402`): the chosen AKNS squared-eigenfunction symmetries `\eqref{chosen_sym}` and
their $D_\mu$-derivative realizations, the $t = 0$ secular-coefficient identities `(520)–(523)`
and `(529)–(531)`, the exact algebraic identifications between the Darboux combinations and
`\eqref{Sym1}`/`\eqref{Sym2}` (with the sign-error counterexample for `(571)–(572)`), and the
resulting linearized NLS PDE theorems for `\eqref{Sym1}`, `\eqref{Sym2}`, `\eqref{Sym1bis}`, and
`\eqref{Sym2bis}` in both background-shifted and unshifted focusing cubic NLS form. All results
in this module are proved under the standard Lean axioms.

## Source correspondence & errata

- `akhm_instability_last_03Dec.tex`: `\eqref{chosen_sym}` (485–494), `\eqref{-}`/`\eqref{+}`
  (520–532), `\eqref{Sym1}`/`\eqref{Sym2}`/`\eqref{Sym1bis}`/`\eqref{Sym2bis}` (538–656).
- **Erratum (`(571)–(572)`)**: the printed combination `abSym2Printed` has a sign error before
  $(2 m_0 / l_0^2)$ (and overall sign relative to `\eqref{Sym2}`) and fails spatial periodicity
  (`abSym2Printed_not_periodic_erratum`). The repaired combination `abSym2Darboux` agrees
  identically with `abSym2Closed` (`abSym2Darboux_eq_abSym2Closed`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE TauCeti
open scoped ContDiff Topology

/-! ### 1. Chosen symmetries `\eqref{chosen_sym}` and their $D_\mu$-derivative realizations -/

/-- First chosen $+$ symmetry $\langle \chi_+^{(1)}, \chi_-^{(0)} \rangle_+$ (`(487)–(488)`). -/
def abChosenSym1Plus (φ t x : ℝ) : ℂ := aknsPairPlus (abChiPlus₁ φ t x) (abChiMinus₀ φ t x)
lemma abChosenSym1Plus_def (φ t x : ℝ) :
    abChosenSym1Plus φ t x = aknsPairPlus (abChiPlus₁ φ t x) (abChiMinus₀ φ t x) := by rfl

/-- First chosen $-$ symmetry $\langle \chi_+^{(1)}, \chi_-^{(0)} \rangle_-$ (`(487)–(488)`). -/
def abChosenSym1Minus (φ t x : ℝ) : ℂ := aknsPairMinus (abChiPlus₁ φ t x) (abChiMinus₀ φ t x)
lemma abChosenSym1Minus_def (φ t x : ℝ) :
    abChosenSym1Minus φ t x = aknsPairMinus (abChiPlus₁ φ t x) (abChiMinus₀ φ t x) := by rfl

/-- Second chosen $+$ symmetry
$\langle \chi_+^{(2)}, \chi_-^{(0)} \rangle_+ + 2 \langle \chi_+^{(1)}, \chi_-^{(1)} \rangle_+$
(`(489)–(490)`). -/
def abChosenSym2Plus (φ t x : ℝ) : ℂ :=
  aknsPairPlus (abChiPlus₂ φ t x) (abChiMinus₀ φ t x) +
    2 * aknsPairPlus (abChiPlus₁ φ t x) (abChiMinus₁ φ t x)
lemma abChosenSym2Plus_def (φ t x : ℝ) :
    abChosenSym2Plus φ t x = aknsPairPlus (abChiPlus₂ φ t x) (abChiMinus₀ φ t x) +
      2 * aknsPairPlus (abChiPlus₁ φ t x) (abChiMinus₁ φ t x) := by rfl

/-- Second chosen $-$ symmetry
$\langle \chi_+^{(2)}, \chi_-^{(0)} \rangle_- + 2 \langle \chi_+^{(1)}, \chi_-^{(1)} \rangle_-$
(`(489)–(490)`). -/
def abChosenSym2Minus (φ t x : ℝ) : ℂ :=
  aknsPairMinus (abChiPlus₂ φ t x) (abChiMinus₀ φ t x) +
    2 * aknsPairMinus (abChiPlus₁ φ t x) (abChiMinus₁ φ t x)
lemma abChosenSym2Minus_def (φ t x : ℝ) :
    abChosenSym2Minus φ t x = aknsPairMinus (abChiPlus₂ φ t x) (abChiMinus₀ φ t x) +
      2 * aknsPairMinus (abChiPlus₁ φ t x) (abChiMinus₁ φ t x) := by rfl

/-- Third chosen $+$ symmetry $2 \langle \tilde\phi^{(1)}, \tilde\phi^{(0)} \rangle_+$
(`(491)–(492)`). -/
def abChosenSym3Plus (φ t x : ℝ) : ℂ :=
  2 * aknsPairPlus (abBranchDressed₁ φ t x) (abBranchDressed₀ φ t x)
lemma abChosenSym3Plus_def (φ t x : ℝ) :
    abChosenSym3Plus φ t x =
      2 * aknsPairPlus (abBranchDressed₁ φ t x) (abBranchDressed₀ φ t x) := by rfl

/-- Third chosen $-$ symmetry $2 \langle \tilde\phi^{(1)}, \tilde\phi^{(0)} \rangle_-$
(`(491)–(492)`). -/
def abChosenSym3Minus (φ t x : ℝ) : ℂ :=
  2 * aknsPairMinus (abBranchDressed₁ φ t x) (abBranchDressed₀ φ t x)
lemma abChosenSym3Minus_def (φ t x : ℝ) :
    abChosenSym3Minus φ t x =
      2 * aknsPairMinus (abBranchDressed₁ φ t x) (abBranchDressed₀ φ t x) := by rfl

private lemma cos_mem_Ioo_of_Ioo {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Real.cos φ ∈ Ioo (-1) 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq φ; exact ⟨by nlinarith, by nlinarith⟩

private lemma hasDerivAt_proj_finTwo {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {μ : ℝ}
    (hf : HasDerivAt f f' μ) (i : Fin 2) : HasDerivAt (fun ν ↦ f ν i) (f' i) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
    μ hf

private lemma hasDerivAt_conj_real {f : ℝ → ℂ} {f' : ℂ} {μ : ℝ} (hf : HasDerivAt f f' μ) :
    HasDerivAt (fun ν ↦ starRingEnd ℂ (f ν)) (starRingEnd ℂ f') μ :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt μ hf

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℂ} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f μ) : DifferentiableAt ℝ (deriv f) μ :=
  ((hf.fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

private lemma iteratedDeriv_two_conj {f : ℝ → ℂ} {μ : ℝ} (hf : ContDiffAt ℝ 2 f μ) :
    iteratedDeriv 2 (fun ν ↦ starRingEnd ℂ (f ν)) μ = starRingEnd ℂ (iteratedDeriv 2 f μ) := by
  have h1 : deriv (fun ν ↦ starRingEnd ℂ (f ν)) =ᶠ[𝓝 μ] fun ν ↦ starRingEnd ℂ (deriv f ν) :=
    ((hf.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun ν hν ↦
      (hasDerivAt_conj_real (hν.differentiableAt (by decide)).hasDerivAt).deriv)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  exact (hasDerivAt_conj_real (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt).deriv

private lemma iteratedDeriv_two_mul_zero_left {f g : ℝ → ℂ} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f μ) (hg : ContDiffAt ℝ 2 g μ) (hf0 : f μ = 0) :
    iteratedDeriv 2 (fun ν ↦ f ν * g ν) μ =
      iteratedDeriv 2 f μ * g μ + 2 * deriv f μ * deriv g μ := by
  have hprod : deriv (fun ν ↦ f ν * g ν) =ᶠ[𝓝 μ] fun ν ↦ deriv f ν * g ν + f ν * deriv g ν := by
    filter_upwards [hf.eventually (by decide : (2 : ℕ∞ω) ≠ ∞),
      hg.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)] with ν hνf hνg
    exact ((hνf.differentiableAt (by decide)).hasDerivAt.mul
      (hνg.differentiableAt (by decide)).hasDerivAt).deriv
  have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f μ) μ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
  have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g μ) μ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hprod.deriv_eq,
    ((hdf.fun_mul (hg.differentiableAt (by decide)).hasDerivAt).fun_add
      ((hf.differentiableAt (by decide)).hasDerivAt.fun_mul hdg)).deriv, hf0]; ring

private lemma hasDerivAt_aknsPair {a b : ℝ → Fin 2 → ℂ} {a' b' : Fin 2 → ℂ} {μ : ℝ}
    (ha : HasDerivAt a a' μ) (hb : HasDerivAt b b' μ) :
    HasDerivAt (fun ν ↦ aknsPairPlus (a ν) (b ν))
        (aknsPairPlus a' (b μ) + aknsPairPlus (a μ) b') μ ∧
      HasDerivAt (fun ν ↦ aknsPairMinus (a ν) (b ν))
        (aknsPairMinus a' (b μ) + aknsPairMinus (a μ) b') μ := by
  have h0 := (hasDerivAt_proj_finTwo ha 0).mul (hasDerivAt_proj_finTwo hb 0)
  have h1 := hasDerivAt_conj_real ((hasDerivAt_proj_finTwo ha 1).mul (hasDerivAt_proj_finTwo hb 1))
  refine ⟨?_, ?_⟩
  · simp only [aknsPairPlus_def]
    exact (h0.fun_add h1).congr_deriv (by simp [map_add, map_mul]; ring)
  · simp only [aknsPairMinus_def]
    exact ((h0.fun_sub h1).const_mul Complex.I).congr_deriv (by simp [map_add, map_mul]; ring)

/-- First $D_\mu$-derivative of $\langle \chi_+(\mu), \chi_-(\mu) \rangle_+$ at $\mu = \cos\phi$
equals `abChosenSym1Plus` (`(487)–(488)`). -/
theorem deriv_aknsPairPlus_abChi_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    deriv (fun μ ↦ aknsPairPlus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) =
      abChosenSym1Plus φ t x := by
  have hπ : φ < Real.pi := by linarith [Real.pi_pos]
  rw [(hasDerivAt_aknsPair (hasDerivAt_abChiPlus_cos hφ₀ hπ t x)
      (hasDerivAt_abChiMinus_cos hφ₀ hπ t x)).1.deriv, abChiPlus_eval_cos hφ₀.le hπ.le,
    aknsPairPlus_zero_left, add_zero, abChosenSym1Plus_def, abChiMinus₀_def]

/-- First $D_\mu$-derivative of $\langle \chi_+(\mu), \chi_-(\mu) \rangle_-$ at $\mu = \cos\phi$
equals `abChosenSym1Minus` (`(487)–(488)`). -/
theorem deriv_aknsPairMinus_abChi_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    deriv (fun μ ↦ aknsPairMinus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) =
      abChosenSym1Minus φ t x := by
  have hπ : φ < Real.pi := by linarith [Real.pi_pos]
  rw [(hasDerivAt_aknsPair (hasDerivAt_abChiPlus_cos hφ₀ hπ t x)
      (hasDerivAt_abChiMinus_cos hφ₀ hπ t x)).2.deriv, abChiPlus_eval_cos hφ₀.le hπ.le,
    aknsPairMinus_zero_left, add_zero, abChosenSym1Minus_def, abChiMinus₀_def]

private lemma abChi_prod_iteratedDeriv_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) :
    ContDiffAt ℝ 2 (fun μ ↦ abChiPlus φ μ t x 0 * abChiMinus φ μ t x 0) (Real.cos φ) ∧
      ContDiffAt ℝ 2 (fun μ ↦ abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1) (Real.cos φ) ∧
      ∀ i : Fin 2, iteratedDeriv 2 (fun μ ↦ abChiPlus φ μ t x i * abChiMinus φ μ t x i)
        (Real.cos φ) = abChiPlus₂ φ t x i * abChiMinus₀ φ t x i +
          2 * abChiPlus₁ φ t x i * abChiMinus₁ φ t x i := by
  have hπ : φ < Real.pi := by linarith [Real.pi_pos]
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁
  have hp (i : Fin 2) : ContDiffAt ℝ 2 (fun μ ↦ abChiPlus φ μ t x i) (Real.cos φ) :=
    (contDiffAt_abChiPlus hφ₀ hφ₁ hμ t x 2 i).comp (Real.cos φ)
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hm (i : Fin 2) : ContDiffAt ℝ 2 (fun μ ↦ abChiMinus φ μ t x i) (Real.cos φ) :=
    (contDiffAt_abChiMinus hφ₀ hφ₁ hμ t x 2 i).comp (Real.cos φ)
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  refine ⟨(hp 0).mul (hm 0), (hp 1).mul (hm 1), fun i ↦ ?_⟩
  rw [iteratedDeriv_two_mul_zero_left (hp i) (hm i)
      (by rw [abChiPlus_eval_cos hφ₀.le hπ.le]; rfl),
    iteratedDeriv_two_abChiPlus_cos hφ₀ hπ t x i,
    (hasDerivAt_proj_finTwo (hasDerivAt_abChiPlus_cos hφ₀ hπ t x) i).deriv,
    (hasDerivAt_proj_finTwo (hasDerivAt_abChiMinus_cos hφ₀ hπ t x) i).deriv, abChiMinus₀_def]

/-- Second $D_\mu$-derivative of $\langle \chi_+(\mu), \chi_-(\mu) \rangle_+$ at $\mu = \cos\phi$
equals `abChosenSym2Plus` (`(489)–(490)`). -/
theorem iteratedDeriv_two_aknsPairPlus_abChi_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) :
    iteratedDeriv 2 (fun μ ↦ aknsPairPlus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) =
      abChosenSym2Plus φ t x := by
  obtain ⟨h01, h11, hid⟩ := abChi_prod_iteratedDeriv_two hφ₀ hφ₁ t x
  have hc11 : ContDiffAt ℝ 2
      (fun μ ↦ starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) (Real.cos φ) :=
    Complex.conjCLE.contDiff.contDiffAt.comp (Real.cos φ) h11
  simp only [aknsPairPlus_def]
  rw [show (fun μ ↦ abChiPlus φ μ t x 0 * abChiMinus φ μ t x 0 +
      starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) =
      (fun μ ↦ abChiPlus φ μ t x 0 * abChiMinus φ μ t x 0) +
      (fun μ ↦ starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) from rfl,
    iteratedDeriv_add h01 hc11, iteratedDeriv_two_conj h11, hid 0, hid 1]
  simp only [abChosenSym2Plus_def, aknsPairPlus_def, map_add, map_mul, map_ofNat]; ring

/-- Second $D_\mu$-derivative of $\langle \chi_+(\mu), \chi_-(\mu) \rangle_-$ at $\mu = \cos\phi$
equals `abChosenSym2Minus` (`(489)–(490)`). -/
theorem iteratedDeriv_two_aknsPairMinus_abChi_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) :
    iteratedDeriv 2 (fun μ ↦ aknsPairMinus (abChiPlus φ μ t x) (abChiMinus φ μ t x))
      (Real.cos φ) = abChosenSym2Minus φ t x := by
  obtain ⟨h01, h11, hid⟩ := abChi_prod_iteratedDeriv_two hφ₀ hφ₁ t x
  have hc11 : ContDiffAt ℝ 2
      (fun μ ↦ starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) (Real.cos φ) :=
    Complex.conjCLE.contDiff.contDiffAt.comp (Real.cos φ) h11
  simp only [aknsPairMinus_def]
  rw [iteratedDeriv_const_mul (c := Complex.I) (h01.sub hc11),
    show (fun μ ↦ abChiPlus φ μ t x 0 * abChiMinus φ μ t x 0 -
      starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) =
      (fun μ ↦ abChiPlus φ μ t x 0 * abChiMinus φ μ t x 0) -
      (fun μ ↦ starRingEnd ℂ (abChiPlus φ μ t x 1 * abChiMinus φ μ t x 1)) from rfl,
    iteratedDeriv_sub h01 hc11, iteratedDeriv_two_conj h11, hid 0, hid 1]
  simp only [abChosenSym2Minus_def, aknsPairMinus_def, map_add, map_mul, map_ofNat]; ring

/-- First $D_\mu$-derivative of $\langle \tilde\phi(\mu), \tilde\phi(\mu) \rangle_+$ at $\mu = 0$
equals `abChosenSym3Plus` (`(491)–(492)`). -/
theorem deriv_aknsPairPlus_abBranchDressed_zero (φ t x : ℝ) :
    deriv (fun μ ↦ aknsPairPlus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x)) 0 =
      abChosenSym3Plus φ t x := by
  rw [(hasDerivAt_aknsPair (hasDerivAt_abBranchDressed_zero φ t x)
      (hasDerivAt_abBranchDressed_zero φ t x)).1.deriv,
    aknsPairPlus_comm (abBranchDressed φ 0 t x), abChosenSym3Plus_def, abBranchDressed₀_def]; ring

/-- First $D_\mu$-derivative of $\langle \tilde\phi(\mu), \tilde\phi(\mu) \rangle_-$ at $\mu = 0$
equals `abChosenSym3Minus` (`(491)–(492)`). -/
theorem deriv_aknsPairMinus_abBranchDressed_zero (φ t x : ℝ) :
    deriv (fun μ ↦ aknsPairMinus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x)) 0 =
      abChosenSym3Minus φ t x := by
  rw [(hasDerivAt_aknsPair (hasDerivAt_abBranchDressed_zero φ t x)
      (hasDerivAt_abBranchDressed_zero φ t x)).2.deriv,
    aknsPairMinus_comm (abBranchDressed φ 0 t x), abChosenSym3Minus_def, abBranchDressed₀_def]; ring

private lemma contDiff_one_abDarbouxProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t : ℝ) : ContDiff ℝ 1 (abDarbouxProfile φ t) := by
  rw [show abDarbouxProfile φ t = fun x ↦
      (((Complex.I * Real.sin φ) ^ 2 + (Real.cos φ : ℂ) ^ 2) *
          Real.cosh (akhmedievGrowth φ * t) +
        Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x) +
        2 * (Real.cos φ : ℂ) * (Complex.I * Real.sin φ) * Real.sinh (akhmedievGrowth φ * t)) *
        ((Real.cosh (akhmedievGrowth φ * t) -
          Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x))⁻¹) from
    funext fun x ↦ by rw [abDarbouxProfile_eq_explicit hφ₀ hφ₁ t x, div_eq_mul_inv]]
  have hterm : ContDiff ℝ 1 (fun x : ℝ ↦
      Complex.I * (Complex.I * (Real.sin φ : ℂ)) * (Real.sin (akhmedievWavenumber φ * x) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hnum : ContDiff ℝ 1 (fun x : ℝ ↦
      (((Complex.I * Real.sin φ) ^ 2 + (Real.cos φ : ℂ) ^ 2) * Real.cosh (akhmedievGrowth φ * t) +
        Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x) +
        2 * (Real.cos φ : ℂ) * (Complex.I * Real.sin φ) * Real.sinh (akhmedievGrowth φ * t))) :=
    (contDiff_const.add hterm).add contDiff_const
  have hden : ContDiff ℝ 1 (fun x : ℝ ↦ (Real.cosh (akhmedievGrowth φ * t) : ℂ) -
      Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x)) :=
    contDiff_const.sub hterm
  refine hnum.mul (hden.inv fun x ↦ ?_)
  have hpos := zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x
  rw [zsSpinorNormSq_akhmedievDarbouxSeed] at hpos
  rw [show (Real.cosh (akhmedievGrowth φ * t) : ℂ) -
      Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x) =
      ((Real.cosh (akhmedievGrowth φ * t) +
        Real.sin φ * Real.sin (akhmedievWavenumber φ * x) : ℝ) : ℂ) by
    simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring_nf; simp only [Complex.I_sq]; ring]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma contDiffAt_aknsPair_of {a b : ℝ × ℝ × ℝ → Fin 2 → ℂ} {p₀ : ℝ × ℝ × ℝ} {n : ℕ∞ω}
    (ha : ∀ i, ContDiffAt ℝ n (fun p ↦ a p i) p₀)
    (hb : ∀ i, ContDiffAt ℝ n (fun p ↦ b p i) p₀) :
    ContDiffAt ℝ n (fun p ↦ aknsPairPlus (a p) (b p)) p₀ ∧
      ContDiffAt ℝ n (fun p ↦ aknsPairMinus (a p) (b p)) p₀ := by
  have h0 : ContDiffAt ℝ n (fun p ↦ a p 0 * b p 0) p₀ := (ha 0).mul (hb 0)
  have h1 : ContDiffAt ℝ n (fun p ↦ starRingEnd ℂ (a p 1 * b p 1)) p₀ :=
    Complex.conjCLE.contDiff.contDiffAt.comp p₀ ((ha 1).mul (hb 1))
  refine ⟨by simpa only [aknsPairPlus_def] using h0.add h1,
    by simpa only [aknsPairMinus_def] using contDiffAt_const.mul (h0.sub h1)⟩

private lemma isLin_abChi_pair {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    (∀ᶠ μ in 𝓝 (Real.cos φ), IsLinearizedShiftedNLS (abDarbouxProfile φ)
        (fun t x ↦ aknsPairPlus (abChiPlus φ μ t x) (abChiMinus φ μ t x))) ∧
      (∀ᶠ μ in 𝓝 (Real.cos φ), IsLinearizedShiftedNLS (abDarbouxProfile φ)
        (fun t x ↦ aknsPairMinus (abChiPlus φ μ t x) (abChiMinus φ μ t x))) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), IsLinearizedShiftedNLS (abDarbouxProfile φ)
        (fun t x ↦ aknsPairPlus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x))) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), IsLinearizedShiftedNLS (abDarbouxProfile φ)
        (fun t x ↦ aknsPairMinus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x))) := by
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁; have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hμ] with μ hμ'
    exact isLinearizedShiftedNLS_aknsPairPlus (contDiff_one_abDarbouxProfile hφ₀ hφ₁)
      (isShiftedZSLaxEigenfunction_abChiPlus hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
      (isShiftedZSLaxEigenfunction_abChiMinus hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
  · filter_upwards [isOpen_Ioo.mem_nhds hμ] with μ hμ'
    exact isLinearizedShiftedNLS_aknsPairMinus (contDiff_one_abDarbouxProfile hφ₀ hφ₁)
      (isShiftedZSLaxEigenfunction_abChiPlus hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
      (isShiftedZSLaxEigenfunction_abChiMinus hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
  · filter_upwards [isOpen_Ioo.mem_nhds h0] with μ hμ'
    exact isLinearizedShiftedNLS_aknsPairPlus (contDiff_one_abDarbouxProfile hφ₀ hφ₁)
      (isShiftedZSLaxEigenfunction_abBranchDressed hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
      (isShiftedZSLaxEigenfunction_abBranchDressed hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
  · filter_upwards [isOpen_Ioo.mem_nhds h0] with μ hμ'
    exact isLinearizedShiftedNLS_aknsPairMinus (contDiff_one_abDarbouxProfile hφ₀ hφ₁)
      (isShiftedZSLaxEigenfunction_abBranchDressed hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)
      (isShiftedZSLaxEigenfunction_abBranchDressed hφ₀ hφ₁ ⟨hμ'.1.le, hμ'.2.le⟩)

/-- `abChosenSym1Plus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym1Plus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym1Plus φ) := by
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁
  rw [show abChosenSym1Plus φ = fun t x ↦
      deriv (fun μ ↦ aknsPairPlus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) from
    funext fun t ↦ funext fun x ↦ (deriv_aknsPairPlus_abChi_cos hφ₀ hφ₁ t x).symm]
  exact isLinearizedShiftedNLS_deriv_of_contDiffAt (fun t x ↦ (contDiffAt_aknsPair_of
    (contDiffAt_abChiPlus hφ₀ hφ₁ hμ t x 4) (contDiffAt_abChiMinus hφ₀ hφ₁ hμ t x 4)).1)
    (isLin_abChi_pair hφ₀ hφ₁).1

/-- `abChosenSym1Minus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym1Minus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym1Minus φ) := by
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁
  rw [show abChosenSym1Minus φ = fun t x ↦
      deriv (fun μ ↦ aknsPairMinus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) from
    funext fun t ↦ funext fun x ↦ (deriv_aknsPairMinus_abChi_cos hφ₀ hφ₁ t x).symm]
  exact isLinearizedShiftedNLS_deriv_of_contDiffAt (fun t x ↦ (contDiffAt_aknsPair_of
    (contDiffAt_abChiPlus hφ₀ hφ₁ hμ t x 4) (contDiffAt_abChiMinus hφ₀ hφ₁ hμ t x 4)).2)
    (isLin_abChi_pair hφ₀ hφ₁).2.1

/-- `abChosenSym2Plus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym2Plus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym2Plus φ) := by
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁
  rw [show abChosenSym2Plus φ = fun t x ↦ iteratedDeriv 2
      (fun μ ↦ aknsPairPlus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) from
    funext fun t ↦ funext fun x ↦ (iteratedDeriv_two_aknsPairPlus_abChi_cos hφ₀ hφ₁ t x).symm]
  refine isLinearizedShiftedNLS_iteratedDeriv_two_of_contDiffAt ?_ (isLin_abChi_pair hφ₀ hφ₁).1
  filter_upwards [isOpen_Ioo.mem_nhds hμ] with μ hμ' t x
  exact (contDiffAt_aknsPair_of (contDiffAt_abChiPlus hφ₀ hφ₁ hμ' t x 4)
    (contDiffAt_abChiMinus hφ₀ hφ₁ hμ' t x 4)).1

/-- `abChosenSym2Minus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym2Minus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym2Minus φ) := by
  have hμ := cos_mem_Ioo_of_Ioo hφ₀ hφ₁
  rw [show abChosenSym2Minus φ = fun t x ↦ iteratedDeriv 2
      (fun μ ↦ aknsPairMinus (abChiPlus φ μ t x) (abChiMinus φ μ t x)) (Real.cos φ) from
    funext fun t ↦ funext fun x ↦ (iteratedDeriv_two_aknsPairMinus_abChi_cos hφ₀ hφ₁ t x).symm]
  refine isLinearizedShiftedNLS_iteratedDeriv_two_of_contDiffAt ?_ (isLin_abChi_pair hφ₀ hφ₁).2.1
  filter_upwards [isOpen_Ioo.mem_nhds hμ] with μ hμ' t x
  exact (contDiffAt_aknsPair_of (contDiffAt_abChiPlus hφ₀ hφ₁ hμ' t x 4)
    (contDiffAt_abChiMinus hφ₀ hφ₁ hμ' t x 4)).2

/-- `abChosenSym3Plus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym3Plus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym3Plus φ) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  rw [show abChosenSym3Plus φ = fun t x ↦
      deriv (fun μ ↦ aknsPairPlus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x)) 0 from
    funext fun t ↦ funext fun x ↦ (deriv_aknsPairPlus_abBranchDressed_zero φ t x).symm]
  exact isLinearizedShiftedNLS_deriv_of_contDiffAt (fun t x ↦ (contDiffAt_aknsPair_of
    (contDiffAt_abBranchDressed hφ₀ hφ₁ h0 t x 4)
    (contDiffAt_abBranchDressed hφ₀ hφ₁ h0 t x 4)).1) (isLin_abChi_pair hφ₀ hφ₁).2.2.1

/-- `abChosenSym3Minus φ` solves the linearized shifted NLS equation around `abDarbouxProfile φ`. -/
theorem isLinearizedShiftedNLS_abChosenSym3Minus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abChosenSym3Minus φ) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  rw [show abChosenSym3Minus φ = fun t x ↦
      deriv (fun μ ↦ aknsPairMinus (abBranchDressed φ μ t x) (abBranchDressed φ μ t x)) 0 from
    funext fun t ↦ funext fun x ↦ (deriv_aknsPairMinus_abBranchDressed_zero φ t x).symm]
  exact isLinearizedShiftedNLS_deriv_of_contDiffAt (fun t x ↦ (contDiffAt_aknsPair_of
    (contDiffAt_abBranchDressed hφ₀ hφ₁ h0 t x 4)
    (contDiffAt_abBranchDressed hφ₀ hφ₁ h0 t x 4)).2) (isLin_abChi_pair hφ₀ hφ₁).2.2.2

/-! ### 2. Bilinear AKNS pairing algebra and trigonometric spinor reduction -/

private abbrev abC (φ : ℝ) : ℂ := (Real.cos φ : ℂ)
private abbrev abS (φ : ℝ) : ℂ := (Real.sin φ : ℂ)
private abbrev abCx (φ x : ℝ) : ℂ := (Real.cos (akhmedievWavenumber φ * x) : ℂ)
private abbrev abSx (φ x : ℝ) : ℂ := (Real.sin (akhmedievWavenumber φ * x) : ℂ)
private abbrev abCh (φ t : ℝ) : ℂ := (Real.cosh (akhmedievGrowth φ * t) : ℂ)
private abbrev abSh (φ t : ℝ) : ℂ := (Real.sinh (akhmedievGrowth φ * t) : ℂ)
private abbrev abD (φ t x : ℝ) : ℂ := abCh φ t + abS φ * abSx φ x

private lemma aknsPairPlus_add_left (a₁ a₂ b : Fin 2 → ℂ) :
    aknsPairPlus (a₁ + a₂) b = aknsPairPlus a₁ b + aknsPairPlus a₂ b := by
  simp only [aknsPairPlus_def, Pi.add_apply, add_mul, map_add]; ring
private lemma aknsPairPlus_add_right (a b₁ b₂ : Fin 2 → ℂ) :
    aknsPairPlus a (b₁ + b₂) = aknsPairPlus a b₁ + aknsPairPlus a b₂ := by
  rw [aknsPairPlus_comm, aknsPairPlus_add_left, aknsPairPlus_comm, aknsPairPlus_comm b₂]
private lemma aknsPairPlus_sub_left (a₁ a₂ b : Fin 2 → ℂ) :
    aknsPairPlus (a₁ - a₂) b = aknsPairPlus a₁ b - aknsPairPlus a₂ b := by
  simp only [aknsPairPlus_def, Pi.sub_apply, sub_mul, map_sub]; ring
private lemma aknsPairMinus_add_left (a₁ a₂ b : Fin 2 → ℂ) :
    aknsPairMinus (a₁ + a₂) b = aknsPairMinus a₁ b + aknsPairMinus a₂ b := by
  simp only [aknsPairMinus_def, Pi.add_apply, add_mul, map_add]; ring
private lemma aknsPairMinus_add_right (a b₁ b₂ : Fin 2 → ℂ) :
    aknsPairMinus a (b₁ + b₂) = aknsPairMinus a b₁ + aknsPairMinus a b₂ := by
  rw [aknsPairMinus_comm, aknsPairMinus_add_left, aknsPairMinus_comm, aknsPairMinus_comm b₂]
private lemma aknsPairMinus_sub_left (a₁ a₂ b : Fin 2 → ℂ) :
    aknsPairMinus (a₁ - a₂) b = aknsPairMinus a₁ b - aknsPairMinus a₂ b := by
  simp only [aknsPairMinus_def, Pi.sub_apply, sub_mul, map_sub]; ring

private lemma aknsPairPlus_smul_smul (α β : ℂ) (a b : Fin 2 → ℂ) :
    aknsPairPlus (α • a) (β • b) =
      (α * β + starRingEnd ℂ (α * β)) / 2 * aknsPairPlus a b -
      Complex.I * (α * β - starRingEnd ℂ (α * β)) / 2 * aknsPairMinus a b := by
  simp only [aknsPairPlus_def, aknsPairMinus_def, Pi.smul_apply, smul_eq_mul, map_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma aknsPairMinus_smul_smul (α β : ℂ) (a b : Fin 2 → ℂ) :
    aknsPairMinus (α • a) (β • b) =
      (α * β + starRingEnd ℂ (α * β)) / 2 * aknsPairMinus a b +
      Complex.I * (α * β - starRingEnd ℂ (α * β)) / 2 * aknsPairPlus a b := by
  simp only [aknsPairPlus_def, aknsPairMinus_def, Pi.smul_apply, smul_eq_mul, map_mul]; ring

private lemma aknsPairPlus_smul_left (α : ℂ) (a b : Fin 2 → ℂ) :
    aknsPairPlus (α • a) b = (α + starRingEnd ℂ α) / 2 * aknsPairPlus a b -
      Complex.I * (α - starRingEnd ℂ α) / 2 * aknsPairMinus a b := by
  simpa using aknsPairPlus_smul_smul α 1 a b

private lemma aknsPairMinus_smul_left (α : ℂ) (a b : Fin 2 → ℂ) :
    aknsPairMinus (α • a) b = (α + starRingEnd ℂ α) / 2 * aknsPairMinus a b +
      Complex.I * (α - starRingEnd ℂ α) / 2 * aknsPairPlus a b := by
  simpa using aknsPairMinus_smul_smul α 1 a b

private lemma pow_reduce_sq {a b : ℂ} (h : a ^ 2 = b) :
    a ^ 2 = b ∧ a ^ 3 = a * b ∧ a ^ 4 = b ^ 2 ∧ a ^ 5 = a * b ^ 2 ∧ a ^ 6 = b ^ 3 :=
  ⟨h, by rw [pow_succ, h]; ring, by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h],
   by rw [pow_succ, show a ^ 4 = (a ^ 2) ^ 2 by ring, h]; ring,
   by rw [show a ^ 6 = (a ^ 2) ^ 3 by ring, h]⟩

private lemma abTrig_conj (φ t x : ℝ) :
    starRingEnd ℂ (abC φ) = abC φ ∧ starRingEnd ℂ (abS φ) = abS φ ∧
      starRingEnd ℂ (abCx φ x) = abCx φ x ∧ starRingEnd ℂ (abSx φ x) = abSx φ x ∧
      starRingEnd ℂ (abCh φ t) = abCh φ t ∧ starRingEnd ℂ (abSh φ t) = abSh φ t ∧
      starRingEnd ℂ (abD φ t x) = abD φ t x := by
  simp only [abD, abC, abS, abCx, abSx, abCh, abSh, map_add, map_mul, Complex.conj_ofReal, and_self]

private lemma abCosSeed_pairings {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    let q := akhmedievDarbouxSeed φ t x; let r := abSeedR (Real.cos φ) t x
    let qc := zsSpinorConj q; let fr : Fin 2 → ℂ := ![-r 0, r 1]
    aknsPairPlus q qc = 0 ∧
      aknsPairMinus q qc = -4 * (abS φ * abCh φ t + abSx φ x - Complex.I * abC φ * abSh φ t) ∧
      aknsPairPlus q r = -4 * abCx φ x * (abC φ * abSh φ t + Complex.I * abS φ * abCh φ t) ∧
      aknsPairMinus q r = -4 * abSx φ x * (abC φ * abCh φ t + Complex.I * abS φ * abSh φ t) ∧
      aknsPairPlus qc r = 4 * abCx φ x ∧
      aknsPairMinus qc r = 4 * (abS φ * abSh φ t - Complex.I * abC φ * abCh φ t) ∧
      aknsPairPlus qc qc = 4 * abCx φ x * (abC φ * abCh φ t + Complex.I * abS φ * abSh φ t) ∧
      aknsPairMinus qc qc =
        -4 * Complex.I * (1 + abSx φ x * (abS φ * abCh φ t - Complex.I * abC φ * abSh φ t)) ∧
      aknsPairPlus fr qc = 4 * (abC φ * abCh φ t + Complex.I * abS φ * abSh φ t) ∧
      aknsPairMinus fr qc = -4 * Complex.I * abCx φ x ∧
      q 0 * (-starRingEnd ℂ (q 1)) =
        2 * Complex.I * (abS φ * abCh φ t + abSx φ x - Complex.I * abC φ * abSh φ t) ∧
      q 0 * starRingEnd ℂ (q 0) = 2 * (abC φ * abCx φ x + abCh φ t + abS φ * abSx φ x) := by
  intro q r qc fr; have hπ : φ ≤ Real.pi := by linarith [Real.pi_pos]
  let S := Complex.exp (Complex.I * φ / 2)
  let A := Complex.exp (Complex.I * ((akhmedievWavenumber φ * x / 2 : ℝ) : ℂ))
  let B := Complex.exp (-((akhmedievGrowth φ * t / 2 : ℝ) : ℂ))
  have hS : S ≠ 0 := Complex.exp_ne_zero _
  have hA : A ≠ 0 := Complex.exp_ne_zero _
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hSi : Complex.exp (-Complex.I * φ / 2) = S⁻¹ := by
    dsimp [S]; rw [← Complex.exp_neg]; congr 1; ring
  have hbd : Real.cos φ ∈ Icc (-1) 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hS1 : S⁻¹ ^ 2 = abC φ - Complex.I * abS φ := by
    have h := abCurveSMinus_sq hbd
    rw [abCurveSMinus_cos hφ₀.le hπ, hSi, abCurveLam_cos hφ₀.le hπ] at h; exact h
  have hS2 : S ^ 2 = abC φ + Complex.I * abS φ := by
    have h := abCurveSPlus_sq hbd
    rw [abCurveSPlus_cos hφ₀.le hπ, abCurveLam_cos hφ₀.le hπ] at h; exact h
  have he : Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) = A * B := by
    dsimp only [A, B]; rw [← Complex.exp_add, zsPlaneWavePhase_def, akhmedievWavenumber_def,
      akhmedievGrowth_eq_four_sin_cos]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf; simp only [Complex.I_sq]; ring
  have hq0 : q 0 = S⁻¹ * (A * B) + S * (A * B)⁻¹ := by
    simp only [q, akhmedievDarbouxSeed_def, Pi.add_apply, zsPlaneWaveSeedPlus_apply_zero,
      zsPlaneWaveSeedMinus_apply_zero, Complex.exp_neg, hSi, he]; rfl
  have hq1 : q 1 = S * (A * B) - S⁻¹ * (A * B)⁻¹ := by
    simp only [q, akhmedievDarbouxSeed_def, Pi.add_apply, zsPlaneWaveSeedPlus_apply_one,
      zsPlaneWaveSeedMinus_apply_one, Complex.exp_neg, hSi, he]; ring
  have hr0 : r 0 = S⁻¹ * (A * B) - S * (A * B)⁻¹ := by
    simp only [r, abSeedR_def, abSeedPlus_def, abSeedMinus_def, abCurveSMinus_cos hφ₀.le hπ,
      abCurveSPlus_cos hφ₀.le hπ, abCurveLam_cos hφ₀.le hπ, Pi.sub_apply,
      zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedMinus_apply_zero, Complex.exp_neg, hSi, he]
    rfl
  have hr1 : r 1 = S * (A * B) + S⁻¹ * (A * B)⁻¹ := by
    simp only [r, abSeedR_def, abSeedPlus_def, abSeedMinus_def, abCurveSMinus_cos hφ₀.le hπ,
      abCurveSPlus_cos hφ₀.le hπ, abCurveLam_cos hφ₀.le hπ, Pi.sub_apply,
      zsPlaneWaveSeedPlus_apply_one, zsPlaneWaveSeedMinus_apply_one, Complex.exp_neg, hSi, he]
    ring
  have hce {z : ℂ} (hz : starRingEnd ℂ z = -z) : starRingEnd ℂ (Complex.exp z) = (Complex.exp z)⁻¹
    := by rw [← Complex.exp_conj, hz, Complex.exp_neg]
  have hcS : starRingEnd ℂ S = S⁻¹ := hce (by simp [Complex.conj_I, map_ofNat]; ring)
  have hcA : starRingEnd ℂ A = A⁻¹ := hce (by simp [Complex.conj_I, map_ofNat])
  have hcB : starRingEnd ℂ B = B := by
    dsimp [B]; rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  have hA1 : A ^ 2 = abCx φ x + abSx φ x * Complex.I := by
    dsimp [A, abCx, abSx]; rw [← Complex.exp_nat_mul, show (2 : ℕ) *
      (Complex.I * ↑(akhmedievWavenumber φ * x / 2)) =
      ((akhmedievWavenumber φ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  have hA2 : A⁻¹ ^ 2 = abCx φ x - abSx φ x * Complex.I := by
    rw [← hcA, ← map_pow, hA1]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hB1 : B ^ 2 = ((Real.exp (-(akhmedievGrowth φ * t)) : ℝ) : ℂ) := by
    dsimp [B]; rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hB2 : B⁻¹ ^ 2 = ((Real.exp (akhmedievGrowth φ * t) : ℝ) : ℂ) := by
    rw [inv_pow, hB1, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have hcx : abCx φ x = (A ^ 2 + A⁻¹ ^ 2) / 2 := by rw [hA1, hA2]; ring
  have hsx : abSx φ x = (A ^ 2 - A⁻¹ ^ 2) / (2 * Complex.I) := by
    rw [hA1, hA2]; field_simp [Complex.I_ne_zero]; ring
  have hch : abCh φ t = (B⁻¹ ^ 2 + B ^ 2) / 2 := by
    dsimp [abCh]; rw [hB1, hB2, Real.cosh_eq]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hsh : abSh φ t = (B⁻¹ ^ 2 - B ^ 2) / 2 := by
    dsimp [abSh]; rw [hB1, hB2, Real.sinh_eq]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  have hc : abC φ = (S ^ 2 + S⁻¹ ^ 2) / 2 := by rw [hS1, hS2]; ring
  have hs : abS φ = (S ^ 2 - S⁻¹ ^ 2) / (2 * Complex.I) := by
    rw [hS1, hS2]; field_simp [Complex.I_ne_zero]; ring
  have hq0c : starRingEnd ℂ (q 0) = S * (A⁻¹ * B) + S⁻¹ * (A * B⁻¹) := by
    rw [hq0]; simp only [map_add, map_mul, map_inv₀, mul_inv, hcS, hcA, hcB, inv_inv]
  have hq1c : starRingEnd ℂ (q 1) = S⁻¹ * (A⁻¹ * B) - S * (A * B⁻¹) := by
    rw [hq1]; simp only [map_sub, map_mul, map_inv₀, mul_inv, hcS, hcA, hcB, inv_inv]
  have hr1c : starRingEnd ℂ (r 1) = S⁻¹ * (A⁻¹ * B) + S * (A * B⁻¹) := by
    rw [hr1]; simp only [map_add, map_mul, map_inv₀, mul_inv, hcS, hcA, hcB, inv_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [aknsPairPlus_def, aknsPairMinus_def, qc, fr, zsSpinorConj_apply_zero,
      zsSpinorConj_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
      starRingEnd_self_apply]
    simp only [hq0c, hq1c, hr1c]
    simp only [hq0, hr0, hcx, hsx, hch, hsh, hc, hs]
    field_simp [hS, hA, hB, Complex.I_ne_zero]
    first | (ring; done) | (ring_nf; simp only [Complex.I_sq]; ring)

private lemma abCosh_sinh_two_phase (φ t x : ℝ) :
    let θ := zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x
    Complex.cosh (2 * θ) = abCx φ x * abCh φ t - Complex.I * abSx φ x * abSh φ t ∧
      Complex.sinh (2 * θ) = -abCx φ x * abSh φ t + Complex.I * abSx φ x * abCh φ t := by
  intro θ
  have h2θ : 2 * θ = ((akhmedievWavenumber φ * x : ℝ) : ℂ) * Complex.I -
      ((akhmedievGrowth φ * t : ℝ) : ℂ) := by
    dsimp [θ]; rw [zsPlaneWavePhase_def, akhmedievWavenumber_def, akhmedievGrowth_eq_four_sin_cos]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring_nf; simp only [Complex.I_sq]; ring
  rw [h2θ, Complex.cosh_sub, Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  exact ⟨by ring, by ring⟩

private lemma abDenom_pos_helper {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    0 < Real.cosh (akhmedievGrowth φ * t) + Real.sin φ * Real.sin (akhmedievWavenumber φ * x) := by
  have h := zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x
  rw [zsSpinorNormSq_akhmedievDarbouxSeed] at h; linarith

private lemma abTrig_relations {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abD φ t x ≠ 0 ∧ abS φ ≠ 0 ∧ abC φ ≠ 0 ∧ abS φ ^ 2 = 1 - abC φ ^ 2 ∧
      abSx φ x ^ 2 = 1 - abCx φ x ^ 2 ∧ abSh φ t ^ 2 = abCh φ t ^ 2 - 1 ∧
      (akhmedievWavenumber φ : ℂ) = 2 * abC φ ∧
      (akhmedievGrowth φ : ℂ) = 4 * abS φ * abC φ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [abD, abCh, abS, abSx, ← Complex.ofReal_mul, ← Complex.ofReal_add] using
      Complex.ofReal_ne_zero.mpr (abDenom_pos_helper hφ₀ hφ₁ t x).ne'
  · exact Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  · exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  · have h : abS φ ^ 2 + abC φ ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq φ
    linear_combination h
  · have h : abSx φ x ^ 2 + abCx φ x ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (akhmedievWavenumber φ * x)
    linear_combination h
  · have h : abCh φ t ^ 2 - abSh φ t ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (akhmedievGrowth φ * t)
    linear_combination -h
  · rw [akhmedievWavenumber_def]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  · rw [akhmedievGrowth_eq_four_sin_cos]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma abPhaseDeriv_real_imag {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abPhaseDeriv₁ (Real.cos φ) t x = 2 * (abC φ ^ 2 - abS φ ^ 2) / abS φ * t + Complex.I * x ∧
      abPhaseDeriv₂ (Real.cos φ) t = 2 * (3 * abC φ / abS φ + abC φ ^ 3 / abS φ ^ 3) * t := by
  have hs := (abTrig_relations hφ₀ hφ₁ t x).2.1
  rw [abPhaseDeriv₁_def, abPhaseDeriv₂_def, abCurveLam_cos hφ₀.le (by linarith [Real.pi_pos])]
  refine ⟨?_, ?_⟩ <;> field_simp [hs, Complex.I_ne_zero] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

private lemma abChiMinus₀_scaled {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abChiMinus₀ φ t x = (2 * Complex.I * abS φ * abC φ / abD φ t x) •
      zsSpinorConj (akhmedievDarbouxSeed φ t x) := by
  rw [abChiMinus₀_eq hφ₀.le (by linarith [Real.pi_pos]), zsSpinorNormSq_akhmedievDarbouxSeed]
  congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [show 8 * (Complex.I * abS φ) * abC φ = 4 * (2 * Complex.I * abS φ * abC φ) by ring,
    mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]

/-! Shared polynomial numerators in `(c, s, cx, sx, ch, sh)` for pairings and chosen symmetries. -/

private def polyM00Ps (c s cx ch sh : ℂ) : ℂ := -16 * s * c ^ 2 * cx * (c * ch + Complex.I * s * sh)
private def polyM00Ms (c s sx ch sh : ℂ) : ℂ :=
  16 * Complex.I * s * c ^ 2 * (1 + sx * (s * ch - Complex.I * c * sh))
private def polyM10P (c s cx ch sh : ℂ) : ℂ := 8 * c ^ 3 * cx * (c * ch + Complex.I * s * sh)
private def polyM10M (c s cx sx ch sh : ℂ) : ℂ :=
  8 * c ^ 2 * (ch + s * sx) * (s * sh - Complex.I * c * ch) +
    8 * Complex.I * s * c * (s + sx * ch) * (1 + sx * (s * ch - Complex.I * c * sh)) +
    8 * s * c * cx * sh * cx * (c * ch + Complex.I * s * sh)
private def polyB00P (c s cx ch sh : ℂ) : ℂ :=
  c ^ 2 * ((Complex.I * c * ch - Complex.I * s * cx - s * sh) ^ 2 +
    (-c * ch - s * cx - Complex.I * s * sh) ^ 2)
private def polyB00M (c s cx ch sh : ℂ) : ℂ :=
  Complex.I * c ^ 2 * ((Complex.I * c * ch - Complex.I * s * cx - s * sh) ^ 2 -
    (-c * ch - s * cx - Complex.I * s * sh) ^ 2)
private def polyP10P (c s cx sx ch sh : ℂ) : ℂ :=
  2 * s * c * sx * sh * (4 * cx * (c * ch + Complex.I * s * sh)) +
    2 * s * c * cx * ch * (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh)))
private def polyP10M (c s cx sx ch sh : ℂ) : ℂ :=
  2 * c ^ 2 * (ch + s * sx) * (-4 * (s * ch + sx - Complex.I * c * sh)) +
    2 * s * c * sx * sh * (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh))) -
    2 * s * c * cx * ch * (4 * cx * (c * ch + Complex.I * s * sh))
private def polyP20Ps (c s cx sx ch sh : ℂ) : ℂ :=
  -2 * c ^ 2 * (ch + s * sx) * (-4 * Complex.I * cx) +
    2 * c ^ 2 * sx * sh * (4 * cx * (c * ch + Complex.I * s * sh)) +
    2 * c ^ 2 * cx * ch * (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh)))
private def polyP20Ms2 (c s cx sx ch sh : ℂ) : ℂ :=
  2 * c * (ch + s * sx) * (-4 * (s * ch + sx - Complex.I * c * sh)) -
    (-2 * c ^ 2 * (ch + s * sx) * s) * (4 * (c * ch + Complex.I * s * sh)) +
    2 * c ^ 2 * sx * sh * s * (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh))) -
    2 * c ^ 2 * cx * ch * s * (4 * cx * (c * ch + Complex.I * s * sh))
private def polyP11Ps2 (c s cx sx ch sh : ℂ) : ℂ :=
  -c ^ 2 * (ch + s * sx) ^ 2 * (-4 * cx * (c * sh + Complex.I * s * ch)) +
    c * cx * sh * (ch + s * sx) * s * (-4 * (s * ch + sx - Complex.I * c * sh)) -
    c * sx * sh * (ch + s * sx) * s * (4 * cx) -
    c * cx * ch * (ch + s * sx) * s * (4 * (s * sh - Complex.I * c * ch)) +
    (-cx ^ 2 * ch * sh + sx * sh * (s + sx * ch)) * s ^ 2 *
      (4 * cx * (c * ch + Complex.I * s * sh)) +
    (cx * ch * (s + sx * ch) + cx * sx * sh ^ 2) * s ^ 2 *
      (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh)))
private def polyP11Ms2 (c s cx sx ch sh : ℂ) : ℂ :=
  -c ^ 2 * (ch + s * sx) ^ 2 * (-4 * sx * (c * ch + Complex.I * s * sh)) +
    c * (s + sx * ch) * (ch + s * sx) * s * (-4 * (s * ch + sx - Complex.I * c * sh)) -
    c * sx * sh * (ch + s * sx) * s * (4 * (s * sh - Complex.I * c * ch)) +
    c * cx * ch * (ch + s * sx) * s * (4 * cx) +
    (-cx ^ 2 * ch * sh + sx * sh * (s + sx * ch)) * s ^ 2 *
      (-4 * Complex.I * (1 + sx * (s * ch - Complex.I * c * sh))) -
    (cx * ch * (s + sx * ch) + cx * sx * sh ^ 2) * s ^ 2 *
      (4 * cx * (c * ch + Complex.I * s * sh))
private def polyB10P (c s cx sx ch sh : ℂ) : ℂ :=
  -s * (s * ch + sx - Complex.I * c * sh) *
      (c * (Complex.I * c * ch - Complex.I * s * cx - s * sh)) +
    (-Complex.I * (ch + s * sx + s * c * cx)) * (c * (-c * ch - s * cx - Complex.I * s * sh))

private lemma abBranchDressed₁_split {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abBranchDressed₁ φ t x =
      ![-abS φ * (abS φ * abCh φ t + abSx φ x - Complex.I * abC φ * abSh φ t) / abD φ t x,
        Complex.I * (abD φ t x + abS φ * abC φ * abCx φ x) / abD φ t x] +
        (Complex.I * x - 2 * t) • abBranchDressed₀ φ t x := by
  have hD := (abTrig_relations hφ₀ hφ₁ t x).1
  rw [abBranchDressed₁_def, abBranchDressed₀_def, abBranchDressed_def, abCurveLam_zero,
    abBranchSeed_zero, Matrix.mulVec_add, Matrix.mulVec_smul]; congr 1
  have hq_norm : (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ) = 4 * abD φ t x := by
    rw [zsSpinorNormSq_akhmedievDarbouxSeed]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hD4 : (4 : ℂ) * abD φ t x ≠ 0 := mul_ne_zero (by norm_num) hD
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp1, hp2⟩ := abCosSeed_pairings hφ₀ hφ₁ t x
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      zsDarbouxMatrix_zero_zero, zsDarbouxMatrix_zero_one, zsDarbouxProj_zero_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one, hq_norm]
    have htmp : -(akhmedievDarbouxSeed φ t x 0 * starRingEnd ℂ (akhmedievDarbouxSeed φ t x 1)) =
        2 * Complex.I * (abS φ * abCh φ t + abSx φ x - Complex.I * abC φ * abSh φ t) := by
      linear_combination hp1
    rw [htmp]; field_simp [hD, hD4]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      zsDarbouxMatrix_one_zero, zsDarbouxMatrix_one_one, zsDarbouxProj_one_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one, hq_norm,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hp2]
    field_simp [hD, hD4]; ring

private lemma abBranchDressed₀_pairings {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    aknsPairPlus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) =
        polyB00P (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 ∧
      aknsPairMinus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) =
        polyB00M (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 := by
  have hD := (abTrig_relations hφ₀ hφ₁ t x).1
  have hDconj := (abTrig_conj φ t x).2.2.2.2.2.2
  have hD_eq : abCh φ t - Complex.I * (Complex.I * abS φ) * abSx φ x = abD φ t x := by
    ring_nf; simp only [Complex.I_sq]; ring
  have htrig := abBranchDressed_zero_eq_trig hφ₀ hφ₁ t x; dsimp only at htrig; rw [hD_eq] at htrig
  have h0 : abBranchDressed₀ φ t x 0 = abC φ / abD φ t x *
      (Complex.I * abC φ * abCh φ t - Complex.I * abS φ * abCx φ x - abS φ * abSh φ t) := by
    rw [htrig]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have h1c : starRingEnd ℂ (abBranchDressed₀ φ t x 1) = abC φ / abD φ t x *
      (-abC φ * abCh φ t - abS φ * abCx φ x - Complex.I * abS φ * abSh φ t) := by
    rw [htrig]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [map_mul, map_div₀, map_add, map_neg, hDconj, Complex.conj_ofReal, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; ring
  refine ⟨?_, ?_⟩ <;>
    (simp only [aknsPairPlus_def, aknsPairMinus_def, polyB00P, polyB00M, map_mul, h0, h1c];
      field_simp [hD])

private lemma abChiMinus_pairings {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) =
        abS φ * polyM00Ps (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 ∧
      aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) =
        abS φ * polyM00Ms (abC φ) (abS φ) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 ∧
      aknsPairPlus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) =
        polyM10P (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 ∧
      aknsPairMinus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) =
        polyM10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 := by
  obtain ⟨hD, hs_ne, _, hs2, _, hsh2, _, _⟩ := abTrig_relations hφ₀ hφ₁ t x
  obtain ⟨hcC, hsC, hcxC, hsxC, hchC, hshC, hDC⟩ := abTrig_conj φ t x
  obtain ⟨_, _, _, _, hqcrP, hqcrM, hqcqcP, hqcqcM, _, _, _, _⟩ := abCosSeed_pairings hφ₀ hφ₁ t x
  have hcm0 := abChiMinus₀_scaled hφ₀ hφ₁ t x
  have hcm1 : abChiMinus₁ φ t x = (abC φ / (Complex.I * abS φ)) • abSeedR (Real.cos φ) t x +
      ((Complex.I * abS φ + Complex.sinh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
        (Real.cos φ) t x)) / abD φ t x) • zsSpinorConj (akhmedievDarbouxSeed φ t x) := by
    rw [abChiMinus₁_def, zsSpinorNormSq_akhmedievDarbouxSeed]
    congr 2; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
    rw [mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]
  have hsh2p := (abCosh_sinh_two_phase φ t x).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcm0, aknsPairPlus_smul_smul, hqcqcP]
    simp only [polyM00Ps, map_mul, map_div₀, map_ofNat, hcC, hsC, hDC, Complex.conj_I]
    field_simp [hD]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  · rw [hcm0, aknsPairMinus_smul_smul, hqcqcM]
    simp only [polyM00Ms, map_mul, map_div₀, map_ofNat, hcC, hsC, hDC, Complex.conj_I]
    field_simp [hD]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  · rw [hcm1, hcm0, aknsPairPlus_add_left, aknsPairPlus_smul_smul, aknsPairPlus_smul_smul,
      aknsPairPlus_comm (abSeedR _ _ _), hqcrP, hqcqcP, hqcqcM, hsh2p]
    simp only [polyM10P, map_add, map_mul, map_div₀, map_neg, map_ofNat, hcC, hsC, hcxC, hsxC,
      hchC, hshC, hDC, Complex.conj_I]
    field_simp [hD, hs_ne, Complex.I_ne_zero]
    obtain ⟨hs2', hs3', _, _, _⟩ := pow_reduce_sq hs2
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, hs2', hs3', hsh2]; ring
  · rw [hcm1, hcm0, aknsPairMinus_add_left, aknsPairMinus_smul_smul, aknsPairMinus_smul_smul,
      aknsPairMinus_comm (abSeedR _ _ _), hqcrM, hqcqcP, hqcqcM, hsh2p]
    simp only [polyM10M, map_add, map_mul, map_div₀, map_neg, map_ofNat, hcC, hsC, hcxC, hsxC,
      hchC, hshC, hDC, Complex.conj_I]
    field_simp [hD, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring

/-! ### 3. Explicit $t = 0$ secular-coefficient identities (`\eqref{-}` and `\eqref{+}`) -/

private lemma abZeroTimeDenom_eq {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    (1 : ℂ) - Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x) =
        1 + (Real.sin φ : ℂ) * Real.sin (akhmedievWavenumber φ * x) ∧
      (1 : ℂ) + (Real.sin φ : ℂ) * Real.sin (akhmedievWavenumber φ * x) ≠ 0 := by
  have heq : (1 : ℂ) - Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x) =
      1 + (Real.sin φ : ℂ) * Real.sin (akhmedievWavenumber φ * x) := by
    ring_nf; simp only [Complex.I_sq]; ring
  have hpos := abDenom_pos_helper hφ₀ hφ₁ 0 x; rw [mul_zero, Real.cosh_zero] at hpos
  exact ⟨heq, by simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
    Complex.ofReal_ne_zero.mpr hpos.ne'⟩

/-- Secular coefficient `(520)` at $t = 0$ for $\langle \chi_-^{(0)}, \chi_-^{(0)} \rangle_-$. -/
theorem aknsPairMinus_abChiMinus₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairMinus (abChiMinus₀ φ 0 x) (abChiMinus₀ φ 0 x) =
      -16 * Complex.I * lam1 ^ 2 * mu1 ^ 2 / (1 - Complex.I * lam1 * Real.sin (k * x)) := by
  intro lam1 mu1 k; obtain ⟨hDeq, hDne⟩ := abZeroTimeDenom_eq hφ₀ hφ₁ x
  have h := (abChiMinus_pairings hφ₀ hφ₁ 0 x).2.1
  simp only [polyM00Ms, abD, abCh, abSh, abS, abC, abSx, mul_zero, Real.cosh_zero, Real.sinh_zero,
    Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; rw [hDeq]; field_simp [hDne]; ring_nf
  simp only [Complex.I_sq]; ring

/-- Secular coefficient `(521)–(522)` at $t = 0$ for
$\langle \chi_-^{(1)}, \chi_-^{(0)} \rangle_-$. -/
theorem aknsPairMinus_abChiMinus₁_abChiMinus₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairMinus (abChiMinus₁ φ 0 x) (abChiMinus₀ φ 0 x) =
      -8 * Complex.I * mu1 * (2 * mu1 ^ 2 - 1 + Complex.I * lam1 * Real.sin (k * x)) /
        (1 - Complex.I * lam1 * Real.sin (k * x)) := by
  intro lam1 mu1 k; obtain ⟨hDeq, hDne⟩ := abZeroTimeDenom_eq hφ₀ hφ₁ x
  have hcs : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  have h := (abChiMinus_pairings hφ₀ hφ₁ 0 x).2.2.2
  simp only [polyM10M, abD, abCh, abSh, abS, abC, abSx, abCx, mul_zero, Real.cosh_zero,
    Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; rw [hDeq]; field_simp [hDne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq; grind

/-- Secular coefficient `(523)` at $t = 0$ for
$\langle \tilde\phi^{(0)}, \tilde\phi^{(0)} \rangle_-$. -/
theorem aknsPairMinus_abBranchDressed₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairMinus (abBranchDressed₀ φ 0 x) (abBranchDressed₀ φ 0 x) =
      -2 * Complex.I * mu1 ^ 2 * (1 + Complex.I * lam1 * Real.sin (k * x)) /
        (1 - Complex.I * lam1 * Real.sin (k * x)) := by
  intro lam1 mu1 k; obtain ⟨hDeq, hDne⟩ := abZeroTimeDenom_eq hφ₀ hφ₁ x
  have hcs : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  have htr : (Real.sin (k * x) : ℂ) ^ 2 + (Real.cos (k * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (k * x)
  have h := (abBranchDressed₀_pairings hφ₀ hφ₁ 0 x).2
  simp only [polyB00M, abD, abCh, abSh, abS, abC, abSx, abCx, mul_zero, Real.cosh_zero,
    Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; rw [hDeq]; field_simp [hDne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq; grind

/-- Secular coefficient `(529)` at $t = 0$ for $\langle \chi_-^{(0)}, \chi_-^{(0)} \rangle_+$. -/
theorem aknsPairPlus_abChiMinus₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairPlus (abChiMinus₀ φ 0 x) (abChiMinus₀ φ 0 x) =
      16 * lam1 ^ 2 * mu1 ^ 3 * Real.cos (k * x) /
        (1 - Complex.I * lam1 * Real.sin (k * x)) ^ 2 := by
  intro lam1 mu1 k; have h := (abChiMinus_pairings hφ₀ hφ₁ 0 x).1
  simp only [polyM00Ps, abD, abCh, abSh, abS, abC, abSx, abCx, mul_zero, Real.cosh_zero,
    Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; congr 1
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring_nf; simp only [Complex.I_sq, Complex.I_pow_four]; ring

/-- Secular coefficient `(530)` at $t = 0$ for
$\langle \chi_-^{(1)}, \chi_-^{(0)} \rangle_+$. -/
theorem aknsPairPlus_abChiMinus₁_abChiMinus₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairPlus (abChiMinus₁ φ 0 x) (abChiMinus₀ φ 0 x) =
      8 * mu1 ^ 4 * Real.cos (k * x) / (1 - Complex.I * lam1 * Real.sin (k * x)) ^ 2 := by
  intro lam1 mu1 k; have h := (abChiMinus_pairings hφ₀ hφ₁ 0 x).2.2.1
  simp only [polyM10P, abD, abCh, abSh, abS, abC, abSx, abCx, mul_zero, Real.cosh_zero,
    Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; congr 1
  · ring
  · ring_nf; simp only [Complex.I_sq, Complex.I_pow_four]; ring

/-- Secular coefficient `(531)` at $t = 0$ for
$\langle \tilde\phi^{(0)}, \tilde\phi^{(0)} \rangle_+$. -/
theorem aknsPairPlus_abBranchDressed₀_zero_time {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (x : ℝ) :
    let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    let k := akhmedievWavenumber φ
    aknsPairPlus (abBranchDressed₀ φ 0 x) (abBranchDressed₀ φ 0 x) =
      -4 * Complex.I * lam1 * mu1 ^ 3 * Real.cos (k * x) /
        (1 - Complex.I * lam1 * Real.sin (k * x)) ^ 2 := by
  intro lam1 mu1 k; have h := (abBranchDressed₀_pairings hφ₀ hφ₁ 0 x).1
  simp only [polyB00P, abD, abCh, abSh, abS, abC, abSx, abCx, mul_zero, Real.cosh_zero,
    Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero] at h
  rw [h]; dsimp only [lam1, mu1, k]; congr 1
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring_nf; simp only [Complex.I_sq, Complex.I_pow_four]; ring

/-! ### 4. Darboux linear combinations, closed-form identifications, and erratum counterexample -/

/-- Darboux linear combination for $\mathrm{Sym}_1$ (`(538)–(539)`):
$2 \sin^2\phi (\cos\phi \cdot \mathrm{Sym}_{2,+} - 4 \mathrm{Sym}_{1,+} - 8 \mathrm{Sym}_{3,+})$. -/
def abSym1Darboux (φ t x : ℝ) : ℂ :=
  2 * (Real.sin φ : ℂ) ^ 2 *
    ((Real.cos φ : ℂ) * abChosenSym2Plus φ t x - 4 * abChosenSym1Plus φ t x -
      8 * abChosenSym3Plus φ t x)
lemma abSym1Darboux_def (φ t x : ℝ) :
    abSym1Darboux φ t x = 2 * (Real.sin φ : ℂ) ^ 2 *
      ((Real.cos φ : ℂ) * abChosenSym2Plus φ t x - 4 * abChosenSym1Plus φ t x -
        8 * abChosenSym3Plus φ t x) := by rfl

/-- Exact printed Darboux combination `(571)–(572)` for $\mathrm{Sym}_2$ (contains a sign error
before $2 m_0 / l_0^2$ and fails spatial periodicity; see `abSym2Printed_not_periodic_erratum`). -/
def abSym2Printed (φ t x : ℝ) : ℂ :=
  2 * (Real.sin φ : ℂ) ^ 2 *
    (abChosenSym2Minus φ t x - (2 * Real.cos φ / Real.sin φ ^ 2 : ℂ) * abChosenSym1Minus φ t x)
lemma abSym2Printed_def (φ t x : ℝ) :
    abSym2Printed φ t x = 2 * (Real.sin φ : ℂ) ^ 2 *
      (abChosenSym2Minus φ t x -
        (2 * Real.cos φ / Real.sin φ ^ 2 : ℂ) * abChosenSym1Minus φ t x) := by rfl

/-- Repaired Darboux combination for $\mathrm{Sym}_2$ cancelling the secular $x$-term and matching
`abSym2Closed` identically (`abSym2Darboux_eq_abSym2Closed`). -/
def abSym2Darboux (φ t x : ℝ) : ℂ :=
  -(2 * (Real.sin φ : ℂ) ^ 2) *
    (abChosenSym2Minus φ t x + (2 * Real.cos φ / Real.sin φ ^ 2 : ℂ) * abChosenSym1Minus φ t x)
lemma abSym2Darboux_def (φ t x : ℝ) :
    abSym2Darboux φ t x = -(2 * (Real.sin φ : ℂ) ^ 2) *
      (abChosenSym2Minus φ t x +
        (2 * Real.cos φ / Real.sin φ ^ 2 : ℂ) * abChosenSym1Minus φ t x) := by rfl

private lemma trig_hyp_multiples (u v : ℝ) :
    Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 ∧
      Real.sin (2 * u) = 2 * Real.sin u * Real.cos u ∧
      Real.cos (3 * u) = 4 * Real.cos u ^ 3 - 3 * Real.cos u ∧
      Real.sin (3 * u) = 3 * Real.sin u - 4 * Real.sin u ^ 3 ∧
      Real.cosh (2 * v) = 2 * Real.cosh v ^ 2 - 1 ∧
      Real.sinh (2 * v) = 2 * Real.sinh v * Real.cosh v ∧
      Real.cosh (3 * v) = 4 * Real.cosh v ^ 3 - 3 * Real.cosh v ∧
      Real.sinh (3 * v) = 4 * Real.sinh v ^ 3 + 3 * Real.sinh v := by
  have hc2 : Real.cosh (2 * v) = 2 * Real.cosh v ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add]; linear_combination -Real.cosh_sq_sub_sinh_sq v
  have hs2 : Real.sinh (2 * v) = 2 * Real.sinh v * Real.cosh v := by
    rw [two_mul, Real.sinh_add]; ring
  have hc3 : Real.cosh (3 * v) = 4 * Real.cosh v ^ 3 - 3 * Real.cosh v := by
    rw [show 3 * v = 2 * v + v by ring, Real.cosh_add, hc2, hs2]
    linear_combination -2 * Real.cosh v * Real.cosh_sq_sub_sinh_sq v
  have hs3 : Real.sinh (3 * v) = 4 * Real.sinh v ^ 3 + 3 * Real.sinh v := by
    rw [show 3 * v = 2 * v + v by ring, Real.sinh_add, hc2, hs2]
    linear_combination 4 * Real.sinh v * Real.cosh_sq_sub_sinh_sq v
  exact ⟨Real.cos_two_mul u, Real.sin_two_mul u, Real.cos_three_mul u, Real.sin_three_mul u,
    hc2, hs2, hc3, hs3⟩

private lemma abChosenSym_decomp {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    let r1 : ℂ := 2 * (abC φ ^ 2 - abS φ ^ 2) / abS φ
    let r2 : ℂ := 2 * (3 * abC φ / abS φ + abC φ ^ 3 / abS φ ^ 3)
    abChosenSym1Plus φ t x =
        polyP10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 +
          r1 * t * aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) +
          x * aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) ∧
      abChosenSym1Minus φ t x =
        polyP10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 +
          r1 * t * aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) -
          x * aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) ∧
      abChosenSym2Plus φ t x =
        (polyP20Ps (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
            (abS φ * abD φ t x ^ 2) +
          2 * polyP11Ps2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
            (abS φ ^ 2 * abD φ t x ^ 2)) +
          (4 * r1 * aknsPairPlus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) +
            r2 * aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)) * t +
          4 * x * aknsPairMinus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) ∧
      abChosenSym2Minus φ t x =
        (polyP20Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
            (abS φ ^ 2 * abD φ t x ^ 2) +
          2 * polyP11Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
            (abS φ ^ 2 * abD φ t x ^ 2)) +
          (4 * r1 * aknsPairMinus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) +
            r2 * aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)) * t -
          4 * x * aknsPairPlus (abChiMinus₁ φ t x) (abChiMinus₀ φ t x) ∧
      abChosenSym3Plus φ t x =
        2 * (polyB10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
            abD φ t x ^ 2) -
          4 * t * aknsPairPlus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) +
          2 * x * aknsPairMinus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) := by
  intro r1 r2
  obtain ⟨hD_ne, hs_ne, _, _, _, _, _, _⟩ := abTrig_relations hφ₀ hφ₁ t x
  obtain ⟨hcC, hsC, hcxC, hsxC, hchC, hshC, hDC⟩ := abTrig_conj φ t x
  obtain ⟨hqqcP, hqqcM, hqrP, hqrM, hqcrP, hqcrM, hqcqcP, hqcqcM, hfrqcP, hfrqcM, _, _⟩ :=
    abCosSeed_pairings hφ₀ hφ₁ t x
  obtain ⟨hch2, hsh2⟩ := abCosh_sinh_two_phase φ t x
  obtain ⟨hph1, hph2⟩ := abPhaseDeriv_real_imag hφ₀ hφ₁ t x
  set q := akhmedievDarbouxSeed φ t x; set r := abSeedR (Real.cos φ) t x
  set qc := zsSpinorConj q; set fr : Fin 2 → ℂ := ![-r 0, r 1]
  have hnorm_eq : (zsSpinorNormSq q : ℂ) = 4 * abD φ t x := by
    rw [zsSpinorNormSq_akhmedievDarbouxSeed]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hcm0 := abChiMinus₀_scaled hφ₀ hφ₁ t x
  have hcm1 : abChiMinus₁ φ t x = (abC φ / (Complex.I * abS φ)) • r +
      ((Complex.I * abS φ + Complex.sinh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
        (Real.cos φ) t x)) / abD φ t x) • qc := by
    rw [abChiMinus₁_def, hnorm_eq]; congr 2; rw [mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]
  set cp1Per : Fin 2 → ℂ := (abC φ / (Complex.I * abS φ)) • q +
      (Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) /
        abD φ t x) • qc
  have hcp1 : abChiPlus₁ φ t x = cp1Per + abPhaseDeriv₁ (Real.cos φ) t x • abChiMinus₀ φ t x := by
    rw [abChiPlus₁_def, hnorm_eq]; congr 1; congr 1; congr 1
    rw [mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]
  set cp2Per : Fin 2 → ℂ := (-(1 / (Complex.I * abS φ) ^ 3)) • q +
      (abC φ / (Complex.I * abS φ) ^ 2) • fr -
      (abC φ * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) /
        ((Complex.I * abS φ) ^ 2 * abD φ t x)) • qc
  have hcp2 : abChiPlus₂ φ t x = cp2Per + (2 * abPhaseDeriv₁ (Real.cos φ) t x) • abChiMinus₁ φ t x +
      abPhaseDeriv₂ (Real.cos φ) t • abChiMinus₀ φ t x := by
    rw [abChiPlus₂_def, hnorm_eq]; congr 2; congr 1; congr 1
    rw [show 4 * abC φ * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ)
        t x) = 4 * (abC φ * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
        (Real.cos φ) t x)) by ring,
      show (Complex.I * abS φ) ^ 2 * (4 * abD φ t x) =
        4 * ((Complex.I * abS φ) ^ 2 * abD φ t x) by ring,
      mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]
  obtain ⟨hI2, hI3, hI4, hI5, hI6⟩ := pow_reduce_sq Complex.I_sq
  have hp10P_eq : aknsPairPlus cp1Per (abChiMinus₀ φ t x) =
      polyP10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 := by
    rw [hcm0, aknsPairPlus_add_left, aknsPairPlus_smul_smul, aknsPairPlus_smul_smul, hqqcP, hqcqcP,
      hqcqcM, hch2]
    simp only [polyP10P, map_sub, map_mul, map_div₀, map_ofNat, hcC, hsC, hcxC, hsxC, hchC, hshC,
      hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [hI2, hI3, hI4]; ring
  have hp10M_eq : aknsPairMinus cp1Per (abChiMinus₀ φ t x) =
      polyP10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 := by
    rw [hcm0, aknsPairMinus_add_left, aknsPairMinus_smul_smul, aknsPairMinus_smul_smul, hqqcM,
      hqcqcP, hqcqcM, hch2]
    simp only [polyP10M, map_sub, map_mul, map_div₀, map_ofNat, hcC, hsC, hcxC, hsxC, hchC, hshC,
      hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [hI2, hI3, hI4]; ring
  have hp20P_eq : aknsPairPlus cp2Per (abChiMinus₀ φ t x) =
      polyP20Ps (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
        (abS φ * abD φ t x ^ 2) := by
    rw [hcm0, aknsPairPlus_sub_left, aknsPairPlus_add_left, aknsPairPlus_smul_smul,
      aknsPairPlus_smul_smul, aknsPairPlus_smul_smul, hqqcP, hfrqcP, hfrqcM, hqcqcP, hqcqcM, hch2]
    simp only [polyP20Ps, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_ofNat, hcC,
      hsC, hcxC, hsxC, hchC, hshC, hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring
  have hp20M_eq : aknsPairMinus cp2Per (abChiMinus₀ φ t x) =
      polyP20Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
        (abS φ ^ 2 * abD φ t x ^ 2) := by
    rw [hcm0, aknsPairMinus_sub_left, aknsPairMinus_add_left, aknsPairMinus_smul_smul,
      aknsPairMinus_smul_smul, aknsPairMinus_smul_smul, hqqcM, hfrqcP, hfrqcM, hqcqcP, hqcqcM, hch2]
    simp only [polyP20Ms2, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_ofNat, hcC,
      hsC, hcxC, hsxC, hchC, hshC, hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [hI2, hI3, hI4]; ring
  have hp11P_eq : aknsPairPlus cp1Per (abChiMinus₁ φ t x) =
      polyP11Ps2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
        (abS φ ^ 2 * abD φ t x ^ 2) := by
    rw [hcm1, aknsPairPlus_add_left, aknsPairPlus_add_right, aknsPairPlus_add_right,
      aknsPairPlus_smul_smul, aknsPairPlus_smul_smul, aknsPairPlus_smul_smul,
      aknsPairPlus_smul_smul, hqrP, hqqcP, hqqcM, hqcrP, hqcrM, hqcqcP, hqcqcM, hch2, hsh2]
    simp only [polyP11Ps2, map_add, map_sub, map_mul, map_div₀, map_neg, hcC, hsC, hcxC, hsxC, hchC,
      hshC, hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [hI2, hI3, hI4, hI5, hI6]; ring
  have hp11M_eq : aknsPairMinus cp1Per (abChiMinus₁ φ t x) =
      polyP11Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) /
        (abS φ ^ 2 * abD φ t x ^ 2) := by
    rw [hcm1, aknsPairMinus_add_left, aknsPairMinus_add_right, aknsPairMinus_add_right,
      aknsPairMinus_smul_smul, aknsPairMinus_smul_smul, aknsPairMinus_smul_smul,
      aknsPairMinus_smul_smul, hqrM, hqqcP, hqqcM, hqcrP, hqcrM, hqcqcP, hqcqcM, hch2, hsh2]
    simp only [polyP11Ms2, map_add, map_sub, map_mul, map_div₀, map_neg, hcC, hsC, hcxC, hsxC, hchC,
      hshC, hDC, Complex.conj_I]
    field_simp [hD_ne, hs_ne, Complex.I_ne_zero]; ring_nf
    simp only [hI2, hI3, hI4, hI5, hI6]; ring
  have hbr10_eq : aknsPairPlus (abBranchDressed₁ φ t x) (abBranchDressed₀ φ t x) =
      polyB10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 -
        2 * t * aknsPairPlus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) +
        x * aknsPairMinus (abBranchDressed₀ φ t x) (abBranchDressed₀ φ t x) := by
    rw [abBranchDressed₁_split hφ₀ hφ₁, aknsPairPlus_add_left, aknsPairPlus_smul_left]
    have hper : aknsPairPlus
        ![-abS φ * (abS φ * abCh φ t + abSx φ x - Complex.I * abC φ * abSh φ t) / abD φ t x,
          Complex.I * (abD φ t x + abS φ * abC φ * abCx φ x) / abD φ t x]
        (abBranchDressed₀ φ t x) =
        polyB10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) / abD φ t x ^ 2 := by
      have htrig := abBranchDressed_zero_eq_trig hφ₀ hφ₁ t x
      have hDeq' : abCh φ t - Complex.I * (Complex.I * abS φ) * abSx φ x = abD φ t x := by
        ring_nf; simp only [Complex.I_sq]; ring
      dsimp only at htrig; rw [hDeq'] at htrig
      simp only [aknsPairPlus_def, Matrix.cons_val_one, Matrix.cons_val_zero, htrig,
        Pi.smul_apply, smul_eq_mul, polyB10P]
      simp only [map_mul, map_div₀, map_add, map_neg, hDC, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hD_ne]; ring_nf; simp only [hI2, hI3]; ring
    rw [hper]; simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring_nf; simp only [hI2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abChosenSym1Plus_def, hcp1, aknsPairPlus_add_left, hp10P_eq, aknsPairPlus_smul_left, hph1]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hcC, hsC,
      Complex.conj_ofReal, Complex.conj_I]
    dsimp only [r1]; field_simp [hs_ne]; ring_nf; simp only [hI2]; ring
  · rw [abChosenSym1Minus_def, hcp1, aknsPairMinus_add_left, hp10M_eq, aknsPairMinus_smul_left,
      hph1]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hcC, hsC,
      Complex.conj_ofReal, Complex.conj_I]
    dsimp only [r1]; field_simp [hs_ne]; ring_nf; simp only [hI2]; ring
  · rw [abChosenSym2Plus_def, hcp2, hcp1, aknsPairPlus_add_left, aknsPairPlus_add_left,
      aknsPairPlus_add_left, hp20P_eq, hp11P_eq, aknsPairPlus_smul_left, aknsPairPlus_smul_left,
      aknsPairPlus_smul_left, hph1, hph2, aknsPairPlus_comm (abChiMinus₀ φ t x) (abChiMinus₁ φ t x),
      aknsPairMinus_comm (abChiMinus₀ φ t x) (abChiMinus₁ φ t x)]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hcC, hsC,
      Complex.conj_ofReal, Complex.conj_I]
    dsimp only [r1, r2]; field_simp [hs_ne]; ring_nf; simp only [hI2]; ring
  · rw [abChosenSym2Minus_def, hcp2, hcp1, aknsPairMinus_add_left, aknsPairMinus_add_left,
      aknsPairMinus_add_left, hp20M_eq, hp11M_eq, aknsPairMinus_smul_left, aknsPairMinus_smul_left,
      aknsPairMinus_smul_left, hph1, hph2,
      aknsPairPlus_comm (abChiMinus₀ φ t x) (abChiMinus₁ φ t x),
      aknsPairMinus_comm (abChiMinus₀ φ t x) (abChiMinus₁ φ t x)]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, hcC, hsC,
      Complex.conj_ofReal, Complex.conj_I]
    dsimp only [r1, r2]; field_simp [hs_ne]; ring_nf; simp only [hI2]; ring
  · rw [abChosenSym3Plus_def, hbr10_eq]; ring

private lemma abSym1_poly_parts {c s cx sx ch sh : ℂ}
    (hs2 : s ^ 2 = 1 - c ^ 2) (hsx2 : sx ^ 2 = 1 - cx ^ 2) (hsh2 : sh ^ 2 = ch ^ 2 - 1) :
    let k := 2 * c; let σ := 4 * s * c
    let c2x := 2 * cx ^ 2 - 1; let c3x := 4 * cx ^ 3 - 3 * cx; let s2x := 2 * sx * cx
    let ch2 := 2 * ch ^ 2 - 1; let ch3 := 4 * ch ^ 3 - 3 * ch
    let sh2 := 2 * sh * ch; let sh3 := 4 * sh ^ 3 + 3 * sh
    (2 * s ^ 2 * (4 * c * polyM10M c s cx sx ch sh - 4 * s * polyM00Ms c s sx ch sh -
        16 * polyB00M c s cx ch sh) = 0) ∧
      (16 * (2 * (c * (8 * s * (c ^ 2 - s ^ 2) * polyM10P c s cx ch sh +
            2 * (3 * c * s ^ 2 + c ^ 3) * polyM00Ps c s cx ch sh) -
          8 * s ^ 2 * (c ^ 2 - s ^ 2) * polyM00Ps c s cx ch sh +
          32 * s ^ 2 * polyB00P c s cx ch sh)) =
        192 * Complex.I * k ^ 4 * cx * sh - 80 * Complex.I * k ^ 6 * cx * sh +
          8 * Complex.I * k ^ 8 * cx * sh + 48 * k ^ 4 * σ * cx * ch -
          8 * k ^ 6 * σ * cx * ch) ∧
      (16 * (2 * (c * (s * polyP20Ps c s cx sx ch sh + 2 * polyP11Ps2 c s cx sx ch sh) -
          4 * s ^ 2 * polyP10P c s cx sx ch sh - 16 * s ^ 2 * polyB10P c s cx sx ch sh)) =
        16 * k ^ 2 * c3x * sh - 8 * k ^ 4 * c3x * sh + k ^ 6 * c3x * sh + 24 * k ^ 4 * cx * sh -
          k ^ 6 * cx * sh + 32 * k ^ 2 * σ * sh2 - 8 * k ^ 4 * σ * sh2 - 48 * k ^ 2 * cx * sh3 +
          16 * k ^ 4 * cx * sh3 - 64 * k ^ 2 * cx * sh - 32 * k * σ * s2x * sh2 +
          8 * k ^ 3 * σ * s2x * sh2 - 64 * Complex.I * k * s2x +
          Complex.I * k ^ 4 * σ * c3x * ch - Complex.I * k ^ 4 * σ * cx * ch +
          48 * Complex.I * k ^ 3 * s2x - 8 * Complex.I * k ^ 5 * s2x - 4 * Complex.I * k ^ 6 * c2x -
          64 * Complex.I * k ^ 2 * c2x - 48 * Complex.I * k ^ 4 * ch2 +
          32 * Complex.I * k ^ 4 * c2x + 64 * Complex.I * k ^ 2 * ch2 +
          8 * Complex.I * k ^ 6 * ch2 - 64 * Complex.I * σ * cx * ch -
          16 * Complex.I * σ * cx * ch3 - 64 * Complex.I * k * s2x * ch2 +
          48 * Complex.I * k ^ 3 * s2x * ch2 - 8 * Complex.I * k ^ 5 * s2x * ch2 +
          16 * Complex.I * σ * c3x * ch - 128 * Complex.I * k ^ 2 + 48 * Complex.I * k ^ 4 -
          4 * Complex.I * k ^ 6 + 16 * Complex.I * k ^ 2 * σ * cx * ch3 +
          40 * Complex.I * k ^ 2 * σ * cx * ch - 8 * Complex.I * k ^ 2 * σ * c3x * ch) := by
  obtain ⟨hs2', hs3', hs4', hs5', hs6'⟩ := pow_reduce_sq hs2
  obtain ⟨hsx2', _, _, _, _⟩ := pow_reduce_sq hsx2
  obtain ⟨hsh2', hsh3', _, _, _⟩ := pow_reduce_sq hsh2
  refine ⟨?_, ?_, ?_⟩
  · simp only [polyM10M, polyM00Ms, polyB00M]
    ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, hs2', hs3', hs4', hs5', hsx2', hsh2']
    ring
  · simp only [polyM10P, polyM00Ps, polyB00P]
    ring_nf; simp only [Complex.I_sq, hs2', hs3', hs4', hs5', hs6', hsh2']; ring
  · simp only [polyP20Ps, polyP11Ps2, polyP10P, polyB10P]
    ring_nf; simp only [Complex.I_sq, hs2', hs3', hs4', hs5', hsx2', hsh2', hsh3']; ring

private lemma abSym2_poly_parts {c s cx sx ch sh : ℂ}
    (hs2 : s ^ 2 = 1 - c ^ 2) (hsx2 : sx ^ 2 = 1 - cx ^ 2) (hsh2 : sh ^ 2 = ch ^ 2 - 1) :
    let k := 2 * c; let σ := 4 * s * c
    let c2x := 2 * cx ^ 2 - 1; let s3x := 3 * sx - 4 * sx ^ 3
    let ch2 := 2 * ch ^ 2 - 1; let ch3 := 4 * ch ^ 3 - 3 * ch
    let sh2 := 2 * sh * ch; let sh3 := 4 * sh ^ 3 + 3 * sh
    (4 * s ^ 2 * polyM10P c s cx ch sh + 2 * c * s * polyM00Ps c s cx ch sh = 0) ∧
      (32 * c * (-2 * (8 * s * (c ^ 2 - s ^ 2) * polyM10M c s cx sx ch sh +
          (2 * (3 * c * s ^ 2 + c ^ 3) + 4 * c * (c ^ 2 - s ^ 2)) *
            polyM00Ms c s sx ch sh)) =
        512 * k ^ 2 * σ * sx * sh + 256 * Complex.I * k * σ * ch2 -
          2176 * Complex.I * k ^ 4 * sx * ch - 416 * k ^ 4 * σ * sx * sh +
          48 * k ^ 6 * σ * sx * sh + 608 * Complex.I * k ^ 6 * sx * ch -
          48 * Complex.I * k ^ 8 * sx * ch + 2048 * Complex.I * k ^ 2 * sx * ch +
          64 * Complex.I * k ^ 5 * σ + 64 * k ^ 7 * sh2 - 256 * Complex.I * k ^ 3 * σ * ch2 +
          192 * Complex.I * k ^ 3 * σ * c2x - 32 * Complex.I * k ^ 5 * σ * c2x -
          256 * Complex.I * k * σ * c2x - 512 * Complex.I * k ^ 3 * σ +
          64 * Complex.I * k ^ 5 * σ * ch2 + 512 * Complex.I * k * σ + 512 * k ^ 3 * sh2 -
          384 * k ^ 5 * sh2) ∧
      (32 * c * (-2 * (polyP20Ms2 c s cx sx ch sh + 2 * polyP11Ms2 c s cx sx ch sh +
          2 * c * polyP10M c s cx sx ch sh)) =
        -64 * k * σ * c2x * ch2 + 16 * k ^ 3 * σ * c2x * ch2 + 128 * k * σ -
          32 * k ^ 2 * s3x * ch - 64 * k * σ * c2x + 128 * k * σ * ch2 + 640 * k ^ 2 * sx * ch +
          96 * k ^ 2 * sx * ch3 - 112 * k ^ 4 * sx * ch + 6 * k ^ 6 * sx * ch +
          16 * k ^ 4 * s3x * ch - 2 * k ^ 6 * s3x * ch - 32 * k ^ 4 * sx * ch3 +
          16 * k ^ 3 * σ * c2x + 128 * Complex.I * k * sh2 - 128 * Complex.I * k ^ 3 * sh2 -
          128 * Complex.I * k * c2x * sh2 - 32 * Complex.I * σ * s3x * sh +
          96 * Complex.I * k ^ 3 * c2x * sh2 - 16 * Complex.I * k ^ 5 * c2x * sh2 +
          128 * Complex.I * σ * sx * sh + 32 * Complex.I * σ * sx * sh3 -
          2 * Complex.I * k ^ 4 * σ * s3x * sh + 16 * Complex.I * k ^ 2 * σ * s3x * sh -
          80 * Complex.I * k ^ 2 * σ * sx * sh + 6 * Complex.I * k ^ 4 * σ * sx * sh -
          32 * Complex.I * k ^ 2 * σ * sx * sh3) := by
  obtain ⟨hs2', hs3', hs4', hs5', hs6'⟩ := pow_reduce_sq hs2
  obtain ⟨hsx2', hsx3', _, _, _⟩ := pow_reduce_sq hsx2
  obtain ⟨hsh2', hsh3', _, _, _⟩ := pow_reduce_sq hsh2
  refine ⟨by simp only [polyM10P, polyM00Ps]; ring, ?_, ?_⟩
  · simp only [polyM10M, polyM00Ms]
    ring_nf; simp only [Complex.I_sq, hs2', hs3', hs4', hs5', hs6', hsx2', hsh2']; ring
  · simp only [polyP20Ms2, polyP11Ms2, polyP10M]
    ring_nf; simp only [Complex.I_sq, hs2', hs3', hs4', hsx2', hsx3', hsh2', hsh3']; ring

/-- Exact algebraic identification `abSym1Darboux φ t x = abSym1Closed φ t x` for all
$0 < \phi < \pi / 2$ and $(t, x) \in \mathbb{R}^2$ (`(538)–(564)`). -/
theorem abSym1Darboux_eq_abSym1Closed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abSym1Darboux φ t x = abSym1Closed φ t x := by
  obtain ⟨hD, hs, hc, hs2, hsx2, hsh2, hk_eq, hσ_eq⟩ := abTrig_relations hφ₀ hφ₁ t x
  obtain ⟨hs1P, _, hs2P, _, hs3P⟩ := abChosenSym_decomp hφ₀ hφ₁ t x
  obtain ⟨hm00P, hm00M, hm10P, hm10M⟩ := abChiMinus_pairings hφ₀ hφ₁ t x
  obtain ⟨hb00P, hb00M⟩ := abBranchDressed₀_pairings hφ₀ hφ₁ t x
  obtain ⟨hc2x, hs2x, hc3x, _, hch2, hsh2', hch3, hsh3⟩ :=
    trig_hyp_multiples (akhmedievWavenumber φ * x) (akhmedievGrowth φ * t)
  obtain ⟨hx, ht, h0⟩ := abSym1_poly_parts hs2 hsx2 hsh2
  have hden : (abSymDenom φ t x : ℂ) = 16 * (akhmedievWavenumber φ : ℂ) * abD φ t x ^ 2 := by
    rw [abSymDenom_eq_sixteen_mul_sq]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hk_ne : (akhmedievWavenumber φ : ℂ) ≠ 0 := by rw [hk_eq]; exact mul_ne_zero two_ne_zero hc
  have hRHS : abSym1Closed φ t x = abSym1Numer φ t x / (16 * abD φ t x ^ 2) := by
    rw [abSym1Closed_def, hden, show 16 * (akhmedievWavenumber φ : ℂ) * abD φ t x ^ 2 =
      (akhmedievWavenumber φ : ℂ) * (16 * abD φ t x ^ 2) by ring, mul_div_mul_left _ _ hk_ne]
  rw [hRHS]; refine (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))).mpr ?_
  have hL : abSym1Darboux φ t x * (16 * abD φ t x ^ 2) =
      16 * (2 * (abC φ * (abS φ * polyP20Ps (abC φ) (abS φ) (abCx φ x) (abSx φ x)
              (abCh φ t) (abSh φ t) +
            2 * polyP11Ps2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t)) -
          4 * abS φ ^ 2 * polyP10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) -
          16 * abS φ ^ 2 * polyB10P (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t))) +
        (t : ℂ) * (16 * (2 * (abC φ * (8 * abS φ * (abC φ ^ 2 - abS φ ^ 2) *
              polyM10P (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) +
            2 * (3 * abC φ * abS φ ^ 2 + abC φ ^ 3) *
              polyM00Ps (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t)) -
          8 * abS φ ^ 2 * (abC φ ^ 2 - abS φ ^ 2) *
            polyM00Ps (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) +
          32 * abS φ ^ 2 * polyB00P (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t)))) +
        16 * (x : ℂ) * (2 * abS φ ^ 2 * (4 * abC φ *
            polyM10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) -
          4 * abS φ * polyM00Ms (abC φ) (abS φ) (abSx φ x) (abCh φ t) (abSh φ t) -
          16 * polyB00M (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t))) := by
    rw [abSym1Darboux_def, hs1P, hs2P, hs3P, hm00P, hm00M, hm10P, hm10M, hb00P, hb00M]
    field_simp [hD, hs]; ring
  rw [hL, hx, ht, h0, abSym1Numer_def]; dsimp only
  rw [show 2 * akhmedievWavenumber φ * x = 2 * (akhmedievWavenumber φ * x) by ring,
    show 3 * akhmedievWavenumber φ * x = 3 * (akhmedievWavenumber φ * x) by ring,
    show 2 * akhmedievGrowth φ * t = 2 * (akhmedievGrowth φ * t) by ring,
    show 3 * akhmedievGrowth φ * t = 3 * (akhmedievGrowth φ * t) by ring,
    hc2x, hs2x, hc3x, hch2, hsh2', hch3, hsh3]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one, hk_eq, hσ_eq]; ring

/-- Exact algebraic identification `abSym2Darboux φ t x = abSym2Closed φ t x` for all
$0 < \phi < \pi / 2$ and $(t, x) \in \mathbb{R}^2$ (`(576)–(597)`). -/
theorem abSym2Darboux_eq_abSym2Closed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abSym2Darboux φ t x = abSym2Closed φ t x := by
  obtain ⟨hD, hs, hc, hs2, hsx2, hsh2, hk_eq, hσ_eq⟩ := abTrig_relations hφ₀ hφ₁ t x
  obtain ⟨_, hs1M, _, hs2M, _⟩ := abChosenSym_decomp hφ₀ hφ₁ t x
  obtain ⟨hm00P, hm00M, hm10P, hm10M⟩ := abChiMinus_pairings hφ₀ hφ₁ t x
  obtain ⟨hc2x, _, _, hs3x, hch2, hsh2', hch3, hsh3⟩ :=
    trig_hyp_multiples (akhmedievWavenumber φ * x) (akhmedievGrowth φ * t)
  obtain ⟨hx, ht, h0⟩ := abSym2_poly_parts hs2 hsx2 hsh2
  have hden : (abSymDenom φ t x : ℂ) = 32 * abC φ * abD φ t x ^ 2 := by
    rw [abSymDenom_eq_sixteen_mul_sq]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat,
      hk_eq]; ring
  rw [abSym2Closed_def, hden]
  refine (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 hD))).mpr ?_
  have hL : abSym2Darboux φ t x * (32 * abC φ * abD φ t x ^ 2) =
      32 * abC φ * (-2 * (polyP20Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) +
          2 * polyP11Ms2 (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) +
          2 * abC φ * polyP10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t))) +
        (t : ℂ) * (32 * abC φ * (-2 * (8 * abS φ * (abC φ ^ 2 - abS φ ^ 2) *
            polyM10M (abC φ) (abS φ) (abCx φ x) (abSx φ x) (abCh φ t) (abSh φ t) +
          (2 * (3 * abC φ * abS φ ^ 2 + abC φ ^ 3) + 4 * abC φ * (abC φ ^ 2 - abS φ ^ 2)) *
            polyM00Ms (abC φ) (abS φ) (abSx φ x) (abCh φ t) (abSh φ t)))) +
        64 * abC φ * (x : ℂ) * (4 * abS φ ^ 2 *
            polyM10P (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t) +
          2 * abC φ * abS φ * polyM00Ps (abC φ) (abS φ) (abCx φ x) (abCh φ t) (abSh φ t)) := by
    rw [abSym2Darboux_def, hs1M, hs2M, hm00P, hm00M, hm10P, hm10M]
    field_simp [hD, hs]; ring
  rw [hL, hx, ht, h0, abSym2Numer_def]; dsimp only
  rw [show 2 * akhmedievWavenumber φ * x = 2 * (akhmedievWavenumber φ * x) by ring,
    show 3 * akhmedievWavenumber φ * x = 3 * (akhmedievWavenumber φ * x) by ring,
    show 2 * akhmedievGrowth φ * t = 2 * (akhmedievGrowth φ * t) by ring,
    show 3 * akhmedievGrowth φ * t = 3 * (akhmedievGrowth φ * t) by ring,
    hc2x, hs3x, hch2, hsh2', hch3, hsh3]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one, hk_eq, hσ_eq]; ring

/-- **Erratum counterexample for `(571)–(572)`**: the printed combination `abSym2Printed` (with
`-(2 m_0 / l_0^2)` instead of `+(2 m_0 / l_0^2)`) fails spatial $(\pi / \cos\phi)$-periodicity at
$\phi = \pi / 4, t = 0$. -/
theorem abSym2Printed_not_periodic_erratum :
    ¬ Function.Periodic (abSym2Printed (Real.pi / 4) 0) (Real.pi / Real.cos (Real.pi / 4)) := by
  set φ := Real.pi / 4; set L := Real.pi / Real.cos φ
  have hφ₀ : 0 < φ := by positivity
  have hφ₁ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  have hsin : (Real.sin φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  intro hper; have h0 := hper 0; rw [zero_add] at h0
  have hrel (x : ℝ) : abSym2Printed φ 0 x =
      -abSym2Closed φ 0 x - 8 * (Real.cos φ : ℂ) * abChosenSym1Minus φ 0 x := by
    rw [← abSym2Darboux_eq_abSym2Closed hφ₀ hφ₁, abSym2Printed_def, abSym2Darboux_def]
    field_simp [hsin]; ring
  rw [hrel L, hrel 0, show abSym2Closed φ 0 L = abSym2Closed φ 0 0 from by
    simpa only [zero_add] using periodic_abSym2Closed hcos 0 0] at h0
  have h1 : abChosenSym1Minus φ 0 L = abChosenSym1Minus φ 0 0 :=
    mul_left_cancel₀ (a := (8 : ℂ) * (Real.cos φ : ℂ))
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hcos)) (by linear_combination -h0)
  have hL : akhmedievWavenumber φ * L = 2 * Real.pi := by
    rw [akhmedievWavenumber_def]; dsimp only [L]; field_simp [hcos]
  rw [(abChosenSym_decomp hφ₀ hφ₁ 0 L).2.1, (abChosenSym_decomp hφ₀ hφ₁ 0 0).2.1] at h1
  simp only [abD, abCh, abSh, abCx, abSx, mul_zero, Real.cosh_zero, Real.sinh_zero, hL,
    Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, add_zero, sub_zero] at h1
  rw [show aknsPairPlus (abChiMinus₀ φ 0 L) (abChiMinus₀ φ 0 L) =
      aknsPairPlus (abChiMinus₀ φ 0 0) (abChiMinus₀ φ 0 0) from by
    simpa only [zero_add] using
      periodic_aknsPairPlus_abChiMinus₀ hφ₀.le (by linarith [Real.pi_pos]) hcos 0 0] at h1
  have hm00_ne : aknsPairPlus (abChiMinus₀ φ 0 0) (abChiMinus₀ φ 0 0) ≠ 0 := by
    rw [aknsPairPlus_abChiMinus₀_zero_time hφ₀ hφ₁ 0]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, one_pow, div_one, mul_one]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero hsin)))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hcos))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hcos)) hm00_ne
    (by linear_combination -h1)

/-! ### 5. Main linearized NLS PDE theorems (`\eqref{Sym1}`–`\eqref{Sym2bis}`) -/

/-- `abSym1Closed φ` solves the background-shifted linearized NLS equation around
`abDarbouxProfile φ` for every $0 < \phi < \pi / 2$ (`\eqref{Sym1}`). -/
theorem isLinearizedShiftedNLS_abSym1Closed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abSym1Closed φ) := by
  have hcomb : IsLinearizedShiftedNLS (abDarbouxProfile φ)
      ((2 * Real.sin φ ^ 2) • ((Real.cos φ • abChosenSym2Plus φ) -
        ((4 : ℝ) • abChosenSym1Plus φ) - ((8 : ℝ) • abChosenSym3Plus φ))) :=
    (((isLinearizedShiftedNLS_abChosenSym2Plus hφ₀ hφ₁).real_smul _).sub
      ((isLinearizedShiftedNLS_abChosenSym1Plus hφ₀ hφ₁).real_smul 4) |>.sub
      ((isLinearizedShiftedNLS_abChosenSym3Plus hφ₀ hφ₁).real_smul 8)).real_smul _
  convert hcomb using 1; ext t x
  rw [← abSym1Darboux_eq_abSym1Closed hφ₀ hφ₁, abSym1Darboux_def]
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- `abSym2Closed φ` solves the background-shifted linearized NLS equation around
`abDarbouxProfile φ` for every $0 < \phi < \pi / 2$ (`\eqref{Sym2}`). -/
theorem isLinearizedShiftedNLS_abSym2Closed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abDarbouxProfile φ) (abSym2Closed φ) := by
  have hcomb : IsLinearizedShiftedNLS (abDarbouxProfile φ)
      ((-(2 * Real.sin φ ^ 2)) • (abChosenSym2Minus φ +
        (2 * Real.cos φ / Real.sin φ ^ 2) • abChosenSym1Minus φ)) :=
    ((isLinearizedShiftedNLS_abChosenSym2Minus hφ₀ hφ₁).add
      ((isLinearizedShiftedNLS_abChosenSym1Minus hφ₀ hφ₁).real_smul _)).real_smul _
  convert hcomb using 1; ext t x
  rw [← abSym2Darboux_eq_abSym2Closed hφ₀ hφ₁, abSym2Darboux_def]
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- `abOddSym1 φ` solves the background-shifted linearized NLS equation around the spatially even
Akhmediev breather `abEvenProfile φ` for every $0 < \phi < \pi / 2$ (`\eqref{Sym1bis}`). -/
theorem isLinearizedShiftedNLS_abOddSym1 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abEvenProfile φ) (abOddSym1 φ) := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  have hu : (fun t x ↦ abDarbouxProfile φ t (x - (Real.pi / Real.cos φ) / 4)) =
      abEvenProfile φ :=
    funext fun t ↦ funext fun x ↦ by
      rw [abDarbouxProfile_shift_quarter_period hφ₀ hφ₁,
        abEvenProfile_eq_akhmedievShiftedBreather hcos]
  have hshift := (isLinearizedShiftedNLS_abSym1Closed hφ₀ hφ₁).translate_space
    ((Real.pi / Real.cos φ) / 4)
  rw [hu] at hshift
  convert hshift.oddPart_of_even (abEvenProfile_even φ) using 1
  ext t x; exact (abOddSym1_eq_oddPart_shift hcos t x).symm

/-- `abEvenSym2 φ` solves the background-shifted linearized NLS equation around the spatially even
Akhmediev breather `abEvenProfile φ` for every $0 < \phi < \pi / 2$ (`\eqref{Sym2bis}`). -/
theorem isLinearizedShiftedNLS_abEvenSym2 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedShiftedNLS (abEvenProfile φ) (abEvenSym2 φ) := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  have hu : (fun t x ↦ abDarbouxProfile φ t (x - (Real.pi / Real.cos φ) / 4)) =
      abEvenProfile φ :=
    funext fun t ↦ funext fun x ↦ by
      rw [abDarbouxProfile_shift_quarter_period hφ₀ hφ₁,
        abEvenProfile_eq_akhmedievShiftedBreather hcos]
  have hw : (fun t x ↦ abSym2Closed φ t (x - (Real.pi / Real.cos φ) / 4)) = abEvenSym2 φ :=
    funext fun t ↦ funext fun x ↦ abEvenSym2_eq_shift hcos t x
  simpa only [hu, hw] using
    (isLinearizedShiftedNLS_abSym2Closed hφ₀ hφ₁).translate_space ((Real.pi / Real.cos φ) / 4)

/-- Unshifted focusing cubic NLS linearization for `abSym1Closed φ` (`\eqref{Sym1}`). -/
theorem isLinearizedNLS_nlsPhaseGauge_abSym1Closed {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedNLS (nlsPhaseGauge 2 (abDarbouxProfile φ)) (nlsPhaseGauge 2 (abSym1Closed φ)) :=
  isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_abSym1Closed hφ₀ hφ₁)

/-- Unshifted focusing cubic NLS linearization for `abSym2Closed φ` (`\eqref{Sym2}`). -/
theorem isLinearizedNLS_nlsPhaseGauge_abSym2Closed {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedNLS (nlsPhaseGauge 2 (abDarbouxProfile φ)) (nlsPhaseGauge 2 (abSym2Closed φ)) :=
  isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_abSym2Closed hφ₀ hφ₁)

/-- Unshifted focusing cubic NLS linearization for `abOddSym1 φ` (`\eqref{Sym1bis}`). -/
theorem isLinearizedNLS_nlsPhaseGauge_abOddSym1 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ)) (nlsPhaseGauge 2 (abOddSym1 φ)) :=
  isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_abOddSym1 hφ₀ hφ₁)

/-- Unshifted focusing cubic NLS linearization for `abEvenSym2 φ` (`\eqref{Sym2bis}`). -/
theorem isLinearizedNLS_nlsPhaseGauge_abEvenSym2 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsLinearizedNLS (nlsPhaseGauge 2 (abEvenProfile φ)) (nlsPhaseGauge 2 (abEvenSym2 φ)) :=
  isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_abEvenSym2 hφ₀ hφ₁)

end Papers.arxiv_2011_11402

end
