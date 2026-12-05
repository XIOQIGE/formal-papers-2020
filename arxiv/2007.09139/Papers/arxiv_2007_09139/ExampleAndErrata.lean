module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar T. Sutar, Kishor D. Kucche, "Implicit
   Fractional Differential Equations in Banach Spaces via Picard and Weakly Picard Operator
   Theory", arXiv:2007.09139 (v1), https://arxiv.org/abs/2007.09139. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09139.ExistenceAndDependence
public import Papers.arxiv_2007_09139.WeaklyPicardDependence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic

/-!
# Worked Examples and Source Discrepancy Witnesses

This module formalizes the worked examples of Section 4 of Sutar–Kucche (`arXiv:2007.09139v1`)
together with compiling counterexamples on genuine carriers for the mathematical discrepancies
documented in `Papers/arxiv-2007.09139/README.md` (`## Formalization Notes`):
- exact solution $x^*(t) = t^{1/2} + E_{1/2}(t^{1/2})$ and uniqueness for the first worked example
  on $[0, 1/2]$;
- exact solution $y^*(t) = t^{1/2} + E_{1/2}(t^{1/2}) - \sqrt{\pi}/2$ for the constant-corrected
  second problem, continuous dependence for the original second problem, and verification of the
  Bielecki-norm bound;
- compiling counterexamples for the Lipschitz-invariance claim in Theorem 3.2, the omitted initial
  discrepancy term in the proof of Theorem 3.3, the unguarded ball-invariance and solution-set
  cardinality claim in Theorem 3.4, and the time-Lipschitz and second-example RHS formulas in
  Section 4.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2007_09139

open MeasureTheory Set Filter
open scoped Topology

section WorkedExamples

/-- Half-order Riemann–Liouville integral of a constant $c \in \mathbb{R}$ at $t \ge 0$:
$(I_{0^+}^{1/2} c)(t) = (2 c / \sqrt{\pi}) t^{1/2}$. -/
private lemma riemannLiouvilleIntegral_half_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ c) t =
      (2 * c / Real.sqrt Real.pi) * t ^ (1 / 2 : ℝ) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) ht c,
    sub_zero, smul_eq_mul]
  have hgam : Real.Gamma ((1 / 2 : ℝ) + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [hgam]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Half-order Riemann–Liouville integral of $s \mapsto \sqrt{\pi}/2 + E_{1/2}(s^{1/2})$ at
$t \ge 0$ equals $t^{1/2} + E_{1/2}(t^{1/2}) - 1$. -/
private lemma riemannLiouvilleIntegral_half_example_z {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s : ℝ ↦ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 s) t =
      t ^ (1 / 2 : ℝ) + mittagLefflerWeight (1 / 2) 1 t - 1 := by
  have h1 : RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ Real.sqrt Real.pi / 2) t :=
    continuousOn_const.riemannLiouvilleIntegrable (by norm_num)
  have h2 : RiemannLiouvilleIntegrable (1 / 2) 0 (mittagLefflerWeight (1 / 2) 1) t :=
    ((continuousOn_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2) 1).mono
      (fun s (hs : s ∈ Set.Icc 0 t) ↦ hs.1)).riemannLiouvilleIntegrable (by norm_num)
  have hfun :
      (fun s : ℝ ↦ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 s) =
        (fun _ : ℝ ↦ Real.sqrt Real.pi / 2) + mittagLefflerWeight (1 / 2) 1 := rfl
  rw [hfun, MeasureTheory.riemannLiouvilleIntegral_add h1 h2,
    riemannLiouvilleIntegral_half_const (Real.sqrt Real.pi / 2) ht,
    riemannLiouvilleIntegral_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) one_ne_zero ht]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

/-- Right-hand side $f(t, x, y) = \sqrt{\pi}/4 - \frac{1}{2} t^{1/2} + \frac{1}{2}(x + |y|)$ of
the first worked example in Section 4. -/
noncomputable def exampleF : Set.Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ → ℝ → ℝ :=
  fun t x y ↦ Real.sqrt Real.pi / 4 - (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) +
    (1 / 2 : ℝ) * (x + |y|)

/-- Right-hand side $g(t, x, y) = \frac{1}{2} t^{1/2} + \frac{1}{2}(x + |y|)$ of the second
worked example in Section 4. -/
noncomputable def exampleG : Set.Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ → ℝ → ℝ :=
  fun t x y ↦ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x + |y|)

/-- Constant-corrected right-hand side
$\tilde{g}(t, x, y) = \sqrt{\pi}/2 - \frac{1}{2} t^{1/2} + \frac{1}{2}(x + |y|)$ for which
$y^*(t) = t^{1/2} + E_{1/2}(t^{1/2}) - \sqrt{\pi}/2$ is the exact solution. -/
noncomputable def exampleGTilde : Set.Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ → ℝ → ℝ :=
  fun t x y ↦ Real.sqrt Real.pi / 2 - (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) +
    (1 / 2 : ℝ) * (x + |y|)

/-- Exact solution $x^*(t) = t^{1/2} + E_{1/2}(t^{1/2})$ of the first worked example on
$[0, 1/2]$. -/
noncomputable def exampleXStar : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ) where
  toFun t := (t : ℝ) ^ (1 / 2 : ℝ) + mittagLefflerWeight (1 / 2) 1 (t : ℝ)
  continuous_toFun := by
    have hpow : Continuous (fun t : Set.Icc (0 : ℝ) (1 / 2 : ℝ) ↦ (t : ℝ) ^ (1 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp continuous_subtype_val
    have hml : Continuous (fun t : Set.Icc (0 : ℝ) (1 / 2 : ℝ) ↦
        mittagLefflerWeight (1 / 2) 1 (t : ℝ)) :=
      (continuousOn_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2) 1).comp_continuous
        continuous_subtype_val fun t ↦ t.2.1
    exact hpow.add hml

/-- Pointwise evaluation of `exampleXStar`. -/
@[simp]
theorem exampleXStar_apply (t : Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    exampleXStar t = (t : ℝ) ^ (1 / 2 : ℝ) + mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
  rfl

/-- Candidate solution $y^*(t) = t^{1/2} + E_{1/2}(t^{1/2}) - \sqrt{\pi}/2$ on $[0, 1/2]$. -/
noncomputable def exampleYStar : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ) where
  toFun t := (t : ℝ) ^ (1 / 2 : ℝ) + mittagLefflerWeight (1 / 2) 1 (t : ℝ) -
    Real.sqrt Real.pi / 2
  continuous_toFun := exampleXStar.continuous.sub continuous_const

/-- Pointwise evaluation of `exampleYStar`. -/
@[simp]
theorem exampleYStar_apply (t : Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    exampleYStar t =
      (t : ℝ) ^ (1 / 2 : ℝ) + mittagLefflerWeight (1 / 2) 1 (t : ℝ) - Real.sqrt Real.pi / 2 := by
  rfl

/-- Common half-order Caputo derivative $z^*(t) = \sqrt{\pi}/2 + E_{1/2}(t^{1/2})$ of
`exampleXStar` and `exampleYStar` on $[0, 1/2]$. -/
noncomputable def exampleZStar : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ) where
  toFun t := Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 (t : ℝ)
  continuous_toFun := continuous_const.add
    ((continuousOn_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2) 1).comp_continuous
      continuous_subtype_val fun t ↦ t.2.1)

/-- Pointwise evaluation of `exampleZStar`. -/
@[simp]
theorem exampleZStar_apply (t : Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    exampleZStar t = Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
  rfl

/-- Joint continuity of `exampleF` on $[0, 1/2] \times \mathbb{R} \times \mathbb{R}$. -/
private lemma continuous_exampleF :
    Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦ exampleF p.1 p.2.1 p.2.2) := by
  dsimp only [exampleF]
  have hpow : Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦
      (p.1 : ℝ) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      (continuous_subtype_val.comp continuous_fst)
  fun_prop

/-- Joint continuity of `exampleG` on $[0, 1/2] \times \mathbb{R} \times \mathbb{R}$. -/
private lemma continuous_exampleG :
    Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦ exampleG p.1 p.2.1 p.2.2) := by
  dsimp only [exampleG]
  have hpow : Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦
      (p.1 : ℝ) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      (continuous_subtype_val.comp continuous_fst)
  fun_prop

/-- Joint continuity of `exampleGTilde` on $[0, 1/2] \times \mathbb{R} \times \mathbb{R}$. -/
private lemma continuous_exampleGTilde :
    Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦
      exampleGTilde p.1 p.2.1 p.2.2) := by
  dsimp only [exampleGTilde]
  have hpow : Continuous (fun p : Set.Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ × ℝ ↦
      (p.1 : ℝ) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      (continuous_subtype_val.comp continuous_fst)
  fun_prop

/-- Shared $(1/2, 1/2)$-Lipschitz bound in $(x, y)$ for any nonlinearity of the form
$\phi(t) + \frac{1}{2}(x + |y|)$. -/
private lemma half_abs_lip (φ : Set.Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ)
    (t : Set.Icc (0 : ℝ) (1 / 2 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ) :
    ‖(φ t + (1 / 2 : ℝ) * (x₁ + |y₁|)) - (φ t + (1 / 2 : ℝ) * (x₂ + |y₂|))‖ ≤
      (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsplit :
      (φ t + (1 / 2 : ℝ) * (x₁ + |y₁|)) - (φ t + (1 / 2 : ℝ) * (x₂ + |y₂|)) =
        (1 / 2 : ℝ) * (x₁ - x₂) + (1 / 2 : ℝ) * (|y₁| - |y₂|) := by ring
  rw [hsplit]
  have hy : abs (|y₁| - |y₂|) ≤ |y₁ - y₂| := abs_abs_sub_abs_le_abs_sub y₁ y₂
  calc |(1 / 2 : ℝ) * (x₁ - x₂) + (1 / 2 : ℝ) * (|y₁| - |y₂|)|
      ≤ |(1 / 2 : ℝ) * (x₁ - x₂)| + |(1 / 2 : ℝ) * (|y₁| - |y₂|)| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |x₁ - x₂| + (1 / 2 : ℝ) * abs (|y₁| - |y₂|) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * |x₁ - x₂| + (1 / 2 : ℝ) * |y₁ - y₂| := by linarith

/-- Verification of the first worked example in Section 4: `exampleXStar` is the unique solution
of the implicit Caputo IVP with right-hand side `exampleF` and initial value $x(0) = 1$ on
$[0, 1/2]$, and its regularized Caputo derivative on $(0, 1/2)$ equals
$\sqrt{\pi}/2 + E_{1/2}(t^{1/2})$. -/
theorem example_4_1_exact_solution :
    let hT : (0 : ℝ) ≤ 1 / 2 := by norm_num
    IsImplicitFDESol (1 / 2) hT exampleF 1 exampleXStar ∧
      (∀ x : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ),
        IsImplicitFDESol (1 / 2) hT exampleF 1 x → x = exampleXStar) ∧
      ∀ t : Set.Icc (0 : ℝ) (1 / 2 : ℝ), (0 : ℝ) < t → (t : ℝ) < 1 / 2 →
        regCaputoDeriv (1 / 2) (fun s ↦ exampleXStar (Set.projIcc 0 (1 / 2) hT s)) (t : ℝ) =
          Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
  intro hT
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hrec : exampleXStar = integralReconstruction hα0 hT 1 exampleZStar := by
    ext t
    rw [integralReconstruction_apply, rlIntegralMap_apply_eq_of_eqOn hα0 hT
      (f := fun s : ℝ ↦ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 s)
      (fun _ _ ↦ rfl), riemannLiouvilleIntegral_half_example_z t.2.1, exampleXStar_apply]
    ring
  have hsol_z : IsFunctionalIntegralSol hα0 hT exampleF 1 exampleZStar := by
    rw [isFunctionalIntegralSol_iff]
    intro t
    rw [← integralReconstruction_apply, ← hrec, exampleZStar_apply, exampleXStar_apply]
    dsimp only [exampleF]
    have hw_pos : 0 < mittagLefflerWeight (1 / 2) 1 (t : ℝ) :=
      mittagLefflerWeight_pos hα0 zero_le_one t.2.1
    have hz_nn : 0 ≤ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      linarith
    rw [abs_of_nonneg hz_nn]
    ring
  have hsol_x : IsImplicitFDESol (1 / 2) hT exampleF 1 exampleXStar :=
    (ivp_iff_integralEq hα0 hα1 hT exampleF 1 exampleXStar).mpr ⟨exampleZStar, hsol_z, hrec⟩
  have huniq : ∀ x : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ),
      IsImplicitFDESol (1 / 2) hT exampleF 1 x → x = exampleXStar := by
    obtain ⟨xU, hxU_sol, hxU_uniq⟩ :=
      existsUnique_implicitFDESol hα0 hα1 hT exampleF continuous_exampleF
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (half_abs_lip _) 1
    have hEq : exampleXStar = xU := hxU_uniq exampleXStar hsol_x
    intro x hx
    exact (hxU_uniq x hx).trans hEq.symm
  refine ⟨hsol_x, huniq, ?_⟩
  obtain ⟨_, _, z, hreg, hfz⟩ := (isImplicitFDESol_iff _ _ _ _ _).mp hsol_x
  have hz_eq : z = exampleZStar := by
    ext t
    have h1 : z t =
        exampleF t (1 + rlIntegralMap (1 / 2) (1 / 2) hα0 hT exampleZStar t) (z t) := by
      have h := hfz t
      rwa [hrec, integralReconstruction_apply] at h
    have h2 : exampleZStar t =
        exampleF t (1 + rlIntegralMap (1 / 2) (1 / 2) hα0 hT exampleZStar t) (exampleZStar t) :=
      (isFunctionalIntegralSol_iff hα0 hT exampleF 1 exampleZStar).mp hsol_z t
    let xVal : ℝ := 1 + rlIntegralMap (1 / 2) (1 / 2) hα0 hT exampleZStar t
    have hlip := half_abs_lip (fun s : Set.Icc (0 : ℝ) (1 / 2 : ℝ) ↦
      Real.sqrt Real.pi / 4 - (1 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)) t xVal xVal
      (z t) (exampleZStar t)
    change ‖exampleF t xVal (z t) - exampleF t xVal (exampleZStar t)‖ ≤
      (1 / 2 : ℝ) * ‖xVal - xVal‖ + (1 / 2 : ℝ) * ‖z t - exampleZStar t‖ at hlip
    rw [← h1, ← h2, sub_self, norm_zero, mul_zero, zero_add, Real.norm_eq_abs] at hlip
    have habs0 : |z t - exampleZStar t| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  intro t ht0 htT
  rw [hreg t ht0 htT, hz_eq, exampleZStar_apply]

/-- Exact solution and uniqueness for the constant-corrected second problem with right-hand side
`exampleGTilde` and initial value $y(0) = 1 - \sqrt{\pi}/2$ on $[0, 1/2]$, together with the
exact Bielecki-norm distance $\|x^* - y^*\|_B = \sqrt{\pi}/2$ for $\theta = 2$. -/
theorem example_4_2_corrected_exact_solution :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hθ : (0 : ℝ) ≤ 2 := by norm_num
    let hT : (0 : ℝ) ≤ 1 / 2 := by norm_num
    IsImplicitFDESol (1 / 2) hT exampleGTilde (1 - Real.sqrt Real.pi / 2) exampleYStar ∧
      (∀ y : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ),
        IsImplicitFDESol (1 / 2) hT exampleGTilde (1 - Real.sqrt Real.pi / 2) y →
          y = exampleYStar) ∧
      bieleckiNorm (1 / 2) 2 (1 / 2) hα0 hθ (exampleXStar - exampleYStar) =
        Real.sqrt Real.pi / 2 := by
  intro hα0 hθ hT
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hrec : exampleYStar =
      integralReconstruction hα0 hT (1 - Real.sqrt Real.pi / 2) exampleZStar := by
    ext t
    rw [integralReconstruction_apply, rlIntegralMap_apply_eq_of_eqOn hα0 hT
      (f := fun s : ℝ ↦ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 s)
      (fun _ _ ↦ rfl), riemannLiouvilleIntegral_half_example_z t.2.1, exampleYStar_apply]
    ring
  have hsol_z : IsFunctionalIntegralSol hα0 hT exampleGTilde
      (1 - Real.sqrt Real.pi / 2) exampleZStar := by
    rw [isFunctionalIntegralSol_iff]
    intro t
    rw [← integralReconstruction_apply, ← hrec, exampleZStar_apply, exampleYStar_apply]
    dsimp only [exampleGTilde]
    have hw_pos : 0 < mittagLefflerWeight (1 / 2) 1 (t : ℝ) :=
      mittagLefflerWeight_pos hα0 zero_le_one t.2.1
    have hz_nn : 0 ≤ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      linarith
    rw [abs_of_nonneg hz_nn]
    ring
  have hsol_y : IsImplicitFDESol (1 / 2) hT exampleGTilde
      (1 - Real.sqrt Real.pi / 2) exampleYStar :=
    (ivp_iff_integralEq hα0 hα1 hT exampleGTilde (1 - Real.sqrt Real.pi / 2) exampleYStar).mpr
      ⟨exampleZStar, hsol_z, hrec⟩
  have huniq : ∀ y : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ),
      IsImplicitFDESol (1 / 2) hT exampleGTilde (1 - Real.sqrt Real.pi / 2) y →
        y = exampleYStar := by
    obtain ⟨yU, hyU_sol, hyU_uniq⟩ :=
      existsUnique_implicitFDESol hα0 hα1 hT exampleGTilde continuous_exampleGTilde
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (half_abs_lip _) (1 - Real.sqrt Real.pi / 2)
    have hEq : exampleYStar = yU := hyU_uniq exampleYStar hsol_y
    intro y hy
    exact (hyU_uniq y hy).trans hEq.symm
  refine ⟨hsol_y, huniq, ?_⟩
  have hpi_nn : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
  refine le_antisymm ?_ ?_
  · rw [bieleckiNorm_le_iff hα0 hθ hpi_nn]
    intro t
    have hdiff : (exampleXStar - exampleYStar) t = Real.sqrt Real.pi / 2 := by
      rw [ContinuousMap.sub_apply, exampleXStar_apply, exampleYStar_apply]
      ring
    rw [hdiff, Real.norm_of_nonneg hpi_nn]
    exact div_le_self hpi_nn (one_le_mittagLefflerWeight hα0 hθ t.2.1)
  · have h0 := norm_apply_le_bieleckiNorm_mul hα0 hθ
      (exampleXStar - exampleYStar) ⟨0, ⟨le_rfl, hT⟩⟩
    have hdiff0 : (exampleXStar - exampleYStar) ⟨0, ⟨le_rfl, hT⟩⟩ = Real.sqrt Real.pi / 2 := by
      rw [ContinuousMap.sub_apply, exampleXStar_apply, exampleYStar_apply]
      ring
    rw [hdiff0, Real.norm_of_nonneg hpi_nn, mittagLefflerWeight_zero hα0 2, mul_one] at h0
    exact h0

/-- Quantitative data-dependence bound in Section 4: the unique solution $\hat{y}^*$ of the
second problem with right-hand side `exampleG` and initial value $1 - \sqrt{\pi}/2$ satisfies
$\|x^* - \hat{y}^*\|_B \le \sqrt{\pi}/2 + 2(\sqrt{\pi}/4 + (1/2)^{1/2})$ for $\theta = 2$. -/
theorem example_4_data_dependence_bound :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hθ : (0 : ℝ) ≤ 2 := by norm_num
    let hT : (0 : ℝ) ≤ 1 / 2 := by norm_num
    ∃ yHat : C(Set.Icc (0 : ℝ) (1 / 2 : ℝ), ℝ),
      IsImplicitFDESol (1 / 2) hT exampleG (1 - Real.sqrt Real.pi / 2) yHat ∧
      bieleckiNorm (1 / 2) 2 (1 / 2) hα0 hθ (exampleXStar - yHat) ≤
        Real.sqrt Real.pi / 2 +
          (Real.sqrt Real.pi / 4 + (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) /
            (2 * (1 - ((1 / 2 : ℝ) / 2 + 1 / 2))) := by
  intro hα0 hθ hT
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hθ_pos : (0 : ℝ) < 2 := by norm_num
  obtain ⟨yHat, hyHat_sol, -⟩ :=
    existsUnique_implicitFDESol hα0 hα1 hT exampleG continuous_exampleG
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (half_abs_lip _) (1 - Real.sqrt Real.pi / 2)
  obtain ⟨zX, hzX_sol, hx_rec⟩ :=
    (ivp_iff_integralEq hα0 hα1 hT exampleF 1 exampleXStar).mp example_4_1_exact_solution.1
  obtain ⟨zY, hzY_sol, hy_rec⟩ :=
    (ivp_iff_integralEq hα0 hα1 hT exampleG (1 - Real.sqrt Real.pi / 2) yHat).mp hyHat_sol
  let Kη : ℝ := Real.sqrt Real.pi / 4 + (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hfg : ∀ (t : Set.Icc (0 : ℝ) (1 / 2 : ℝ)) (x y : ℝ),
      ‖exampleF t x y - exampleG t x y‖ ≤ Kη := by
    intro t x y
    dsimp only [exampleF, exampleG, Kη]
    rw [Real.norm_eq_abs]
    have hsub :
        (Real.sqrt Real.pi / 4 - (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * (x + |y|)) -
        ((1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x + |y|)) =
          Real.sqrt Real.pi / 4 - (t : ℝ) ^ (1 / 2 : ℝ) := by ring
    rw [hsub]
    have htri := abs_sub (Real.sqrt Real.pi / 4) ((t : ℝ) ^ (1 / 2 : ℝ))
    have hpi_nn : 0 ≤ Real.sqrt Real.pi / 4 := by positivity
    have ht_nn : 0 ≤ (t : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg t.2.1 _
    have ht_le : (t : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow t.2.1 t.2.2 (by norm_num)
    rw [abs_of_nonneg hpi_nn, abs_of_nonneg ht_nn] at htri
    linarith
  have hdep := theorem_3_3_data_dependence hα0 hα1 hθ_pos hT
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) / 2 + 1 / 2 < 1)
    (half_abs_lip _) hfg hzX_sol hzY_sol
  rw [← hx_rec, ← hy_rec] at hdep
  have h0_diff : ‖(1 : ℝ) - (1 - Real.sqrt Real.pi / 2)‖ = Real.sqrt Real.pi / 2 := by
    have hsub : (1 : ℝ) - (1 - Real.sqrt Real.pi / 2) = Real.sqrt Real.pi / 2 := by ring
    rw [hsub, Real.norm_of_nonneg (by positivity)]
  rw [h0_diff] at hdep
  exact ⟨yHat, hyHat_sol, hdep⟩

end WorkedExamples

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`main.tex:213, 281–283`)**: for $X = \mathbb{R}$, $\alpha = 1/2$,
$T = 1/4$, $x_0 = 0$, and $f(t, x, y) = \frac{1}{2}x + \frac{1}{2}$ (which satisfies (A1) with
$M_1 = 1$, $M_2 = 1/2$, $M_3 = 1/4$ and smallness condition (3.4)), the unique fixed point $z^*$
of the Picard operator satisfies $z^*(t) - z^*(0) \ge t^{1/2} / (2\sqrt{\pi})$ on $[0, 1/4]$ and
therefore does not belong to the Lipschitz ball $C_L([0, 1/4], B_R)$ for any $L, R > 0$. -/
theorem erratum_1_not_lipschitz_counterexample :
    let α : ℝ := 1 / 2
    let T : ℝ := 1 / 4
    let f : Set.Icc (0 : ℝ) T → ℝ → ℝ → ℝ := fun _ x _ ↦ x / 2 + 1 / 2
    ∃ (hα0 : 0 < α) (hT : 0 < T) (zStar : C(Set.Icc (0 : ℝ) T, ℝ)),
      (∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
        ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
          1 * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖) ∧
      (1 / 2 : ℝ) / Real.Gamma (α + 1) * T ^ α + 1 / 4 < 1 ∧
      IsFunctionalIntegralSol hα0 hT.le f 0 zStar ∧
      ∀ L R : ℝ, zStar ∉ lipschitzBallSet T L R ℝ := by
  intro α T f
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hT : 0 < T := by norm_num [T]
  have hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hf_lip : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
        1 * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro t₁ t₂ x₁ x₂ y₁ y₂
    dsimp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub : (x₁ / 2 + 1 / 2) - (x₂ / 2 + 1 / 2) = (1 / 2 : ℝ) * (x₁ - x₂) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : 0 ≤ |(t₁ : ℝ) - t₂| := abs_nonneg _
    have h2 : 0 ≤ |y₁ - y₂| := abs_nonneg _
    linarith
  have hcond : (1 / 2 : ℝ) / Real.Gamma (α + 1) * T ^ α + 1 / 4 < 1 := by
    have hpow : T ^ α = 1 / 2 := by
      dsimp only [T, α]
      rw [← Real.sqrt_eq_rpow]
      have h4 : √4 = 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      norm_num [h4]
    have hgam : (1 : ℝ) / 2 < Real.Gamma (α + 1) := by
      dsimp only [α]
      rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      have hsqrt : (1 : ℝ) < Real.sqrt Real.pi := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith [Real.pi_gt_three]
      linarith
    have hdiv : (1 / 2 : ℝ) / Real.Gamma (α + 1) < (1 / 2 : ℝ) / (1 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hgam
    rw [hpow]
    linarith
  have hf_xy : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hf_lip t t x₁ x₂ y₁ y₂
  obtain ⟨zStar, hzStar, _⟩ := existsUnique_functionalIntegralSol hα0 hα1 hT.le f hf_cont
    (by norm_num) (by norm_num) (by norm_num) hf_xy 0
  have hθ : (0 : ℝ) < 2 := by norm_num
  let S : Set (BieleckiSpace α 2 T hα0 hθ.le ℝ) := {z | ∀ t, (1 / 2 : ℝ) ≤ z.toFun t}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ t : Set.Icc (0 : ℝ) T,
        {z : BieleckiSpace α 2 T hα0 hθ.le ℝ | (1 / 2 : ℝ) ≤ z.toFun t} := by
      ext z
      simp [S]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_le continuous_const (BieleckiSpace.continuous_eval t)
  have hS_maps : Set.MapsTo (picardOperator hα0 hθ.le hT.le f hf_cont 0) S S := by
    intro z hz t
    rw [picardOperator_toFun, picardOperatorFun_apply]
    dsimp only [f]
    have hnn : 0 ≤ rlIntegralMap α T hα0 hT.le z.toFun t := by
      rw [rlIntegralMap_apply]
      refine MeasureTheory.riemannLiouvilleIntegral_nonneg hα0 fun s _ ↦ ?_
      linarith [hz (Set.projIcc 0 T hT.le s)]
    linarith
  have hconv := (tendsto_picardOperator_iterate hα0 hα1 hθ hT.le f hf_cont
    (by norm_num) (by norm_num) hf_xy (by norm_num : (1 / 2 : ℝ) / 2 + 1 / 4 < 1) 0
    hzStar ⟨ContinuousMap.const _ (1 / 2)⟩).1
  have hz_ge : ∀ t : Set.Icc (0 : ℝ) T, (1 / 2 : ℝ) ≤ zStar t := by
    refine hS_closed.mem_of_tendsto hconv (Eventually.of_forall fun n ↦ ?_)
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hS_maps ih
  have hz0 : zStar ⟨0, ⟨le_rfl, hT.le⟩⟩ = 1 / 2 := by
    have h := (isFunctionalIntegralSol_iff hα0 hT.le f 0 zStar).mp hzStar ⟨0, ⟨le_rfl, hT.le⟩⟩
    rw [rlIntegralMap_zero_time] at h
    dsimp only [f] at h
    linarith
  have hz_lower : ∀ t : Set.Icc (0 : ℝ) T,
      (1 / 2 : ℝ) + (1 / (2 * Real.sqrt Real.pi)) * (t : ℝ) ^ (1 / 2 : ℝ) ≤ zStar t := by
    intro t
    have h := (isFunctionalIntegralSol_iff hα0 hT.le f 0 zStar).mp hzStar t
    dsimp only [f] at h
    rw [zero_add, rlIntegralMap_apply] at h
    have hint1 : RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (t : ℝ) :=
      continuousOn_const.riemannLiouvilleIntegrable hα0
    have hint2 : RiemannLiouvilleIntegrable (1 / 2) 0
        (fun s : ℝ ↦ zStar (Set.projIcc 0 T hT.le s)) (t : ℝ) :=
      (zStar.continuous.comp continuous_projIcc).continuousOn.riemannLiouvilleIntegrable hα0
    have hmono := MeasureTheory.riemannLiouvilleIntegral_mono_on hα0 hint1 hint2
      fun s _ ↦ hz_ge (Set.projIcc 0 T hT.le s)
    rw [riemannLiouvilleIntegral_half_const (1 / 2) t.2.1] at hmono
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hmul : (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) / Real.sqrt Real.pi * (t : ℝ) ^ (1 / 2 : ℝ)) =
        (1 / (2 * Real.sqrt Real.pi)) * (t : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hpi]
    linarith
  refine ⟨hα0, hT, zStar, hf_lip, hcond, hzStar, fun L R hmem ↦ ?_⟩
  obtain ⟨-, hlip_z⟩ := mem_lipschitzBallSet_iff.mp hmem
  let L' : ℝ := max L 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_le : L ≤ L' := le_max_left _ _
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let δ : ℝ := min (1 / 4) (1 / (8 * Real.pi * L' ^ 2))
  have hδ_pos : 0 < δ := by
    have : 0 < 1 / (8 * Real.pi * L' ^ 2) := by positivity
    exact lt_min (by norm_num) this
  have hδ_le : δ ≤ T := min_le_left _ _
  let t₁ : Set.Icc (0 : ℝ) T := ⟨δ, ⟨hδ_pos.le, hδ_le⟩⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hbound := hlip_z t₁ t₀
  rw [Real.norm_eq_abs] at hbound
  have hlow := hz_lower t₁
  have hdiff_ge : (1 / (2 * Real.sqrt Real.pi)) * δ ^ (1 / 2 : ℝ) ≤ zStar t₁ - zStar t₀ := by
    dsimp only [t₀]
    linarith
  have habs_ge : (1 / (2 * Real.sqrt Real.pi)) * δ ^ (1 / 2 : ℝ) ≤ |zStar t₁ - zStar t₀| :=
    hdiff_ge.trans (le_abs_self _)
  have ht_abs : |(t₁ : ℝ) - (t₀ : ℝ)| = δ := by
    dsimp only [t₁, t₀]
    rw [sub_zero, abs_of_pos hδ_pos]
  rw [ht_abs] at hbound
  have hle_L' : (1 / (2 * Real.sqrt Real.pi)) * δ ^ (1 / 2 : ℝ) ≤ L' * δ :=
    habs_ge.trans (hbound.trans (mul_le_mul_of_nonneg_right hL_le hδ_pos.le))
  have hsqrt : δ ^ (1 / 2 : ℝ) = Real.sqrt δ := (Real.sqrt_eq_rpow δ).symm
  rw [hsqrt] at hle_L'
  have hδ_le2 : δ ≤ 1 / (8 * Real.pi * L' ^ 2) := min_le_right _ _
  have hsq : Real.sqrt δ ≤ 1 / (2 * Real.sqrt (2 * Real.pi) * L') := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hrew : (1 / (2 * Real.sqrt (2 * Real.pi) * L')) ^ 2 = 1 / (8 * Real.pi * L' ^ 2) := by
      have : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := by
        exact Real.sq_sqrt (by positivity)
      calc (1 / (2 * Real.sqrt (2 * Real.pi) * L')) ^ 2
          = 1 / (4 * Real.sqrt (2 * Real.pi) ^ 2 * L' ^ 2) := by ring
        _ = 1 / (8 * Real.pi * L' ^ 2) := by rw [this]; ring
    rwa [hrew]
  have hsqrt2_gt : Real.sqrt Real.pi < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_pos])
  have hsqrt2_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hstrict : L' * Real.sqrt δ < 1 / (2 * Real.sqrt Real.pi) := by
    calc L' * Real.sqrt δ
        ≤ L' * (1 / (2 * Real.sqrt (2 * Real.pi) * L')) :=
          mul_le_mul_of_nonneg_left hsq hL'_pos.le
      _ = 1 / (2 * Real.sqrt (2 * Real.pi)) := by field_simp [hL'_pos.ne', hsqrt2_pos.ne']
      _ < 1 / (2 * Real.sqrt Real.pi) :=
          div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  have hmul_sqrt :
      (1 / (2 * Real.sqrt Real.pi)) * Real.sqrt δ ≤ L' * (Real.sqrt δ * Real.sqrt δ) := by
    have hsq_eq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
    rwa [hsq_eq]
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hcancel : 1 / (2 * Real.sqrt Real.pi) ≤ L' * Real.sqrt δ := by
    nlinarith
  linarith

/-- **Erratum 2 counterexample (`main.tex:341–344`)**: when $x_0 \ne y_0$, the operator difference
$\|(Tz)(t) - (Sz)(t)\|$ is not bounded by $\eta(t)$ because $T$ and $S$ shift the state
argument by $x_0$ and $y_0$ respectively. For $f = g$ given by $f(t, x, y) = x$ ($\eta = 0$),
$x_0 = 1$, $y_0 = 0$, and $z = 0$, one has $\|(Tz)(0) - (Sz)(0)\| = 1 > 0 = \eta(0)$. -/
theorem erratum_2_operator_diff_counterexample :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hT : (0 : ℝ) ≤ 1 := by norm_num
    let f : Set.Icc (0 : ℝ) (1 : ℝ) → ℝ → ℝ → ℝ := fun _ x _ ↦ x
    have hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) (1 : ℝ) × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := by
      dsimp only [f]
      fun_prop
    ‖picardOperatorFun hα0 hT f hf_cont 1 0 ⟨0, ⟨le_rfl, hT⟩⟩ -
      picardOperatorFun hα0 hT f hf_cont 0 0 ⟨0, ⟨le_rfl, hT⟩⟩‖ = 1 := by
  intro hα0 hT f hf_cont
  rw [picardOperatorFun_apply, picardOperatorFun_apply]
  dsimp only [f]
  norm_num

/-- **Erratum 3 counterexample (`main.tex:385–402`)**: without the smallness condition (3.4), for
$X = \mathbb{R}$, $\alpha = 1/2$, $T = 4$, and $f(t, x, y) = \frac{1}{2}x + \frac{1}{2}y$
($f(0, x, x) = x$, $M_1 = 1$, $M_2 = M_3 = 1/2$), the free operator $T_*$ fails to map
$C_L([0, 4], B_R)$ (or $C([0, 4], B_R)$) into itself for every $L, R > 0$, and the ball-restricted
solution set $\mathcal{S} \cap C_L([0, 4], B_R)$ is `{0}` (cardinality $1 \ne \mathrm{card}\,B_R$)
for every $L, R > 0$. -/
theorem erratum_3_weakly_picard_ball_counterexample :
    let α : ℝ := 1 / 2
    let T : ℝ := 4
    let f : Set.Icc (0 : ℝ) T → ℝ → ℝ → ℝ := fun _ x y ↦ x / 2 + y / 2
    ∃ (hα0 : 0 < α) (hT : 0 ≤ T)
      (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)),
      (∀ x : ℝ, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) ∧
      (∀ L R : ℝ, 0 ≤ L → 0 < R →
        ∃ z ∈ lipschitzBallSet T L R ℝ,
          freeOperatorFun hα0 hT f hf_cont z ∉ lipschitzBallSet T L R ℝ) ∧
      ∀ L R : ℝ, 0 ≤ L → 0 < R →
        freeSolutionSet hα0 hT f ∩ lipschitzBallSet T L R ℝ = {0} := by
  intro α T f
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hT : 0 ≤ T := by norm_num [T]
  have hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hf0 : ∀ x : ℝ, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x := fun x ↦ by
    dsimp only [f]
    ring
  have hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    dsimp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub : (x₁ / 2 + y₁ / 2) - (x₂ / 2 + y₂ / 2) =
        (1 / 2 : ℝ) * (x₁ - x₂) + (1 / 2 : ℝ) * (y₁ - y₂) := by ring
    rw [hsub]
    calc |(1 / 2 : ℝ) * (x₁ - x₂) + (1 / 2 : ℝ) * (y₁ - y₂)|
        ≤ |(1 / 2 : ℝ) * (x₁ - x₂)| + |(1 / 2 : ℝ) * (y₁ - y₂)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x₁ - x₂| + (1 / 2 : ℝ) * |y₁ - y₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨hα0, hT, hf_cont, hf0, ?_, ?_⟩
  · intro L R hL hR
    have h4 : √4 = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    have hTpow : T ^ (1 / 2 : ℝ) = 2 := by
      dsimp only [T]
      rw [← Real.sqrt_eq_rpow]
      exact h4
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    let zR : C(Set.Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ R
    have hval : freeOperatorFun hα0 hT f hf_cont zR ⟨T, ⟨hT, le_rfl⟩⟩ =
        R + R * 2 / Real.sqrt Real.pi := by
      rw [freeOperatorFun_apply, rlIntegralMap_apply_eq_of_eqOn hα0 hT
        (f := fun _ : ℝ ↦ R) (fun _ _ ↦ rfl),
        riemannLiouvilleIntegral_half_const R hT]
      dsimp only [f, zR, ContinuousMap.const_apply]
      rw [hTpow]
      ring
    have hzR_mem : zR ∈ lipschitzBallSet T L R ℝ := by
      rw [mem_lipschitzBallSet_iff]
      refine ⟨fun _ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
      · change ‖R‖ ≤ R
        rw [Real.norm_of_nonneg hR.le]
      · change ‖R - R‖ ≤ L * |(t₁ : ℝ) - t₂|
        rw [sub_self, norm_zero]
        exact mul_nonneg hL (abs_nonneg _)
    refine ⟨zR, hzR_mem, fun hmem ↦ ?_⟩
    have hle := (mem_lipschitzBallSet_iff.mp hmem).1 ⟨T, ⟨hT, le_rfl⟩⟩
    rw [hval, Real.norm_eq_abs] at hle
    have hfrac : 0 < R * 2 / Real.sqrt Real.pi := by positivity
    linarith [le_abs_self (R + R * 2 / Real.sqrt Real.pi)]
  · intro L R hL hR
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_sol, hlip_mem⟩
      obtain ⟨z, hz, rfl⟩ := (mem_freeSolutionSet_iff hα0 hT f).mp hx_sol
      let a : ℝ := z ⟨0, ⟨le_rfl, hT⟩⟩
      let zA : C(Set.Icc (0 : ℝ) T, ℝ) :=
        ⟨fun t ↦ a * mittagLefflerWeight (1 / 2) 1 (t : ℝ),
          continuous_const.mul
            ((continuousOn_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2) 1).comp_continuous
              continuous_subtype_val fun t ↦ t.2.1)⟩
      have hzA_apply : ∀ t : Set.Icc (0 : ℝ) T,
          zA t = a * mittagLefflerWeight (1 / 2) 1 (t : ℝ) := fun _ ↦ rfl
      have hsmul : (fun s : ℝ ↦ a * mittagLefflerWeight (1 / 2) 1 s) =
          a • mittagLefflerWeight (1 / 2) 1 := by
        ext s
        simp [smul_eq_mul]
      have hzA_fix : zA ∈ freeFixedPoints hα0 hT f := by
        rw [mem_freeFixedPoints_iff]
        intro t
        rw [hzA_apply t, hzA_apply ⟨0, ⟨le_rfl, hT⟩⟩,
          rlIntegralMap_apply_eq_of_eqOn hα0 hT
            (f := fun s : ℝ ↦ a * mittagLefflerWeight (1 / 2) 1 s) (fun _ _ ↦ rfl),
          hsmul, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) one_ne_zero t.2.1]
        dsimp only [f]
        rw [mittagLefflerWeight_zero hα0 1]
        ring
      have hzA0 : zA ⟨0, ⟨le_rfl, hT⟩⟩ = a := by
        rw [hzA_apply, mittagLefflerWeight_zero hα0 1, mul_one]
      have hz_eq : z = zA := by
        obtain ⟨_, _, huniq⟩ := exists_unique_freeFixedPoint_on_fiber hα0 hα1 hT hf_cont
          (by norm_num) (by norm_num) (by norm_num) hf_lip hf0 a
        exact (huniq z ⟨hz, rfl⟩).trans (huniq zA ⟨hzA_fix, hzA0⟩).symm
      rw [hz_eq] at hlip_mem ⊢
      have hx_eq : ∀ t : Set.Icc (0 : ℝ) T,
          freeReconstruction hα0 hT zA t = a * mittagLefflerWeight (1 / 2) 1 (t : ℝ) := by
        intro t
        rw [freeReconstruction_apply, hzA0, rlIntegralMap_apply_eq_of_eqOn hα0 hT
          (f := fun s : ℝ ↦ a * mittagLefflerWeight (1 / 2) 1 s) (fun _ _ ↦ rfl),
          hsmul, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_mittagLefflerWeight (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) one_ne_zero t.2.1]
        ring
      by_cases ha : a = 0
      · ext t
        rw [hx_eq t, ha, zero_mul, ContinuousMap.zero_apply]
      · exfalso
        have ha_pos : 0 < |a| := abs_pos.mpr ha
        obtain ⟨-, hlip_x⟩ := mem_lipschitzBallSet_iff.mp hlip_mem
        let L' : ℝ := max L 1
        have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hL_le : L ≤ L' := le_max_left _ _
        have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        let δ : ℝ := min 1 ((|a| / (Real.sqrt Real.pi * L')) ^ 2)
        have hδ_pos : 0 < δ := by
          have : 0 < (|a| / (Real.sqrt Real.pi * L')) ^ 2 := by positivity
          exact lt_min zero_lt_one this
        have hδ_leT : δ ≤ T := (min_le_left _ _).trans (by norm_num [T])
        let t₁ : Set.Icc (0 : ℝ) T := ⟨δ, ⟨hδ_pos.le, hδ_leT⟩⟩
        let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
        have hbound := hlip_x t₁ t₀
        rw [hx_eq t₁, hx_eq t₀, Real.norm_eq_abs, mittagLefflerWeight_zero hα0 1, mul_one]
          at hbound
        have hml_lower : 1 + (2 / Real.sqrt Real.pi) * δ ^ (1 / 2 : ℝ) ≤
            mittagLefflerWeight (1 / 2) 1 δ := by
          have hident := riemannLiouvilleIntegral_mittagLefflerWeight
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) one_ne_zero hδ_pos.le
          have hint1 : RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) δ :=
            continuousOn_const.riemannLiouvilleIntegrable hα0
          have hint2 : RiemannLiouvilleIntegrable (1 / 2) 0 (mittagLefflerWeight (1 / 2) 1) δ :=
            ((continuousOn_mittagLefflerWeight hα0 1).mono
              (fun s (hs : s ∈ Set.Icc 0 δ) ↦ hs.1)).riemannLiouvilleIntegrable hα0
          have hmono := MeasureTheory.riemannLiouvilleIntegral_mono_on hα0 hint1 hint2
            fun s hs ↦ one_le_mittagLefflerWeight hα0 zero_le_one hs.1.le
          rw [riemannLiouvilleIntegral_half_const 1 hδ_pos.le, hident, div_one, mul_one] at hmono
          linarith
        have habs_diff : |a * mittagLefflerWeight (1 / 2) 1 δ - a| =
            |a| * (mittagLefflerWeight (1 / 2) 1 δ - 1) := by
          have hfac : a * mittagLefflerWeight (1 / 2) 1 δ - a =
              a * (mittagLefflerWeight (1 / 2) 1 δ - 1) := by ring
          have hml_ge : 0 ≤ mittagLefflerWeight (1 / 2) 1 δ - 1 :=
            sub_nonneg.mpr (one_le_mittagLefflerWeight hα0 zero_le_one hδ_pos.le)
          rw [hfac, abs_mul, abs_of_nonneg hml_ge]
        have ht_abs : |(t₁ : ℝ) - (t₀ : ℝ)| = δ := by
          dsimp only [t₁, t₀]
          rw [sub_zero, abs_of_pos hδ_pos]
        rw [habs_diff, ht_abs] at hbound
        have h1 : |a| * ((2 / Real.sqrt Real.pi) * Real.sqrt δ) ≤ L' * δ := by
          have hsqrt : δ ^ (1 / 2 : ℝ) = Real.sqrt δ := (Real.sqrt_eq_rpow δ).symm
          have hsub : (2 / Real.sqrt Real.pi) * Real.sqrt δ ≤
              mittagLefflerWeight (1 / 2) 1 δ - 1 := by
            rw [← hsqrt]
            linarith
          exact (mul_le_mul_of_nonneg_left hsub ha_pos.le).trans
            (hbound.trans (mul_le_mul_of_nonneg_right hL_le hδ_pos.le))
        have hδ_le2 : δ ≤ (|a| / (Real.sqrt Real.pi * L')) ^ 2 := min_le_right _ _
        have hsq : Real.sqrt δ ≤ |a| / (Real.sqrt Real.pi * L') := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, hδ_le2⟩
        have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
        have hsq_eq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        have h2 : |a| * (2 / Real.sqrt Real.pi) ≤ L' * Real.sqrt δ := by
          nlinarith
        have h3 : L' * Real.sqrt δ ≤ |a| / Real.sqrt Real.pi := by
          calc L' * Real.sqrt δ
              ≤ L' * (|a| / (Real.sqrt Real.pi * L')) :=
                mul_le_mul_of_nonneg_left hsq hL'_pos.le
            _ = |a| / Real.sqrt Real.pi := by field_simp [hL'_pos.ne', hpi_pos.ne']
        have h4 : |a| * (2 / Real.sqrt Real.pi) ≤ |a| / Real.sqrt Real.pi := h2.trans h3
        have hpos_rhs : 0 < |a| / Real.sqrt Real.pi := div_pos ha_pos hpi_pos
        have hmul_eq : |a| * (2 / Real.sqrt Real.pi) = 2 * (|a| / Real.sqrt Real.pi) := by ring
        linarith
    · rintro rfl
      refine ⟨(mem_freeSolutionSet_iff hα0 hT f).mpr ⟨0, ?_, ?_⟩,
        zero_mem_lipschitzBallSet hL hR.le⟩
      · rw [mem_freeFixedPoints_iff]
        intro t
        dsimp only [f]
        have hrl0 : MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ (0 : ℝ))
            (t : ℝ) = 0 := MeasureTheory.riemannLiouvilleIntegral_zero α 0 (t : ℝ)
        rw [rlIntegralMap_apply]
        dsimp only [ContinuousMap.zero_apply]
        rw [hrl0]
        ring
      · ext t
        rw [freeReconstruction_apply, rlIntegralMap_apply]
        have hrl0 : MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ (0 : ℝ))
            (t : ℝ) = 0 := MeasureTheory.riemannLiouvilleIntegral_zero α 0 (t : ℝ)
        dsimp only [ContinuousMap.zero_apply]
        rw [hrl0, add_zero]

/-- **Erratum 4a counterexample (`main.tex:497–498`)**: on $[0, 1/2]$, the inequality
$\frac{1}{2}|t_1^{1/2} - t_2^{1/2}| \le \frac{1}{2}|t_1 - t_2|$ fails at $t_1 = 0, t_2 = 1/4$
(where $\frac{1}{2}|0^{1/2} - (1/4)^{1/2}| = 1/4 > 1/8 = \frac{1}{2}|0 - 1/4|$). -/
theorem erratum_4a_sqrt_not_lipschitz :
    ¬ ∀ t₁ t₂ : Set.Icc (0 : ℝ) (1 / 2 : ℝ),
      (1 / 2 : ℝ) * |(t₁ : ℝ) ^ (1 / 2 : ℝ) - (t₂ : ℝ) ^ (1 / 2 : ℝ)| ≤
        (1 / 2 : ℝ) * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  intro hall
  have h := hall ⟨0, by norm_num⟩ ⟨1 / 4, by norm_num⟩
  simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_sub, abs_neg] at h
  have hpow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : √4 = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    norm_num [h4]
  rw [hpow] at h
  norm_num at h

/-- **Erratum 4b counterexample (`main.tex:510–519`)**: the candidate function
$y^*(t) = t^{1/2} + E_{1/2}(t^{1/2}) - \sqrt{\pi}/2$ is not a solution of the second worked
example (4.3)–(4.4) with $g(t, x, y) = \frac{1}{2}t^{1/2} + \frac{1}{2}(x + |y|)$, because
$g(t, y^*(t), z^*(t)) = t^{1/2} + E_{1/2}(t^{1/2}) \ne \sqrt{\pi}/2 + E_{1/2}(t^{1/2}) = z^*(t)$
at $t = 1/4$. -/
theorem erratum_4b_example_g_mismatch :
    let hT : (0 : ℝ) ≤ 1 / 2 := by norm_num
    ¬ IsImplicitFDESol (1 / 2) hT exampleG (1 - Real.sqrt Real.pi / 2) exampleYStar := by
  intro hT hsol
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨z, hz_sol, hy_rec⟩ :=
    (ivp_iff_integralEq hα0 hα1 hT exampleG (1 - Real.sqrt Real.pi / 2) exampleYStar).mp hsol
  have hrec0 : exampleYStar =
      integralReconstruction hα0 hT (1 - Real.sqrt Real.pi / 2) exampleZStar := by
    ext t
    rw [integralReconstruction_apply, rlIntegralMap_apply_eq_of_eqOn hα0 hT
      (f := fun s : ℝ ↦ Real.sqrt Real.pi / 2 + mittagLefflerWeight (1 / 2) 1 s)
      (fun _ _ ↦ rfl), riemannLiouvilleIntegral_half_example_z t.2.1, exampleYStar_apply]
    ring
  let zExt : ℝ → ℝ := fun s ↦ z (Set.projIcc 0 (1 / 2) hT s)
  let zStarExt : ℝ → ℝ := fun s ↦ exampleZStar (Set.projIcc 0 (1 / 2) hT s)
  have hzExt_cont : Continuous zExt := z.continuous.comp continuous_projIcc
  have hzStarExt_cont : Continuous zStarExt := exampleZStar.continuous.comp continuous_projIcc
  have hrl_Iio : ∀ u < (1 / 2 : ℝ),
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 zExt u =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 zStarExt u := by
    intro u hu
    rcases le_total u 0 with hu0 | hu0
    · rw [MeasureTheory.riemannLiouvilleIntegral_of_le (f := zExt) hu0,
        MeasureTheory.riemannLiouvilleIntegral_of_le (f := zStarExt) hu0]
    · have hpt := congrFun (congrArg DFunLike.coe (hy_rec.symm.trans hrec0)) ⟨u, ⟨hu0, hu.le⟩⟩
      rw [integralReconstruction_apply, integralReconstruction_apply,
        rlIntegralMap_apply, rlIntegralMap_apply] at hpt
      exact add_left_cancel hpt
  have hd1 := MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral (x := 1 / 4) hα0 hα1
    (hzExt_cont.continuousOn (s := Set.Icc 0 (1 / 2))) ⟨by norm_num, by norm_num⟩
  have hd2 := MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral (x := 1 / 4) hα0 hα1
    (hzStarExt_cont.continuousOn (s := Set.Icc 0 (1 / 2))) ⟨by norm_num, by norm_num⟩
  have hderiv_eq :
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0
          (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 zExt) (1 / 4) =
        MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0
          (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 zStarExt) (1 / 4) := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with s hs
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ hrl_Iio u (hu.2.trans hs)
  have hquarter_eq : z ⟨1 / 4, by norm_num⟩ = exampleZStar ⟨1 / 4, by norm_num⟩ := by
    have h14 := hd1.symm.trans (hderiv_eq.trans hd2)
    dsimp only [zExt, zStarExt] at h14
    rwa [Set.projIcc_of_mem hT (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 (1 / 2))] at h14
  have h1 := (isFunctionalIntegralSol_iff hα0 hT exampleG (1 - Real.sqrt Real.pi / 2) z).mp
    hz_sol ⟨1 / 4, by norm_num⟩
  rw [← integralReconstruction_apply, ← hy_rec, exampleYStar_apply] at h1
  dsimp only [exampleG] at h1
  have hpi_lt : Real.sqrt Real.pi / 2 < 1 := by
    have hsqrt : Real.sqrt Real.pi < 2 := by
      by_contra h
      push Not at h
      have hsq : (2 : ℝ) ^ 2 ≤ Real.sqrt Real.pi ^ 2 := by nlinarith
      rw [Real.sq_sqrt Real.pi_pos.le] at hsq
      linarith [Real.pi_lt_four]
    linarith
  have hw_ge : 1 ≤ mittagLefflerWeight (1 / 2) 1 (1 / 4 : ℝ) :=
    one_le_mittagLefflerWeight hα0 zero_le_one (by norm_num)
  have hpow14 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : √4 = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    norm_num [h4]
  rw [hpow14] at h1
  have hz_pos : 0 < z ⟨1 / 4, by norm_num⟩ := by
    have habs := le_abs_self (z ⟨1 / 4, by norm_num⟩)
    linarith
  rw [abs_of_pos hz_pos, hquarter_eq, exampleZStar_apply] at h1
  have hpi_gt : 3 < Real.sqrt Real.pi ^ 2 := by
    rw [Real.sq_sqrt Real.pi_pos.le]
    exact Real.pi_gt_three
  nlinarith

end ErrataCounterexamples

end Papers.arxiv_2007_09139
