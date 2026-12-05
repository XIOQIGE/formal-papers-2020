module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.RegCauchyReduction
public import Papers.arxiv_2012_04431.ZakharovMikhailovDefect
public import Papers.arxiv_2012_04431.WorldsheetCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# 2d Zakharov–Mikhailov Action from 4d Chern–Simons and Linear Chiral Model

This module formalizes the second half of Section 2.6 and Section 2.7 of Caudrelier, Stoppato, and
Vicedo under standard Lean axioms, building on the regularised Cauchy–Pompeiu kernel reduction
`s4dReducedLax` formalized in `Papers.«arxiv-2012.04431».RegCauchyReduction` and
`Papers.«arxiv-2012.04431».RegLaxConnection`:

1. **2d Zakharov–Mikhailov action from 4d Chern–Simons** (eqs. (2.17)–(2.18), Section 2.6):
   evaluation of the surface defect action $S_{\mathrm{defect}}(A, \phi, \psi)$ on the Lax
   connection, combination $S_{4d,\mathrm{red}} + S_{\mathrm{defect}} = S_{2d}$, agreement with
   `lagrangianZM` in the gauge $U_0 = V_0 = 0$, and overall sign comparison with
   Zakharov–Mikhailov (*Funct. Anal. Appl.* 14 (1980), eq. (10)).
2. **Two-point linear chiral model & sign comparison** (Section 2.7):
   specialization to $N_1 = N_2 = 1$, $U_0 = V_0 = 0$, $U_0^{(0)} = -\Lambda$,
   $V_0^{(0)} = \Lambda$, $2\nu = a_0 - b_0$ recovering the linear chiral model action
   (Appadu–Hollowood–Price, *J. Phys. A* 50 (2017), 305401, eq. (3.20), with the derived
   $-\frac{1}{2\nu}$ interaction sign and an explicit smooth compactly supported
   $GL_2(\mathbb{C})$ counterexample witnessing the sign discrepancy noted in
   `README.md#formalization-notes`).

## Main declarations

- `Papers.«arxiv-2012.04431».defectAction_on_laxConnection`:
  evaluation of $S_{\mathrm{defect}}$ on the meromorphic Lax connection (eq. (2.17)).
- `Papers.«arxiv-2012.04431».zakharovMikhailovAction`:
  the 2d Zakharov–Mikhailov action $S_{2d}$ (eq. (2.18)).
- `Papers.«arxiv-2012.04431».s4dReducedLax_add_defectAction_eq_zakharovMikhailovAction`:
  combination $S_{4d,\mathrm{red}} + S_{\mathrm{defect}} = S_{2d}$.
- `Papers.«arxiv-2012.04431».zakharovMikhailovAction_zero_bg_eq_neg_integral_lagrangianZM`:
  residual gauge $U_0 = V_0 = 0$ identification with $-\int_\Sigma L_{\mathrm{ZM}}$.
- `Papers.«arxiv-2012.04431».linearChiralModelAction`,
  `Papers.«arxiv-2012.04431».zakharovMikhailovAction_twoPoint_linearChiralModel`,
  `Papers.«arxiv-2012.04431».exists_linearChiralModel_sign_discrepancy`,
  `Papers.«arxiv-2012.04431».zakharovMikhailovAction_eq_neg_originalSign`:
  two-point linear chiral model specialization (Section 2.7), sign-discrepancy counterexample, and
  comparison with Zakharov–Mikhailov (eq. (10)).

## Source correspondence

- Section 2.6 (eqs. (2.17), (2.18)): surface defect evaluation and
  2d Zakharov–Mikhailov action $S_{2d}$.
- Section 2.7 (Appadu–Hollowood–Price, eq. (3.20)): two-point reduction $N_1 = N_2 = 1$ to the
  linear chiral model.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-! ### 1. 4d Chern–Simons Reduction & 2d Zakharov–Mikhailov Action (Section 2.6) -/

section ZakharovMikhailovReduction

/-- Surface defect action (eq. (2.17), Section 2.6) evaluated on the meromorphic
Lax connection $\mathcal{L}$:
$$S_{\mathrm{defect}}(\mathcal{L}, \phi, \psi)
  = -\int_\Sigma \mathrm{Tr}\bigg(
      \sum_{m=1}^{N_1} \phi_m^{-1}(\partial_\eta - V_0)\phi_m U_m^{(0)}
      - \sum_{n=1}^{N_2} \psi_n^{-1}(\partial_\xi - U_0)\psi_n V_n^{(0)}
      - 2 \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \frac{U_m V_n}{a_m - b_n}
    \bigg) d\eta \wedge d\xi.$$ -/
theorem defectAction_on_laxConnection {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hab : ∀ m n, a_pts m ≠ b_pts n)
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s : Worldsheet ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s : Worldsheet ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis)) :
    Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (∑ m : Fin N₁, (φ m s)⁻¹.1 *
        (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
      (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
      (2 : ℂ) • ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) •
          (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))) ∧
    defectAction a_pts b_pts U₀ V₀ A φ ψ =
      -∫ s : Worldsheet, Matrix.trace (
        (∑ m : Fin N₁, (φ m s)⁻¹.1 *
          (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
        (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
        (2 : ℂ) • ∑ m : Fin N₁, ∑ n : Fin N₂,
          (1 / (a_pts m - b_pts n)) •
            (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) := by
  have hU_pt (m : Fin N₁) (s : Worldsheet) :
      defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis =
        Matrix.trace ((φ m s)⁻¹.1 *
          (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
        ∑ n : Fin N₂, (1 / (a_pts m - b_pts n)) *
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n) := by
    rw [defectFormU_worldsheetBasis_eq (a_pts m) (U₀ m) A (φ m) s, hA_eta m s, laxEta_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, one_div]
    have htr (n : Fin N₂) :
        Matrix.trace ((φ m s)⁻¹.1 * (dressedV V₀ (fun k ↦ ψ k s) n * (φ m s).1) * U₀ m) =
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n) := by
      rw [dressedU_def, Matrix.mul_assoc (φ m s)⁻¹.1 _ (U₀ m),
        Matrix.trace_mul_comm (φ m s)⁻¹.1 _]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (dressedV V₀ (fun k ↦ ψ k s) n) _]
      simp only [Matrix.mul_assoc]
    simp_rw [htr]
    ring
  have hV_pt (n : Fin N₂) (s : Worldsheet) :
      defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis =
        -Matrix.trace ((ψ n s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
        ∑ m : Fin N₁, (1 / (a_pts m - b_pts n)) *
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n) := by
    rw [defectFormV_worldsheetBasis_eq (b_pts n) (V₀ n) A (ψ n) s, hA_xi n s, laxXi_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    have htr (m : Fin N₁) :
        Matrix.trace ((ψ n s)⁻¹.1 * (dressedU U₀ (fun k ↦ φ k s) m * (ψ n s).1) * V₀ n) =
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n) := by
      rw [dressedV_def, Matrix.mul_assoc (ψ n s)⁻¹.1 _ (V₀ n),
        Matrix.trace_mul_comm (ψ n s)⁻¹.1 _]
      simp only [Matrix.mul_assoc]
    have hinv (m : Fin N₁) : (b_pts n - a_pts m)⁻¹ = -(1 / (a_pts m - b_pts n)) := by
      have hne : a_pts m - b_pts n ≠ 0 := sub_ne_zero.mpr (hab m n)
      have hne' : b_pts n - a_pts m ≠ 0 := sub_ne_zero.mpr (hab m n).symm
      field_simp [hne, hne']
      ring
    simp_rw [htr, hinv, neg_mul, Finset.sum_neg_distrib]
    ring
  have hs_eq (s : Worldsheet) :
      (∑ m : Fin N₁, defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis) +
        (∑ n : Fin N₂, defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis) =
      Matrix.trace (
        (∑ m : Fin N₁, (φ m s)⁻¹.1 *
          (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
        (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
        (2 : ℂ) • ∑ m : Fin N₁, ∑ n : Fin N₂,
          (1 / (a_pts m - b_pts n)) •
            (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) := by
    simp only [hU_pt, hV_pt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, one_div]
    rw [Finset.sum_comm (f := fun m n ↦
      (a_pts m - b_pts n)⁻¹ *
        Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))]
    ring
  have hint_sum : Integrable (fun s : Worldsheet ↦
      (∑ m : Fin N₁, defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis) +
        (∑ n : Fin N₂, defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis)) :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hintU m).add
      (integrable_finsetSum Finset.univ fun n _ ↦ hintV n)
  refine ⟨hint_sum.congr (ae_of_all _ hs_eq), ?_⟩
  have hsumU :
      (∑ m : Fin N₁, ∫ s : Worldsheet, defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis) =
        ∫ s : Worldsheet, ∑ m : Fin N₁, defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis :=
    (integral_finsetSum Finset.univ fun m _ ↦ hintU m).symm
  have hsumV :
      (∑ n : Fin N₂, ∫ s : Worldsheet, defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis) =
        ∫ s : Worldsheet, ∑ n : Fin N₂, defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis :=
    (integral_finsetSum Finset.univ fun n _ ↦ hintV n).symm
  rw [defectAction_def, hsumU, hsumV, sub_eq_add_neg, ← neg_add,
    ← integral_add (integrable_finsetSum Finset.univ fun m _ ↦ hintU m)
      (integrable_finsetSum Finset.univ fun n _ ↦ hintV n)]
  congr 1
  exact integral_congr_ae (ae_of_all _ hs_eq)

/-- 2d Zakharov–Mikhailov action (eq. (2.18), Section 2.6):
$$S_{\mathrm{2d}}(\{\phi_m\}, \{\psi_n\})
  = -\int_\Sigma \mathrm{Tr}\bigg(
      \sum_{m=1}^{N_1} \phi_m^{-1}(\partial_\eta - V_0)\phi_m U_m^{(0)}
      - \sum_{n=1}^{N_2} \psi_n^{-1}(\partial_\xi - U_0)\psi_n V_n^{(0)}
      - \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \frac{U_m V_n}{a_m - b_n}
    \bigg) d\eta \wedge d\xi.$$ -/
def zakharovMikhailovAction {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) : ℂ :=
  -∫ s : Worldsheet, Matrix.trace (
    (∑ m : Fin N₁, (φ m s)⁻¹.1 * (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) *
      U₀ m) -
    (∑ n : Fin N₂, (ψ n s)⁻¹.1 * (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) *
      V₀ n) -
    ∑ m : Fin N₁, ∑ n : Fin N₂,
      (1 / (a_pts m - b_pts n)) •
        (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))

/-- Sum of the reduced 4d Chern–Simons action (eq. (2.16)) and the defect evaluation
(eq. (2.17)) equals the 2d Zakharov–Mikhailov action (eq. (2.18)), together with
integrability of the resulting 2d worldsheet density. -/
theorem s4dReducedLax_add_defectAction_eq_zakharovMikhailovAction {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hab : ∀ m n, a_pts m ≠ b_pts n)
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s : Worldsheet ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s : Worldsheet ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hint2 : ∀ m n, Integrable (fun s : Worldsheet ↦
      (1 / (a_pts m - b_pts n)) *
        Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))) :
    Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (∑ m : Fin N₁, (φ m s)⁻¹.1 *
        (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
      (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
      ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) •
          (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))) ∧
    s4dReducedLax a_pts b_pts (fun m s ↦ dressedU U₀ (fun k ↦ φ k s) m)
        (fun n s ↦ dressedV V₀ (fun k ↦ ψ k s) n) +
      defectAction a_pts b_pts U₀ V₀ A φ ψ =
      zakharovMikhailovAction a_pts b_pts U₀ V₀ U₀_bg V₀_bg φ ψ := by
  obtain ⟨hint1, hdef⟩ := defectAction_on_laxConnection a_pts b_pts U₀ V₀ U₀_bg V₀_bg A φ ψ hab
    hA_eta hA_xi hintU hintV
  have hint_sum : Integrable (fun s : Worldsheet ↦
      ∑ m : Fin N₁, ∑ n : Fin N₂, (1 / (a_pts m - b_pts n)) *
        Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) :=
    integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint2 m n
  have hs_eq (s : Worldsheet) :
      (∑ m : Fin N₁, ∑ n : Fin N₂, (1 / (a_pts m - b_pts n)) *
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) +
        Matrix.trace (
          (∑ m : Fin N₁, (φ m s)⁻¹.1 *
            (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
          (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
            (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
          (2 : ℂ) • ∑ m : Fin N₁, ∑ n : Fin N₂,
            (1 / (a_pts m - b_pts n)) •
              (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) =
      Matrix.trace (
        (∑ m : Fin N₁, (φ m s)⁻¹.1 *
          (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
        (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (1 / (a_pts m - b_pts n)) •
            (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    ring
  refine ⟨(hint_sum.add hint1).congr (ae_of_all _ hs_eq), ?_⟩
  rw [hdef, s4dReducedLax_def, zakharovMikhailovAction]
  have hsum_int :
      (∑ m : Fin N₁, ∑ n : Fin N₂, ∫ s : Worldsheet,
        (1 / (a_pts m - b_pts n)) *
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) =
      ∫ s : Worldsheet, ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) *
          Matrix.trace (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n) := by
    simp_rw [← integral_finsetSum _ fun n _ ↦ hint2 _ n]
    exact (integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint2 m n).symm
  rw [hsum_int, ← neg_add, ← integral_add hint_sum hint1]
  congr 1
  exact integral_congr_ae (ae_of_all _ hs_eq)

/-- In the residual gauge $U_0 = V_0 = 0$ (Section 3.1), `zakharovMikhailovAction` agrees with
$-\int_\Sigma L_{\mathrm{ZM}}(\partial_\eta, \partial_\xi)$. -/
theorem zakharovMikhailovAction_zero_bg_eq_neg_integral_lagrangianZM {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hab : ∀ m n, a_pts m ≠ b_pts n)
    (hint : Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (∑ m : Fin N₁, (φ m s)⁻¹.1 * partialEta (fun t ↦ (φ m t).1) s * U₀ m) -
      (∑ n : Fin N₂, (ψ n s)⁻¹.1 * partialXi (fun t ↦ (ψ n t).1) s * V₀ n) -
      ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) •
          (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)))) :
    Integrable (fun s : Worldsheet ↦ lagrangianZM a_pts b_pts U₀ V₀
      (fun t m ↦ φ m t) (fun t n ↦ ψ n t) s ![worldsheetEta, worldsheetXi]) ∧
    zakharovMikhailovAction a_pts b_pts U₀ V₀ 0 0 φ ψ =
      -∫ s : Worldsheet, lagrangianZM a_pts b_pts U₀ V₀
        (fun t m ↦ φ m t) (fun t n ↦ ψ n t) s ![worldsheetEta, worldsheetXi] := by
  have hinv (m : Fin N₁) (n : Fin N₂) :
      1 / (a_pts m - b_pts n) = (a_pts m - b_pts n)⁻¹ :=
    eq_inv_of_mul_eq_one_left (div_mul_cancel₀ (1 : ℂ) (sub_ne_zero.mpr (hab m n)))
  have hpt (s : Worldsheet) :
      Matrix.trace (
        (∑ m : Fin N₁, (φ m s)⁻¹.1 * partialEta (fun t ↦ (φ m t).1) s * U₀ m) -
        (∑ n : Fin N₂, (ψ n s)⁻¹.1 * partialXi (fun t ↦ (ψ n t).1) s * V₀ n) -
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (1 / (a_pts m - b_pts n)) •
            (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) =
      lagrangianZM a_pts b_pts U₀ V₀
        (fun t m ↦ φ m t) (fun t n ↦ ψ n t) s ![worldsheetEta, worldsheetXi] := by
    simp [lagrangianZM_def, lagrangianDensityZM_def, hinv]
  refine ⟨hint.congr (ae_of_all _ hpt), ?_⟩
  simp [zakharovMikhailovAction, lagrangianZM_def, lagrangianDensityZM_def, hinv]

end ZakharovMikhailovReduction

/-! ### 2. Two-Point Linear Chiral Model & Sign Comparison (Section 2.7) -/

section LinearChiralModel

private lemma partialXi_const_add_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Worldsheet → ℝ} {s : Worldsheet} (hg : DifferentiableAt ℝ g s) (C v : F) :
    partialXi (fun t ↦ C + g t • v) s = partialXi g s • v := by
  have hfd : HasFDerivAt (fun t : Worldsheet ↦ C + g t • v) ((fderiv ℝ g s).smulRight v) s := by
    have hsum : HasFDerivAt ((fun _ : Worldsheet ↦ C) + fun t ↦ g t • v)
        (0 + (fderiv ℝ g s).smulRight v) s :=
      (hasFDerivAt_const (𝕜 := ℝ) C s).add (hg.hasFDerivAt.smul_const v)
    exact hsum.congr_fderiv (zero_add _)
  rw [partialXi_def, partialXi_def, hfd.fderiv]
  simp

private lemma partialXi_ofReal {g : Worldsheet → ℝ} {s : Worldsheet} (hg : DifferentiableAt ℝ g s) :
    partialXi (fun t ↦ (g t : ℂ)) s = ((partialXi g s : ℝ) : ℂ) := by
  have hfd : HasFDerivAt (fun t ↦ (g t : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g s)) s :=
    Complex.ofRealCLM.hasFDerivAt.comp s hg.hasFDerivAt
  rw [partialXi_def, partialXi_def, hfd.fderiv]
  simp

/-- Two-point linear chiral model action (Appadu–Hollowood–Price, eq. (3.20), Section 2.7) with
coupling
$2\nu = a_0 - b_0$ and constant reference matrix $\Lambda \in \mathfrak{gl}_N(\mathbb{C})$. -/
def linearChiralModelAction {N : ℕ} (ν : ℂ) (Λ : Matrix (Fin N) (Fin N) ℂ)
    (φ ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) : ℂ :=
  ∫ s : Worldsheet, Matrix.trace (
    (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
    (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ -
    (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1)))

/-- Specialization of the 2d Zakharov–Mikhailov action (eq. (2.18), Section 2.7) to
$N_1 = N_2 = 1$, $U_0 = V_0 = 0$, $U_0^{(0)} = -\Lambda$, $V_0^{(0)} = \Lambda$, and
$2\nu = a_0 - b_0$ yields `linearChiralModelAction ν Λ φ ψ` (note the $-\frac{1}{2\nu}$ sign on
the interaction term; see `README.md#formalization-notes`). -/
theorem zakharovMikhailovAction_twoPoint_linearChiralModel {N : ℕ}
    (a₀ b₀ ν : ℂ) (hab : a₀ ≠ b₀) (hν : 2 * ν = a₀ - b₀) (Λ : Matrix (Fin N) (Fin N) ℂ)
    (φ ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hint : Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
      (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ -
      (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1))))) :
    Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (∑ _ : Fin 1, (φ s)⁻¹.1 *
        (partialEta (fun t ↦ (φ t).1) s - (0 : Worldsheet → Matrix (Fin N) (Fin N) ℂ) s *
          (φ s).1) * (-Λ)) -
      (∑ _ : Fin 1, (ψ s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ t).1) s - (0 : Worldsheet → Matrix (Fin N) (Fin N) ℂ) s *
          (ψ s).1) * Λ) -
      ∑ _ : Fin 1, ∑ _ : Fin 1,
        (1 / (a₀ - b₀)) •
          (dressedU (fun _ : Fin 1 ↦ -Λ) (fun _ ↦ φ s) 0 *
            dressedV (fun _ : Fin 1 ↦ Λ) (fun _ ↦ ψ s) 0))) ∧
    zakharovMikhailovAction (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀)
        (fun _ : Fin 1 ↦ -Λ) (fun _ : Fin 1 ↦ Λ) 0 0
        (fun _ : Fin 1 ↦ φ) (fun _ : Fin 1 ↦ ψ) =
      linearChiralModelAction ν Λ φ ψ := by
  have hinv : (a₀ - b₀)⁻¹ = 1 / (2 * ν) := by
    have hne : a₀ - b₀ ≠ 0 := sub_ne_zero.mpr hab
    have hν0 : ν ≠ 0 := right_ne_zero_of_mul (hν ▸ hne)
    field_simp [hne, hν0]
    exact hν
  have hpt (s : Worldsheet) :
      -(Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ -
        (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1)))) =
      Matrix.trace (
        (∑ _ : Fin 1, (φ s)⁻¹.1 *
          (partialEta (fun t ↦ (φ t).1) s - (0 : Worldsheet → Matrix (Fin N) (Fin N) ℂ) s *
            (φ s).1) * (-Λ)) -
        (∑ _ : Fin 1, (ψ s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ t).1) s - (0 : Worldsheet → Matrix (Fin N) (Fin N) ℂ) s *
            (ψ s).1) * Λ) -
        ∑ _ : Fin 1, ∑ _ : Fin 1,
          (1 / (a₀ - b₀)) •
            (dressedU (fun _ : Fin 1 ↦ -Λ) (fun _ ↦ φ s) 0 *
              dressedV (fun _ : Fin 1 ↦ Λ) (fun _ ↦ ψ s) 0)) := by
    simp only [Pi.zero_apply, zero_mul, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, dressedU_def, dressedV_def, one_div, hinv, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
      smul_eq_mul]
    ring
  refine ⟨hint.neg.congr (ae_of_all _ hpt), ?_⟩
  simp only [zakharovMikhailovAction, linearChiralModelAction, Pi.zero_apply, zero_mul, sub_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dressedU_def, dressedV_def,
    one_div, hinv]
  rw [← integral_neg]
  congr 1
  ext s
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Smooth, compactly supported $GL_2(\mathbb{C})$ counterexample witnessing the potential sign
discrepancy in `main.tex` Section 2.7 (which writes $+\frac{1}{2\nu}$ rather than the derived
$-\frac{1}{2\nu}$ in `linearChiralModelAction`): there exist $a_0 \neq b_0$, $\nu = (a_0 - b_0)/2$,
$\Lambda \in \mathfrak{gl}_2(\mathbb{C})$, and smooth fields $\phi, \psi : \Sigma \to
GL_2(\mathbb{C})$ trivial outside a compact set such that both actions are integrable and
`linearChiralModelAction ν Λ φ ψ` strictly differs from the printed `$+1/(2\nu)$` expression. -/
theorem exists_linearChiralModel_sign_discrepancy :
    ∃ (a₀ b₀ ν : ℂ) (_ : a₀ ≠ b₀) (_ : 2 * ν = a₀ - b₀)
      (Λ : Matrix (Fin 2) (Fin 2) ℂ)
      (φ ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      Integrable (fun s : Worldsheet ↦ Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ -
        (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1)))) ∧
      Integrable (fun s : Worldsheet ↦ Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ +
        (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1)))) ∧
      zakharovMikhailovAction (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀)
          (fun _ : Fin 1 ↦ -Λ) (fun _ : Fin 1 ↦ Λ) 0 0
          (fun _ : Fin 1 ↦ φ) (fun _ : Fin 1 ↦ ψ) ≠
        ∫ s : Worldsheet, Matrix.trace (
          (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * Λ +
          (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * Λ +
          (1 / (2 * ν)) • ((φ s).1 * Λ * (φ s)⁻¹.1 * ((ψ s).1 * Λ * (ψ s)⁻¹.1))) := by
  let b : ContDiffBump (0 : Worldsheet) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : Worldsheet → ℝ := b
  let fC : Worldsheet → ℂ := fun t ↦ (f t : ℂ)
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 (1 : ℂ)
  let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 (1 : ℂ)
  have hf_cont : Continuous f := b.continuous
  have hf_cs : HasCompactSupport f := b.hasCompactSupport
  have hint_sq : Integrable (fun s : Worldsheet ↦ f s ^ 2) :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport
      (hf_cs.mono fun s ↦ mt fun hs ↦ by simp [hs])
  have hpos : 0 < ∫ s : Worldsheet, f s ^ 2 := by
    have hmem : ∀ s ∈ Metric.closedBall (0 : Worldsheet) 1, f s = 1 :=
      fun s hs ↦ b.one_of_mem_closedBall hs
    have hball_pos : 0 < volume.real (Metric.closedBall (0 : Worldsheet) 1) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
        (measure_closedBall_lt_top).ne
    have hle : ∫ s in Metric.closedBall (0 : Worldsheet) 1, (1 : ℝ) ≤
        ∫ s in Metric.closedBall (0 : Worldsheet) 1, f s ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn
        measurableSet_closedBall fun s hs ↦ ?_
      rw [hmem s hs]; norm_num
    have hge : ∫ s in Metric.closedBall (0 : Worldsheet) 1, f s ^ 2 ≤
        ∫ s : Worldsheet, f s ^ 2 :=
      setIntegral_le_integral hint_sq (ae_of_all _ fun s ↦ sq_nonneg (f s))
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle
    linarith
  have hf_diff (s : Worldsheet) : DifferentiableAt ℝ f s :=
    ((b.contDiff (n := 1)).differentiable one_ne_zero) s
  have hfC_cd : ContDiff ℝ 1 fC := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
  have hfC_cs : HasCompactSupport fC := hf_cs.comp_left Complex.ofReal_zero
  obtain ⟨_, ⟨hint_px, hzero_px⟩⟩ := integral_worldsheet_partial_eq_zero hfC_cd hfC_cs
  let φ : Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun _ ↦ 1
  let ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun s ↦
    { val := 1 + fC s • E10
      inv := 1 - fC s • E10
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E10, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E10, Matrix.mul_apply, Fin.sum_univ_two] }
  have hφ_kin (s : Worldsheet) :
      Matrix.trace ((φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * E01) = 0 := by
    simp [φ, partialEta_def]
  have hψ_deriv (s : Worldsheet) :
      partialXi (fun t ↦ (ψ t).1) s = (partialXi fC s) • E10 := by
    have heq : (fun t : Worldsheet ↦ (ψ t).1) = fun t ↦ 1 + f t • E10 := by
      ext t i j; simp [ψ, fC, Complex.real_smul]
    rw [heq, partialXi_const_add_real_smul (hf_diff s) 1 E10,
      show fC = (fun t ↦ (f t : ℂ)) from rfl, partialXi_ofReal (hf_diff s)]
    exact (Complex.coe_smul (partialXi f s) E10).symm
  have hψ_kin (s : Worldsheet) :
      Matrix.trace ((ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * E01) = partialXi fC s := by
    rw [hψ_deriv s, Matrix.trace_fin_two]
    simp [ψ, E10, E01, Matrix.mul_apply, Fin.sum_univ_two]
  have hinter (s : Worldsheet) :
      Matrix.trace ((φ s).1 * E01 * (φ s)⁻¹.1 * ((ψ s).1 * E01 * (ψ s)⁻¹.1)) =
        -((f s ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two]
    simp only [φ, ψ, E01, E10, fC, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Fin.sum_univ_two, smul_eq_mul, Fin.isValue]
    norm_num
    ring
  have hint_sqC : Integrable (fun s : Worldsheet ↦ ((f s ^ 2 : ℝ) : ℂ)) := hint_sq.ofReal
  have hint_half_sq : Integrable (fun s : Worldsheet ↦ ((1 / 2 : ℂ) * ((f s ^ 2 : ℝ) : ℂ))) :=
    hint_sqC.const_mul (1 / 2 : ℂ)
  have htr_minus (s : Worldsheet) :
      Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * E01 +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * E01 -
        (1 / (2 * (1 : ℂ))) •
          ((φ s).1 * E01 * (φ s)⁻¹.1 * ((ψ s).1 * E01 * (ψ s)⁻¹.1))) =
        partialXi fC s + (1 / 2 : ℂ) * ((f s ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hφ_kin s, hψ_kin s, hinter s, zero_add]
    ring
  have htr_plus (s : Worldsheet) :
      Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * E01 +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * E01 +
        (1 / (2 * (1 : ℂ))) •
          ((φ s).1 * E01 * (φ s)⁻¹.1 * ((ψ s).1 * E01 * (ψ s)⁻¹.1))) =
        partialXi fC s - (1 / 2 : ℂ) * ((f s ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hφ_kin s, hψ_kin s, hinter s, zero_add]
    ring
  have hint_minus :
      Integrable (fun s : Worldsheet ↦ Matrix.trace (
        (φ s)⁻¹.1 * partialEta (fun t ↦ (φ t).1) s * E01 +
        (ψ s)⁻¹.1 * partialXi (fun t ↦ (ψ t).1) s * E01 -
        (1 / (2 * (1 : ℂ))) •
          ((φ s).1 * E01 * (φ s)⁻¹.1 * ((ψ s).1 * E01 * (ψ s)⁻¹.1)))) :=
    (hint_px.add hint_half_sq).congr (ae_of_all _ fun s ↦ (htr_minus s).symm)
  refine ⟨(1 : ℂ), (-1 : ℂ), (1 : ℂ), by norm_num, by norm_num, E01, φ, ψ, hint_minus, ?_, ?_⟩
  · exact (hint_px.sub hint_half_sq).congr (ae_of_all _ fun s ↦ (htr_plus s).symm)
  · rw [(zakharovMikhailovAction_twoPoint_linearChiralModel (1 : ℂ) (-1 : ℂ) (1 : ℂ)
      (by norm_num) (by norm_num) E01 φ ψ hint_minus).2]
    unfold linearChiralModelAction
    simp_rw [htr_minus, htr_plus]
    rw [integral_add hint_px hint_half_sq, integral_sub hint_px hint_half_sq, hzero_px,
      zero_add, zero_sub, integral_const_mul, integral_complex_ofReal]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
    norm_num at hre
    linarith

/-- Overall sign relation between `zakharovMikhailovAction` (eq. (2.18)) and the action
of Zakharov and Mikhailov (*Funct. Anal. Appl.* 14 (1980), eq. (10), `main.tex` line 612). -/
theorem zakharovMikhailovAction_eq_neg_originalSign {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hint : Integrable (fun s : Worldsheet ↦ Matrix.trace (
      (∑ m : Fin N₁, (φ m s)⁻¹.1 *
        (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
      (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
      ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) •
          (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)))) :
    Integrable (fun s : Worldsheet ↦ -Matrix.trace (
      (∑ m : Fin N₁, (φ m s)⁻¹.1 *
        (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
      (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
      ∑ m : Fin N₁, ∑ n : Fin N₂,
        (1 / (a_pts m - b_pts n)) •
          (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n))) ∧
    -zakharovMikhailovAction a_pts b_pts U₀ V₀ U₀_bg V₀_bg φ ψ =
      ∫ s : Worldsheet, Matrix.trace (
        (∑ m : Fin N₁, (φ m s)⁻¹.1 *
          (partialEta (fun t ↦ (φ m t).1) s - V₀_bg s * (φ m s).1) * U₀ m) -
        (∑ n : Fin N₂, (ψ n s)⁻¹.1 *
          (partialXi (fun t ↦ (ψ n t).1) s - U₀_bg s * (ψ n s).1) * V₀ n) -
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (1 / (a_pts m - b_pts n)) •
            (dressedU U₀ (fun k ↦ φ k s) m * dressedV V₀ (fun k ↦ ψ k s) n)) :=
  ⟨hint.neg, by simp [zakharovMikhailovAction]⟩

end LinearChiralModel

end Papers.arxiv_2012_04431

end
