module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "New cosmological
   solutions in hybrid metric-Palatini gravity from dynamical symmetries", arXiv:2011.05615
   (v1), https://arxiv.org/abs/2011.05615, DOI: https://doi.org/10.1142/S0217732321501005.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DynamicalNoether
public import Papers.arxiv_2011_05615.HybridGravity
public import Papers.arxiv_2011_05615.PotentialsAndSymmetries
public import Papers.arxiv_2011_05615.SolutionsA
public import Papers.arxiv_2011_05615.SolutionsB
public import Papers.arxiv_2011_05615.SolutionsC
public import Papers.arxiv_2011_05615.SolutionsD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Non-Degenerate Witnesses and Statement-Discrepancy Counterexamples

This module supplies non-degenerate intended-domain joint-satisfiability witnesses and compiling
genuine-carrier counterexamples for *New cosmological solutions in hybrid metric-Palatini
gravity from dynamical symmetries* (`arXiv:2011.05615v1`), under standard Lean axioms.

## Main contents

1. **Intended-domain joint-satisfiability witnesses**:
   - `witness_hybridFLRW_cosmic_and_conformal`: explicit non-constant cosmic (`N = 1`) and
     conformal (`N = a`) FLRW solutions for `potentialB 6 6`, satisfying `Eqs. (8)`–`(11)`,
     Euler–Lagrange equations, `hybridActionDensity`, `eulerLagrangeB`, `constraintB`,
     `separatedOdeB`, and `conservedPhiB = 0`.
   - `witness_hybridPhaseRegular_all_potentials`: concrete phase point `z ∈ hybridPhaseDomain`
     with all components nonzero where `TauCeti.IsRegularPoint` holds simultaneously for
     `hybridIntegrableMapA 2`, `hybridIntegrableMapB 2 3`, `hybridIntegrableMapC 2 3`, and
     `hybridIntegrableMapD 2 3`.
   - `witness_deSitter_potentialD`: non-degenerate `1 / t` de Sitter solution for `V₀ = 5, V₁ = -3`
     via `uSolD`, `vSolD`.
   - `witness_jacobi_potentialB`: non-constant coupled Jacobi elliptic solution for `V₀ = -3`,
     `V₁ = 3`, `h₁ = 3`.
2. **Source discrepancy counterexamples**:
   - `erratum_s03_flrw_counterexample`, `erratum_LB09_factor_two_counterexample`,
     `erratum_fC_clairaut_counterexample`, `sourcePhiD`, `sourcePhiD_phase`,
     `erratum_phiD_missing_a5_counterexample`, `erratum_rA_V0_power_counterexample`,
     `erratum_VA_thetaB_real_obstruction`, `erratum_VB_power_law_and_laurent_counterexample`,
     `erratum_VC_separated_coeff_counterexample`,
     `erratum_VC_factor_two_and_laurent_counterexample`, and
     `erratum_VD_factor_six_counterexample`.
-/

public section

namespace Papers.arxiv_2011_05615

open ContinuousLinearMap Filter Set Topology TauCeti TauCeti.Real
open scoped ContDiff Manifold

/-! ### 1. Non-Degenerate Intended-Domain Joint-Satisfiability Witnesses -/

private noncomputable def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

@[simp]
private theorem proj2_apply (i : Fin 2) (x : Fin 2 → ℝ) : proj2 i x = x i := rfl

private theorem hasDerivAt_cosmicPhi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((1 + Real.exp s)⁻¹) ^ 2)
      (-2 * Real.exp t / (1 + Real.exp t) ^ 3) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp s)⁻¹)
      (-Real.exp t / (1 + Real.exp t) ^ 2) t :=
    ((hasDerivAt_inv hden).comp t hexp).congr_deriv (by ring)
  refine (hinv.fun_pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hden]

private theorem hasDerivAt_cosmicPhiDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -2 * Real.exp s / (1 + Real.exp s) ^ 3)
      (2 * Real.exp t * (2 * Real.exp t - 1) / (1 + Real.exp t) ^ 4) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp s) (-2 * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (-2)
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp s) ^ 3)
      (3 * (1 + Real.exp t) ^ 2 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_add 1).fun_pow 3
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  refine (hnum.fun_div hden (pow_ne_zero 3 hpos)).congr_deriv ?_
  field_simp [hpos]; ring

/-- Non-degenerate cosmic (`N = 1`) and conformal (`N = a_c`) FLRW solutions for `potentialB 6 6`,
jointly satisfying `Eqs. (8)`–`(11)`, Euler–Lagrange equations, `hybridActionDensity`,
`eulerLagrangeB`, `constraintB`, `separatedOdeB`, and `conservedPhiB = 0`. -/
theorem witness_hybridFLRW_cosmic_and_conformal :
    let V : ℝ → ℝ := potentialB 6 6
    let a : ℝ → ℝ := fun t ↦ Real.exp t
    let φ : ℝ → ℝ := fun t ↦ ((1 + Real.exp t)⁻¹) ^ 2
    let a_c : ℝ → ℝ := fun τ ↦ (1 - τ)⁻¹
    let φ_c : ℝ → ℝ := fun τ ↦ ((1 - τ) / (2 - τ)) ^ 2
    let ψ_c : ℝ → ℝ := fun τ ↦ (2 - τ)⁻¹
    (a 0 ≠ a 1 ∧ φ 0 ≠ φ 1) ∧
    (∀ t : ℝ, 0 < a t ∧ 0 < φ t ∧
      friedmannEq V (a t) (deriv a t) (φ t) (deriv φ t) ∧
      raychaudhuriEq V (deriv a t / a t)
        ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2)
        (φ t) (deriv φ t) (deriv (deriv φ) t) ∧
      kleinGordonEq (2 * 6 * φ t) (deriv a t / a t)
        ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2)
        (φ t) (deriv φ t) (deriv (deriv φ) t) ∧
      deriv (fun N ↦ hybridLagrangian V N (a t) (deriv a t) (φ t) (deriv φ t)) 1 = 0 ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ hybridLagrangian V 1 (a s) u (φ s) (deriv φ s))
          (deriv a s))
        (deriv (fun u ↦ hybridLagrangian V 1 u (deriv a t) (φ t) (deriv φ t)) (a t)) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ hybridLagrangian V 1 (a s) (deriv a s) (φ s) u)
          (deriv φ s))
        (deriv (fun u ↦ hybridLagrangian V 1 (a t) (deriv a t) u (deriv φ t)) (φ t)) t ∧
      HasDerivAt (fun s ↦ 6 * (1 + φ s) * a s ^ 2 * deriv a s / 1)
        (hybridActionDensity V (fun _ ↦ 1) a φ (fun _ ↦ 0)
            (deriv a) (deriv (deriv a)) (deriv φ) t +
          hybridLagrangian V 1 (a t) (deriv a t) (φ t) (deriv φ t)) t) ∧
    (a_c 0 ≠ a_c (1 / 4) ∧ φ_c 0 ≠ φ_c (1 / 4)) ∧
    (∀ t : ℝ, 0 < t → a_c (1 - Real.exp (-t)) = a t ∧ φ_c (1 - Real.exp (-t)) = φ t) ∧
    (∀ τ ∈ Set.Ioo (-1 : ℝ) (1 / 2),
      ![a_c τ, φ_c τ] ∈ hybridDomain ∧
      a_c τ * Real.sqrt (φ_c τ) = ψ_c τ ∧
      eulerLagrangeB 6 6 (a_c τ) (deriv (deriv a_c) τ) (ψ_c τ) (deriv (deriv ψ_c) τ) ∧
      constraintB 6 6 (a_c τ) (deriv a_c τ) (ψ_c τ) (deriv ψ_c τ) ∧
      separatedOdeB 6 6 0 (a_c τ) (deriv a_c τ) (ψ_c τ) (deriv ψ_c τ) ∧
      conservedPhiB 6 ![a_c τ, φ_c τ] ![deriv a_c τ, deriv φ_c τ] = 0) := by
  intro V a φ a_c φ_c ψ_c
  have hda : ∀ s : ℝ, HasDerivAt a (a s) s := fun s ↦ Real.hasDerivAt_exp s
  have hda_eq : deriv a = a := funext fun s ↦ (hda s).deriv
  have hdφ : ∀ s : ℝ, HasDerivAt φ (-2 * Real.exp s / (1 + Real.exp s) ^ 3) s :=
    hasDerivAt_cosmicPhi
  have hdφ_eq : deriv φ = fun s ↦ -2 * Real.exp s / (1 + Real.exp s) ^ 3 :=
    funext fun s ↦ (hdφ s).deriv
  have hddφ : ∀ s : ℝ, HasDerivAt (deriv φ)
      (2 * Real.exp s * (2 * Real.exp s - 1) / (1 + Real.exp s) ^ 4) s := fun s ↦ by
    rw [hdφ_eq]; exact hasDerivAt_cosmicPhiDeriv s
  refine ⟨⟨by simp only [a, Real.exp_zero]; exact ne_of_lt (Real.one_lt_exp_iff.mpr one_pos),
    by
      simp only [φ, Real.exp_zero]
      intro h; have hinv := congrArg Inv.inv h
      simp only [← inv_pow, inv_inv] at hinv; norm_num at hinv
      nlinarith [Real.one_lt_exp_iff.mpr one_pos]⟩, fun t ↦ ?_,
    ⟨by norm_num [a_c], by norm_num [φ_c]⟩, fun t _ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have ha_pos : 0 < a t := Real.exp_pos t
    have hφ_pos : 0 < φ t := by dsimp only [φ]; positivity
    have h1x : 1 + Real.exp t ≠ 0 := by positivity
    have hda' : HasDerivAt (deriv a) (a t) t := by rw [hda_eq]; exact hda t
    have hda_val : deriv a t = a t := by rw [hda_eq]
    have hdda_val : deriv (deriv a) t = a t := by rw [hda_eq, hda_eq]
    have hdφ_val : deriv φ t = -2 * Real.exp t / (1 + Real.exp t) ^ 3 := (hdφ t).deriv
    have hddφ_val : deriv (deriv φ) t =
        2 * Real.exp t * (2 * Real.exp t - 1) / (1 + Real.exp t) ^ 4 := (hddφ t).deriv
    have hfr : friedmannEq V (a t) (deriv a t) (φ t) (deriv φ t) := by
      rw [friedmannEq_def, hda_val, hdφ_val]; simp only [V, potentialB_apply, a, φ]
      field_simp [ha_pos.ne', h1x]; ring
    have hray : raychaudhuriEq V (deriv a t / a t)
        ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2)
        (φ t) (deriv φ t) (deriv (deriv φ) t) := by
      rw [raychaudhuriEq_def, hda_val, hdda_val, hdφ_val, hddφ_val]
      simp only [V, potentialB_apply, a, φ]; field_simp [ha_pos.ne', h1x]; ring
    have hkg : kleinGordonEq (2 * 6 * φ t) (deriv a t / a t)
        ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2)
        (φ t) (deriv φ t) (deriv (deriv φ) t) := by
      rw [kleinGordonEq_def, hda_val, hdda_val, hdφ_val, hddφ_val]; simp only [φ]
      field_simp [ha_pos.ne', h1x]; ring
    have hel_a := (eulerLagrange_a_hybridLagrangian_iff_raychaudhuriEq V
      ((hda t).congr_deriv hda_val.symm) (hda'.congr_deriv hdda_val.symm)
      ((hdφ t).congr_deriv hdφ_val.symm) ((hddφ t).congr_deriv hddφ_val.symm)
      ha_pos.ne').2 hray
    have hV_d : HasDerivAt V (2 * 6 * φ t) (φ t) := by
      simpa only [V] using hasDerivAt_potentialB 6 6 (φ t)
    have hel_φ := (eulerLagrange_phi_hybridLagrangian_iff_kleinGordonEq V
      ((hda t).congr_deriv hda_val.symm) (hda'.congr_deriv hdda_val.symm)
      ((hdφ t).congr_deriv hdφ_val.symm) ((hddφ t).congr_deriv hddφ_val.symm)
      hV_d ha_pos.ne' hφ_pos.ne').2 hkg
    have hact := hybridActionDensity_add_hybridLagrangian_eq_deriv V
      (N := fun _ ↦ (1 : ℝ)) (N' := fun _ ↦ (0 : ℝ))
      (hasDerivAt_const t (1 : ℝ)) ((hda t).congr_deriv hda_val.symm)
      (hda'.congr_deriv hdda_val.symm) ((hdφ t).congr_deriv hdφ_val.symm)
      one_ne_zero ha_pos.ne' hφ_pos.ne'
    exact ⟨ha_pos, hφ_pos, hfr, hray, hkg,
      (partialN_hybridLagrangian_eq_zero_iff_friedmannEq V _ _ _ _).2 hfr,
      hel_a, hel_φ, hact⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [a_c, a]
      rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, Real.exp_neg, inv_inv]
    · dsimp only [φ_c, φ]
      rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring,
        show 2 - (1 - Real.exp (-t)) = 1 + Real.exp (-t) by ring, Real.exp_neg]
      have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have h1x : 1 + Real.exp t ≠ 0 := by positivity
      congr 1; field_simp [hexp, h1x]; ring
  · have h1τ : 0 < 1 - τ := by linarith [hτ.2]
    have h2τ : 0 < 2 - τ := by linarith [hτ.2]
    have hτ1 : τ ≠ 1 := by linarith
    have hτ2 : τ ≠ 2 := by linarith
    have hmem : ![a_c τ, φ_c τ] ∈ hybridDomain := by
      rw [mem_hybridDomain_iff]
      exact ⟨inv_pos.mpr h1τ, sq_pos_of_pos (div_pos h1τ h2τ)⟩
    have hsq : a_c τ * Real.sqrt (φ_c τ) = ψ_c τ := by
      dsimp only [a_c, φ_c, ψ_c]; rw [Real.sqrt_sq (div_pos h1τ h2τ).le]
      field_simp [h1τ.ne', h2τ.ne']
    have ha_sol := (h1_zero_exact_sol (V₀ := 6) (σ := -1) (by norm_num) (by norm_num) 1 hτ1).2
    have hψ_sol := (h1_zero_exact_sol (V₀ := 6) (σ := -1) (by norm_num) (by norm_num) 2 hτ2).2
    have ha_eq : a_c = fun s ↦ -1 * Real.sqrt (6 / 6) * (s - 1)⁻¹ := by
      ext s; simp only [a_c, div_self (by norm_num : (6 : ℝ) ≠ 0), Real.sqrt_one, neg_mul,
        one_mul, ← inv_neg, neg_sub]
    have hψ_eq : ψ_c = fun s ↦ -1 * Real.sqrt (6 / 6) * (s - 2)⁻¹ := by
      ext s; simp only [ψ_c, div_self (by norm_num : (6 : ℝ) ≠ 0), Real.sqrt_one, neg_mul,
        one_mul, ← inv_neg, neg_sub]
    have ha_ode : 6 * deriv a_c τ ^ 2 - 6 * a_c τ ^ 4 = 0 := by rw [ha_eq]; exact ha_sol.1
    have ha_el : deriv (deriv a_c) τ - 6 / 3 * a_c τ ^ 3 = 0 := by rw [ha_eq]; exact ha_sol.2
    have hψ_ode : 6 * deriv ψ_c τ ^ 2 - 6 * ψ_c τ ^ 4 = 0 := by rw [hψ_eq]; exact hψ_sol.1
    have hψ_el : deriv (deriv ψ_c) τ - 6 / 3 * ψ_c τ ^ 3 = 0 := by rw [hψ_eq]; exact hψ_sol.2
    refine ⟨hmem, hsq, ?_, ?_, ?_, ?_⟩
    · rw [eulerLagrangeB_iff]; exact ⟨ha_el, hψ_el⟩
    · rw [constraintB_iff]; linarith
    · rw [separatedOdeB_iff]; exact ⟨ha_ode, by linarith⟩
    · simp only [conservedPhiB_apply, Matrix.cons_val_zero]; exact ha_ode

private theorem diffAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private def quadMom (c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  c₀₀ z.1 * (z.2 (Pi.single 0 1)) ^ 2 +
    c₀₁ z.1 * (z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1)) +
    c₁₁ z.1 * (z.2 (Pi.single 1 1)) ^ 2 + c₀ z.1

private theorem quadMom_at_one {f : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ}
    {c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ}
    (hc00 : DifferentiableAt ℝ c₀₀ ![1, 1]) (hc01 : DifferentiableAt ℝ c₀₁ ![1, 1])
    (hc11 : DifferentiableAt ℝ c₁₁ ![1, 1]) (hc0 : DifferentiableAt ℝ c₀ ![1, 1])
    (heq : ∀ y ∈ hybridPhaseDomain, f y = quadMom c₀₀ c₀₁ c₁₁ c₀ y) :
    let q : Fin 2 → ℝ := ![1, 1]
    let p : StrongDual ℝ (Fin 2 → ℝ) := proj2 0 + proj2 1
    DifferentiableAt ℝ f (q, p) ∧
      HasDerivAt (fun t : ℝ ↦ f (q, p + t • proj2 0)) (2 * c₀₀ q + c₀₁ q) 0 ∧
      HasDerivAt (fun t : ℝ ↦ f (q, p + t • proj2 1)) (c₀₁ q + 2 * c₁₁ q) 0 := by
  intro q p
  have hmem (y : StrongDual ℝ (Fin 2 → ℝ)) : (q, y) ∈ hybridPhaseDomain := by
    simp [mem_hybridPhaseDomain_iff, q]
  have hev (i : Fin 2) :
      DifferentiableAt ℝ (fun y : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) ↦ y.2 (Pi.single i 1))
        (q, p) := by
    let e : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ)))
    exact e.differentiableAt (x := (q, p))
  have hcd {g : (Fin 2 → ℝ) → ℝ} (hg : DifferentiableAt ℝ g q) :
      DifferentiableAt ℝ (fun y : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) ↦ g y.1) (q, p) :=
    hg.comp (q, p)
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ))).differentiableAt
  have hdiff : DifferentiableAt ℝ f (q, p) := by
    refine ((((hcd hc00).fun_mul ((hev 0).fun_pow 2)).fun_add
      ((hcd hc01).fun_mul ((hev 0).fun_mul (hev 1)))).fun_add
      ((hcd hc11).fun_mul ((hev 1).fun_pow 2))).fun_add (hcd hc0) |>.congr_of_eventuallyEq ?_
    filter_upwards [hybridPhaseDomain.isOpen.mem_nhds (hmem p)] with y hy
    exact heq y hy
  have ht := (hasDerivAt_id (0 : ℝ)).const_add 1
  have h0 : HasDerivAt (fun t : ℝ ↦ f (q, p + t • proj2 0)) (2 * c₀₀ q + c₀₁ q) 0 := by
    have hd := ((((ht.fun_pow 2).const_mul (c₀₀ q)).fun_add
      ((ht.mul_const 1).const_mul (c₀₁ q))).add_const (c₁₁ q * 1 ^ 2)).add_const (c₀ q)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [heq _ (hmem _)]; simp [quadMom, proj2_apply, p]
    · simp; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ f (q, p + t • proj2 1)) (c₀₁ q + 2 * c₁₁ q) 0 := by
    have hd := ((((hasDerivAt_const (0 : ℝ) (c₀₀ q * 1 ^ 2)).fun_add
      ((ht.const_mul 1).const_mul (c₀₁ q))).fun_add
      ((ht.fun_pow 2).const_mul (c₁₁ q))).add_const (c₀ q))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [heq _ (hmem _)]; simp [quadMom, proj2_apply, p]
    · simp; ring
  exact ⟨hdiff, h0, h1⟩

private theorem regularPoint_quadMom_pair
    {H Φ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ}
    {a₀₀ a₀₁ a₁₁ a₀ b₀₀ b₀₁ b₁₁ b₀ : (Fin 2 → ℝ) → ℝ}
    (ha00 : DifferentiableAt ℝ a₀₀ ![1, 1]) (ha01 : DifferentiableAt ℝ a₀₁ ![1, 1])
    (ha11 : DifferentiableAt ℝ a₁₁ ![1, 1]) (ha0 : DifferentiableAt ℝ a₀ ![1, 1])
    (hHeq : ∀ y ∈ hybridPhaseDomain, H y = quadMom a₀₀ a₀₁ a₁₁ a₀ y)
    (hb00 : DifferentiableAt ℝ b₀₀ ![1, 1]) (hb01 : DifferentiableAt ℝ b₀₁ ![1, 1])
    (hb11 : DifferentiableAt ℝ b₁₁ ![1, 1]) (hb0 : DifferentiableAt ℝ b₀ ![1, 1])
    (hΦeq : ∀ y ∈ hybridPhaseDomain, Φ y = quadMom b₀₀ b₀₁ b₁₁ b₀ y)
    (hdet : (2 * a₀₀ ![1, 1] + a₀₁ ![1, 1]) * (b₀₁ ![1, 1] + 2 * b₁₁ ![1, 1]) -
      (a₀₁ ![1, 1] + 2 * a₁₁ ![1, 1]) * (2 * b₀₀ ![1, 1] + b₀₁ ![1, 1]) ≠ 0) :
    let q : Fin 2 → ℝ := ![1, 1]
    let p : StrongDual ℝ (Fin 2 → ℝ) := proj2 0 + proj2 1
    let z : hybridPhaseDomain := ⟨(q, p), by simp [mem_hybridPhaseDomain_iff, q]⟩
    TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ)
      (fun x : hybridPhaseDomain ↦ ![H x.1, Φ x.1]) z := by
  intro q p z
  obtain ⟨hH_diff, hdH0, hdH1⟩ := quadMom_at_one ha00 ha01 ha11 ha0 hHeq
  obtain ⟨hΦ_diff, hdP0, hdP1⟩ := quadMom_at_one hb00 hb01 hb11 hb0 hΦeq
  let F₀ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![H y, Φ y]
  have hF_diff : DifferentiableAt ℝ F₀ z.1 :=
    differentiableAt_pi.2 fun i ↦ by fin_cases i <;> [exact hH_diff; exact hΦ_diff]
  have hγ (k : Fin 2) : HasDerivAt (fun t : ℝ ↦ (z.1.1, z.1.2 + t • proj2 k))
      ((0 : Fin 2 → ℝ), proj2 k) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z.1.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (proj2 k)).const_add z.1.2)
  have hderiv (k j : Fin 2) {f : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ} {d : ℝ}
      (hj : ∀ y, F₀ y j = f y)
      (hd : HasDerivAt (fun t : ℝ ↦ f (z.1.1, z.1.2 + t • proj2 k)) d 0) :
      fderiv ℝ F₀ z.1 ((0 : Fin 2 → ℝ), proj2 k) j = d := by
    have hF' : HasFDerivAt F₀ (fderiv ℝ F₀ z.1) (z.1.1, z.1.2 + (0 : ℝ) • proj2 k) := by
      simpa using hF_diff.hasFDerivAt
    exact ((proj2 j).hasFDerivAt.comp_hasDerivAt 0 (hF'.comp_hasDerivAt 0 (hγ k))).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [hj]))
  have hsurj : Function.Surjective (fderiv ℝ F₀ z.1) := by
    let δ₀ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) := ((0 : Fin 2 → ℝ), proj2 0)
    let δ₁ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) := ((0 : Fin 2 → ℝ), proj2 1)
    let d := fderiv ℝ F₀ z.1 δ₀ 0 * fderiv ℝ F₀ z.1 δ₁ 1 -
      fderiv ℝ F₀ z.1 δ₁ 0 * fderiv ℝ F₀ z.1 δ₀ 1
    have hd_ne : d ≠ 0 := by
      dsimp only [d]
      rw [hderiv 0 0 (fun _ ↦ rfl) hdH0, hderiv 1 1 (fun _ ↦ rfl) hdP1,
        hderiv 1 0 (fun _ ↦ rfl) hdH1, hderiv 0 1 (fun _ ↦ rfl) hdP0]; exact hdet
    intro w
    refine ⟨((fderiv ℝ F₀ z.1 δ₁ 1 * w 0 - fderiv ℝ F₀ z.1 δ₁ 0 * w 1) / d) • δ₀ +
      ((fderiv ℝ F₀ z.1 δ₀ 0 * w 1 - fderiv ℝ F₀ z.1 δ₀ 1 * w 0) / d) • δ₁, ?_⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] <;> field_simp [hd_ne] <;> dsimp only [d] <;> ring
  exact (TauCeti.isRegularPoint_iff_surjective_fderiv.2 hsurj).comp
    (TauCeti.isRegularPoint_subtype_val z)

/-- Simultaneous regularity (`TauCeti.IsRegularPoint`) of all four energy-integral maps
`hybridIntegrableMapA`–`D` at a concrete point `z ∈ hybridPhaseDomain` with all four components
nonzero and nonzero coupling constants `V₀ = 2, V₁ = 3`. -/
theorem witness_hybridPhaseRegular_all_potentials :
    let q : Fin 2 → ℝ := ![1, 1]
    let p : StrongDual ℝ (Fin 2 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let z : hybridPhaseDomain := ⟨(q, p), by simp [mem_hybridPhaseDomain_iff, q]⟩
    q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ p (Pi.single 0 1) ≠ 0 ∧ p (Pi.single 1 1) ≠ 0 ∧
      TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ)
        (hybridIntegrableMapA 2) z ∧
      TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ)
        (hybridIntegrableMapB 2 3) z ∧
      TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ)
        (hybridIntegrableMapC 2 3) z ∧
      TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ)
        (hybridIntegrableMapD 2 3) z := by
  intro q p z
  have dq0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) ![1, 1] := (proj2 0).differentiableAt
  have dq1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) ![1, 1] := (proj2 1).differentiableAt
  have dsq1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 1)) ![1, 1] :=
    (Real.hasDerivAt_sqrt (by simp : (![1, 1] : Fin 2 → ℝ) 1 ≠ 0)).differentiableAt.comp
      ![1, 1] dq1
  have dsq1p : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (1 + y 1)) ![1, 1] :=
    (Real.hasDerivAt_sqrt (by norm_num : (1 + (![1, 1] : Fin 2 → ℝ) 1) ≠ 0)
      ).differentiableAt.comp ![1, 1] (dq1.const_add 1)
  have hH_eq (V : ℝ → ℝ) (y : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) (hy : y ∈ hybridPhaseDomain) :
      hybridHamiltonian V y = quadMom (fun _ ↦ 1 / 24) (fun q ↦ -(q 1 / (6 * q 0)))
        (fun q ↦ q 1 * (1 + q 1) / (6 * q 0 ^ 2)) (fun q ↦ -(q 0 ^ 4 * V (q 1))) y := by
    rw [hybridHamiltonian_apply_hybridDomain V hy]; simp only [quadMom]; ring
  have dh01 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(q 1 / (6 * q 0))) ![1, 1] :=
    (diffAt_fun_div dq1 (dq0.const_mul 6) (by simp)).neg
  have dh11 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ q 1 * (1 + q 1) / (6 * q 0 ^ 2)) ![1, 1] :=
    diffAt_fun_div (dq1.fun_mul (dq1.const_add 1)) ((dq0.fun_pow 2).const_mul 6) (by simp)
  have dhV {V : ℝ → ℝ} (hV : DifferentiableAt ℝ V 1) :
      DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(q 0 ^ 4 * V (q 1))) ![1, 1] :=
    ((dq0.fun_pow 4).fun_mul (hV.comp ![1, 1] dq1)).neg
  refine ⟨by norm_num [q], by norm_num [q], by simp [p], by simp [p], ?_, ?_, ?_, ?_⟩
  · rw [hybridIntegrableMapA_def]
    refine regularPoint_quadMom_pair (differentiableAt_const _) dh01 dh11
      (dhV (hasDerivAt_potentialA 2 1).differentiableAt) (hH_eq _)
      (((dq0.fun_pow 2).fun_mul dq1).const_mul (1 / 36 : ℝ))
      (((dq0.fun_mul dq1).fun_mul (dq1.const_add 1)).const_mul (-(1 / 9 : ℝ)))
      ((dq1.fun_mul ((dq1.const_add 1).fun_pow 2)).const_mul (1 / 9 : ℝ))
      (differentiableAt_const (0 : ℝ))
      (fun y hy ↦ by rw [phasePhiA_apply_hybridDomain hy]; simp only [quadMom]; ring)
      (by norm_num)
  · rw [hybridIntegrableMapB_def]
    refine regularPoint_quadMom_pair (differentiableAt_const _) dh01 dh11
      (dhV (hasDerivAt_potentialB 2 3 1).differentiableAt) (hH_eq _)
      (differentiableAt_const (1 / 24 : ℝ)) dh01
      (diffAt_fun_div (dq1.fun_pow 2) ((dq0.fun_pow 2).const_mul 6) (by simp))
      (((dq0.fun_pow 4).const_mul 2).neg)
      (fun y hy ↦ by
        rw [phasePhiB_apply_hybridDomain 2 hy]; simp only [quadMom, Pi.neg_apply]
        field_simp [((mem_hybridDomain_iff _).1 ((mem_hybridPhaseDomain_iff y).1 hy)).1.ne']
        ring)
      (by norm_num)
  · rw [hybridIntegrableMapC_def]
    have dkc : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -killingPotentialC 2 3 q) ![1, 1] :=
      ((((dq0.fun_pow 4).const_mul (-(3 / 4 : ℝ))).fun_mul
        ((((dq1.const_mul 6).const_add 1).fun_add (dq1.fun_pow 2)).const_mul 2 |>.fun_add
          ((dsq1.const_mul (16 * 3)).fun_mul (dq1.const_add 1)))).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [killingPotentialC_apply])
    refine regularPoint_quadMom_pair (differentiableAt_const _) dh01 dh11
      (dhV (hasDerivAt_potentialC 2 3 one_pos).differentiableAt) (hH_eq _)
      (differentiableAt_const (0 : ℝ)) (diffAt_fun_div dsq1 (dq0.const_mul 2) (by simp)).neg
      (diffAt_fun_div (dq1.fun_mul dsq1) (dq0.fun_pow 2) (by simp)) dkc
      (fun y hy ↦ by
        rw [phasePhiC_apply_hybridDomain 2 3 hy]; simp only [quadMom, Pi.neg_apply]; ring)
      (by norm_num)
  · rw [hybridIntegrableMapD_def]
    have dkd : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -killingPotentialD 2 3 q) ![1, 1] :=
      ((((((dq0.fun_pow 5).const_mul ((2 / 3 : ℝ) * 2)).fun_mul dsq1).fun_mul
        ((dq1.const_mul 2).const_add 1)).fun_add
        (diffAt_fun_div (((dq0.fun_pow 5).const_mul (3 / 6)).fun_mul
          (((dq1.fun_mul (dq1.const_add 1)).const_mul 8).const_add 1)) dsq1p
          (by simp))).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [killingPotentialD_apply]; ring)
    refine regularPoint_quadMom_pair (differentiableAt_const _) dh01 dh11
      (dhV (hasDerivAt_potentialD 2 3 one_pos).differentiableAt) (hH_eq _)
      ((dq0.fun_mul dsq1).const_mul (-(1 / 72 : ℝ)))
      ((dsq1.fun_mul ((dq1.const_mul 2).const_add 1)).const_mul (1 / 36 : ℝ))
      (diffAt_fun_div ((dq1.fun_mul (dq1.const_add 1)).fun_mul dsq1) (dq0.const_mul 18)
        (by simp)).neg dkd
      (fun y hy ↦ by
        rw [phasePhiD_apply_hybridDomain 2 3 hy]; simp only [quadMom, Pi.neg_apply]
        field_simp [((mem_hybridDomain_iff _).1 ((mem_hybridPhaseDomain_iff y).1 hy)).1.ne']
        ring)
      (by norm_num)

/-- Concrete non-degenerate `1 / t` de Sitter cosmological solution for `potentialD 5 (-3)`. -/
theorem witness_deSitter_potentialD :
    let V₀ : ℝ := 5
    let V₁ : ℝ := -3
    let u : ℝ → ℝ := uSolD V₀ V₁ 0
    let v : ℝ → ℝ := vSolD V₀ V₁ 0
    let a : ℝ → ℝ := fun t ↦ uvToHybridD (u t) (v t) 0
    0 < V₀ + V₁ ∧ V₀ + V₁ < V₀ - V₁ ∧
      (∀ t : ℝ, 0 < t →
        uvToHybridD (u t) (v t) ∈ hybridDomain ∧
        (u t)⁻¹ ^ 4 / Real.sqrt (V₀ + V₁) = (v t)⁻¹ ^ 4 / Real.sqrt (V₀ - V₁) ∧
        separatedOdeD V₀ V₁ 0 (u t) (deriv u t) (v t) (deriv v t) ∧
        hamiltonianD V₀ V₁ (u t) (v t) (pU_D (u t) (v t) (deriv u t))
          (pV_D (u t) (v t) (deriv v t)) = 0 ∧
        HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) w (v r) (deriv v r))
            (deriv u r))
          (deriv (fun w ↦ lagrangianD V₀ V₁ w (deriv u t) (v t) (deriv v t)) (u t)) t ∧
        HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) (deriv u r) (v r) w)
            (deriv v r))
          (deriv (fun w ↦ lagrangianD V₀ V₁ (u t) (deriv u t) w (deriv v t)) (v t)) t ∧
        a t = ratioD V₀ V₁ / (2 * c0D V₀ V₁) * t⁻¹ ∧
        0 < a t ∧
        uvToHybridD (u t) (v t) 1 = ((1 - ratioD V₀ V₁ ^ 2) / (2 * ratioD V₀ V₁)) ^ 2 ∧
        deriv a t / a t ^ 2 = -2 * c0D V₀ V₁ / ratioD V₀ V₁) ∧
      a 1 ≠ a 2 := by
  intro V₀ V₁ u v a
  have hp : 0 < V₀ + V₁ := by norm_num [V₀, V₁]
  have hlt : V₀ + V₁ < V₀ - V₁ := by norm_num [V₀, V₁]
  have hm : 0 < V₀ - V₁ := hp.trans hlt
  refine ⟨hp, hlt, fun t ht ↦ ?_, ?_⟩
  · have hmem := (vSolD_lt_uSolD hp hlt ht).2
    have hsol := uSolD_vSolD_solves_all hp hlt ht
    have hds := uvToHybridD_uSolD_vSolD_deSitter hp hm ht
    exact ⟨hmem, hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2,
      by simpa only [sub_zero] using hds.1, ((mem_hybridDomain_iff _).1 hmem).1, hds.2.1, hds.2.2.2⟩
  · have h1 := (uvToHybridD_uSolD_vSolD_deSitter hp hm (by norm_num : (0 : ℝ) < 1)).1
    have h2 := (uvToHybridD_uSolD_vSolD_deSitter hp hm (by norm_num : (0 : ℝ) < 2)).1
    dsimp only at h1 h2; dsimp only [a, u, v]; rw [h1, h2]
    intro h
    have h0 : ratioD V₀ V₁ / (2 * c0D V₀ V₁) = 0 := by linarith
    exact (div_ne_zero (ratioD_pos hp hm).ne' (mul_ne_zero two_ne_zero (c0D_pos hp).ne')) h0

/-- Concrete non-constant coupled Jacobi elliptic solution for `potentialB (-3) 3` at `t = 0`. -/
theorem witness_jacobi_potentialB :
    let k : ℝ := 1 / Real.sqrt 2
    let a : ℝ → ℝ := fun s ↦ 1 * jacobiCn k (1 * (s - 0))
    let ψ : ℝ → ℝ := fun s ↦ 1 / jacobiCn k (1 * (s - 0))
    let V₀ : ℝ := -3
    let V₁ : ℝ := 3
    let h₁ : ℝ := 3
    jacobiCn k 0 = 1 ∧ jacobiCn k 0 ≠ 0 ∧
      cartesianToHybrid ![a 0, ψ 0] ∈ hybridDomain ∧
      eulerLagrangeB V₀ V₁ (a 0) (deriv (deriv a) 0) (ψ 0) (deriv (deriv ψ) 0) ∧
      constraintB V₀ V₁ (a 0) (deriv a 0) (ψ 0) (deriv ψ 0) ∧
      separatedOdeB V₀ V₁ h₁ (a 0) (deriv a 0) (ψ 0) (deriv ψ 0) ∧
      deriv (deriv a) 0 = -1 ∧
      ∃ s : ℝ, a s ≠ a 0 := by
  intro k a ψ V₀ V₁ h₁
  have hcn0 : jacobiCn k 0 = 1 := jacobiCn_zero k
  have hcn_ne : jacobiCn k (1 * ((0 : ℝ) - 0)) ≠ 0 := by simp [hcn0]
  have hmem : cartesianToHybrid ![a 0, ψ 0] ∈ hybridDomain :=
    cartesianToHybrid_mem_hybridDomain (by simp [mem_hybridDomain_iff, a, ψ, hcn0])
  have hcpl := jacobi_coupledB_neg_pos_sol (A := 1) (B := 1) (Ωa := 1) (Ωψ := 1)
    one_ne_zero one_ne_zero (by norm_num) 0 0 0 hcn_ne
  have ha_ode := jacobiCn_quartic_ode (A := 1) one_ne_zero 1 0 0
  have hψ_ode := jacobiInvCn_quartic_ode (A := 1) one_ne_zero 1 0 0 hcn_ne
  dsimp only at hcpl ha_ode hψ_ode
  have hV0 : (-3 * (1 : ℝ) ^ 2 / 1 ^ 2 : ℝ) = V₀ := by norm_num [V₀]
  have hV1 : (3 * (1 : ℝ) ^ 2 / 1 ^ 2 : ℝ) = V₁ := by norm_num [V₁]
  have hh1 : (3 * (1 : ℝ) ^ 2 * 1 ^ 2 : ℝ) = h₁ := by norm_num [h₁]
  have hmh1 : (-3 * (1 : ℝ) ^ 2 * 1 ^ 2 : ℝ) = -h₁ := by norm_num [h₁]
  rw [hV0, hV1] at hcpl; rw [hV0, hh1] at ha_ode; rw [hV1, hmh1] at hψ_ode
  have ha_eq : (fun s : ℝ ↦ 1 * jacobiCn (1 / Real.sqrt 2) (1 * (s - 0))) = a := rfl
  have hψ_eq : (fun s : ℝ ↦ 1 / jacobiCn (1 / Real.sqrt 2) (1 * (s - 0))) = ψ := rfl
  have ha0_eq : 1 * jacobiCn (1 / Real.sqrt 2) (1 * ((0 : ℝ) - 0)) = a 0 := rfl
  have hψ0_eq : 1 / jacobiCn (1 / Real.sqrt 2) (1 * ((0 : ℝ) - 0)) = ψ 0 := rfl
  rw [ha_eq, hψ_eq, ha0_eq, hψ0_eq] at hcpl
  rw [ha_eq, ha0_eq] at ha_ode
  rw [hψ_eq, hψ0_eq] at hψ_ode
  have ha0 : a 0 = 1 := by simp [a, hcn0]
  have hdda : deriv (deriv a) 0 = -1 := by
    have h0 := ha_ode.2.2; rw [ha0] at h0; norm_num [V₀] at h0; linarith
  have hnonconst : ∃ s : ℝ, a s ≠ a 0 := by
    by_contra hconst; push Not at hconst
    have hda : deriv a = fun _ ↦ (0 : ℝ) := by
      rw [funext hconst]; ext s; exact deriv_const s (a 0)
    have hdd0 : deriv (deriv a) 0 = 0 := by rw [hda]; exact deriv_const 0 (0 : ℝ)
    linarith
  refine ⟨hcn0, by rw [hcn0]; exact one_ne_zero, hmem, hcpl.1, hcpl.2, ?_, hdda, hnonconst⟩
  rw [separatedOdeB_iff]; exact ⟨ha_ode.2.1, hψ_ode.2.1⟩

/-! ### 2. Compiling Genuine-Carrier Statement-Discrepancy Counterexamples (`arXiv:2011.05615v1`) -/

/-- Counterexample refuting the source `Eq. (3)` and inline conformal scalar display (between
`Eq. (5)` and `Eq. (6)`) using `F = f(R)` in place of `φ = f'(R)`, while confirming the
repaired conformal identities `palatiniFLRWRicci_eq_conformal`, `palatiniMetric_ricci_gTrace_eq`,
and `palatiniFLRWScalar_eq`. -/
theorem erratum_s03_flrw_counterexample :
    let N : ℝ → ℝ := fun _ ↦ 1
    let a : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun R ↦ R ^ 2 / 4
    let R_pal : ℝ → ℝ := fun t ↦ 2 * (1 + t)
    let φ : ℝ → ℝ := fun t ↦ 1 + t
    let F : ℝ → ℝ := fun t ↦ f (R_pal t)
    let φ' : ℝ → ℝ := fun _ ↦ 1
    let φ'' : ℝ → ℝ := fun _ ↦ 0
    let F' : ℝ → ℝ := fun t ↦ 2 * (1 + t)
    let F'' : ℝ → ℝ := fun _ ↦ 2
    let ricci00_of : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun ψ ψ' ψ'' ↦
      flrwRicci N a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 0 0 +
        3 / (2 * (ψ 0) ^ 2) * (ψ' 0 * ψ' 0) -
        1 / ψ 0 * flrwCovHessian N a (fun _ ↦ 0) (fun _ ↦ 0) ψ' ψ'' 0 0 0 -
        1 / (2 * ψ 0) * flrwMetric N a ![0, 0, 0, 0] 0 0 *
          flrwBox N a (fun _ ↦ 0) (fun _ ↦ 0) ψ' ψ'' 0
    0 < φ 0 ∧
      (∀ t : ℝ, HasDerivAt f (φ t) (R_pal t)) ∧
      HasDerivAt φ (φ' 0) 0 ∧ HasDerivAt φ' (φ'' 0) 0 ∧
      HasDerivAt F (F' 0) 0 ∧ HasDerivAt F' (F'' 0) 0 ∧
      ricci00_of φ φ' φ'' = 3 / 2 ∧
      ricci00_of F F' F'' = 3 ∧
      (3 : ℝ) ≠ 3 / 2 ∧
      palatiniFLRWRicci N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ' φ'' 0 0 0 = 3 / 2 ∧
      (∑ μ : Fin 4, flrwInvMetric N a ![0, 0, 0, 0] μ μ *
          palatiniFLRWRicci N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ' φ'' 0 μ μ) =
        -(3 / 2) ∧
      (flrwRicciScalar N a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 +
          3 / 2 * ((φ 0 / F 0) ^ 2 - 2 * flrwBox N a (fun _ ↦ 0) (fun _ ↦ 0) F' F'' 0) =
        3 / 2 * 1 - 3 * (-2)) ∧
      palatiniFLRWScalar N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ' φ'' 0 = 3 / 2 * (-1) ∧
      (3 / 2 * (1 : ℝ) - 3 * (-2) ≠ 3 / 2 * (-1)) := by
  intro N a f R_pal φ F φ' φ'' F' F'' ricci00_of
  have hf_d : ∀ t : ℝ, HasDerivAt f (φ t) (R_pal t) := fun t ↦ by
    refine (((hasDerivAt_id (R_pal t)).pow 2).div_const 4).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, R_pal, φ]; ring
  have hφ_d : HasDerivAt φ (φ' 0) 0 := by simpa [φ, φ'] using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hF_d : HasDerivAt F (F' 0) 0 :=
    ((hf_d 0).comp 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2)
      ).congr_deriv (by simp [φ, F'])
  have hF'_d : HasDerivAt F' (F'' 0) 0 := by
    simpa [F', F''] using ((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2
  have hRic := palatiniFLRWRicci_eq_conformal N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    φ' φ'' (by norm_num [φ] : 0 < φ 0) (by norm_num [N]) (by norm_num [a]) 0 0
  have hTr := palatiniMetric_ricci_gTrace_eq N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    φ' φ'' (by norm_num [φ] : 0 < φ 0) (by norm_num [N]) (by norm_num [a])
  have hSc := palatiniFLRWScalar_eq N a φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    φ' φ'' (by norm_num [φ] : 0 < φ 0) (by norm_num [N]) (by norm_num [a])
  have hBoxφ : flrwBox N a (fun _ ↦ 0) (fun _ ↦ 0) φ' φ'' 0 = 0 := by
    rw [flrwBox_eq N a _ _ φ' φ'' (by norm_num [N]) (by norm_num [a])]; simp [N, φ', φ'']
  have hBoxF : flrwBox N a (fun _ ↦ 0) (fun _ ↦ 0) F' F'' 0 = -2 := by
    rw [flrwBox_eq N a _ _ F' F'' (by norm_num [N]) (by norm_num [a])]; simp [N, F', F'']
  have hHessφ : flrwCovHessian N a (fun _ ↦ 0) (fun _ ↦ 0) φ' φ'' 0 0 0 = 0 := by
    rw [flrwCovHessian_def]; simp [N, φ', φ'']
  have hHessF : flrwCovHessian N a (fun _ ↦ 0) (fun _ ↦ 0) F' F'' 0 0 0 = 2 := by
    rw [flrwCovHessian_def]; simp [N, F', F'']
  have hRscal : flrwRicciScalar N a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 := by
    rw [flrwRicciScalar_eq N a _ _ _ (by norm_num [N]) (by norm_num [a])]; simp
  refine ⟨by norm_num [φ], hf_d, hφ_d, hasDerivAt_const 0 1, hF_d, hF'_d, ?_, ?_, by norm_num,
    ?_, ?_, ?_, ?_, by norm_num⟩
  · simp [ricci00_of, hHessφ, hBoxφ, N, a, φ, φ']
  · simp [ricci00_of, hHessF, hBoxF, N, a, f, R_pal, F, F']; norm_num
  · rw [hRic, hHessφ, hBoxφ]; simp [N, a, φ, φ']
  · rw [hTr, hRscal, hBoxφ]; simp [N, φ, φ']
  · rw [hRscal, hBoxF]; simp [f, R_pal, φ, F]; norm_num
  · rw [hSc, hRscal, hBoxφ]; simp [N, φ, φ']

/-- Direct specialization of `Variational.harmonic_oscillator_factor_two_sharpness`
refuting `Eq. (20)` without the factor of `2` (for `Eqs. (17)` and `(21)`). -/
theorem erratum_LB09_factor_two_counterexample :
    let g : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
    let V : ℝ → ℝ := fun q ↦ q ^ 2 / 2
    let K : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
    let f : ℝ → ℝ := fun q ↦ -V q
    (∀ t : ℝ, Variational.IsTimeDepEulerLagrange
      (fun x : ℝ × ℝ × ℝ ↦ Variational.naturalLagrangian g V x.2)
      Real.cos (fun s ↦ -Real.sin s) t) ∧
    Variational.IsQuadraticKillingTensorOn g K Set.univ ∧
    (∀ q v : ℝ, K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v = 0) ∧
    ¬ Variational.IsKillingPotentialPairOn g K V f Set.univ ∧
    Variational.quadraticCharge K f (Real.cos 0) (-Real.sin 0) ≠
      Variational.quadraticCharge K f (Real.cos (Real.pi / 2)) (-Real.sin (Real.pi / 2)) := by
  intro g V K f
  obtain ⟨hEL, hKill, hNoTwo, hNe⟩ := Variational.harmonic_oscillator_factor_two_sharpness
  refine ⟨hEL, hKill, hNoTwo, fun hPair ↦ ?_, hNe⟩
  have h1 := (Variational.isKillingPotentialPairOn_iff _ _ _ _ _).1 hPair 1 (Set.mem_univ 1) 1
  have h2 := hNoTwo 1 1
  have hfd : HasDerivAt f (-1) 1 :=
    (by simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).div_const 2) : HasDerivAt V 1 1).neg
  have hf1 : fderiv ℝ f 1 1 = -1 := by rw [hfd.hasFDerivAt.fderiv]; simp
  linarith

/-- Counterexample at `V₀ = 1, R = 2` refuting the Sec. 3.1 inline Clairaut formula `f_C`
while confirming the repaired `clairautFC_V1Zero`. -/
theorem erratum_fC_clairaut_counterexample :
    let V₀ : ℝ := 1
    let R : ℝ := 2
    let f_C_src : ℝ → ℝ := fun r ↦
      -(1 / 3 : ℝ) * r + 2 / (27 * V₀ ^ 2) * r ^ 3 + (r ^ 2 - 3 * V₀ ^ 2) ^ ((2 : ℝ) / 2)
    f_C_src R = 25 / 27 ∧
      deriv f_C_src R = 41 / 9 ∧
      potentialC V₀ 0 (deriv f_C_src R) ≠ R * deriv f_C_src R - f_C_src R ∧
      potentialC V₀ 0 (deriv (clairautFC_V1Zero V₀) R) =
        R * deriv (clairautFC_V1Zero V₀) R - clairautFC_V1Zero V₀ R := by
  intro V₀ R f_C_src
  have hval : f_C_src R = 25 / 27 := by
    simp only [f_C_src, V₀, R, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]; norm_num
  have hd_src : HasDerivAt f_C_src (41 / 9) R := by
    have hp : HasDerivAt (fun r : ℝ ↦ -(1 / 3 : ℝ) * r + 2 / 27 * r ^ 3 + (r ^ 2 - 3))
        (41 / 9) R := by
      refine ((((hasDerivAt_id R).const_mul (-(1 / 3 : ℝ))).add
        (((hasDerivAt_id R).pow 3).const_mul (2 / 27 : ℝ))).add
        (((hasDerivAt_id R).pow 2).sub_const 3)).congr_deriv (by simp [R]; norm_num)
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    simp only [f_C_src, V₀, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]; norm_num
  have hrep := hasDerivAt_clairautFC_V1Zero (V₀ := V₀) (R := R) one_pos
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  refine ⟨hval, hd_src.deriv, ?_, hrep.2⟩
  rw [hd_src.deriv, hval, potentialC_apply]
  have hsq : Real.sqrt (41 / 9) = Real.sqrt 41 / 3 := by
    rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [V₀, R, one_mul, zero_mul, add_zero, hsq]
  intro h; have hmul : 50 * Real.sqrt 41 = 221 := by linarith
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)]

/-- The source expression (`Eq. (29)`) for `Φ_D`, omitting `a^5` on the `V₀` term. -/
noncomputable def sourcePhiD (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) : ℝ :=
  (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
    ((2 / 3 : ℝ) * V₀ * Real.sqrt (q 1) * (1 + 2 * q 1) +
      V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1))

/-- Definitional formula for `sourcePhiD`. -/
theorem sourcePhiD_def (V₀ V₁ : ℝ) :
    sourcePhiD V₀ V₁ = fun q v ↦
      (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
        ((2 / 3 : ℝ) * V₀ * Real.sqrt (q 1) * (1 + 2 * q 1) +
          V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1)) := by rfl

@[simp]
theorem sourcePhiD_apply (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) :
    sourcePhiD V₀ V₁ q v =
      (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
        ((2 / 3 : ℝ) * V₀ * Real.sqrt (q 1) * (1 + 2 * q 1) +
          V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1)) := by rfl

/-- Phase-space lift of `sourcePhiD` via `(q, p) ↦ sourcePhiD V₀ V₁ q (γ(q)⁻¹ p)`. -/
noncomputable def sourcePhiD_phase (V₀ V₁ : ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  sourcePhiD V₀ V₁ z.1 ((hybridMinisuperspaceMetric z.1).inverse z.2)

/-- Definitional formula for `sourcePhiD_phase`. -/
theorem sourcePhiD_phase_def (V₀ V₁ : ℝ) :
    sourcePhiD_phase V₀ V₁ = fun z ↦
      sourcePhiD V₀ V₁ z.1 ((hybridMinisuperspaceMetric z.1).inverse z.2) := by rfl

@[simp]
theorem sourcePhiD_phase_apply (V₀ V₁ : ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    sourcePhiD_phase V₀ V₁ z =
      sourcePhiD V₀ V₁ z.1 ((hybridMinisuperspaceMetric z.1).inverse z.2) := by rfl

private noncomputable def basisBilin2 (i j : Fin 2) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (proj2 i).smulRight (proj2 j)

@[simp]
private theorem basisBilin2_apply (i j : Fin 2) (u v : Fin 2 → ℝ) :
    basisBilin2 i j u v = u i * v j := rfl

/-- Counterexample refuting `sourcePhiD` (`Eq. (29)` without `a^5` on the `V₀` term):
(a) at `V₀ = 1, V₁ = 0` and `z = (![1, 1], proj2 0 + proj2 1) ∈ hybridPhaseDomain`, the
Poisson bracket with `hybridHamiltonian (potentialD 1 0)` is nonzero (`5 / 6 ≠ 0`);
(b) along `(uSolD 5 (-3) 0, vSolD 5 (-3) 0)` mapped via `uvToHybridD` between `t = 1` and `t = 2`,
`conservedPhiD` is conserved while `sourcePhiD` changes. -/
theorem erratum_phiD_missing_a5_counterexample :
    let z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) :=
      (![1, 1], ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    let q : ℝ → Fin 2 → ℝ := fun t ↦ uvToHybridD (uSolD 5 (-3) 0 t) (vSolD 5 (-3) 0 t)
    z ∈ hybridPhaseDomain ∧
      (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
        (hybridHamiltonian (potentialD 1 0)) (sourcePhiD_phase 1 0) z ≠ 0 ∧
      (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
        (hybridHamiltonian (potentialD 1 0)) (phasePhiD 1 0) z = 0 ∧
      conservedPhiD 5 (-3) (q 1) (deriv q 1) = conservedPhiD 5 (-3) (q 2) (deriv q 2) ∧
      sourcePhiD 5 (-3) (q 1) (deriv q 1) ≠ sourcePhiD 5 (-3) (q 2) (deriv q 2) := by
  intro z q
  have hz_mem : z ∈ hybridPhaseDomain := by simp [mem_hybridPhaseDomain_iff, z]
  have hq_mem : z.1 ∈ hybridDomain := (mem_hybridPhaseDomain_iff z).1 hz_mem
  let f_src : (Fin 2 → ℝ) → ℝ := fun y ↦ (2 / 3 : ℝ) * Real.sqrt (y 1) * (1 + 2 * y 1)
  have hphase_eq : sourcePhiD_phase 1 0 =
      Variational.quadraticPhaseCharge hybridMinisuperspaceMetric killingTensorD f_src := by
    ext y; simp [sourcePhiD_phase_apply, sourcePhiD_apply, Variational.quadraticPhaseCharge_apply,
      killingTensorD_apply, f_src]; ring
  have hH_eq : hybridHamiltonian (potentialD 1 0) =
      Variational.naturalHamiltonian hybridMinisuperspaceMetric
        (hybridEffPotential (potentialD 1 0)) := by
    ext y
    rw [hybridHamiltonian_def, hybridGaugeLagrangian_def, ← Variational.naturalLagrangian_def,
      Variational.legendreHamiltonian_naturalLagrangian]
  have hsq1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 1)) z.1 :=
    (Real.hasDerivAt_sqrt one_ne_zero).differentiableAt.comp z.1 (proj2 1).differentiableAt
  have hdiff_g : DifferentiableAt ℝ hybridMinisuperspaceMetric z.1 :=
    (contDiffOn_hybridMinisuperspaceMetric.differentiableOn (by simp) z.1 hq_mem).differentiableAt
      (isOpen_hybridDomain.mem_nhds hq_mem)
  have hdiff_V : DifferentiableAt ℝ (hybridEffPotential (potentialD 1 0)) z.1 := by
    have heff : hybridEffPotential (potentialD 1 0) =
        fun y ↦ -(y 0) ^ 4 * potentialD 1 0 (y 1) :=
      funext fun y ↦ hybridEffPotential_apply (potentialD 1 0) y
    rw [heff]
    exact (((proj2 0).differentiableAt.fun_pow 4).neg).fun_mul
      ((hasDerivAt_potentialD 1 0 one_pos).differentiableAt.comp z.1 (proj2 1).differentiableAt)
  have hdiff_K : DifferentiableAt ℝ killingTensorD z.1 := by
    have hKeq : killingTensorD =
        fun y ↦ (y 0 ^ 2 / (2 * Real.sqrt (y 1))) • (basisBilin2 0 1 + basisBilin2 1 0) := by
      ext y u v; simp [killingTensorD_apply, basisBilin2_apply]; ring
    rw [hKeq]
    have hnum : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) z.1 :=
      (proj2 0).differentiableAt.fun_pow 2
    have hden : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * Real.sqrt (y 1)) z.1 :=
      hsq1.const_mul 2
    exact (diffAt_fun_div hnum hden (by simp [z])).smul_const _
  have hdiff_fsrc : DifferentiableAt ℝ f_src z.1 :=
    (hsq1.const_mul (2 / 3 : ℝ)).fun_mul (((proj2 1).differentiableAt.const_mul 2).const_add 1)
  have hKill := (Variational.isQuadraticKillingTensorOn_iff _ _ _).1
    isQuadraticKillingTensorOn_killingTensorD z.1 hq_mem
  have hPair := (Variational.isKillingPotentialPairOn_iff _ _ _ _ _).1
    (isKillingPotentialPairOn_killingTensorD 1 0) z.1 hq_mem
    ((hybridMinisuperspaceMetric z.1).inverse z.2)
  have hpb := Variational.poissonBracket_naturalHamiltonian_quadraticPhaseCharge
    (Eventually.of_forall hybridMinisuperspaceMetric_isSymm)
    (hybridMinisuperspaceMetric_nondegenerate hq_mem) hdiff_g hdiff_V hdiff_K hKill.1 hdiff_fsrc
  rw [← hH_eq, ← hphase_eq] at hpb
  have hv0 : (hybridMinisuperspaceMetric z.1).inverse z.2 0 = -(1 / 12 : ℝ) := by
    rw [hybridMinisuperspaceMetric_inverse_apply hq_mem z.2 0]
    simp [Fin.sum_univ_two, hybridMinisuperspaceInvMatrix_def, z]; norm_num
  have hfdiff_eq : fderiv ℝ f_src z.1 ((hybridMinisuperspaceMetric z.1).inverse z.2) =
      fderiv ℝ (killingPotentialD 1 0) z.1 ((hybridMinisuperspaceMetric z.1).inverse z.2) +
        5 / 6 := by
    have hsub : HasFDerivAt (fun y : Fin 2 → ℝ ↦ f_src y - killingPotentialD 1 0 y)
        ((-10 : ℝ) • proj2 0) z.1 := by
      have hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - y 0 ^ 5) ((-5 : ℝ) • proj2 0) z.1 :=
        ((hasFDerivAt_const (1 : ℝ) z.1).sub ((proj2 0).hasFDerivAt.pow 5)).congr_fderiv
          (by ext w; simp [z, proj2_apply])
      have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 1))
          ((1 / 2 : ℝ) • proj2 1) z.1 :=
        ((Real.hasDerivAt_sqrt one_ne_zero).comp_hasFDerivAt z.1
          (proj2 1).hasFDerivAt).congr_fderiv (by ext w; simp [proj2_apply])
      have hf2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 1) * (1 + 2 * y 1))
          ((7 / 2 : ℝ) • proj2 1) z.1 :=
        (hsq.mul (((proj2 1).hasFDerivAt.const_mul 2).const_add 1)).congr_fderiv
          (by ext w; simp [z, proj2_apply]; ring)
      refine (((hf1.const_mul (2 / 3 : ℝ)).mul hf2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · simp [f_src, killingPotentialD_apply]; ring
      · ext w; simp [z, proj2_apply]; ring
    have hdiff_kd : DifferentiableAt ℝ (killingPotentialD 1 0) z.1 :=
      (hdiff_fsrc.fun_sub hsub.differentiableAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring)
    have hsub_eq : (f_src - killingPotentialD 1 0) = fun y ↦ f_src y - killingPotentialD 1 0 y :=
      rfl
    have hfd_sub :
        fderiv ℝ f_src z.1 - fderiv ℝ (killingPotentialD 1 0) z.1 = (-10 : ℝ) • proj2 0 := by
      rw [← fderiv_sub hdiff_fsrc hdiff_kd, hsub_eq, hsub.fderiv]
    have heval := congrArg (fun φ : (Fin 2 → ℝ) →L[ℝ] ℝ ↦
        φ ((hybridMinisuperspaceMetric z.1).inverse z.2)) hfd_sub
    simp only [sub_apply, smul_apply, proj2_apply, smul_eq_mul, hv0] at heval; linarith
  have hpb_val : (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian (potentialD 1 0)) (sourcePhiD_phase 1 0) z = 5 / 6 := by
    rw [hpb, hKill.2 _, zero_sub, neg_neg]; linarith [hPair, hfdiff_eq]
  have hp : (0 : ℝ) < 5 + (-3) := by norm_num
  have hlt : (5 : ℝ) + (-3) < 5 - (-3) := by norm_num
  have hm : (0 : ℝ) < 5 - (-3) := hp.trans hlt
  let R : ℝ := ratioD 5 (-3)
  have hR_pos : 0 < R := ratioD_pos hp hm
  have hR_lt : R < 1 := ratioD_lt_one hp hlt
  have hR4 : R ^ 4 = 1 / 2 := by
    dsimp only [R]
    rw [ratioD_pow_four hp.le hm,
      show (5 + (-3 : ℝ)) / (5 - (-3 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hq1_const : ∀ t : ℝ, 0 < t → q t 1 = ((1 - R ^ 2) / (2 * R)) ^ 2 := fun t ht ↦ by
    simpa [q, R] using (uvToHybridD_uSolD_vSolD_deSitter hp hm ht).2.1
  have hdq_one : ∀ t : ℝ, 0 < t → deriv q t 1 = 0 := fun t ht ↦ by
    have hq_d := hasDerivAt_uvToHybridD (hasDerivAt_uSolD (V₀ := 5) (V₁ := -3) (t₀ := 0) hp ht)
      (hasDerivAt_vSolD (V₀ := 5) (V₁ := -3) (t₀ := 0) hp ht)
      (uSolD_pos hp ht).ne' (vSolD_pos hp hm ht).ne'
    have h1_d : HasDerivAt (fun s ↦ q s 1) (deriv q t 1) t := by
      simpa only [Function.comp_def, proj2_apply] using
        (proj2 1).hasFDerivAt.comp_hasDerivAt t (hq_d.deriv ▸ hq_d)
    exact h1_d.unique ((hasDerivAt_const t (((1 - R ^ 2) / (2 * R)) ^ 2)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hq1_const s hs))
  have hcons : ∀ t : ℝ, 0 < t → conservedPhiD 5 (-3) (q t) (deriv q t) = 0 := fun t ht ↦ by
    have h1R : 0 < 1 - R ^ 2 := by nlinarith
    have hsq1 : Real.sqrt (q t 1) = (1 - R ^ 2) / (2 * R) := by
      rw [hq1_const t ht, Real.sqrt_sq (div_pos h1R (by positivity)).le]
    have h1pq : 1 + q t 1 = ((1 + R ^ 2) / (2 * R)) ^ 2 := by
      rw [hq1_const t ht]; field_simp [hR_pos.ne']; ring
    have hsq2 : Real.sqrt (1 + q t 1) = (1 + R ^ 2) / (2 * R) := by
      rw [h1pq, Real.sqrt_sq (div_pos (by positivity) (by positivity)).le]
    have hkd0 : killingPotentialD 5 (-3) (q t) = 0 := by
      rw [killingPotentialD_apply, hsq1, hsq2, hq1_const t ht]
      field_simp [hR_pos.ne', (by positivity : 1 + R ^ 2 ≠ 0)]
      ring_nf; rw [show R ^ 8 = (R ^ 4) ^ 2 by ring, hR4]; ring
    simp only [conservedPhiD_eq_quadraticCharge, Variational.quadraticCharge_apply,
      killingTensorD_apply, hdq_one t ht, mul_zero, zero_mul, add_zero, hkd0, sub_zero]
  have hsrc_ne : sourcePhiD 5 (-3) (q 1) (deriv q 1) ≠ sourcePhiD 5 (-3) (q 2) (deriv q 2) := by
    have hsrc_eq (t : ℝ) (ht : 0 < t) : sourcePhiD 5 (-3) (q t) (deriv q t) =
        (10 / 3 : ℝ) * (q t 0 ^ 5 - 1) * Real.sqrt (q t 1) * (1 + 2 * q t 1) := by
      have h0 := hcons t ht; rw [conservedPhiD_apply, hdq_one t ht, mul_zero, mul_zero] at h0
      rw [sourcePhiD_apply, hdq_one t ht, mul_zero, mul_zero]; linarith
    have ha1 := (uvToHybridD_uSolD_vSolD_deSitter hp hm (by norm_num : (0 : ℝ) < 1)).1
    have ha2 := (uvToHybridD_uSolD_vSolD_deSitter hp hm (by norm_num : (0 : ℝ) < 2)).1
    have hq1_pos : 0 < q 1 1 :=
      ((mem_hybridDomain_iff (q 1)).1 ((vSolD_lt_uSolD hp hlt one_pos).2)).2
    have hq0_pos : 0 < q 2 0 :=
      ((mem_hybridDomain_iff (q 2)).1 ((vSolD_lt_uSolD hp hlt (by norm_num : (0 : ℝ) < 2)).2)).1
    have hratio_a : q 1 0 = 2 * q 2 0 := by
      change uvToHybridD (uSolD 5 (-3) 0 1) (vSolD 5 (-3) 0 1) 0 =
        2 * uvToHybridD (uSolD 5 (-3) 0 2) (vSolD 5 (-3) 0 2) 0
      dsimp only at ha1 ha2; rw [ha1, ha2]; norm_num; ring
    have hq1_12 : q 1 1 = q 2 1 := by rw [hq1_const 1 one_pos, hq1_const 2 (by norm_num)]
    rw [hsrc_eq 1 one_pos, hsrc_eq 2 (by norm_num), ← hq1_12, hratio_a]
    have hfac : 0 < (10 / 3 : ℝ) * Real.sqrt (q 1 1) * (1 + 2 * q 1 1) :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq1_pos)) (by linarith)
    intro h; have h5 : (2 * q 2 0) ^ 5 - 1 = q 2 0 ^ 5 - 1 := by nlinarith
    exact (pow_ne_zero 5 hq0_pos.ne') (by linarith)
  refine ⟨hz_mem, by rw [hpb_val]; norm_num,
    poissonBracket_hybridHamiltonian_phasePhiD 1 0 hz_mem,
    by rw [hcons 1 one_pos, hcons 2 (by norm_num)], hsrc_ne⟩

/-- Counterexample at `r₀ = 2` refuting `V₀ = 6 / r₀ ^ 6` (`Eqs. (35)` and `(38)`) while
confirming the repaired `V₀ = 6 / r₀ ^ 2`. -/
theorem erratum_rA_V0_power_counterexample (Φ_A : ℝ) :
    let r₀ : ℝ := 2
    ¬ HasLeadingOrderBalance (reducedOdeAExpr (6 / r₀ ^ 6) Φ_A) r₀ (-1) (-4) ∧
      HasLeadingOrderBalance (reducedOdeAExpr (6 / r₀ ^ 2) Φ_A) r₀ (-1) (-4) := by
  intro r₀
  rw [hasLeadingOrderBalance_reducedOdeA_neg_one (6 / r₀ ^ 6) Φ_A (by norm_num [r₀]),
    hasLeadingOrderBalance_reducedOdeA_neg_one (6 / r₀ ^ 2) Φ_A (by norm_num [r₀])]
  exact ⟨by norm_num [r₀], rfl⟩

/-- Real-domain obstruction for `V_A` (`p = 1/2`, `θ_B`, `a_B`, `Eqs. (36)`–`(37)` and Sec. 4.1):
`HasLeadingOrderBalance` at `p = 1/2` requires `Φ_A = -r₀^4 < 0`, whereas real
`r_B(t) = r₀ (t - t₀)^{1/2}`, `θ_B(t) = c ln(t - t₀) + θ₁` yields `Φ_A = 4 c^2 r₀^4 ≥ 0`
(`4 ≠ -1` at `r₀ = 1, c = 1, t₀ = 0, t = 1`), and for `c ≠ 0`, `a_B(t) / r_B(t)` does not
converge to `1` as `t → t₀⁺`. -/
theorem erratum_VA_thetaB_real_obstruction :
    (HasLeadingOrderBalance (reducedOdeAExpr 1 (-1)) 1 (1 / 2) (-1)) ∧
    (let r : ℝ → ℝ := fun s ↦ 1 * (s - 0) ^ ((1 : ℝ) / 2)
     let θ' : ℝ → ℝ := fun s ↦ 1 * (s - 0)⁻¹
     phiA_polar (r 1) (θ' 1) = 4 ∧ (4 : ℝ) ≠ -1) ∧
    (∀ r₀ c _θ₁ t₀ t : ℝ, r₀ ≠ 0 → t₀ < t →
      phiA_polar (r₀ * (t - t₀) ^ ((1 : ℝ) / 2)) (c * (t - t₀)⁻¹) ≠ -r₀ ^ 4) ∧
    (∀ r₀ c θ₁ t₀ : ℝ, r₀ ≠ 0 → c ≠ 0 →
      ¬ Tendsto (fun s ↦ polarToHybrid (r₀ * (s - t₀) ^ ((1 : ℝ) / 2))
          (c * Real.log (s - t₀) + θ₁) 0 / (r₀ * (s - t₀) ^ ((1 : ℝ) / 2)))
        (𝓝[>] t₀) (𝓝 1)) := by
  refine ⟨?_, ?_, thetaB_real_obstruction.1, fun r₀ c θ₁ t₀ hr₀ hc htend ↦ ?_⟩
  · rw [hasLeadingOrderBalance_reducedOdeA_half 1 (-1) one_ne_zero]; norm_num
  · have h4 := (thetaB_leading_sol (r₀ := 1) one_ne_zero 1 0 0 zero_lt_one).2.2.2
    rw [show (4 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 4) = 4 by norm_num] at h4
    exact ⟨h4, by norm_num⟩
  · refine thetaB_real_obstruction.2 c θ₁ t₀ hc (htend.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t₀ < s)
    have hrs : r₀ * (s - t₀) ^ ((1 : ℝ) / 2) ≠ 0 :=
      mul_ne_zero hr₀ (Real.rpow_pos_of_pos (sub_pos.mpr hs) _).ne'
    simp only [polarToHybrid_def, Matrix.cons_val_zero]
    exact mul_div_cancel_left₀ _ hrs

/-- Counterexamples for Section 4.2 (`V_B`) discrepancies (`Eqs. (44)`–`(46)` and inline Sec. 4.2):
(a) `a_src(t) = (24 / V₀) (t - t₀)^{-2}` fails both first- and second-order ODEs;
(b) source Laurent expansion fails leading-order balance and `O(1)` ARS consistency while
repaired `aB_laurent2` achieves `O(τ^4)` consistency;
(c) `a_lin(t) = h₁ (t - t₀)` fails `6 a'^2 = h₁` at `V₀ = 0, h₁ = 2`, and at `V₀ = 0, h₁ = 0`
a nonzero constant `a₀ = 1` solves the system rather than `0`;
(d) true `h₁ = 0, V₀ = 6` solution satisfies `a_true(2)^2 ≠ (2 - t₀)^4`. -/
theorem erratum_VB_power_law_and_laurent_counterexample :
    let V₀ : ℝ := 6
    let h₁ : ℝ := 1
    let t₀ : ℝ := 0
    let a_src : ℝ → ℝ := fun t ↦ (24 / V₀) * (t - t₀) ^ (-2 : ℤ)
    let a_laur_src : ℝ → ℝ := fun τ ↦ (24 / V₀) * τ ^ (-2 : ℤ) + (-V₀ * h₁ / 4032) * τ ^ 4
    let a_lin : ℝ → ℝ := fun t ↦ (2 : ℝ) * (t - t₀)
    let a_true : ℝ → ℝ := fun t ↦ Real.sqrt (6 / V₀) * (t - t₀)⁻¹
    (6 * (deriv a_src 1) ^ 2 - V₀ * (a_src 1) ^ 4 ≠ 0 ∧
      deriv (deriv a_src) 1 - V₀ / 3 * (a_src 1) ^ 3 ≠ 0 ∧
      6 * (deriv a_true 1) ^ 2 - V₀ * (a_true 1) ^ 4 = 0 ∧
      deriv (deriv a_true) 1 - V₀ / 3 * (a_true 1) ^ 3 = 0) ∧
    (¬ HasLeadingOrderBalance (separatedOdeBExpr V₀ h₁) (24 / V₀) (-2) (-4) ∧
      ¬ IsARSConsistentUpTo (separatedOdeBExpr V₀ h₁) a_laur_src (deriv a_laur_src) 0 ∧
      IsARSConsistentUpTo (separatedOdeBExpr V₀ h₁) (aB_laurent2 1 h₁)
        (aB_laurent2_deriv 1 h₁) 4) ∧
    (6 * (deriv a_lin 1) ^ 2 ≠ (2 : ℝ) ∧
      (∀ t : ℝ, 6 * (deriv (fun _ : ℝ ↦ (1 : ℝ)) t) ^ 2 - 0 * (1 : ℝ) ^ 4 = 0 ∧
        deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) t - 0 / 3 * (1 : ℝ) ^ 3 = 0 ∧
        (1 : ℝ) ≠ (0 : ℝ) * (t - t₀))) ∧
    ((a_true 2) ^ 2 ≠ (2 - t₀) ^ 4) := by
  intro V₀ h₁ t₀ a_src a_laur_src a_lin a_true
  have ha_src_d : ∀ s : ℝ, s ≠ 0 → HasDerivAt a_src (-8 * s ^ (-3 : ℤ)) s := fun s hs ↦ by
    refine (((hasDerivAt_zpow (-2 : ℤ) s (Or.inl hs)).const_mul 4).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp only [a_src, V₀, t₀, sub_zero]; norm_num)
      ).congr_deriv (by push_cast; ring)
  have hda_src_d : HasDerivAt (deriv a_src) 24 1 := by
    refine (((hasDerivAt_zpow (-3 : ℤ) (1 : ℝ) (Or.inl one_ne_zero)).const_mul (-8 : ℝ)
      ).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with s hs; exact (ha_src_d s hs).deriv
  have htrue_sol := (h1_zero_exact_sol (V₀ := 6) (σ := 1) (by norm_num) (by norm_num) 0
    one_ne_zero).2
  have htrue_eq : (fun s ↦ 1 * Real.sqrt (6 / 6) * (s - 0)⁻¹) = a_true := by
    ext s; simp [a_true, V₀, t₀]
  rw [htrue_eq] at htrue_sol
  have htend_pow (c : ℝ) (n : ℕ) (hn : 0 < n) :
      Tendsto (fun τ : ℝ ↦ c * τ ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ ↦ c * τ ^ n) := by fun_prop
    convert (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp [hn.ne']
  refine ⟨⟨by rw [(ha_src_d 1 one_ne_zero).deriv]; simp [a_src, V₀, t₀]; norm_num,
    by rw [hda_src_d.deriv]; simp [a_src, V₀, t₀]; norm_num, htrue_sol.1, htrue_sol.2⟩,
    ⟨?_, ?_, ?_⟩, ?_, by simp [a_true, V₀, t₀]; norm_num⟩
  · intro hbal
    rw [hasLeadingOrderBalance_iff] at hbal
    have h0 : Tendsto (fun τ : ℝ ↦ τ ^ 4 * (τ ^ (-(-4 : ℝ)) *
        separatedOdeBExpr V₀ h₁ ((24 / V₀) * τ ^ (-2 : ℝ))
          ((24 / V₀) * (-2 : ℝ) * τ ^ ((-2 : ℝ) - 1)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (htend_pow 1 4 (by norm_num)).mul hbal.2
    have hc : Continuous (fun τ : ℝ ↦ -1536 + 384 * τ ^ 2 - τ ^ 8) := by fun_prop
    have hm : Tendsto (fun τ : ℝ ↦ -1536 + 384 * τ ^ 2 - τ ^ 8) (𝓝[>] 0) (𝓝 (-1536)) := by
      convert (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      norm_num
    have hcongr : Tendsto (fun τ : ℝ ↦ -1536 + 384 * τ ^ 2 - τ ^ 8) (𝓝[>] 0) (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      simp only [separatedOdeBExpr_apply, V₀, h₁, neg_neg, show (-2 : ℝ) - 1 = -3 by norm_num]
      rw [show (24 / 6 : ℝ) = 4 by norm_num, Real.rpow_neg hτ.le, Real.rpow_neg hτ.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hτ.ne']; ring
    exact absurd (tendsto_nhds_unique hm hcongr) (by norm_num)
  · intro hcons
    obtain ⟨C, hC⟩ := (isARSConsistentUpTo_iff _ _ _ _).1 hcons
    have hda_laur : ∀ τ : ℝ, τ ≠ 0 →
        deriv a_laur_src τ = -8 * τ ^ (-3 : ℤ) - τ ^ 3 / 168 := fun τ hτ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ 4 * r ^ (-2 : ℤ)) (-8 * τ ^ (-3 : ℤ)) τ :=
        ((hasDerivAt_zpow (-2 : ℤ) τ (Or.inl hτ)).const_mul 4).congr_deriv
          (by norm_num [zpow_neg]; ring)
      have h2 : HasDerivAt (fun r : ℝ ↦ -(1 / 672 : ℝ) * r ^ 4) (-(τ ^ 3 / 168)) τ :=
        (((hasDerivAt_id τ).pow 4).const_mul (-(1 / 672 : ℝ))).congr_deriv (by simp; ring)
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).deriv
      simp only [a_laur_src, V₀, h₁]; norm_num
    have hlim0 : Tendsto (fun τ : ℝ ↦ τ ^ 8 *
        separatedOdeBExpr V₀ h₁ (a_laur_src τ) (deriv a_laur_src τ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend_pow (-|C|) 8 (by norm_num))
        (htend_pow |C| 8 (by norm_num)) ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin, hC] with τ (hτ : 0 < τ) hbd
        rw [Real.rpow_zero, mul_one] at hbd
        have hle := hbd.trans (le_abs_self C)
        have h1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hle) (pow_nonneg hτ.le 8)
        have h2 := mul_le_mul_of_nonneg_left (le_of_abs_le hle) (pow_nonneg hτ.le 8)
        linarith
    let P : ℝ → ℝ := fun τ ↦ 6 * (-8 * τ - τ ^ 7 / 168) ^ 2 - 6 * (4 - τ ^ 6 / 672) ^ 4 - τ ^ 8
    have hlimP : Tendsto P (𝓝[>] 0) (𝓝 (-1536)) := by
      have hc : Continuous P := by fun_prop
      convert (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      norm_num [P]
    have hcongr : Tendsto P (𝓝[>] 0) (𝓝 0) := by
      refine hlim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [hda_laur τ hτ.ne']
      simp only [separatedOdeBExpr_apply, a_laur_src, V₀, h₁, zpow_neg, zpow_ofNat, P]
      field_simp [hτ.ne']; ring
    exact absurd (tendsto_nhds_unique hlimP hcongr) (by norm_num)
  · simpa only [V₀, show (6 : ℝ) / (1 : ℝ) ^ 2 = 6 by norm_num] using
      isARSConsistentUpTo_aB_laurent2 h₁ (a₀ := 1) one_ne_zero
  · refine ⟨?_, fun t ↦ ?_⟩
    · have hd_lin : HasDerivAt a_lin 2 1 := by
        simpa [a_lin, t₀] using ((hasDerivAt_id (1 : ℝ)).sub_const 0).const_mul 2
      rw [hd_lin.deriv]; norm_num
    · have hv := v0_zero_exact_sol (1 : ℝ) (le_refl (0 : ℝ)) (one_pow 2) t₀ t
      have heq : (fun s : ℝ ↦ 1 + 1 * Real.sqrt (0 / 6) * (s - t₀)) = fun _ ↦ (1 : ℝ) := by
        ext s; simp
      rw [heq] at hv
      exact ⟨hv.2.1, hv.2.2, by norm_num⟩

/-- Counterexample at `V₀ = 2, V₁ = 1` refuting the source `Eq. (48)` separated coefficient
`V₁` in place of `4 * V₁ - V₀`. -/
theorem erratum_VC_separated_coeff_counterexample :
    let V₀ : ℝ := 2
    let V₁ : ℝ := 1
    let u : ℝ → ℝ := fun r ↦ 1 * Real.sqrt (6 / (V₀ + 4 * V₁)) * (r - 0)⁻¹
    let v : ℝ → ℝ := fun r ↦ 1 * Real.sqrt (6 / (4 * V₁ - V₀)) * (r - 0)⁻¹
    4 * V₁ - V₀ ≠ V₁ ∧
      6 * deriv v 1 ^ 2 - V₁ * v 1 ^ 4 ≠ 0 ∧
      separatedOdeC V₀ V₁ 0 (u 1) (deriv u 1) (v 1) (deriv v 1) := by
  intro V₀ V₁ u v
  have hsol := (h1Zero_solves_separatedOdeC V₀ V₁ 1 1 0 1 (by norm_num [V₀, V₁])
    (by norm_num [V₀, V₁]) (one_pow 2) (one_pow 2) one_ne_zero).1
  refine ⟨by norm_num [V₀, V₁], ?_, hsol⟩
  rw [separatedOdeC_def] at hsol
  have hv1 : v 1 = Real.sqrt 3 := by
    simp only [v, V₀, V₁, sub_zero, inv_one, mul_one, one_mul]; norm_num
  have hv4 : v 1 ^ 4 = 9 := by
    rw [hv1, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : 6 * deriv v 1 ^ 2 - (4 * V₁ - V₀) * v 1 ^ 4 = 0 := by
    simpa only [neg_zero] using hsol.2
  norm_num [V₀, V₁, hv4] at h2 ⊢
  linarith

/-- Counterexample for Section 4.3 (`V_C`) discrepancies (`Eqs. (47)`–`(48)` and Sec. 4.3):
(a) pullback of `Eq. (11)` equals `2 * lagrangianC` (`220 ≠ 110` at `(V₀, V₁) = (2, 1)` and
`(u, u', v, v') = (2, 1, 1, 1)`);
(b) `Eq. (45)` leading pole `p = -2` fails `HasLeadingOrderBalance` for both `u` and `v` at
`V₀ = -9 / 4, V₁ = 15 / 16` (`u₀ = 2, v₀ = 1`);
(c) repaired `p = -1` ARS balance (`6/u₀^2, 6/v₀^2`), resonance `s = -1`, step-4 `O(τ^4)`
consistency, and convergent `τ⁻¹` de Sitter FLRW scaling (`9 • diag(-1, 1, 1, 1)`) hold for
`V₀ = -9 / 4, V₁ = 15 / 16`. -/
theorem erratum_VC_factor_two_and_laurent_counterexample :
    let potC21 : ℝ → ℝ := fun φ ↦ 2 * Real.sqrt φ * (1 + φ) + 1 * (1 + 6 * φ + φ ^ 2)
    let u₀ : ℝ := 2
    let v₀ : ℝ := 1
    let V₀ : ℝ := 3 / u₀ ^ 2 - 3 / v₀ ^ 2
    let V₁ : ℝ := 3 / (4 * u₀ ^ 2) + 3 / (4 * v₀ ^ 2)
    (hybridGaugeLagrangian potC21
        (uvToHybridC 2 1,
          fderiv ℝ (fun p : Fin 2 → ℝ ↦ uvToHybridC (p 0) (p 1)) ![2, 1] ![1, 1]) =
      2 * lagrangianC 2 1 2 1 1 1 ∧
      2 * lagrangianC 2 1 2 1 1 1 = 220 ∧
      lagrangianC 2 1 2 1 1 1 = 110 ∧
      (220 : ℝ) ≠ 110) ∧
    (¬ HasLeadingOrderBalance (separatedOdeBExpr (V₀ + 4 * V₁) 1) u₀ (-2) (-8) ∧
      ¬ HasLeadingOrderBalance (separatedOdeBExpr (4 * V₁ - V₀) (-1)) v₀ (-2) (-8)) ∧
    (HasLeadingOrderBalance (separatedOdeBExpr (V₀ + 4 * V₁) 1) u₀ (-1) (-4) ∧
      HasLeadingOrderBalance (separatedOdeBExpr (4 * V₁ - V₀) (-1)) v₀ (-1) (-4) ∧
      IsARSResonance (separatedOdeBExpr (6 / u₀ ^ 2) 1) u₀ (-1) (-4) (-1) ∧
      IsARSResonance (separatedOdeBExpr (6 / v₀ ^ 2) (-1)) v₀ (-1) (-4) (-1) ∧
      IsARSConsistentUpTo (separatedOdeBExpr (6 / u₀ ^ 2) 1)
        (aB_laurent2 u₀ 1) (aB_laurent2_deriv u₀ 1) 4 ∧
      IsARSConsistentUpTo (separatedOdeBExpr (6 / v₀ ^ 2) (-1))
        (aB_laurent2 v₀ (-1)) (aB_laurent2_deriv v₀ (-1)) 4 ∧
      (∃ δ > 0, ∃ wu wv : ℝ → ℝ, wu 0 = 0 ∧ deriv wu 0 = u₀⁻¹ ∧
        AnalyticOnNhd ℝ wu (Set.Ioo (-δ) δ) ∧ wv 0 = 0 ∧ deriv wv 0 = v₀⁻¹ ∧
        AnalyticOnNhd ℝ wv (Set.Ioo (-δ) δ) ∧
        (∀ t ∈ Set.Ioo 0 δ,
          let u : ℝ → ℝ := fun s ↦ (wu s)⁻¹
          let v : ℝ → ℝ := fun s ↦ (wv s)⁻¹
          0 < v t ∧ v t < u t ∧ uvToHybridC (u t) (v t) ∈ hybridDomain ∧
            separatedOdeC V₀ V₁ 1 (u t) (deriv u t) (v t) (deriv v t) ∧
            constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t) ∧
            eulerLagrangeC V₀ V₁ (u t) (deriv (deriv u) t) (v t) (deriv (deriv v) t)) ∧
        Tendsto (fun t ↦ t * uvToHybridC (wu t)⁻¹ (wv t)⁻¹ 0) (𝓝[>] 0) (𝓝 3) ∧
        (∀ x₁ x₂ x₃ : ℝ,
          let a : ℝ → ℝ := fun s ↦ uvToHybridC (wu s)⁻¹ (wv s)⁻¹ 0
          Tendsto (fun t ↦ t ^ 2 • flrwMetric a a ![t, x₁, x₂, x₃])
            (𝓝[>] 0) (𝓝 ((9 : ℝ) • Matrix.diagonal ![-1, 1, 1, 1]))))) := by
  intro potC21 u₀ v₀ V₀ V₁
  have hpb := hybridGaugeLagrangian_uvToHybridC 2 1 2 1 1 1 (by norm_num) (by norm_num)
  have hV0b : V₀ + 4 * V₁ = 6 / u₀ ^ 2 := by dsimp only [V₀, V₁]; ring
  have hV1b : 4 * V₁ - V₀ = 6 / v₀ ^ 2 := by dsimp only [V₀, V₁]; ring
  have hcons := isARSConsistentUpTo_separatedOdeC 1 (u₀ := u₀) (v₀ := v₀)
    (by norm_num [u₀]) (by norm_num [v₀])
  obtain ⟨δ, hδ, wu, wv, hwu0, hdwu0, hwu_an, hwv0, hdwv0, hwv_an, hsol, hta, hmet⟩ :=
    exists_analytic_inv_sol_separatedOdeC 1 0 (u₀ := u₀) (v₀ := v₀) (by norm_num [v₀])
      (by norm_num [u₀, v₀])
  refine ⟨⟨hpb, by norm_num [lagrangianC_apply], by norm_num [lagrangianC_apply], by norm_num⟩,
    ⟨not_hasLeadingOrderBalance_separatedOdeB_neg_two (Vbar := V₀ + 4 * V₁) (c := u₀)
        (by rw [hV0b]; norm_num [u₀]) (by norm_num [u₀]) 1 (le_refl (-8)),
      not_hasLeadingOrderBalance_separatedOdeB_neg_two (Vbar := 4 * V₁ - V₀) (c := v₀)
        (by rw [hV1b]; norm_num [v₀]) (by norm_num [v₀]) (-1) (le_refl (-8))⟩,
    (hasLeadingOrderBalance_separatedOdeC_u V₀ V₁ 1 (by norm_num [u₀])).2 hV0b,
    (hasLeadingOrderBalance_separatedOdeC_v V₀ V₁ 1 (by norm_num [v₀])).2 hV1b,
    (isARSResonance_separatedOdeC_u 1 (by norm_num [u₀]) (-1)).2 rfl,
    (isARSResonance_separatedOdeC_v 1 (by norm_num [v₀]) (-1)).2 rfl,
    hcons.1, hcons.2,
    ⟨δ, hδ, wu, wv, hwu0, hdwu0, hwu_an, hwv0, hdwv0, hwv_an, ?_, ?_, fun x₁ x₂ x₃ ↦ ?_⟩⟩
  · intro t ht; simpa only [zero_add, sub_zero] using hsol t (by simpa only [zero_add] using ht)
  · simpa only [sub_zero, show u₀ + v₀ = 3 by norm_num [u₀, v₀]] using hta
  · simpa only [sub_zero, show (u₀ + v₀) ^ 2 = (9 : ℝ) by norm_num [u₀, v₀]] using hmet x₁ x₂ x₃

/-- Counterexample at `V₀ = 5, V₁ = -3` refuting the source factor-of-`6` Hamiltonian
(`Eq. (51)`) and separated ODEs (`Eqs. (54)`–`(56)`), while confirming `hamiltonianD` and
`separatedOdeD` (`24`). -/
theorem erratum_VD_factor_six_counterexample :
    let V₀ : ℝ := 5
    let V₁ : ℝ := -3
    let u := uSolD V₀ V₁ 0
    let v := vSolD V₀ V₁ 0
    let pu0 := pU_D 2 1 1
    let pv0 := pV_D 2 1 1
    let H_src : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun u v u' v' pu pv ↦
      1 / (6 * (u' ^ 2 + v' ^ 2)) *
        (pu ^ 2 + pv ^ 2 - 6 * (V₀ + V₁) * u ^ 10 + 6 * (V₀ - V₁) * v ^ 10)
    (H_src 2 1 1 1 pu0 pv0 ≠ pu0 * 1 + pv0 * 1 - lagrangianD V₀ V₁ 2 1 1 1 ∧
      hamiltonianD V₀ V₁ 2 1 pu0 pv0 = pu0 * 1 + pv0 * 1 - lagrangianD V₀ V₁ 2 1 1 1) ∧
    (H_src (u 1) (v 1) (deriv u 1) (deriv v 1) (pU_D (u 1) (v 1) (deriv u 1))
        (pV_D (u 1) (v 1) (deriv v 1)) ≠
      pU_D (u 1) (v 1) (deriv u 1) * deriv u 1 +
        pV_D (u 1) (v 1) (deriv v 1) * deriv v 1 -
        lagrangianD V₀ V₁ (u 1) (deriv u 1) (v 1) (deriv v 1)) ∧
    (12 * (u 1 ^ 2 + v 1 ^ 2) * deriv u 1) ^ 2 ≠ 0 + 6 * (V₀ + V₁) * u 1 ^ 10 ∧
    separatedOdeD V₀ V₁ 0 (u 1) (deriv u 1) (v 1) (deriv v 1) := by
  intro V₀ V₁ u v pu0 pv0 H_src
  have hp : 0 < V₀ + V₁ := by norm_num [V₀, V₁]
  have hlt : V₀ + V₁ < V₀ - V₁ := by norm_num [V₀, V₁]
  have hm : 0 < V₀ - V₁ := hp.trans hlt
  have hsol := uSolD_vSolD_solves_all hp hlt one_pos
  have hu_pos : 0 < u 1 := uSolD_pos hp one_pos
  have hv_pos : 0 < v 1 := vSolD_pos hp hm one_pos
  have hH_leg := hamiltonianD_eq_legendre V₀ V₁ (u 1) (deriv u 1) (v 1) (deriv v 1) (by positivity)
  have hsep := hsol.2.1
  rw [separatedOdeD_def] at hsep
  have hu_sq : (12 * (u 1 ^ 2 + v 1 ^ 2) * deriv u 1) ^ 2 = 48 * u 1 ^ 10 := by
    rw [hsep.1, neg_sq, Real.sq_sqrt (by norm_num [V₀, V₁]; positivity)]; norm_num [V₀, V₁]; ring
  have hv_sq : (12 * (u 1 ^ 2 + v 1 ^ 2) * deriv v 1) ^ 2 = 192 * v 1 ^ 10 := by
    rw [hsep.2, neg_sq, Real.sq_sqrt (by norm_num [V₀, V₁]; positivity)]; norm_num [V₀, V₁]; ring
  refine ⟨⟨by simp [H_src, pu0, pv0, V₀, V₁]; norm_num,
    hamiltonianD_eq_legendre V₀ V₁ 2 1 1 1 (by norm_num)⟩, ?_, ?_, hsol.2.1⟩
  · rw [← hH_leg, hsol.2.2.1]
    simp only [H_src, pU_D_apply, pV_D_apply]
    rw [hu_sq, hv_sq]
    have hden_pos : 0 < 6 * (deriv u 1 ^ 2 + deriv v 1 ^ 2) := by
      have hdu_ne : deriv u 1 ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, zero_pow two_ne_zero] at hu_sq
        exact (mul_ne_zero (by norm_num) (pow_ne_zero 10 hu_pos.ne')) hu_sq.symm
      positivity
    have hnum_pos : 0 < 48 * u 1 ^ 10 + 192 * v 1 ^ 10 - 6 * (V₀ + V₁) * u 1 ^ 10 +
        6 * (V₀ - V₁) * v 1 ^ 10 := by
      rw [show 48 * u 1 ^ 10 + 192 * v 1 ^ 10 - 6 * (V₀ + V₁) * u 1 ^ 10 +
          6 * (V₀ - V₁) * v 1 ^ 10 = 36 * u 1 ^ 10 + 240 * v 1 ^ 10 by norm_num [V₀, V₁]; ring]
      positivity
    exact mul_ne_zero (one_div_ne_zero hden_pos.ne') hnum_pos.ne'
  · rw [hu_sq]; norm_num [V₀, V₁]
    intro h; exact (pow_ne_zero 10 hu_pos.ne') (by linarith)

end Papers.arxiv_2011_05615
