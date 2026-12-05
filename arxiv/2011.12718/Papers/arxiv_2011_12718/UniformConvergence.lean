module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.ConvectionError
public import Papers.arxiv_2011_12718.CornerConvection
public import Papers.arxiv_2011_12718.ErrorSplitting

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameter-Uniform Energy-Norm Convergence (`arXiv:2011.12718v1`, §§5–6, Theorem 2)

Formalizes the main uniform convergence theorem of Zhang and Lv (`arXiv:2011.12718v1`):
- **Theorem 2** (`\label{eq:uI-uN}`, Section 5): parameter-uniform `ε₁`-energy convergence
  `‖u^I - u^N‖_E + ‖Π u - u^N‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})` and
  `‖u - u^N‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})`, together with the canonical
  `M.femSolution` specialization `theorem2_uniform_convergence_femSolution`.
- **Section 6 benchmark specialization**: end-to-end verification of all hypotheses and Theorem 2
  convergence on `exampleCoeffs`, `exampleExactSol`, `exampleRHS`, `exampleDecomp`, and
  `InExampleParamRange`.

## Main declarations
- `Papers.«arxiv-2011.12718».theorem2_uniform_convergence`
- `Papers.«arxiv-2011.12718».theorem2_uniform_convergence_femSolution`
- `Papers.«arxiv-2011.12718».section6_example_uniform_convergence`
- `Papers.«arxiv-2011.12718».section6_example_uniform_convergence_general_degree`

## Source correspondence
- `V6-11-20.tex`: §5 Theorem 2 (`\label{eq:uI-uN}`, lines
  2238–2256) and §6 numerical test problem (`\eqref{eq:test-1}`, lines 2257–2295).

## Formalization notes
- Downstream of **Erratum 2** (`DirectionalError.lean`, Lemma 9) and **Erratum 3**
  (`ConvectionError.lean`, Lemma 10), `lemma10_convection_e11` yields
  `C (ε₂ N^{-k} + ε₂^{1/2} N^{-(k+1/2)}) ‖χ‖_E` whose second factor satisfies
  `ε₂^{1/2} N^{-(k+1/2)} ≤ (ε₁^{1/2} + ε₂)^{1/2} N^{-k}`, preserving Theorem 2 unchanged.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Classical Solution Transfer onto $d.\mathrm{total}$ -/

section Helpers

private lemma iteratedDeriv_two_eq_of_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[nhds x] g) : iteratedDeriv 2 f x = iteratedDeriv 2 g x := by
  simp_rw [iteratedDeriv_succ, iteratedDeriv_zero]
  exact Filter.EventuallyEq.deriv_eq ((eventually_eventually_nhds.mpr h).mono
    fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy)

private lemma isClassicalSolution_total_of_decomposes {M : TwoParamCoeffs} {ε₁ ε₂ : ℝ}
    {f u : ℝ × ℝ → ℝ} {d : NineTermDecomp} (hd : d.DecomposesOnClosed u)
    (hsol : M.IsClassicalSolution ε₁ ε₂ f u) : M.IsClassicalSolution ε₁ ε₂ f d.total := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp' := mem_unitSquareOpen_iff.mp hp
    have hfx : (fun s ↦ d.total (s, p.2)) =ᶠ[nhds p.1] fun s ↦ u (s, p.2) :=
      Filter.mem_of_superset (Ioo_mem_nhds hp'.1 hp'.2.1) fun s hs ↦
        (hd (s, p.2) (mem_unitSquareClosed_iff.mpr
          ⟨hs.1.le, hs.2.le, hp'.2.2.1.le, hp'.2.2.2.le⟩)).symm
    have hfy : (fun t ↦ d.total (p.1, t)) =ᶠ[nhds p.2] fun t ↦ u (p.1, t) :=
      Filter.mem_of_superset (Ioo_mem_nhds hp'.2.2.1 hp'.2.2.2) fun t ht ↦
        (hd (p.1, t) (mem_unitSquareClosed_iff.mpr
          ⟨hp'.1.le, hp'.2.1.le, ht.1.le, ht.2.le⟩)).symm
    have hdx : partialDerivX d.total p = partialDerivX u p := hfx.deriv_eq
    have hxx : iteratedPartialDeriv 2 0 d.total p = iteratedPartialDeriv 2 0 u p := by
      simp only [iteratedPartialDeriv_def, iteratedDeriv_zero]
      exact iteratedDeriv_two_eq_of_eventuallyEq hfx
    have hyy : iteratedPartialDeriv 0 2 d.total p = iteratedPartialDeriv 0 2 u p := by
      simp only [iteratedPartialDeriv_def, iteratedDeriv_zero]
      exact iteratedDeriv_two_eq_of_eventuallyEq hfy
    have hu_eq : d.total p = u p := (hd p (unitSquareOpen_subset_unitSquareClosed hp)).symm
    rw [TwoParamCoeffs.pdeOp_def, laplacian2D_def, hxx, hyy, hdx, hu_eq, ← laplacian2D_def,
      ← TwoParamCoeffs.pdeOp_def]
    exact hsol.1 p hp
  · exact (hd p (mem_unitSquareBoundary_iff.mp hp).1).symm.trans (hsol.2 p hp)

end Helpers

/-! ### 2. Theorem 2 (`\label{eq:uI-uN}`) and Section 6 Benchmark Specialization -/

section Theorem2AndSection6

/-- **Theorem 2** (`arXiv:2011.12718v1`, `\label{eq:uI-uN}`, Section 5, lines 2239–2256):
for `τ ≥ k + 1` on the Bakhvalov-type mesh `\mathcal{T}`, under coercivity and Assumption 1,
there exists `C > 0` independent of `N, ε₁, ε₂, f, u, u^N, d` such that every discrete finite
element solution `u^N ∈ V^N` satisfies
1. `‖u^I - u^N‖_E + ‖Π u - u^N‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})`, and
2. `‖u - u^N‖_E ≤ C ((ε₁^{1/2} + ε₂)^{1/2} N^{-k} + N^{-(k+1)})`. -/
theorem theorem2_uniform_convergence (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta gamma C_u : ℝ)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {f u uN : ℝ × ℝ → ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      M.IsCoerciveCoeffs lam beta gamma ε₂ →
      M.IsClassicalSolution ε₁ ε₂ f u →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.IsAssumption1 M u k p lam beta ε₁ ε₂ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN →
      (energyNorm ε₁ (T.lagrangeInterp k u - uN) + energyNorm ε₁ (zhangLvInterp T k d - uN) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) ∧
        (energyNorm ε₁ (u - uN) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := by
  have hb_cont : ContinuousOn M.b (Set.Icc (0 : ℝ) 1) := hb.continuous.continuousOn
  by_cases hlb : lam ≤ M.maxB
  · obtain ⟨C1, hC1, hT1⟩ := theorem1_interp_error k tau p delta M.maxB lam beta C_u hk htau
      hp0 hp1 hdelta hlam hlb hbeta hCu
    obtain ⟨CA, hCA, hbdA⟩ := bound_I_VI_VII M k tau p delta lam beta C_u hb hc hk htau hp0 hp1
      hdelta hlam hlb hbeta hCu
    obtain ⟨CB, hCB, hbdB⟩ := bound_II_III M k tau p delta lam beta gamma C_u hb_cont hc hk htau
      hp0 hdelta hlam hbeta hCu
    obtain ⟨C10, hC10, hL10⟩ := lemma10_convection_e11 M k tau p delta lam beta C_u hb_cont hk
      htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C11, hC11, hL11⟩ := lemma11_convection_corner M k tau p delta lam beta C_u hb_cont hk
      htau hp0 hdelta hlam hlb hbeta hCu
    have hMmax : 0 < M.maxB := hlam.trans_le hlb
    have hco_pos : 0 < coercivityConst gamma := coercivityConst_pos hgamma
    let K_eps2 : ℝ := beta / (8 * M.maxB)
    let C_chi : ℝ := (CA + CB + C10 * (Real.sqrt K_eps2 + 1) + C11) / coercivityConst gamma
    let C_tot : ℝ := 2 * C1 + 2 * C_chi + 1
    refine ⟨C_tot, by positivity, fun {N ε₁ ε₂ f u uN d} hε₂ hco hsol hmesh hassump hfem ↦ ?_⟩
    rcases hassump with ⟨hd, hsm, hbd⟩
    let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
    have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
      TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
    have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
    have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
    have hN8 := hmesh.N_ge_eight
    have hε₁ := hmesh.eps1_pos
    let W : ℝ := (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
      (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
    have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
    have hTotal_sm : ContDiff ℝ 2 d.total := contDiff_total_of_smoothComponents hk hsm
    have hTotal_sol : M.IsClassicalSolution ε₁ ε₂ f d.total :=
      isClassicalSolution_total_of_decomposes hd hsol
    let uPi := zhangLvInterp T k d
    let χ := uPi - uN
    have huPi_mem : T.MemFiniteElementSpace k uPi :=
      zhangLvInterp_memFiniteElementSpace hT (by rw [hTN]; exact hN8) hk hd hsol.2
    have hχ : T.MemFiniteElementSpace k χ := huPi_mem.sub hfem.1
    have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
    have hχ_bc : VanishesOnBoundary χ := hχ.vanishesOnBoundary
    have hEχ : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
    have hco_le : coercivityConst gamma * energyNorm ε₁ χ ^ 2 ≤ M.bilinearForm ε₁ ε₂ χ χ := by
      have hsq : energyNorm ε₁ χ ^ 2 = energyNormSq ε₁ χ := by
        rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
        exact Real.sq_sqrt (add_nonneg (mul_nonneg hε₁.le (h1SeminormSqOn_nonneg _ _))
          (l2NormSqOn_nonneg _ _))
      rw [hsq]
      exact M.coercivity_bilinearForm_fem hT hco hb hc hε₁.le hχ
    have hgal : M.bilinearForm ε₁ ε₂ χ χ = M.bilinearForm ε₁ ε₂ (uPi - d.total) χ :=
      M.bilinearForm_sub_femSolution_eq hT hTotal_sol hTotal_sm hb_cont hc hfem
        (zhangLvInterp_isPiecewiseC1 hT hk d) hχ
    have hsplit := bilinearForm_zhangLvInterp_sub_eq_seven_terms M hT hk ε₁ ε₂ hb hc
      (fun _ _ ↦ rfl : d.DecomposesOnClosed d.total) hsm hχ_c1 hχ_bc
    have hA := hbdA hε₂ hmesh (fun _ _ ↦ rfl : d.DecomposesOnClosed d.total) hsm hbd hχ_c1
    have hB := hbdB hε₂ hco hmesh hsm hbd hχ_c1
    have h10 := hL10 hε₂ hmesh hsm.2.2.1 (NineTermDecomp.hasComponentBounds_iff.mp hbd).2.2.1 hχ
    have h11 := hL11 hε₂ hmesh hsm hbd hχ
    have heps2 : ε₂ ≤ K_eps2 := eps2_le_beta_div_eight_maxB hlam hlb hbeta hε₂ hmesh
    have heps2_mix := eps2_le_sqrt_mul_sum_rpow_half hε₁.le hε₂.le heps2
    have heps2_half := rpow_half_le_sum_rpow_half hε₁.le hε₂.le
    have hNpow : (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(k : ℝ)) := by
      rw [show -(k : ℝ) - (1 / 2 : ℝ) = -((k : ℝ) + 1 / 2) by ring]
      exact rpow_neg_le_of_le_nat hN8 (by linarith)
    have hNk_nn : 0 ≤ (N : ℝ) ^ (-(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hIV_bd : |-(ε₂ * ∫ p in unitSquareOpen,
        (piMod T k d.E11 p - d.E11 p) * M.b p.1 * partialDerivX χ p)| ≤
        C10 * (Real.sqrt K_eps2 + 1) * W * energyNorm ε₁ χ := by
      rw [abs_neg]
      have hrate :
          ε₂ * (N : ℝ) ^ (-(k : ℝ)) + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) ≤
            (Real.sqrt K_eps2 + 1) * W := by
        have ht1 : ε₂ * (N : ℝ) ^ (-(k : ℝ)) ≤
            Real.sqrt K_eps2 * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) :=
          (mul_le_mul_of_nonneg_right heps2_mix hNk_nn).trans_eq (by ring)
        have ht2 : ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) ≤
            (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) :=
          mul_le_mul heps2_half hNpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by positivity)
        have hW_mix : (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) ≤ W :=
          le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        calc ε₂ * (N : ℝ) ^ (-(k : ℝ)) + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))
            ≤ (Real.sqrt K_eps2 + 1) *
                ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) := by linarith
          _ ≤ (Real.sqrt K_eps2 + 1) * W := mul_le_mul_of_nonneg_left hW_mix (by positivity)
      exact h10.trans (mul_le_mul_of_nonneg_right
        ((mul_assoc C10 _ _).symm ▸ mul_le_mul_of_nonneg_left hrate hC10.le) hEχ)
    have hV_bd : |-(ε₂ * (∫ p in unitSquareOpen,
          (piMod T k d.E32 p - d.E32 p) * M.b p.1 * partialDerivX χ p) +
          ε₂ * (∫ p in unitSquareOpen,
          (piMod T k d.E33 p - d.E33 p) * M.b p.1 * partialDerivX χ p))| ≤
        C11 * W * energyNorm ε₁ χ := by
      rw [abs_neg]
      have hrate : ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) ≤ W :=
        (mul_le_mul heps2_half hNpow (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          (by positivity)).trans (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      exact h11.trans (mul_le_mul_of_nonneg_right
        ((mul_assoc C11 _ _).symm ▸ mul_le_mul_of_nonneg_left hrate hC11.le) hEχ)
    have hbil_le : coercivityConst gamma * energyNorm ε₁ χ ^ 2 ≤
        (CA + CB + C10 * (Real.sqrt K_eps2 + 1) + C11) * W * energyNorm ε₁ χ := by
      have hsum_abs : M.bilinearForm ε₁ ε₂ (uPi - d.total) χ ≤
          (CA + CB + C10 * (Real.sqrt K_eps2 + 1) + C11) * W * energyNorm ε₁ χ := by
        rw [hsplit]
        set tI := ε₁ * gradInner (zhangLvInterp T k d - d.total) χ
        set tII := ε₂ * ∫ p in unitSquareOpen,
          M.b p.1 * partialDerivX (T.lagrangeInterp k d.S - d.S) p * χ p
        set tIII := ε₂ * (
          (∫ p in unitSquareOpen,
            M.b p.1 * partialDerivX (T.lagrangeInterp k d.E10 - d.E10) p * χ p) +
          (∫ p in unitSquareOpen,
            M.b p.1 * partialDerivX (T.lagrangeInterp k d.E20 - d.E20) p * χ p) +
          (∫ p in unitSquareOpen,
            M.b p.1 * partialDerivX (T.lagrangeInterp k d.E21 - d.E21) p * χ p) +
          (∫ p in unitSquareOpen,
            M.b p.1 * partialDerivX (T.lagrangeInterp k d.E31 - d.E31) p * χ p) +
          (∫ p in unitSquareOpen,
            M.b p.1 * partialDerivX (T.lagrangeInterp k d.E34 - d.E34) p * χ p))
        set tIV := -(ε₂ * ∫ p in unitSquareOpen,
          (piMod T k d.E11 p - d.E11 p) * M.b p.1 * partialDerivX χ p)
        set tV := -(ε₂ * (∫ p in unitSquareOpen,
          (piMod T k d.E32 p - d.E32 p) * M.b p.1 * partialDerivX χ p) +
          ε₂ * (∫ p in unitSquareOpen,
          (piMod T k d.E33 p - d.E33 p) * M.b p.1 * partialDerivX χ p))
        set tVI := -ε₂ * (
          (∫ p in unitSquareOpen, (piMod T k d.E11 p - d.E11 p) * deriv M.b p.1 * χ p) +
          (∫ p in unitSquareOpen, (piMod T k d.E32 p - d.E32 p) * deriv M.b p.1 * χ p) +
          (∫ p in unitSquareOpen, (piMod T k d.E33 p - d.E33 p) * deriv M.b p.1 * χ p))
        set tVII := l2Inner (fun p ↦ M.c p.1 * (zhangLvInterp T k d - d.total) p) χ
        have hre : tI + tII + tIII + tIV + tV + tVI + tVII =
            ((tI + tVII) + tVI) + (tII + tIII) + tIV + tV := by ring
        rw [hre]
        linarith [le_abs_self ((tI + tVII) + tVI), le_abs_self (tII + tIII),
          le_abs_self tIV, le_abs_self tV, hA, hB, hIV_bd, hV_bd]
      exact hco_le.trans (hgal.trans_le hsum_abs)
    have hχ_bd : energyNorm ε₁ χ ≤ C_chi * W := by
      by_cases h0 : energyNorm ε₁ χ = 0
      · rw [h0]; dsimp only [C_chi]; positivity
      · have hpos : 0 < energyNorm ε₁ χ := lt_of_le_of_ne hEχ (Ne.symm h0)
        have h1' : coercivityConst gamma * energyNorm ε₁ χ ≤
            (CA + CB + C10 * (Real.sqrt K_eps2 + 1) + C11) * W :=
          le_of_mul_le_mul_right (by linarith [show coercivityConst gamma * energyNorm ε₁ χ ^ 2 =
            (coercivityConst gamma * energyNorm ε₁ χ) * energyNorm ε₁ χ by ring]) hpos
        exact (le_div_iff₀' hco_pos).mpr h1' |>.trans_eq (by dsimp only [C_chi]; ring)
    have hT1' := (hT1 hε₂ hmesh hd hsm hbd).2
    rw [← hT_eq] at hT1'
    have hT1_W : energyNorm ε₁ (u - T.lagrangeInterp k u) +
        energyNorm ε₁ (u - uPi) ≤ C1 * W := hT1'
    have hu_c1 : T.IsPiecewiseC1 u :=
      isPiecewiseC1_of_eqOn_closed hT hd (.of_contDiff (hTotal_sm.of_le (by norm_num)))
    have huPi_c1 : T.IsPiecewiseC1 (u - uPi) := hu_c1.sub (zhangLvInterp_isPiecewiseC1 hT hk d)
    have hu_uN_eq : u - uN = (u - uPi) + χ := by
      ext q; simp only [Pi.add_apply, Pi.sub_apply, χ]; ring
    have hu_uN : energyNorm ε₁ (u - uN) ≤ (C1 + C_chi) * W := by
      rw [hu_uN_eq]
      have htri := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le huPi_c1 hχ_c1
      have hnn := energyNormOn_nonneg ε₁ unitSquareOpen (u - T.lagrangeInterp k u)
      rw [← energyNorm_def] at hnn
      linarith
    have huI_c1 : T.IsPiecewiseC1 (T.lagrangeInterp k u - u) :=
      (hT.lagrangeInterp_isPiecewiseQk hk u).isPiecewiseC1.sub hu_c1
    have hu_uN_c1 : T.IsPiecewiseC1 (u - uN) := hu_c1.sub hfem.1.isPiecewiseC1
    have huI_uN_eq : T.lagrangeInterp k u - uN = (T.lagrangeInterp k u - u) + (u - uN) := by
      ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have huI_uN : energyNorm ε₁ (T.lagrangeInterp k u - uN) ≤ (2 * C1 + C_chi) * W := by
      rw [huI_uN_eq]
      have htri := TensorMesh.energyNorm_add_le_of_isPiecewiseC1 hT hε₁.le huI_c1 hu_uN_c1
      have hcomm : energyNorm ε₁ (T.lagrangeInterp k u - u) =
          energyNorm ε₁ (u - T.lagrangeInterp k u) := by
        rw [energyNorm_def, energyNormOn_sub_comm, ← energyNorm_def]
      have hnn := energyNormOn_nonneg ε₁ unitSquareOpen (u - uPi)
      rw [← energyNorm_def] at hnn
      rw [hcomm] at htri
      linarith
    have hC1_le : 2 * C1 + 2 * C_chi ≤ C_tot := by dsimp only [C_tot]; linarith
    have hC2_le : C1 + C_chi ≤ C_tot := by
      have hCchi_0 : 0 ≤ C_chi := by dsimp only [C_chi]; positivity
      dsimp only [C_tot]; linarith
    refine ⟨?_, hu_uN.trans (mul_le_mul_of_nonneg_right hC2_le hW_nn)⟩
    calc energyNorm ε₁ (T.lagrangeInterp k u - uN) + energyNorm ε₁ (zhangLvInterp T k d - uN)
        ≤ (2 * C1 + C_chi) * W + C_chi * W := add_le_add huI_uN hχ_bd
      _ = (2 * C1 + 2 * C_chi) * W := by ring
      _ ≤ C_tot * W := mul_le_mul_of_nonneg_right hC1_le hW_nn
  · exact ⟨1, zero_lt_one, fun _ hco _ _ _ _ ↦ False.elim (hlb (M.lam_le_maxB hco hb_cont))⟩

/-- **Theorem 2 specialization to the canonical discrete FEM solution `M.femSolution`**, proving
discrete well-posedness and parameter-uniform energy convergence without an external `u^N`
existence assumption. -/
theorem theorem2_uniform_convergence_femSolution (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta gamma C_u : ℝ)
    (hb : ContDiff ℝ 1 M.b) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hp1 : p < 1)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {f u : ℝ × ℝ → ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      M.IsCoerciveCoeffs lam beta gamma ε₂ →
      M.IsClassicalSolution ε₁ ε₂ f u →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.IsAssumption1 M u k p lam beta ε₁ ε₂ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      let uN := M.femSolution T k ε₁ ε₂ f
      M.IsDiscreteFEMSolution T k ε₁ ε₂ f uN ∧
        (energyNorm ε₁ (T.lagrangeInterp k u - uN) + energyNorm ε₁ (zhangLvInterp T k d - uN) ≤
            C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
              (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) ∧
        (energyNorm ε₁ (u - uN) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := by
  obtain ⟨C, hC, hthm⟩ := theorem2_uniform_convergence M k tau p delta lam beta gamma C_u
    hb hc hk htau hp0 hp1 hdelta hlam hbeta hgamma hCu
  refine ⟨C, hC, fun {N ε₁ ε₂ f u d} hε₂ hco hsol hmesh hassump ↦ ?_⟩
  let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hTotal_sm : ContDiff ℝ 2 d.total := contDiff_total_of_smoothComponents hk hassump.2.1
  have hTotal_sol : M.IsClassicalSolution ε₁ ε₂ f d.total :=
    isClassicalSolution_total_of_decomposes hassump.1 hsol
  have hf_int : IntegrableOn f unitSquareOpen := by
    have hlap : Continuous (laplacian2D d.total) := by
      rw [funext (laplacian2D_eq_partialDeriv d.total)]
      exact (contDiff_partialDerivX (m := 0) (contDiff_partialDerivX (m := 1)
        hTotal_sm)).continuous.add
        (contDiff_partialDerivY (m := 0) (contDiff_partialDerivY (m := 1) hTotal_sm)).continuous
    have hdx : Continuous (partialDerivX d.total) :=
      (contDiff_partialDerivX (m := 1) hTotal_sm).continuous
    have hpde_cont : ContinuousOn (M.pdeOp ε₁ ε₂ d.total) unitSquareClosed := by
      rw [show M.pdeOp ε₁ ε₂ d.total = fun p ↦
          -ε₁ * laplacian2D d.total p + ε₂ * M.b p.1 * partialDerivX d.total p +
            M.c p.1 * d.total p from funext (M.pdeOp_def ε₁ ε₂ d.total)]
      exact ((hlap.continuousOn.const_mul (-ε₁)).add
        (((continuousOn_fst_unitSquareClosed hb.continuous.continuousOn).const_mul ε₂).mul
          hdx.continuousOn)).add
        ((continuousOn_fst_unitSquareClosed hc).mul hTotal_sm.continuous.continuousOn)
    exact (integrableOn_open_of_continuousOn hpde_cont).congr_fun
      (fun _ hp ↦ hTotal_sol.1 _ hp) measurableSet_unitSquareOpen
  have hfem := (M.femSolution_isDiscreteFEMSolution hT hk hco hb hc hmesh.eps1_pos.le hf_int).1
  exact ⟨hfem, hthm hε₂ hco hsol hmesh hassump hfem⟩

/-- **Section 6 Benchmark Uniform Convergence (`k = 1`, `τ = 2`, `p = 1/2`, `δ = 1/4`)**:
discharges every PDE, coercivity, compatibility, Assumption 1, and Bakhvalov-mesh hypothesis on the
Section 6 test problem (`exampleCoeffs`, `exampleExactSol`, `exampleRHS`, `exampleDecomp`, and
`InExampleParamRange`) for `8 ≤ N ≤ 400`, `4 ∣ N`. -/
theorem section6_example_uniform_convergence :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ},
      8 ≤ N → 4 ∣ N → N ≤ 400 → InExampleParamRange ε₁ ε₂ →
      let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
      exampleCoeffs.IsDiscreteFEMSolution T 1 ε₁ ε₂ (exampleRHS ε₁ ε₂)
          (exampleCoeffs.femSolution T 1 ε₁ ε₂ (exampleRHS ε₁ ε₂)) ∧
        ∀ uN, exampleCoeffs.IsDiscreteFEMSolution T 1 ε₁ ε₂ (exampleRHS ε₁ ε₂) uN →
          exampleEnergyError ε₁ ε₂ uN ≤
            C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) +
              (N : ℝ) ^ (-(2 : ℝ))) := by
  obtain ⟨C, hC, hthm⟩ := theorem2_uniform_convergence exampleCoeffs 1 2 (1 / 2) (1 / 4) 1 1 1 1
    (contDiff_exampleB (n := 1)) continuous_exampleC.continuousOn le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_le_one
  refine ⟨C, hC, fun {N ε₁ ε₂} hN8 hN4 hN400 hR ↦ ?_⟩
  let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hco := hR.coercive_and_assumption1Regime.1
  have hsol := isClassicalSolution_exampleExactSol ε₁ ε₂
  have hmesh := isBakhvalovMeshParams_exampleRange hN8 hN4 hN400 hR
  have hassump := isAssumption1_exampleDecomp 1 hR.eps1_pos hR.eps2_pos
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hf_int : IntegrableOn (exampleRHS ε₁ ε₂) unitSquareOpen :=
    integrableOn_open_of_continuousOn (contDiff_exampleRHS ε₁ ε₂).continuous.continuousOn
  have hfem_sol := (exampleCoeffs.femSolution_isDiscreteFEMSolution hT le_rfl hco
    (contDiff_exampleB (n := 1)) continuous_exampleC.continuousOn hR.eps1_pos.le hf_int).1
  refine ⟨hfem_sol, fun uN hfem ↦ ?_⟩
  rw [exampleEnergyError_def]
  have h2 := (hthm hR.eps2_pos hco hsol hmesh hassump hfem).2
  norm_num at h2 ⊢
  exact h2

/-- **Section 6 Benchmark Uniform Convergence for General Degree `k ≥ 1`** (covering `k = 1, 2, 3`,
`τ = k + 1` in `\eqref{eq:test-1}` across `InExampleParamRange` whenever `IsBakhvalovMeshParams`
holds). -/
theorem section6_example_uniform_convergence_general_degree (k : ℕ) (tau : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ},
      InExampleParamRange ε₁ ε₂ →
      IsBakhvalovMeshParams N k tau (1 / 2) (1 / 4)
        (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ →
      let T := exampleCoeffs.bakhvalovMesh N tau (1 / 2) (1 / 4) 1 1 ε₁ ε₂
      exampleCoeffs.IsDiscreteFEMSolution T k ε₁ ε₂ (exampleRHS ε₁ ε₂)
          (exampleCoeffs.femSolution T k ε₁ ε₂ (exampleRHS ε₁ ε₂)) ∧
        ∀ uN, exampleCoeffs.IsDiscreteFEMSolution T k ε₁ ε₂ (exampleRHS ε₁ ε₂) uN →
          exampleEnergyError ε₁ ε₂ uN ≤
            C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
              (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hthm⟩ := theorem2_uniform_convergence exampleCoeffs k tau (1 / 2) (1 / 4) 1 1 1 1
    (contDiff_exampleB (n := 1)) continuous_exampleC.continuousOn hk htau
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_le_one
  refine ⟨C, hC, fun {N ε₁ ε₂} hR hmesh ↦ ?_⟩
  let T := exampleCoeffs.bakhvalovMesh N tau (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hco := hR.coercive_and_assumption1Regime.1
  have hsol := isClassicalSolution_exampleExactSol ε₁ ε₂
  have hassump := isAssumption1_exampleDecomp k hR.eps1_pos hR.eps2_pos
  have hT_eq : T = bakhvalovMesh N tau (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N tau (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hf_int : IntegrableOn (exampleRHS ε₁ ε₂) unitSquareOpen :=
    integrableOn_open_of_continuousOn (contDiff_exampleRHS ε₁ ε₂).continuous.continuousOn
  have hfem_sol := (exampleCoeffs.femSolution_isDiscreteFEMSolution hT hk hco
    (contDiff_exampleB (n := 1)) continuous_exampleC.continuousOn hR.eps1_pos.le hf_int).1
  refine ⟨hfem_sol, fun uN hfem ↦ ?_⟩
  rw [exampleEnergyError_def]
  exact (hthm hR.eps2_pos hco hsol hmesh hassump hfem).2

end Theorem2AndSection6

end Papers.arxiv_2011_12718
end
