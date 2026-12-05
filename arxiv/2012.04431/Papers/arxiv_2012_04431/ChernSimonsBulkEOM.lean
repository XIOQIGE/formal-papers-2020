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

public import Papers.arxiv_2012_04431.ChernSimonsDefect
public import Papers.arxiv_2012_04431.LaxResidues
public import Papers.arxiv_2012_04431.WorldsheetCalculus
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Bulk First Variation, Equations of Motion, and Cauchy–Pompeiu Localization

This module formalizes Sections 2.3 and 2.4 (`main.tex` lines 498–562) of Caudrelier, Stoppato,
and Vicedo under standard Lean axioms:

1. Bulk first variation `firstVariation_coupledCSAction` of the coupled 4d–2d action
   $S = S_{4d} + S_{\mathrm{defect}}$ under compactly supported variations
   $A \mapsto A + \epsilon a$.
2. Component expansion `bulkVariationForm_connOfComponents` of
   $\frac{i}{2\pi} dz \wedge \mathrm{Tr}(a \wedge F(A))$ in coordinates $(\eta, \xi, \bar{z})$.
3. Matrix du Bois–Reymond lemma `spacetime_matrix_duBoisReymond` and bulk equations of motion
   (`curvatureEtaXi_eq_zero_of_stationarity`, `weak_eom_zbar_xi_of_stationarity`,
   `weak_eom_zbar_eta_of_stationarity`).
4. Cauchy–Pompeiu defect delta localization `cauchyPompeiu_defect_delta_pairing` and verification
   that the rational Lax connection (`laxXi_satisfies_distributional_eom_zbar_xi`,
   `laxEta_satisfies_distributional_eom_zbar_eta`) solves the distributional equations of motion.
5. Residual gauge-fixing of $A_{\bar{z}} = 0$ (`gaugeTransformConn_zbar_eq_zero`,
   `gaugeTransformConn_zbar_eq_zero_of_worldsheet`) and elimination of constant background terms
   $U_0 = \partial_\xi h\,h^{-1}$, $V_0 = \partial_\eta h\,h^{-1}$
   (`gaugeTransform_lax_constant_terms_eq_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

attribute [local instance] matAltNormed
attribute [local instance] matAltSpace

/-! ### 1. Bulk First Variation of the Coupled Action -/

section BulkFirstVariation

private def postcompAltCLM_local {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (L : F →L[ℝ] G) : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ L.compContinuousAlternatingMap ω
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
    ‖L‖ fun ω ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦
      (L.le_opNorm _).trans <| by
        calc ‖L‖ * ‖ω v‖ ≤ ‖L‖ * (‖ω‖ * ∏ i, ‖v i‖) := by gcongr; exact ω.le_opNorm v
          _ = ‖L‖ * ‖ω‖ * ∏ i, ‖v i‖ := by ring

private lemma matCurvature_add_smul {N : ℕ}
    {A a : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {p : Spacetime} (hA : DifferentiableAt ℝ A p) (ha : DifferentiableAt ℝ a p) (ε : ℝ) :
    matCurvature (fun q ↦ A q + ε • a q) p =
      matCurvature A p +
        (ε : ℂ) • (extDerivMat a p + matWedge (A p) (a p) + matWedge (a p) (A p)) +
        ((ε : ℂ) ^ 2) • matWedge (a p) (a p) := by
  have hsmul_alt (q : Spacetime) : ε • a q = (ε : ℂ) • a q := by ext v i j; simp [Complex.real_smul]
  have hed : extDerivMat (fun q ↦ A q + ε • a q) p =
      extDerivMat A p + (ε : ℂ) • extDerivMat a p := by
    have hrew : (fun q ↦ A q + ε • a q) = A + fun q ↦ (ε : ℂ) • a q :=
      funext fun q ↦ congrArg (A q + ·) (hsmul_alt q)
    have hsd : DifferentiableAt ℝ (fun q ↦ (ε : ℂ) • a q) p := by
      rw [show (fun q ↦ (ε : ℂ) • a q) =
          fun q ↦ postcompAltCLM_local (scalarMatMulCLM N (ε : ℂ)) (a q) by ext q v i j; rfl]
      exact (postcompAltCLM_local (scalarMatMulCLM N (ε : ℂ))).differentiableAt.comp p ha
    rw [hrew, extDerivMat_def, extDerivMat_def, extDerivMat_def]
    exact (extDeriv_add hA hsd).trans
      (congrArg (extDeriv A p + ·) (TauCeti.extDeriv_smul_field (ε : ℂ) a (x := p)))
  rw [matCurvature_def, hed, hsmul_alt p, matWedge_add_left, matWedge_add_right, matWedge_add_right,
    matWedge_smul_left, matWedge_smul_right, matWedge_smul_left, matWedge_smul_right, smul_smul,
    ← sq]
  simp only [matCurvature_def, smul_add]; abel

private lemma hasCompactSupport_defectEmbed_comp {E : Type*} {f : Spacetime → E} [Zero E]
    (hc : HasCompactSupport f) (x : ℂ) :
    HasCompactSupport (fun s : Worldsheet ↦ f (defectEmbed x s)) := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Spacetime)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Worldsheet) r)
    fun s hs ↦ ?_
  have hnorm : ‖defectEmbed x s‖ ≤ r := by
    simpa [mem_closedBall, dist_zero_right] using
      hr (subset_tsupport f (Function.mem_support.mpr hs))
  rw [mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg ((norm_nonneg (defectEmbed x s)).trans hnorm)]
  intro i
  have heq : defectEmbed x s (Fin.castAdd 2 i) = s i := by fin_cases i <;> rfl
  rw [← heq]; exact (norm_le_pi_norm (defectEmbed x s) (Fin.castAdd 2 i)).trans hnorm

private lemma matWedge_constOfIsEmpty_right_local {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N k : ℕ} (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 0) → E) :
    matWedge α (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v = α v * M := by
  simpa [matWedge_def, matMulCLM_apply] using
    ContinuousAlternatingMap.pairedWedge_apply_zero_right (matMulCLM N) (matMulCLM N).continuous₂
      α (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v

private lemma defectFormU_add_smul {N : ℕ} (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A a : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (ε : ℝ) (s : Worldsheet) :
    defectFormU x U₀ (fun q ↦ A q + ε • a q) φ s worldsheetBasis =
      defectFormU x U₀ A φ s worldsheetBasis +
        (ε : ℂ) * Matrix.trace
          (a (defectEmbed x s) ![Pi.single ηIdx 1] * adjointOrbit (φ s) U₀) := by
  have hb : (⇑worldsheetBasis : Fin 2 → Worldsheet) = ![worldsheetEta, worldsheetXi] := by
    ext i; fin_cases i <;> simp [worldsheetEta_def, worldsheetXi_def]
  have h10 : ![defectEmbedCLM worldsheetEta] = ![Pi.single ηIdx 1] := by
    congr 1; ext i; fin_cases i <;> simp [defectEmbedCLM_apply, worldsheetEta_def, ηIdx_def]
  have heval (B : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
      defectFormU x U₀ B φ s worldsheetBasis =
        Matrix.trace ((φ s)⁻¹.1 * (fderiv ℝ (fun t ↦ (φ t).1) s worldsheetEta +
          B (defectEmbed x s) ![Pi.single ηIdx 1] * (φ s).1) * U₀) := by
    rw [hb, defectFormU_def, complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [complexMulCLM_apply, traceForm_apply, dXi2d_apply, Matrix.cons_val_zero,
      show worldsheetEta 1 = 0 by simp, show worldsheetXi 1 = 1 by simp, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, mul_one, sub_zero, matWedge_constOfIsEmpty_right_local,
      defectCovDeriv_apply, h10]
  have hsm (M : Matrix (Fin N) (Fin N) ℂ) : ε • M = (ε : ℂ) • M := by
    ext i j; simp [Complex.real_smul]
  rw [heval (fun q ↦ A q + ε • a q), heval A]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hsm,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  rw [← add_assoc]; congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (φ s)⁻¹.1]
  simp only [adjointOrbit_def, Matrix.mul_assoc]

private lemma defectFormV_add_smul {N : ℕ} (x : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A a : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (ε : ℝ) (s : Worldsheet) :
    defectFormV x V₀ (fun q ↦ A q + ε • a q) ψ s worldsheetBasis =
      defectFormV x V₀ A ψ s worldsheetBasis -
        (ε : ℂ) * Matrix.trace
          (a (defectEmbed x s) ![Pi.single ξIdx 1] * adjointOrbit (ψ s) V₀) := by
  have hb : (⇑worldsheetBasis : Fin 2 → Worldsheet) = ![worldsheetEta, worldsheetXi] := by
    ext i; fin_cases i <;> simp [worldsheetEta_def, worldsheetXi_def]
  have h01 : ![defectEmbedCLM worldsheetXi] = ![Pi.single ξIdx 1] := by
    congr 1; ext i; fin_cases i <;> simp [defectEmbedCLM_apply, worldsheetXi_def, ξIdx_def]
  have heval (B : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
      defectFormV x V₀ B ψ s worldsheetBasis =
        -Matrix.trace ((ψ s)⁻¹.1 * (fderiv ℝ (fun t ↦ (ψ t).1) s worldsheetXi +
          B (defectEmbed x s) ![Pi.single ξIdx 1] * (ψ s).1) * V₀) := by
    rw [hb, defectFormV_def, complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [complexMulCLM_apply, traceForm_apply, dEta2d_apply, Matrix.cons_val_zero,
      show worldsheetEta 0 = 1 by simp, show worldsheetXi 0 = 0 by simp, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, mul_one, zero_sub, matWedge_constOfIsEmpty_right_local,
      defectCovDeriv_apply, ← Matrix.trace_neg, h01]
  have hsm (M : Matrix (Fin N) (Fin N) ℂ) : ε • M = (ε : ℂ) • M := by
    ext i j; simp [Complex.real_smul]
  rw [heval (fun q ↦ A q + ε • a q), heval A]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hsm,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, neg_add, sub_eq_add_neg]
  rw [add_assoc]; congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (ψ s)⁻¹.1]
  simp only [adjointOrbit_def, Matrix.mul_assoc]

private lemma integrable_trace_defect_pair {N : ℕ}
    {a : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (ha : Continuous a) (hca : HasCompactSupport a)
    (hφ : Continuous (fun s ↦ (φ s).1)) (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin 1 → Spacetime) :
    Integrable (fun s : Worldsheet ↦
      Matrix.trace (a (defectEmbed x s) v * adjointOrbit (φ s) U₀)) := by
  have hce : Continuous (defectEmbed x) := continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1;
      exact continuous_const; exact continuous_const]
  have hφ_inv : Continuous (fun s ↦ (φ s)⁻¹.1) := by
    rw [show (fun s ↦ (φ s)⁻¹.1) = fun s ↦ Ring.inverse (φ s).1 from
      funext fun s ↦ (Ring.inverse_unit (φ s)).symm]
    exact continuous_iff_continuousAt.mpr fun s ↦
      (differentiableAt_matrix_ringInverse (φ s)).continuousAt.comp
        (f := fun y ↦ (φ y).1) hφ.continuousAt
  have hca' : Continuous (fun s : Worldsheet ↦ a (defectEmbed x s) v) :=
    (ContinuousAlternatingMap.apply ℝ Spacetime (Matrix (Fin N) (Fin N) ℂ) v).continuous.comp
      (ha.comp hce)
  have horb : Continuous (fun s : Worldsheet ↦ adjointOrbit (φ s) U₀) :=
    (matMulCLM N).continuous₂.comp
      (((matMulCLM N).continuous₂.comp (hφ.prodMk continuous_const)).prodMk hφ_inv)
  exact ((traceCLM N).continuous.comp ((matMulCLM N).continuous₂.comp
    (hca'.prodMk horb))).integrable_of_hasCompactSupport
    ((hasCompactSupport_defectEmbed_comp hca x).mono fun s hs h0 ↦ hs (by
      change Matrix.trace (a (defectEmbed x s) v * adjointOrbit (φ s) U₀) = 0
      simp [show a (defectEmbed x s) = 0 from h0]))

private lemma hasDerivAt_poly4 {c₀ c₁ c₂ c₃ c₄ : ℂ} :
    HasDerivAt (fun ε : ℝ ↦ c₀ + (ε : ℂ) * c₁ + (ε : ℂ) ^ 2 * c₂ +
      (ε : ℂ) ^ 3 * c₃ + (ε : ℂ) ^ 4 * c₄) c₁ 0 := by
  have hε : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hpow (k : ℕ) (hk : 2 ≤ k) (d : ℂ) : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ k * d) 0 0 := by
    simpa [Complex.ofReal_zero, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0)] using
      (hε.fun_pow k).fun_mul (hasDerivAt_const 0 d)
  have h1 : HasDerivAt (fun ε : ℝ ↦ c₀ + (ε : ℂ) * c₁) c₁ 0 := by
    simpa using (hasDerivAt_const 0 c₀).fun_add (hε.fun_mul (hasDerivAt_const 0 c₁))
  simpa using (((h1.fun_add (hpow 2 (by decide) c₂)).fun_add (hpow 3 (by decide) c₃)).fun_add
    (hpow 4 (by decide) c₄))

/-- Bulk first variation of the coupled 4d–2d Chern–Simons action under compactly supported $C^2$
variations $A \mapsto A + \epsilon a$:
$$\frac{d}{d\epsilon}\Big|_{\epsilon=0} S(A + \epsilon a, \{\phi_m\}, \{\psi_n\})
  = \frac{i}{2\pi} \int_X dz \wedge \mathrm{Tr}(a \wedge F(A))
    - \sum_{m=1}^{N_1} \int_\Sigma \mathrm{Tr}(a_\eta(\cdot, a_m) U_m)
    + \sum_{n=1}^{N_2} \int_\Sigma \mathrm{Tr}(a_\xi(\cdot, b_n) V_n).$$ -/
theorem firstVariation_coupledCSAction {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A a : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (ha : MatFormContDiff 2 a) (hca : HasCompactSupport a)
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s).1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s).1))
    (hintA : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis)) :
    HasDerivAt
      (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀ (fun p ↦ A p + ε • a p) φ ψ)
      ((Complex.I / (2 * Real.pi)) *
          (∫ p : Spacetime,
            complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis) -
        (∑ m : Fin N₁, ∫ s : Worldsheet,
          Matrix.trace (a (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] *
            dressedU U₀ (fun k ↦ φ k s) m)) +
        (∑ n : Fin N₂, ∫ s : Worldsheet,
          Matrix.trace (a (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] *
            dressedV V₀ (fun k ↦ ψ k s) n)))
      0 := by
  have hwl {k l : ℕ} (β : Spacetime [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
      matWedge (0 : Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) β = 0 :=
    ContinuousAlternatingMap.pairedWedge_zero_left _ _ β
  have hA1 : MatFormContDiff 1 A := hA.of_le one_le_two
  have ha1 : MatFormContDiff 1 a := ha.of_le one_le_two
  have hF1 : MatFormContDiff 1 (matCurvature A) :=
    (TauCeti.contDiff_extDeriv hA le_rfl).add (contDiff_const.pairedWedge hA1 hA1)
  let K₀ := fun p ↦ matCurvature A p
  let K₁ := fun p ↦ extDerivMat a p + matWedge (A p) (a p) + matWedge (a p) (A p)
  let K₂ := fun p ↦ matWedge (a p) (a p)
  have hK₁_cont : Continuous K₁ :=
    (((TauCeti.contDiff_extDeriv ha le_rfl).add (contDiff_const.pairedWedge hA1 ha1)).add
      (contDiff_const.pairedWedge ha1 hA1)).continuous
  have hK₂_cont : Continuous K₂ := (contDiff_const.pairedWedge ha1 ha1).continuous
  have hK₁_supp : HasCompactSupport K₁ :=
    HasCompactSupport.of_support_subset_isCompact hca.isCompact fun p hp ↦ by
      by_contra hnp
      have hed0 : extDerivMat a p = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnp (TauCeti.tsupport_extDeriv_subset h)
      exact hp (by simp [K₁, image_eq_zero_of_notMem_tsupport hnp, hed0, hwl])
  have hK₂_supp : HasCompactSupport K₂ :=
    HasCompactSupport.of_support_subset_isCompact hca.isCompact fun p hp ↦ by
      by_contra hnp; exact hp (by simp [K₂, image_eq_zero_of_notMem_tsupport hnp])
  let c : ℂ := -(Complex.I / (4 * Real.pi))
  let term (X Y : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :=
    c * (zOf p * traceForm (matWedge (X p) (Y p)) spacetimeBasis)
  have hz1 : ContDiff ℝ 1 zOf := by
    rw [show zOf = (zOfCLM : Spacetime → ℂ) from funext fun q ↦ (zOfCLM_apply q).symm]
    exact zOfCLM.contDiff
  have hterm_int {X Y} (hX : Continuous X) (hY : Continuous Y)
      (hs : HasCompactSupport X ∨ HasCompactSupport Y) : Integrable (term X Y) := by
    have hcont : Continuous (term X Y) := continuous_const.mul (hz1.continuous.mul
      ((ContinuousAlternatingMap.apply ℝ Spacetime ℂ spacetimeBasis).continuous.comp
        ((postcompAltCLM_local (traceCLM N)).continuous.comp
          (contDiff_const.pairedWedge (contDiff_zero.mpr hX) (contDiff_zero.mpr hY)).continuous)))
    refine hcont.integrable_of_hasCompactSupport ?_
    rcases hs with hXs | hYs
    · exact hXs.mono fun p hp h0 ↦ hp (by simp [term, h0, hwl])
    · exact hYs.mono fun p hp h0 ↦ hp (by simp [term, h0])
  have hi10 : Integrable (term K₁ K₀) := hterm_int hK₁_cont hF1.continuous (Or.inl hK₁_supp)
  let t₁ p := term K₀ K₁ p + term K₁ K₀ p
  let t₂ p := term K₀ K₂ p + term K₁ K₁ p + term K₂ K₀ p
  let t₃ p := term K₁ K₂ p + term K₂ K₁ p
  let t₄ p := term K₂ K₂ p
  have ht₁_int : Integrable t₁ := (hterm_int hF1.continuous hK₁_cont (Or.inr hK₁_supp)).add hi10
  have ht₂_int : Integrable t₂ :=
    ((hterm_int hF1.continuous hK₂_cont (Or.inr hK₂_supp)).add
      (hterm_int hK₁_cont hK₁_cont (Or.inl hK₁_supp))).add
      (hterm_int hK₂_cont hF1.continuous (Or.inl hK₂_supp))
  have ht₃_int : Integrable t₃ := (hterm_int hK₁_cont hK₂_cont (Or.inl hK₁_supp)).add
    (hterm_int hK₂_cont hK₁_cont (Or.inr hK₁_supp))
  have ht₄_int : Integrable t₄ := hterm_int hK₂_cont hK₂_cont (Or.inl hK₂_supp)
  have h4d_eq (ε : ℝ) :
      regChernSimonsAction (fun p ↦ A p + ε • a p) =
        regChernSimonsAction A + (ε : ℂ) * (∫ p, t₁ p) +
          (ε : ℂ) ^ 2 * (∫ p, t₂ p) + (ε : ℂ) ^ 3 * (∫ p, t₃ p) + (ε : ℂ) ^ 4 * (∫ p, t₄ p) := by
    have hpt (p : Spacetime) :
        regChernSimons4Form (fun q ↦ A q + ε • a q) p spacetimeBasis =
          regChernSimons4Form A p spacetimeBasis + (ε : ℂ) * t₁ p +
            (ε : ℂ) ^ 2 * t₂ p + (ε : ℂ) ^ 3 * t₃ p + (ε : ℂ) ^ 4 * t₄ p := by
      have hcurv := matCurvature_add_smul ((hA1.differentiable one_ne_zero) p)
        ((ha1.differentiable one_ne_zero) p) ε
      rw [regChernSimons4Form_def, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, hcurv]
      change c * (zOf p * traceForm (matWedge (K₀ p + (ε : ℂ) • K₁ p + (ε : ℂ) ^ 2 • K₂ p)
        (K₀ p + (ε : ℂ) • K₁ p + (ε : ℂ) ^ 2 • K₂ p)) spacetimeBasis) = _
      simp only [matWedge_add_left, matWedge_add_right, matWedge_smul_left, matWedge_smul_right,
        traceForm_add, traceForm_smul, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, regChernSimons4Form_def,
        t₁, t₂, t₃, t₄, term, c, K₀, K₁, K₂]; ring
    have hi1 : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis + (ε : ℂ) * t₁ p) :=
      hintA.add (ht₁_int.const_mul _)
    have hi2 : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis + (ε : ℂ) * t₁ p +
        (ε : ℂ) ^ 2 * t₂ p) := hi1.add (ht₂_int.const_mul _)
    have hi3 : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis + (ε : ℂ) * t₁ p +
        (ε : ℂ) ^ 2 * t₂ p + (ε : ℂ) ^ 3 * t₃ p) := hi2.add (ht₃_int.const_mul _)
    simp_rw [regChernSimonsAction_def, hpt]
    rw [integral_add hi3 (ht₄_int.const_mul _), integral_add hi2 (ht₃_int.const_mul _),
      integral_add hi1 (ht₂_int.const_mul _), integral_add hintA (ht₁_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  let ω : Spacetime → Spacetime [⋀^Fin 3]→L[ℝ] ℂ :=
    fun q ↦ zOf q • traceForm (matWedge (a q) (matCurvature A q))
  have hz0 : ContDiff ℝ 1
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Spacetime ℂ
      (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hz1
  have haF1 : ContDiff ℝ 1 (fun q ↦ traceForm (matWedge (a q) (matCurvature A q))) :=
    (postcompAltCLM_local (traceCLM N)).contDiff.comp (contDiff_const.pairedWedge ha1 hF1)
  have hint_exact := integral_extDeriv_spacetime_eq_zero (show ContDiff ℝ 1 ω from hz1.smul haF1)
    (hca.mono fun q hq h0 ↦ hq (by dsimp only [ω]; rw [h0, hwl]; ext v; simp))
  have hω_ext (p : Spacetime) :
      extDeriv ω p spacetimeBasis =
        complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis +
          zOf p * traceForm (matWedge (K₁ p) (matCurvature A p)) spacetimeBasis := by
    have hd := extDeriv_complexWedge ((hz0.differentiable one_ne_zero) p)
      ((haF1.differentiable one_ne_zero) p) ⇑spacetimeBasis
    rw [← show ω = fun q ↦ complexWedge
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q))
          (traceForm (matWedge (a q) (matCurvature A q))) by
        ext q v
        rw [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
        simp [ω],
      extDeriv_zOf_zeroForm,
      show (⇑spacetimeBasis ∘ Fin.cast (show 0 + 1 + 3 = 0 + 3 + 1 by omega)) =
        ⇑spacetimeBasis by ext i; rfl, pow_zero, one_smul,
      show complexWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf p))
        (extDeriv (fun q ↦ traceForm (matWedge (a q) (matCurvature A q))) p) ⇑spacetimeBasis =
        zOf p * extDeriv (fun q ↦ traceForm (matWedge (a q) (matCurvature A q))) p
          ⇑spacetimeBasis by
        rw [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]; rfl] at hd
    rw [hd]; congr 2
    have hdiff_aF : DifferentiableAt ℝ (fun q ↦ matWedge (a q) (matCurvature A q)) p :=
      (differentiableAt_const (matMulCLM N)).pairedWedge
        ((ha1.differentiable one_ne_zero) p) ((hF1.differentiable one_ne_zero) p)
    rw [extDeriv_traceForm hdiff_aF]; simp only [traceForm_apply]
    let v : Fin 4 → Spacetime := ⇑spacetimeBasis
    have hw' : extDeriv (fun q ↦ matWedge (a q) (matCurvature A q)) p v =
        matWedge (extDerivMat a p) (matCurvature A p) v -
          matWedge (a p) (extDerivMat (matCurvature A) p) v := by
      simpa [show v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega) = v by ext i; rfl,
        extDerivMat_def, sub_eq_add_neg] using
        extDeriv_matWedge ((ha1.differentiable one_ne_zero) p)
          ((hF1.differentiable one_ne_zero) p) v
    have hb : extDerivMat (matCurvature A) p =
        matWedge (matCurvature A p) (A p) - matWedge (A p) (matCurvature A p) := by
      ext w i j; exact congrFun (congrFun (DFunLike.congr_fun (bianchi_matCurvature hA p) w) i) j
    change Matrix.trace (extDeriv (fun q ↦ matWedge (a q) (matCurvature A q)) p v) = _
    rw [hw', hb]
    simp only [matWedge_sub_right, ContinuousAlternatingMap.sub_apply, Matrix.trace_sub]
    have hv_121 : v ∘ Fin.cast (Nat.add_assoc 1 2 1) = v := by ext i; rfl
    have hv_112 : v ∘ Fin.cast (Nat.add_assoc 1 1 2) = v := by ext i; rfl
    have hcomm1 : Matrix.trace (matWedge (a p) (matWedge (matCurvature A p) (A p)) v) =
        -Matrix.trace (matWedge (matWedge (A p) (a p)) (matCurvature A p) v) := by
      have hc := traceForm_matWedge_comm (matWedge (a p) (matCurvature A p)) (A p) v
      rw [show v ∘ Fin.cast (Nat.add_comm 1 3) = v by ext i; rfl] at hc; norm_num at hc
      have hma1 := (matWedge_assoc (a p) (matCurvature A p) (A p) v).symm
      have hma2 := (matWedge_assoc (A p) (a p) (matCurvature A p) v).symm
      rw [hv_121] at hma1; rw [hv_112] at hma2
      rw [hma1]; simpa [traceForm_apply, hma2] using hc
    have hcomm2 : Matrix.trace (matWedge (a p) (matWedge (A p) (matCurvature A p)) v) =
        Matrix.trace (matWedge (matWedge (a p) (A p)) (matCurvature A p) v) := by
      have hma3 := (matWedge_assoc (a p) (A p) (matCurvature A p) v).symm
      rw [hv_112] at hma3; exact congrArg Matrix.trace hma3
    rw [hcomm1, hcomm2]
    simp only [K₁, matWedge_add_left, ContinuousAlternatingMap.add_apply, Matrix.trace_add]; ring
  have hI₁ : (∫ p, t₁ p) =
      (Complex.I / (2 * Real.pi)) * ∫ p : Spacetime,
        complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis := by
    have hcomm22 (p : Spacetime) :
        traceForm (matWedge (matCurvature A p) (K₁ p)) spacetimeBasis =
          traceForm (matWedge (K₁ p) (matCurvature A p)) spacetimeBasis := by
      have h := traceForm_matWedge_comm (matCurvature A p) (K₁ p) ⇑spacetimeBasis
      rw [show (⇑spacetimeBasis ∘ Fin.cast (Nat.add_comm 2 2)) = ⇑spacetimeBasis by ext i; rfl] at h
      norm_num at h; exact h
    have ht₁_eq (p : Spacetime) : t₁ p =
        2 * c * (zOf p * traceForm (matWedge (K₁ p) (matCurvature A p)) spacetimeBasis) := by
      simp only [t₁, term, K₀, hcomm22]; ring
    have hzK₁_int : Integrable (fun p : Spacetime ↦
        zOf p * traceForm (matWedge (K₁ p) (matCurvature A p)) spacetimeBasis) := by
      have hc_ne : c ≠ 0 := by simp [c, Complex.I_ne_zero, Real.pi_ne_zero]
      simpa [term, K₀, ← mul_assoc, inv_mul_cancel₀ hc_ne] using hi10.const_mul c⁻¹
    have hdz_int : Integrable (fun p : Spacetime ↦
        complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis) :=
      (hint_exact.1.sub hzK₁_int).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.sub_apply]; rw [hω_ext p]; ring)
    have hzk_eq :
        (∫ p : Spacetime, zOf p * traceForm (matWedge (K₁ p) (matCurvature A p)) spacetimeBasis) =
        -∫ p : Spacetime,
          complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis :=
      eq_neg_of_add_eq_zero_right <| by
        rw [← integral_add hdz_int hzK₁_int]; simpa only [← hω_ext] using hint_exact.2
    simp_rw [ht₁_eq]; rw [integral_const_mul, hzk_eq]; dsimp only [c]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have hdef_eq (ε : ℝ) :
      defectAction a_pts b_pts U₀ V₀ (fun p ↦ A p + ε • a p) φ ψ =
        defectAction a_pts b_pts U₀ V₀ A φ ψ + (ε : ℂ) * (
          -(∑ m : Fin N₁, ∫ s : Worldsheet,
            Matrix.trace (a (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] *
              dressedU U₀ (fun k ↦ φ k s) m)) +
          (∑ n : Fin N₂, ∫ s : Worldsheet,
            Matrix.trace (a (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] *
              dressedV V₀ (fun k ↦ ψ k s) n))) := by
    have hUm (m : Fin N₁) :
        (∫ s : Worldsheet, defectFormU (a_pts m) (U₀ m) (fun p ↦ A p + ε • a p)
          (φ m) s worldsheetBasis) =
        (∫ s : Worldsheet, defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis) +
          (ε : ℂ) * ∫ s : Worldsheet, Matrix.trace
            (a (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] *
              dressedU U₀ (fun k ↦ φ k s) m) := by
      simp_rw [defectFormU_add_smul]
      rw [integral_add (hintU m) ((integrable_trace_defect_pair ha1.continuous hca
        (hφ m).continuous (a_pts m) (U₀ m) ![Pi.single ηIdx 1]).const_mul (ε : ℂ)),
        integral_const_mul]; simp only [dressedU_apply]
    have hVn (n : Fin N₂) :
        (∫ s : Worldsheet, defectFormV (b_pts n) (V₀ n) (fun p ↦ A p + ε • a p)
          (ψ n) s worldsheetBasis) =
        (∫ s : Worldsheet, defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis) -
          (ε : ℂ) * ∫ s : Worldsheet, Matrix.trace
            (a (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] *
              dressedV V₀ (fun k ↦ ψ k s) n) := by
      simp_rw [defectFormV_add_smul]
      rw [integral_sub (hintV n) ((integrable_trace_defect_pair ha1.continuous hca
        (hψ n).continuous (b_pts n) (V₀ n) ![Pi.single ξIdx 1]).const_mul (ε : ℂ)),
        integral_const_mul]; simp only [dressedV_apply]
    simp only [defectAction_def, hUm, hVn, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]; ring
  have hcs_eq (B) : coupledCSAction a_pts b_pts U₀ V₀ B φ ψ =
      regChernSimonsAction B + defectAction a_pts b_pts U₀ V₀ B φ ψ := rfl
  rw [show (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀ (fun p ↦ A p + ε • a p) φ ψ) =
      fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀ A φ ψ +
        (ε : ℂ) * ((Complex.I / (2 * Real.pi)) *
            (∫ p : Spacetime,
              complexWedge dzForm (traceForm (matWedge (a p) (matCurvature A p))) spacetimeBasis) -
          (∑ m : Fin N₁, ∫ s : Worldsheet,
            Matrix.trace (a (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] *
              dressedU U₀ (fun k ↦ φ k s) m)) +
          (∑ n : Fin N₂, ∫ s : Worldsheet,
            Matrix.trace (a (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] *
              dressedV V₀ (fun k ↦ ψ k s) n))) +
        (ε : ℂ) ^ 2 * (∫ p, t₂ p) + (ε : ℂ) ^ 3 * (∫ p, t₃ p) + (ε : ℂ) ^ 4 * (∫ p, t₄ p) by
    funext ε; rw [hcs_eq, hcs_eq, h4d_eq, hdef_eq, hI₁]; ring]
  exact hasDerivAt_poly4

end BulkFirstVariation

/-! ### 2. Component Expansion of the Bulk Variation 4-Form -/

section ComponentExpansion

private def permFin3 (a : Fin 3) (b : Fin 2) : Equiv.Perm (Fin 3) :=
  Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b, 1))

private def permFin4 (a : Fin 4) (b : Fin 3) (c : Fin 2) : Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin.symm
    (a, Equiv.Perm.decomposeFin.symm (b, Equiv.Perm.decomposeFin.symm (c, 1)))

private lemma matWedge_one_two_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α : E [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (F : E [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (u v w : E) :
    matWedge α F ![u, v, w] = α ![u] * F ![v, w] - α ![v] * F ![u, w] + α ![w] * F ![u, v] := by
  have hswap (x y : E) : F ![y, x] = -F ![x, y] := by
    simpa [show (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] by ext k; fin_cases k <;> rfl] using
      F.map_swap (v := ![x, y]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hsum (f : Equiv.Perm (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
      ∑ σ : Equiv.Perm (Fin 3), f σ = ∑ a : Fin 3, ∑ b : Fin 2, f (permFin3 a b) := by
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
        Fin 3 × Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 3)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
        Fin 2 × Equiv.Perm (Fin 1) ≃ Equiv.Perm (Fin 2)), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Fintype.sum_unique]; rfl
  have h0 (a : Fin 3) (b : Fin 2) : permFin3 a b 0 = a := by simp [permFin3]
  have h1 (a : Fin 3) (b : Fin 2) : permFin3 a b 1 = Equiv.swap 0 a b.succ := by simp [permFin3]
  have h2 (a : Fin 3) (b : Fin 2) : permFin3 a b 2 = Equiv.swap 0 a (Equiv.swap 0 b 1).succ := by
    rw [permFin3, show (2 : Fin 3) = Fin.succ 1 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_one, Equiv.Perm.coe_one, id_eq, Fin.succ_zero_eq_one]
  have hsgn (a : Fin 3) (b : Fin 2) :
      (Equiv.Perm.sign : Equiv.Perm (Fin (1 + 2)) →* ℤˣ) (permFin3 a b) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    fin_cases a <;> fin_cases b <;> simp [permFin3]
  have hterm (σ : Equiv.Perm (Fin 3)) :
      (matMulCLM N) (α fun i ↦ ![u, v, w] (σ (Fin.castAdd 2 i)))
        (F fun j ↦ ![u, v, w] (σ (Fin.natAdd 1 j))) =
      α ![ ![u, v, w] (σ 0) ] * F ![ ![u, v, w] (σ 1), ![u, v, w] (σ 2) ] := by
    rw [show (fun i : Fin 1 ↦ ![u, v, w] (σ (Fin.castAdd 2 i))) = ![ ![u, v, w] (σ 0) ] by
        ext k; fin_cases k; rfl,
      show (fun j : Fin 2 ↦ ![u, v, w] (σ (Fin.natAdd 1 j))) =
        ![ ![u, v, w] (σ 1), ![u, v, w] (σ 2) ] by ext k; fin_cases k <;> rfl]; rfl
  rw [matWedge_apply, hsum]; simp_rw [hterm, h0, h1, h2, hsgn]
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.isValue, Equiv.swap_apply_def, Fin.succ_zero_eq_one,
    show Fin.succ (1 : Fin 2) = 2 from rfl]
  norm_num; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    hswap v u, hswap w u, hswap w v, Matrix.mul_neg]
  norm_num [Complex.real_smul]; ring

private lemma complexWedge_dzForm_threeForm_spacetimeBasis (β : Spacetime [⋀^Fin 3]→L[ℝ] ℂ) :
    complexWedge dzForm β spacetimeBasis =
      β ![Pi.single ηIdx 1, Pi.single ξIdx 1, Pi.single yIdx 1] -
        Complex.I * β ![Pi.single ηIdx 1, Pi.single ξIdx 1, Pi.single xIdx 1] := by
  have hsb (i : Fin 4) : spacetimeBasis i = Pi.single i 1 := Pi.basisFun_apply ℝ (Fin 4) i
  have hsb0 : spacetimeBasis 0 = Pi.single ηIdx 1 := by rw [hsb, ηIdx_def]
  have hsb1 : spacetimeBasis 1 = Pi.single ξIdx 1 := by rw [hsb, ξIdx_def]
  have hsb2 : spacetimeBasis 2 = Pi.single xIdx 1 := by rw [hsb, xIdx_def]
  have hsb3 : spacetimeBasis 3 = Pi.single yIdx 1 := by rw [hsb, yIdx_def]
  have hsum (f : Equiv.Perm (Fin 4) → ℂ) :
      ∑ σ : Equiv.Perm (Fin 4), f σ =
        ∑ a : Fin 4, ∑ b : Fin 3, ∑ c : Fin 2, f (permFin4 a b c) := by
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
        Fin 4 × Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 4)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
        Fin 3 × Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 3)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
        Fin 2 × Equiv.Perm (Fin 1) ≃ Equiv.Perm (Fin 2)), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Fintype.sum_unique]; rfl
  have h0 (a : Fin 4) (b : Fin 3) (c : Fin 2) : permFin4 a b c 0 = a := by simp [permFin4]
  have h1 (a : Fin 4) (b : Fin 3) (c : Fin 2) : permFin4 a b c 1 = Equiv.swap 0 a b.succ := by
    simp [permFin4]
  have h2 (a : Fin 4) (b : Fin 3) (c : Fin 2) :
      permFin4 a b c 2 = Equiv.swap 0 a (Equiv.swap 0 b c.succ).succ := by
    rw [permFin4, show (2 : Fin 4) = Fin.succ 1 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_one, Equiv.Perm.decomposeFin_symm_apply_zero]
  have h3 (a : Fin 4) (b : Fin 3) (c : Fin 2) :
      permFin4 a b c 3 = Equiv.swap 0 a (Equiv.swap 0 b (Equiv.swap 0 c 1).succ).succ := by
    rw [permFin4, show (3 : Fin 4) = Fin.succ 2 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
      show (2 : Fin 3) = Fin.succ 1 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_one, Equiv.Perm.coe_one, id_eq, Fin.succ_zero_eq_one]
  have hsgn (a : Fin 4) (b : Fin 3) (c : Fin 2) :
      (Equiv.Perm.sign : Equiv.Perm (Fin (1 + 3)) →* ℤˣ) (permFin4 a b c) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [permFin4]
  have heval (σ : Equiv.Perm (Fin 4)) :
      complexMulCLM (dzForm (fun i ↦ spacetimeBasis (σ (Fin.castAdd 3 i))))
        (β (fun j ↦ spacetimeBasis (σ (Fin.natAdd 1 j)))) =
      dzForm ![spacetimeBasis (σ 0)] *
        β ![spacetimeBasis (σ 1), spacetimeBasis (σ 2), spacetimeBasis (σ 3)] := by
    rw [show (fun i : Fin 1 ↦ spacetimeBasis (σ (Fin.castAdd 3 i))) = ![spacetimeBasis (σ 0)] by
        ext i; fin_cases i; rfl,
      show (fun j : Fin 3 ↦ spacetimeBasis (σ (Fin.natAdd 1 j))) =
        ![spacetimeBasis (σ 1), spacetimeBasis (σ 2), spacetimeBasis (σ 3)] by
        ext j; fin_cases j <;> rfl]; rfl
  have hs01 (x y z : Spacetime) : β ![y, x, z] = -β ![x, y, z] := by
    simpa [show ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] by ext k; fin_cases k <;> rfl]
      using β.map_swap (v := ![x, y, z]) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have hs12 (x y z : Spacetime) : β ![x, z, y] = -β ![x, y, z] := by
    simpa [show ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] by ext k; fin_cases k <;> rfl]
      using β.map_swap (v := ![x, y, z]) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
  have hs02 (x y z : Spacetime) : β ![z, y, x] = -β ![x, y, z] := by
    simpa [show ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 2 = ![z, y, x] by ext k; fin_cases k <;> rfl]
      using β.map_swap (v := ![x, y, z]) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)
  have hp3 (u v w : Spacetime) :
      β ![u, w, v] = -β ![u, v, w] ∧ β ![v, u, w] = -β ![u, v, w] ∧ β ![v, w, u] = β ![u, v, w] ∧
      β ![w, u, v] = β ![u, v, w] ∧ β ![w, v, u] = -β ![u, v, w] :=
    ⟨hs12 u v w, hs01 u v w, by rw [hs12 v u w, hs01 u v w, neg_neg],
      by rw [hs01 u w v, hs12 u v w, neg_neg], hs02 u v w⟩
  obtain ⟨hx021, hx102, hx120, hx201, hx210⟩ :=
    hp3 (Pi.single ηIdx 1) (Pi.single ξIdx 1) (Pi.single xIdx 1)
  obtain ⟨hy021, hy102, hy120, hy201, hy210⟩ :=
    hp3 (Pi.single ηIdx 1) (Pi.single ξIdx 1) (Pi.single yIdx 1)
  have hdz0 : dzForm ![spacetimeBasis 0] = 0 := by
    simp [hsb0, dzForm_apply, ηIdx_def, xIdx_def, yIdx_def]
  have hdz1 : dzForm ![spacetimeBasis 1] = 0 := by
    simp [hsb1, dzForm_apply, ξIdx_def, xIdx_def, yIdx_def]
  have hdz2 : dzForm ![spacetimeBasis 2] = 1 := by simp [hsb2, dzForm_apply, xIdx_def, yIdx_def]
  have hdz3 : dzForm ![spacetimeBasis 3] = Complex.I := by
    simp [hsb3, dzForm_apply, xIdx_def, yIdx_def]
  rw [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply, hsum]
  simp_rw [heval, h0, h1, h2, h3, hsgn]
  simp only [Nat.factorial_succ, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, Equiv.swap_apply_def, Fin.succ_zero_eq_one,
    show Fin.succ (1 : Fin 2) = 2 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hdz0, hdz1, hdz2, hdz3]
  simp only [hsb0, hsb1, hsb2, hsb3, hx021, hx102, hx120, hx201, hx210, hy021, hy102, hy120,
    hy201, hy210]; norm_num; ring

/-- Component expansion of the bulk variation 4-form:
$$\frac{i}{2\pi} (dz \wedge \mathrm{Tr}(a \wedge F(A)))(e_\eta, e_\xi, e_x, e_y)
  = \frac{1}{\pi} \mathrm{Tr}\big(-a_\eta F_{\bar{z}\xi} + a_\xi F_{\bar{z}\eta}
    + a_{\bar{z}} F_{\eta\xi}\big).$$ -/
theorem bulkVariationForm_connOfComponents {N : ℕ}
    (a_eta a_xi a_zbar A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ)
    {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (hzb : DifferentiableAt ℝ A_zbar p) :
    (Complex.I / (2 * Real.pi)) *
        complexWedge dzForm
          (traceForm (matWedge (connOfComponents a_eta a_xi a_zbar p)
            (matCurvature (connOfComponents A_eta A_xi A_zbar) p)))
          spacetimeBasis =
      (1 / (Real.pi : ℂ)) *
        Matrix.trace (-a_eta p * curvatureZBarXi A_xi A_zbar p +
          a_xi p * curvatureZBarEta A_eta A_zbar p +
          a_zbar p * curvatureEtaXi A_eta A_xi p) := by
  let a := connOfComponents a_eta a_xi a_zbar p
  let F := matCurvature (connOfComponents A_eta A_xi A_zbar) p
  rw [complexWedge_dzForm_threeForm_spacetimeBasis]
  simp only [traceForm_apply, matWedge_one_two_apply]
  have ha_eta : a ![Pi.single ηIdx 1] = a_eta p := by
    simp [a, connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have ha_xi : a ![Pi.single ξIdx 1] = a_xi p := by
    simp [a, connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have ha_x : a ![Pi.single xIdx 1] = a_zbar p := by
    simp [a, connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have ha_y : a ![Pi.single yIdx 1] = (-Complex.I) • a_zbar p := by
    simp [a, connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF_swap (u v : Spacetime) : F ![u, v] = -F ![v, u] := by
    simpa [show (![v, u] ∘ Equiv.swap (0 : Fin 2) 1) = ![u, v] by ext k; fin_cases k <;> rfl] using
      F.map_swap (v := ![v, u]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hzb_xi : F ![Pi.single xIdx 1, Pi.single ξIdx 1] +
      Complex.I • F ![Pi.single yIdx 1, Pi.single ξIdx 1] =
      (2 : ℂ) • curvatureZBarXi A_xi A_zbar p := by
    dsimp [F]; rw [← matCurvature_connOfComponents_zbar_xi hη hξ hzb, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
  have hzb_eta : F ![Pi.single xIdx 1, Pi.single ηIdx 1] +
      Complex.I • F ![Pi.single yIdx 1, Pi.single ηIdx 1] =
      (2 : ℂ) • curvatureZBarEta A_eta A_zbar p := by
    dsimp [F]; rw [← matCurvature_connOfComponents_zbar_eta hη hξ hzb, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [ha_eta, ha_xi, ha_x, ha_y, hF_swap (Pi.single ξIdx 1) (Pi.single xIdx 1),
    hF_swap (Pi.single ξIdx 1) (Pi.single yIdx 1), hF_swap (Pi.single ηIdx 1) (Pi.single xIdx 1),
    hF_swap (Pi.single ηIdx 1) (Pi.single yIdx 1),
    show F ![Pi.single ηIdx 1, Pi.single ξIdx 1] = curvatureEtaXi A_eta A_xi p from
      matCurvature_connOfComponents_eta_xi hη hξ hzb,
    show F ![Pi.single yIdx 1, Pi.single ξIdx 1] = (-Complex.I) •
      ((2 : ℂ) • curvatureZBarXi A_xi A_zbar p - F ![Pi.single xIdx 1, Pi.single ξIdx 1]) by
      simpa [smul_smul] using congrArg ((-Complex.I) • ·) (eq_sub_of_add_eq' hzb_xi),
    show F ![Pi.single yIdx 1, Pi.single ηIdx 1] = (-Complex.I) •
      ((2 : ℂ) • curvatureZBarEta A_eta A_zbar p - F ![Pi.single xIdx 1, Pi.single ηIdx 1]) by
      simpa [smul_smul] using congrArg ((-Complex.I) • ·) (eq_sub_of_add_eq' hzb_eta)]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring

end ComponentExpansion

/-! ### 3. Bulk du Bois–Reymond Lemma and Bulk Equations of Motion -/

section BulkEOM

private lemma contDiff_connOfComponents {N : ℕ}
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hη : ContDiff ℝ 2 A_eta) (hξ : ContDiff ℝ 2 A_xi) (hzb : ContDiff ℝ 2 A_zbar) :
    MatFormContDiff 2 (connOfComponents A_eta A_xi A_zbar) := by
  let L0 := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Spacetime
    (Matrix (Fin N) (Fin N) ℂ) (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  exact ((contDiff_const.pairedWedge contDiff_const (L0.contDiff.comp hη)).add
    (contDiff_const.pairedWedge contDiff_const (L0.contDiff.comp hξ))).add
    (contDiff_const.pairedWedge contDiff_const (L0.contDiff.comp hzb))

private lemma hasCompactSupport_connOfComponents {N : ℕ}
    {a_eta a_xi a_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hη : HasCompactSupport a_eta) (hξ : HasCompactSupport a_xi)
    (hzb : HasCompactSupport a_zbar) :
    HasCompactSupport (connOfComponents a_eta a_xi a_zbar) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((hη.isCompact.union hξ.isCompact).union hzb.isCompact) fun p hp ↦ ?_
  by_contra h
  simp only [Set.mem_union, not_or] at h
  exact hp (by
    ext v i j
    simp [connOfComponents_apply, image_eq_zero_of_notMem_tsupport h.1.1,
      image_eq_zero_of_notMem_tsupport h.1.2, image_eq_zero_of_notMem_tsupport h.2])

/-- Matrix du Bois–Reymond lemma on `Spacetime`: if a continuous matrix field $M : X \to
\mathfrak{gl}_N(\mathbb{C})$ pairs to zero against every compactly supported $C^2$ test matrix
field $\chi$ via $\int_X \mathrm{Tr}(\chi M) = 0$, then $M \equiv 0$. -/
theorem spacetime_matrix_duBoisReymond {N : ℕ}
    {M : Spacetime → Matrix (Fin N) (Fin N) ℂ} (hM : Continuous M)
    (hint0 : ∀ χ : Spacetime → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∫ p : Spacetime, Matrix.trace (χ p * M p)) = 0) :
    ∀ p : Spacetime, M p = 0 := by
  intro p₀; ext i j; by_contra hij
  let c : ℂ := starRingEnd ℂ (M p₀ i j)
  have hc_pos : 0 < (c * M p₀ i j).re := by
    have heq : c * M p₀ i j = ((‖M p₀ i j‖ ^ 2 : ℝ) : ℂ) := by
      simpa [c] using Complex.conj_mul' (M p₀ i j)
    rw [heq, Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hij)
  have hcont_re : Continuous (fun p : Spacetime ↦ (c * M p i j).re) :=
    Complex.continuous_re.comp (continuous_const.mul ((matrixEntryRCLM i j).continuous.comp hM))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt
    ((c * M p₀ i j).re / 2) (half_pos hc_pos)
  let ρ : ContDiffBump p₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr_pos, rIn_lt_rOut := half_lt_self hr_pos }
  let χ : Spacetime → Matrix (Fin N) (Fin N) ℂ := fun p ↦ (ρ p : ℂ) • Matrix.single j i c
  have hχ_cd : ContDiff ℝ 2 χ :=
    (Complex.ofRealCLM.contDiff.comp (ρ.contDiff (n := 2))).smul contDiff_const
  have hχ_cs : HasCompactSupport χ :=
    ρ.hasCompactSupport.mono fun p hp h0 ↦ hp (by simp [χ, h0])
  have htrace_eq (p : Spacetime) : Matrix.trace (χ p * M p) = (ρ p : ℂ) * (c * M p i j) := by
    have hsingle : Matrix.trace (Matrix.single j i c * M p) = c * M p i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
      · exact fun k _ hkj ↦ Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkj]
      · simp
    simp only [χ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsingle]
  have hf_int : Integrable (fun p : Spacetime ↦ Matrix.trace (χ p * M p)) :=
    ((traceCLM N).continuous.comp ((matMulCLM N).continuous₂.comp
      (hχ_cd.continuous.prodMk hM))).integrable_of_hasCompactSupport
      (hχ_cs.mono fun p hp h0 ↦ hp (by
        change Matrix.trace (χ p * M p) = 0; simp [show χ p = 0 from h0]))
  let f_re : Spacetime → ℝ := fun p ↦ ρ p * (c * M p i j).re
  have hre_zero : (∫ p : Spacetime, f_re p) = 0 := by
    have h1 : (∫ p : Spacetime, (Matrix.trace (χ p * M p)).re) = 0 := by
      change (∫ p : Spacetime, RCLike.re (Matrix.trace (χ p * M p))) = 0
      rw [integral_re hf_int, hint0 χ hχ_cd hχ_cs]; rfl
    rw [← h1]; exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [f_re, htrace_eq p])
  have hpos_ball {p : Spacetime} (hp : p ∈ ball p₀ r) : 0 < (c * M p i j).re := by
    have hd := hr_ball hp; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hf_re_nonneg (p : Spacetime) : 0 ≤ f_re p := by
    by_cases hp : p ∈ ball p₀ r
    · exact mul_nonneg ρ.nonneg (hpos_ball hp).le
    · simp [f_re, Function.notMem_support.mp (by rw [ρ.support_eq]; exact hp)]
  have hf_re_int : Integrable f_re :=
    (ρ.continuous.mul hcont_re).integrable_of_hasCompactSupport
      (ρ.hasCompactSupport.mono fun p hp h0 ↦ hp (by simp [h0]))
  have hset_pos : 0 < ∫ p in ball p₀ (r / 2), f_re p := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ hf_re_nonneg) hf_re_int.integrableOn |>.mpr ?_
    refine (measure_ball_pos volume p₀ (half_pos hr_pos)).trans_le
      (measure_mono fun p hp ↦ ⟨?_, hp⟩)
    simp only [f_re, ρ.one_of_mem_closedBall (ball_subset_closedBall hp), one_mul,
      Function.mem_support, ne_eq]
    exact (hpos_ball (ball_subset_ball (half_le_self hr_pos.le) hp)).ne'
  linarith [hre_zero, hset_pos,
    setIntegral_le_integral (s := ball p₀ (r / 2)) hf_re_int (ae_of_all _ hf_re_nonneg)]

private lemma firstVariation_connOfComponents {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A_eta A_xi A_zbar a_eta a_xi a_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hη : ContDiff ℝ 2 A_eta) (hξ : ContDiff ℝ 2 A_xi) (hzb : ContDiff ℝ 2 A_zbar)
    (haη : ContDiff ℝ 2 a_eta) (haξ : ContDiff ℝ 2 a_xi) (hazb : ContDiff ℝ 2 a_zbar)
    (hcaη : HasCompactSupport a_eta) (hcaξ : HasCompactSupport a_xi)
    (hcazb : HasCompactSupport a_zbar)
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s).1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s).1))
    (hintA : Integrable (fun p ↦
      regChernSimons4Form (connOfComponents A_eta A_xi A_zbar) p spacetimeBasis))
    (hintU : ∀ m : Fin N₁, Integrable (fun s ↦
      defectFormU (a_pts m) (U₀ m) (connOfComponents A_eta A_xi A_zbar) (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂, Integrable (fun s ↦
      defectFormV (b_pts n) (V₀ n) (connOfComponents A_eta A_xi A_zbar) (ψ n) s worldsheetBasis)) :
    HasDerivAt
      (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀
        (fun p ↦ connOfComponents A_eta A_xi A_zbar p +
          ε • connOfComponents a_eta a_xi a_zbar p) φ ψ)
      ((1 / (Real.pi : ℂ)) *
          (∫ p : Spacetime,
            Matrix.trace (-a_eta p * curvatureZBarXi A_xi A_zbar p +
              a_xi p * curvatureZBarEta A_eta A_zbar p +
              a_zbar p * curvatureEtaXi A_eta A_xi p)) -
        (∑ m : Fin N₁, ∫ s : Worldsheet,
          Matrix.trace (a_eta (defectEmbed (a_pts m) s) * dressedU U₀ (fun k ↦ φ k s) m)) +
        (∑ n : Fin N₂, ∫ s : Worldsheet,
          Matrix.trace (a_xi (defectEmbed (b_pts n) s) * dressedV V₀ (fun k ↦ ψ k s) n)))
      0 := by
  have hderiv := firstVariation_coupledCSAction a_pts b_pts U₀ V₀
    (contDiff_connOfComponents hη hξ hzb) (contDiff_connOfComponents haη haξ hazb)
    (hasCompactSupport_connOfComponents hcaη hcaξ hcazb) hφ hψ hintA hintU hintV
  have heta (q : Spacetime) :
      connOfComponents a_eta a_xi a_zbar q ![Pi.single ηIdx 1] = a_eta q := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hxi (q : Spacetime) :
      connOfComponents a_eta a_xi a_zbar q ![Pi.single ξIdx 1] = a_xi q := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hbulk :
      (Complex.I / (2 * Real.pi)) * (∫ p : Spacetime, complexWedge dzForm (traceForm (matWedge
        (connOfComponents a_eta a_xi a_zbar p)
        (matCurvature (connOfComponents A_eta A_xi A_zbar) p))) spacetimeBasis) =
      (1 / (Real.pi : ℂ)) * ∫ p : Spacetime,
        Matrix.trace (-a_eta p * curvatureZBarXi A_xi A_zbar p +
          a_xi p * curvatureZBarEta A_eta A_zbar p +
          a_zbar p * curvatureEtaXi A_eta A_xi p) := by
    rw [← integral_const_mul]
    simp_rw [bulkVariationForm_connOfComponents a_eta a_xi a_zbar A_eta A_xi A_zbar
      ((hη.of_le one_le_two).differentiable one_ne_zero _)
      ((hξ.of_le one_le_two).differentiable one_ne_zero _)
      ((hzb.of_le one_le_two).differentiable one_ne_zero _), integral_const_mul]
  simpa only [heta, hxi, hbulk] using hderiv

/-- $A_{\bar{z}}$ equation of motion: stationarity of `coupledCSAction` under all compactly
supported $C^2$ variations $a_{\bar{z}}$ implies zero curvature
$F_{\eta\xi} = \partial_\eta A_\xi - \partial_\xi A_\eta + [A_\eta, A_\xi] = 0$ on `Spacetime`. -/
theorem curvatureEtaXi_eq_zero_of_stationarity {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hη : ContDiff ℝ 2 A_eta) (hξ : ContDiff ℝ 2 A_xi) (hzb : ContDiff ℝ 2 A_zbar)
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s).1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s).1))
    (hintA : Integrable (fun p ↦
      regChernSimons4Form (connOfComponents A_eta A_xi A_zbar) p spacetimeBasis))
    (hintU : ∀ m : Fin N₁, Integrable (fun s ↦
      defectFormU (a_pts m) (U₀ m) (connOfComponents A_eta A_xi A_zbar) (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂, Integrable (fun s ↦
      defectFormV (b_pts n) (V₀ n) (connOfComponents A_eta A_xi A_zbar) (ψ n) s worldsheetBasis))
    (hstat : ∀ a_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ 2 a_zbar → HasCompactSupport a_zbar →
        deriv (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀
          (fun p ↦ connOfComponents A_eta A_xi A_zbar p +
            ε • connOfComponents 0 0 a_zbar p) φ ψ) 0 = 0) :
    ∀ p : Spacetime, curvatureEtaXi A_eta A_xi p = 0 := by
  have hM_cont : Continuous (curvatureEtaXi A_eta A_xi) :=
    ((((hξ.of_le one_le_two).continuous_fderiv one_ne_zero).eval_const (Pi.single ηIdx 1)).sub
      (((hη.of_le one_le_two).continuous_fderiv one_ne_zero).eval_const (Pi.single ξIdx 1))).add
      (((matMulCLM N).continuous₂.comp (hη.continuous.prodMk hξ.continuous)).sub
        ((matMulCLM N).continuous₂.comp (hξ.continuous.prodMk hη.continuous)))
  refine spacetime_matrix_duBoisReymond hM_cont fun a_zbar ha_cd ha_cs ↦ ?_
  have h0cd : ContDiff ℝ 2 (0 : Spacetime → Matrix (Fin N) (Fin N) ℂ) := contDiff_const
  have heq_zero := (firstVariation_connOfComponents a_pts b_pts U₀ V₀ hη hξ hzb h0cd h0cd ha_cd
    HasCompactSupport.zero HasCompactSupport.zero ha_cs hφ hψ hintA hintU hintV).deriv.symm.trans
    (hstat a_zbar ha_cd ha_cs)
  simp only [Pi.zero_apply, neg_zero, Matrix.zero_mul, zero_add, Matrix.trace_zero, integral_zero,
    Finset.sum_const_zero, sub_zero, add_zero] at heq_zero
  exact (mul_eq_zero.mp heq_zero).resolve_left
    (by simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero])

/-- Weak $A_\eta$ equation of motion: stationarity wrt a compactly supported $C^2$ variation
$a_\eta$ gives
$$\int_X \mathrm{Tr}(a_\eta F_{\bar{z}\xi}) = -\pi \sum_{m=1}^{N_1} \int_\Sigma
  \mathrm{Tr}\big((a_\eta \circ \iota_{a_m})\,U_m\big).$$ -/
theorem weak_eom_zbar_xi_of_stationarity {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A_eta A_xi A_zbar a_eta : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hη : ContDiff ℝ 2 A_eta) (hξ : ContDiff ℝ 2 A_xi) (hzb : ContDiff ℝ 2 A_zbar)
    (ha_cd : ContDiff ℝ 2 a_eta) (ha_cs : HasCompactSupport a_eta)
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s).1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s).1))
    (hintA : Integrable (fun p ↦
      regChernSimons4Form (connOfComponents A_eta A_xi A_zbar) p spacetimeBasis))
    (hintU : ∀ m : Fin N₁, Integrable (fun s ↦
      defectFormU (a_pts m) (U₀ m) (connOfComponents A_eta A_xi A_zbar) (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂, Integrable (fun s ↦
      defectFormV (b_pts n) (V₀ n) (connOfComponents A_eta A_xi A_zbar) (ψ n) s worldsheetBasis))
    (hstat : deriv (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀
      (fun p ↦ connOfComponents A_eta A_xi A_zbar p +
        ε • connOfComponents a_eta 0 0 p) φ ψ) 0 = 0) :
    (∫ p : Spacetime, Matrix.trace (a_eta p * curvatureZBarXi A_xi A_zbar p)) =
      -(Real.pi : ℂ) * ∑ m : Fin N₁, ∫ s : Worldsheet,
        Matrix.trace (a_eta (defectEmbed (a_pts m) s) * dressedU U₀ (fun k ↦ φ k s) m) := by
  have h0cd : ContDiff ℝ 2 (0 : Spacetime → Matrix (Fin N) (Fin N) ℂ) := contDiff_const
  have heq_zero := (firstVariation_connOfComponents a_pts b_pts U₀ V₀ hη hξ hzb ha_cd h0cd h0cd
    ha_cs HasCompactSupport.zero HasCompactSupport.zero hφ hψ hintA hintU hintV).deriv.symm.trans
    hstat
  simp only [Pi.zero_apply, Matrix.zero_mul, add_zero, Matrix.trace_zero, integral_zero,
    Finset.sum_const_zero, Matrix.neg_mul, Matrix.trace_neg, integral_neg, mul_neg] at heq_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (-(Real.pi : ℂ) * ·) heq_zero
  simp only [mul_zero] at hmul; linear_combination (norm := (field_simp [hpi]; ring)) hmul

/-- Weak $A_\xi$ equation of motion: stationarity wrt a compactly supported $C^2$ variation
$a_\xi$ gives
$$\int_X \mathrm{Tr}(a_\xi F_{\bar{z}\eta}) = -\pi \sum_{n=1}^{N_2} \int_\Sigma
  \mathrm{Tr}\big((a_\xi \circ \iota_{b_n})\,V_n\big).$$ -/
theorem weak_eom_zbar_eta_of_stationarity {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A_eta A_xi A_zbar a_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hη : ContDiff ℝ 2 A_eta) (hξ : ContDiff ℝ 2 A_xi) (hzb : ContDiff ℝ 2 A_zbar)
    (ha_cd : ContDiff ℝ 2 a_xi) (ha_cs : HasCompactSupport a_xi)
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s).1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s).1))
    (hintA : Integrable (fun p ↦
      regChernSimons4Form (connOfComponents A_eta A_xi A_zbar) p spacetimeBasis))
    (hintU : ∀ m : Fin N₁, Integrable (fun s ↦
      defectFormU (a_pts m) (U₀ m) (connOfComponents A_eta A_xi A_zbar) (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂, Integrable (fun s ↦
      defectFormV (b_pts n) (V₀ n) (connOfComponents A_eta A_xi A_zbar) (ψ n) s worldsheetBasis))
    (hstat : deriv (fun ε : ℝ ↦ coupledCSAction a_pts b_pts U₀ V₀
      (fun p ↦ connOfComponents A_eta A_xi A_zbar p +
        ε • connOfComponents 0 a_xi 0 p) φ ψ) 0 = 0) :
    (∫ p : Spacetime, Matrix.trace (a_xi p * curvatureZBarEta A_eta A_zbar p)) =
      -(Real.pi : ℂ) * ∑ n : Fin N₂, ∫ s : Worldsheet,
        Matrix.trace (a_xi (defectEmbed (b_pts n) s) * dressedV V₀ (fun k ↦ ψ k s) n) := by
  have h0cd : ContDiff ℝ 2 (0 : Spacetime → Matrix (Fin N) (Fin N) ℂ) := contDiff_const
  have heq_zero := (firstVariation_connOfComponents a_pts b_pts U₀ V₀ hη hξ hzb h0cd ha_cd h0cd
    HasCompactSupport.zero ha_cs HasCompactSupport.zero hφ hψ hintA hintU hintV).deriv.symm.trans
    hstat
  simp only [Pi.zero_apply, neg_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.trace_zero,
    integral_zero, Finset.sum_const_zero, sub_zero] at heq_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg ((Real.pi : ℂ) * ·) heq_zero
  simp only [mul_zero] at hmul; linear_combination (norm := (field_simp [hpi]; ring)) hmul

end BulkEOM

/-! ### 4. Cauchy–Pompeiu Defect Delta Localization -/

section CauchyPompeiu

private def spacetimeEquivWorldsheetProdComplex : Spacetime ≃ᵐ Worldsheet × ℂ :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ)
      (finSumFinEquiv (m := 2) (n := 2))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ))).trans
    ((MeasurableEquiv.refl Worldsheet).prodCongr Complex.measurableEquivPi.symm)

private lemma spacetimeEquivWorldsheetProdComplex_apply (p : Spacetime) :
    spacetimeEquivWorldsheetProdComplex p = (![p ηIdx, p ξIdx], zOf p) := by
  ext1
  · ext i; fin_cases i <;> rfl
  · apply Complex.ext <;>
      (simp [spacetimeEquivWorldsheetProdComplex, xIdx_def, yIdx_def, MeasurableEquiv.prodCongr,
        MeasurableEquiv.trans_apply, Complex.measurableEquivPi_symm_apply,
        MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]; rfl)

private lemma spacetimeEquivWorldsheetProdComplex_symm_apply (s : Worldsheet) (z : ℂ) :
    spacetimeEquivWorldsheetProdComplex.symm (s, z) = defectEmbed z s := by
  apply spacetimeEquivWorldsheetProdComplex.injective
  rw [MeasurableEquiv.apply_symm_apply, spacetimeEquivWorldsheetProdComplex_apply]
  exact Prod.ext (by ext i; fin_cases i <;> rfl) (Complex.ext rfl rfl)

private lemma volume_preserving_spacetimeEquivWorldsheetProdComplex :
    MeasurePreserving spacetimeEquivWorldsheetProdComplex volume volume := by
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl Worldsheet).prodCongr Complex.measurableEquivPi.symm)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm
  exact (h3.comp (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ))).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ ℝ)
      (finSumFinEquiv (m := 2) (n := 2))).symm

private def jZ : ℂ →L[ℝ] Spacetime :=
  Complex.reCLM.smulRight (Pi.single xIdx 1) + Complex.imCLM.smulRight (Pi.single yIdx 1)

private lemma defectEmbed_eq_add_jZ (s : Worldsheet) (z : ℂ) :
    defectEmbed z s = ![s 0, s 1, 0, 0] + jZ z := by
  ext i; fin_cases i <;> simp [defectEmbed_def, jZ, xIdx_def, yIdx_def]

private lemma defectEmbed_mem_closedBall_coords {r : ℝ} {s : Worldsheet} {z : ℂ}
    (h : defectEmbed z s ∈ closedBall (0 : Spacetime) r) :
    s ∈ closedBall (0 : Worldsheet) r ∧ z ∈ closedBall (0 : ℂ) (2 * r) := by
  rw [mem_closedBall_zero_iff] at h ⊢
  have hc (i : Fin 4) : ‖defectEmbed z s i‖ ≤ r := (norm_le_pi_norm (defectEmbed z s) i).trans h
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]; intro i; fin_cases i
    · simpa [defectEmbed_def, ηIdx_def] using hc ηIdx
    · simpa [defectEmbed_def, ξIdx_def] using hc ξIdx
  · rw [mem_closedBall_zero_iff]
    linarith [Complex.norm_le_abs_re_add_abs_im z,
      show |z.re| ≤ r by simpa [defectEmbed_def, xIdx_def, Real.norm_eq_abs] using hc xIdx,
      show |z.im| ≤ r by simpa [defectEmbed_def, yIdx_def, Real.norm_eq_abs] using hc yIdx]

private lemma slice_contDiff {N : ℕ} {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (M : Matrix (Fin N) (Fin N) ℂ) (s : Worldsheet) :
    ContDiff ℝ 1 (fun z : ℂ ↦ Matrix.trace (test (defectEmbed z s) * M)) :=
  (matrixTraceRCLM.comp (matrixMulRightCLM M)).contDiff.comp (htest.comp <| by
    simpa [defectEmbed_eq_add_jZ] using
      (contDiff_const (c := (![s 0, s 1, 0, 0] : Spacetime))).add jZ.contDiff)

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_local t fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma partialZBar_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module ℂ F] {f : Spacetime → F} {p : Spacetime} (hp : p ∉ tsupport f) :
    partialZBar f p = 0 := by
  rw [partialZBar_def, (notMem_tsupport_iff_eventuallyEq.mp hp).fderiv_eq]; simp

private lemma slice_hasCompactSupport {N : ℕ} {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hcs : HasCompactSupport test) (M : Matrix (Fin N) (Fin N) ℂ) (s : Worldsheet) :
    HasCompactSupport (fun z : ℂ ↦ Matrix.trace (test (defectEmbed z s) * M)) := by
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Spacetime)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * r))
    fun z hz ↦ (defectEmbed_mem_closedBall_coords (s := s) (hr ?_)).2
  by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])

private lemma slice_conjWirtingerDeriv {N : ℕ} {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (M : Matrix (Fin N) (Fin N) ℂ) (s : Worldsheet) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ Matrix.trace (test (defectEmbed w s) * M)) z 1 =
      Matrix.trace (partialZBar test (defectEmbed z s) * M) := by
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := matrixTraceRCLM.comp (matrixMulRightCLM M)
  have hemb : HasFDerivAt (fun w : ℂ ↦ defectEmbed w s) jZ z := by
    rw [show (fun w : ℂ ↦ defectEmbed w s) = fun w ↦ (![s 0, s 1, 0, 0] : Spacetime) + jZ w from
      funext (defectEmbed_eq_add_jZ s)]
    simpa only [zero_add] using
      (hasFDerivAt_const (![s 0, s 1, 0, 0] : Spacetime) z).fun_add (jZ.hasFDerivAt (x := z))
  have hd := ((L.hasFDerivAt.comp (defectEmbed z s)
    (htest.differentiable one_ne_zero (defectEmbed z s)).hasFDerivAt).comp z hemb).fderiv
  have hj1 : jZ 1 = Pi.single xIdx 1 := by ext i; fin_cases i <;> simp [jZ, xIdx_def, yIdx_def]
  have hjI : jZ Complex.I = Pi.single yIdx 1 := by
    ext i; fin_cases i <;> simp [jZ, xIdx_def, yIdx_def]
  have hf (v : ℂ) : fderiv ℝ (fun w : ℂ ↦ Matrix.trace (test (defectEmbed w s) * M)) z v =
      Matrix.trace (fderiv ℝ test (defectEmbed z s) (jZ v) * M) := by
    change fderiv ℝ ((L ∘ test) ∘ fun w : ℂ ↦ defectEmbed w s) z v = _; rw [hd]; rfl
  simp only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one, hf 1, hf Complex.I, hj1, hjI,
    partialZBar_def, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
  congr

private lemma spacetime_partialZBar_fubini {N : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    {R : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ i j : Fin N, LocallyIntegrable (fun s ↦ R s i j) volume)
    {K : ℂ → ℂ} (hK : LocallyIntegrable K volume) :
    Integrable
      (fun p : Spacetime ↦ K (zOf p) * Matrix.trace (partialZBar test p * R ![p ηIdx, p ξIdx]))
      volume ∧
    (∫ p : Spacetime, K (zOf p) * Matrix.trace (partialZBar test p * R ![p ηIdx, p ξIdx])) =
      ∫ s : Worldsheet, ∫ z : ℂ,
        K z * Matrix.trace (partialZBar test (defectEmbed z s) * R s) := by
  obtain ⟨r₀, hr₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Spacetime)
  set r : ℝ := max r₀ 0
  have hr : tsupport test ⊆ closedBall (0 : Spacetime) r :=
    hr₀.trans (closedBall_subset_closedBall (le_max_left r₀ 0))
  have hcont_ij (i j : Fin N) : Continuous (fun p : Spacetime ↦ partialZBar test p i j) := by
    have hf := htest.continuous_fderiv one_ne_zero
    rw [show (fun p : Spacetime ↦ partialZBar test p i j) = fun p ↦
        (2 : ℂ)⁻¹ * (matrixEntryRCLM i j (fderiv ℝ test p (Pi.single xIdx 1)) +
          Complex.I * matrixEntryRCLM i j (fderiv ℝ test p (Pi.single yIdx 1))) by
      ext p; simp only [partialZBar_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        matrixEntryRCLM_apply]; congr]
    exact continuous_const.mul
      (((matrixEntryRCLM i j).continuous.comp (hf.clm_apply continuous_const)).add
        (continuous_const.mul
          ((matrixEntryRCLM i j).continuous.comp (hf.clm_apply continuous_const))))
  have hcont_emb : Continuous (fun q : Worldsheet × ℂ ↦ defectEmbed q.2 q.1) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
      · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
      · exact Complex.continuous_re.comp continuous_snd
      · exact Complex.continuous_im.comp continuous_snd
  let g₂ : ℂ → ℝ := (closedBall (0 : ℂ) (2 * r)).indicator (fun z ↦ ‖K z‖)
  have hg₂ : Integrable g₂ volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (hK.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) (2 * r))).norm
  have hentry (i j : Fin N) : Integrable
      (fun q : Worldsheet × ℂ ↦ K q.2 * (partialZBar test (defectEmbed q.2 q.1) i j * R q.1 j i))
      (volume.prod volume) := by
    obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Spacetime) r).exists_bound_of_continuousOn
      (hcont_ij i j).continuousOn
    set C : ℝ := max C₀ 0
    let g₁ : Worldsheet → ℝ := (closedBall (0 : Worldsheet) r).indicator (fun s ↦ ‖R s j i‖)
    have hg₁ : Integrable g₁ volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        ((hR j i).integrableOn_isCompact (isCompact_closedBall (0 : Worldsheet) r)).norm
    refine ((hg₁.mul_prod hg₂).const_mul C).mono'
      (hK.aestronglyMeasurable.comp_snd.mul
        ((((hcont_ij i j).comp hcont_emb).aestronglyMeasurable).mul
          (hR j i).aestronglyMeasurable.comp_fst))
      (ae_of_all _ fun q ↦ ?_)
    by_cases hmem : defectEmbed q.2 q.1 ∈ closedBall (0 : Spacetime) r
    · obtain ⟨hs, hz⟩ := defectEmbed_mem_closedBall_coords hmem
      have hzb_le : ‖partialZBar test (defectEmbed q.2 q.1) i j‖ ≤ C :=
        (hC₀ (defectEmbed q.2 q.1) hmem).trans (le_max_left C₀ 0)
      rw [norm_mul, norm_mul]
      calc ‖K q.2‖ * (‖partialZBar test (defectEmbed q.2 q.1) i j‖ * ‖R q.1 j i‖)
          ≤ ‖K q.2‖ * (C * ‖R q.1 j i‖) := by gcongr
        _ = C * (g₁ q.1 * g₂ q.2) := by
            simp only [g₁, g₂, indicator_of_mem hs, indicator_of_mem hz]; ring
    · rw [partialZBar_eq_zero_of_notMem_tsupport (fun ht ↦ hmem (hr ht))]
      simp only [Matrix.zero_apply, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (le_max_right C₀ 0)
        (mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
          (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
  let F : Worldsheet × ℂ → ℂ := fun q ↦
    K q.2 * Matrix.trace (partialZBar test (defectEmbed q.2 q.1) * R q.1)
  have hF_int : Integrable F (volume.prod volume) := by
    rw [show F = fun q : Worldsheet × ℂ ↦ ∑ i : Fin N, ∑ j : Fin N,
        K q.2 * (partialZBar test (defectEmbed q.2 q.1) i j * R q.1 j i) by
      ext q; simp [F, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]]
    exact integrable_finset_sum_local Finset.univ fun i _ ↦
      integrable_finset_sum_local Finset.univ fun j _ ↦ hentry i j
  have hcomp_eq : (fun p : Spacetime ↦
      K (zOf p) * Matrix.trace (partialZBar test p * R ![p ηIdx, p ξIdx])) =
      F ∘ spacetimeEquivWorldsheetProdComplex := by
    ext p
    have hdef : defectEmbed (zOf p) ![p ηIdx, p ξIdx] = p := by
      rw [← spacetimeEquivWorldsheetProdComplex_symm_apply,
        ← spacetimeEquivWorldsheetProdComplex_apply]
      exact MeasurableEquiv.symm_apply_apply _ p
    simp only [Function.comp_apply, spacetimeEquivWorldsheetProdComplex_apply, F, hdef]
  have hmp := volume_preserving_spacetimeEquivWorldsheetProdComplex
  have hF_int' : Integrable F volume := by rwa [Measure.volume_eq_prod]
  refine ⟨?_, ?_⟩
  · rw [hcomp_eq]
    exact (hmp.integrable_comp_emb
      spacetimeEquivWorldsheetProdComplex.measurableEmbedding).mpr hF_int'
  · rw [hcomp_eq]
    change ∫ p : Spacetime, F (spacetimeEquivWorldsheetProdComplex p) = _
    rw [hmp.integral_comp', Measure.volume_eq_prod, integral_prod F hF_int]

private lemma single_pole_cauchyPompeiu {N : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    (c : ℂ) {R : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ i j : Fin N, LocallyIntegrable (fun s ↦ R s i j) volume) :
    Integrable
      (fun p : Spacetime ↦
        Matrix.trace ((-partialZBar test p) * (-((zOf p - c)⁻¹ • R ![p ηIdx, p ξIdx]))))
      volume ∧
    (∫ p : Spacetime,
      Matrix.trace ((-partialZBar test p) * (-((zOf p - c)⁻¹ • R ![p ηIdx, p ξIdx])))) =
      -(Real.pi : ℂ) * ∫ s : Worldsheet, Matrix.trace (test (defectEmbed c s) * R s) := by
  have hpt : (fun p : Spacetime ↦
      Matrix.trace ((-partialZBar test p) * (-((zOf p - c)⁻¹ • R ![p ηIdx, p ξIdx])))) =
      fun p : Spacetime ↦
        (-(c - zOf p)⁻¹) * Matrix.trace (partialZBar test p * R ![p ηIdx, p ξIdx]) := by
    ext p
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show (zOf p - c)⁻¹ = -(c - zOf p)⁻¹ by rw [← inv_neg, neg_sub]]
  have hfub := spacetime_partialZBar_fubini htest hcs hR
    (K := fun z : ℂ ↦ -(c - z)⁻¹) (Complex.locallyIntegrable_sub_inv c).neg
  rw [hpt]; refine ⟨hfub.1, hfub.2.trans ?_⟩
  have hinner (s : Worldsheet) :
      (∫ z : ℂ, (-(c - z)⁻¹) * Matrix.trace (partialZBar test (defectEmbed z s) * R s)) =
        -(Real.pi : ℂ) * Matrix.trace (test (defectEmbed c s) * R s) := by
    let u : ℂ → ℂ := fun z ↦ Matrix.trace (test (defectEmbed z s) * R s)
    have hcp := (slice_hasCompactSupport hcs (R s) s).cauchyTransform_conjWirtingerDeriv
      (slice_contDiff htest (R s) s) c
    rw [TauCeti.cauchyTransform_apply, smul_eq_mul] at hcp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (∫ z : ℂ, (c - z)⁻¹ * TauCeti.conjWirtingerDeriv u z 1) = (Real.pi : ℂ) * u c := by
      simpa [← mul_assoc, mul_inv_cancel₀ hpi, smul_eq_mul] using congrArg ((Real.pi : ℂ) * ·) hcp
    rw [show (fun z : ℂ ↦ (-(c - z)⁻¹) * Matrix.trace (partialZBar test (defectEmbed z s) * R s)) =
        fun z : ℂ ↦ -((c - z)⁻¹ * TauCeti.conjWirtingerDeriv u z 1) by
      ext z; simp only [u, slice_conjWirtingerDeriv htest (R s) s z, neg_mul],
      integral_neg, hI, neg_mul]
  simp_rw [hinner]; rw [integral_const_mul]

private lemma background_partialZBar_pairing_eq_zero {N : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    {U₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : ∀ i j : Fin N, LocallyIntegrable (fun s ↦ U₀_bg s i j) volume) :
    Integrable
      (fun p : Spacetime ↦
        Matrix.trace ((-partialZBar test p) * (-U₀_bg ![p ηIdx, p ξIdx]))) volume ∧
    (∫ p : Spacetime,
      Matrix.trace ((-partialZBar test p) * (-U₀_bg ![p ηIdx, p ξIdx]))) = 0 := by
  have hpt : (fun p : Spacetime ↦
      Matrix.trace ((-partialZBar test p) * (-U₀_bg ![p ηIdx, p ξIdx]))) =
      fun p : Spacetime ↦
        (1 : ℂ) * Matrix.trace (partialZBar test p * U₀_bg ![p ηIdx, p ξIdx]) := by ext p; simp
  have hfub := spacetime_partialZBar_fubini htest hcs hU₀ (locallyIntegrable_const 1)
  rw [hpt]; refine ⟨hfub.1, hfub.2.trans ?_⟩
  have hinner (s : Worldsheet) :
      (∫ z : ℂ, (1 : ℂ) * Matrix.trace (partialZBar test (defectEmbed z s) * U₀_bg s)) = 0 := by
    let u : ℂ → ℂ := fun z ↦ Matrix.trace (test (defectEmbed z s) * U₀_bg s)
    have hu_cd := slice_contDiff htest (U₀_bg s) s
    have hu_cs := slice_hasCompactSupport hcs (U₀_bg s) s
    have hF_eq :
        (fun z : ℂ ↦ (1 : ℂ) * Matrix.trace (partialZBar test (defectEmbed z s) * U₀_bg s)) =
        fun z : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I) := by
      ext z
      have hcw := slice_conjWirtingerDeriv htest (U₀_bg s) s z
      rw [TauCeti.conjWirtingerDeriv_apply] at hcw; simpa [u, smul_eq_mul] using hcw.symm
    rw [hF_eq, integral_const_mul,
      integral_add (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hu_cd hu_cs 1)
        ((TauCeti.integrable_fderiv_apply_of_hasCompactSupport hu_cd hu_cs Complex.I).const_mul _),
      integral_const_mul,
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_cd hu_cs 1,
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_cd hu_cs Complex.I]; ring
  simp_rw [hinner, integral_zero]

/-- Cauchy–Pompeiu defect delta localization: for any compactly supported $C^1$ matrix test field
`test`, defect points $c_1, \dots, c_K \in \mathbb{C}$, and entrywise locally integrable worldsheet
residues $R_k$, pairing $-\partial_{\bar{z}} \mathrm{test}$ with $-\sum_{k=1}^K (z - c_k)^{-1} R_k$
localizes onto the defects via the Cauchy–Pompeiu formula:
$$\int_X \mathrm{Tr}\Big((-\partial_{\bar{z}}\,\mathrm{test})
  \Big(-\sum_{k=1}^K \frac{R_k}{z - c_k}\Big)\Big)
  = -\pi \sum_{k=1}^K \int_\Sigma \mathrm{Tr}\big((\mathrm{test} \circ \iota_{c_k})\,R_k\big).$$ -/
theorem cauchyPompeiu_defect_delta_pairing {N K : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    (c : Fin K → ℂ)
    {R : Fin K → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ k : Fin K, ∀ i j : Fin N, LocallyIntegrable (fun s ↦ R k s i j) volume) :
    (∫ p : Spacetime,
      Matrix.trace ((-partialZBar test p) *
        (-∑ k : Fin K, (zOf p - c k)⁻¹ • R k ![p ηIdx, p ξIdx]))) =
      -(Real.pi : ℂ) * ∑ k : Fin K,
        ∫ s : Worldsheet, Matrix.trace (test (defectEmbed (c k) s) * R k s) := by
  have hsingle (k : Fin K) := single_pole_cauchyPompeiu htest hcs (c k) (hR k)
  rw [show (fun p : Spacetime ↦ Matrix.trace ((-partialZBar test p) *
        (-∑ k : Fin K, (zOf p - c k)⁻¹ • R k ![p ηIdx, p ξIdx]))) =
      fun p : Spacetime ↦ ∑ k : Fin K,
        Matrix.trace ((-partialZBar test p) * (-((zOf p - c k)⁻¹ • R k ![p ηIdx, p ξIdx]))) by
      ext p; simp [Matrix.mul_sum],
    integral_finset_sum_local Finset.univ (fun k _ ↦ (hsingle k).1)]
  simp_rw [(hsingle _).2, Finset.mul_sum]

/-- The rational Lax component $\mathcal{L}_\xi(z) = -U_0 - \sum_{m=1}^{N_1} (z - a_m)^{-1} U_m$
(`laxXi`) solves the distributional $A_\eta$ equation of motion with $A_{\bar{z}} = 0$ in
integrated-by-parts form against any compactly supported $C^1$ test field `test`, for any entrywise
locally integrable worldsheet background $U_0$. -/
theorem laxXi_satisfies_distributional_eom_zbar_xi {N N₁ : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    (a_pts : Fin N₁ → ℂ)
    {U₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : ∀ i j : Fin N, LocallyIntegrable (fun s ↦ U₀_bg s i j) volume)
    {U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ m : Fin N₁, ∀ i j : Fin N, LocallyIntegrable (fun s ↦ U m s i j) volume) :
    (∫ p : Spacetime,
      Matrix.trace ((-partialZBar test p) *
        laxXi (U₀_bg ![p ηIdx, p ξIdx]) a_pts (fun m ↦ U m ![p ηIdx, p ξIdx]) (zOf p))) =
      -(Real.pi : ℂ) * ∑ m : Fin N₁,
        ∫ s : Worldsheet, Matrix.trace (test (defectEmbed (a_pts m) s) * U m s) := by
  have hbg := background_partialZBar_pairing_eq_zero htest hcs hU₀
  have hpoles_int : Integrable (fun p : Spacetime ↦
      Matrix.trace ((-partialZBar test p) *
        (-∑ m : Fin N₁, (zOf p - a_pts m)⁻¹ • U m ![p ηIdx, p ξIdx]))) volume := by
    rw [show (fun p : Spacetime ↦ Matrix.trace ((-partialZBar test p) *
        (-∑ m : Fin N₁, (zOf p - a_pts m)⁻¹ • U m ![p ηIdx, p ξIdx]))) =
      fun p : Spacetime ↦ ∑ m : Fin N₁,
        Matrix.trace ((-partialZBar test p) * (-((zOf p - a_pts m)⁻¹ • U m ![p ηIdx, p ξIdx]))) by
      ext p; simp [Matrix.mul_sum]]
    exact integrable_finset_sum_local Finset.univ
      fun m _ ↦ (single_pole_cauchyPompeiu htest hcs (a_pts m) (hU m)).1
  rw [show (fun p : Spacetime ↦ Matrix.trace ((-partialZBar test p) *
        laxXi (U₀_bg ![p ηIdx, p ξIdx]) a_pts (fun m ↦ U m ![p ηIdx, p ξIdx]) (zOf p))) =
      fun p : Spacetime ↦
        Matrix.trace ((-partialZBar test p) * (-U₀_bg ![p ηIdx, p ξIdx])) +
        Matrix.trace ((-partialZBar test p) *
          (-∑ m : Fin N₁, (zOf p - a_pts m)⁻¹ • U m ![p ηIdx, p ξIdx])) by
      ext p; rw [laxXi_def, sub_eq_add_neg, Matrix.mul_add, Matrix.trace_add],
    integral_add hbg.1 hpoles_int, hbg.2, zero_add]
  exact cauchyPompeiu_defect_delta_pairing htest hcs a_pts hU

/-- The rational Lax component $\mathcal{L}_\eta(z) = -V_0 - \sum_{n=1}^{N_2} (z - b_n)^{-1} V_n$
(`laxEta`) solves the distributional $A_\xi$ equation of motion with $A_{\bar{z}} = 0$ in
integrated-by-parts form against any compactly supported $C^1$ test field `test`, for any entrywise
locally integrable worldsheet background $V_0$. -/
theorem laxEta_satisfies_distributional_eom_zbar_eta {N N₂ : ℕ}
    {test : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (htest : ContDiff ℝ 1 test) (hcs : HasCompactSupport test)
    (b_pts : Fin N₂ → ℂ)
    {V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hV₀ : ∀ i j : Fin N, LocallyIntegrable (fun s ↦ V₀_bg s i j) volume)
    {V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hV : ∀ n : Fin N₂, ∀ i j : Fin N, LocallyIntegrable (fun s ↦ V n s i j) volume) :
    (∫ p : Spacetime,
      Matrix.trace ((-partialZBar test p) *
        laxEta (V₀_bg ![p ηIdx, p ξIdx]) b_pts (fun n ↦ V n ![p ηIdx, p ξIdx]) (zOf p))) =
      -(Real.pi : ℂ) * ∑ n : Fin N₂,
        ∫ s : Worldsheet, Matrix.trace (test (defectEmbed (b_pts n) s) * V n s) := by
  simpa [laxEta_def, laxXi_def] using
    laxXi_satisfies_distributional_eom_zbar_xi htest hcs b_pts hV₀ hV

end CauchyPompeiu

/-! ### 5. Residual Gauge-Fixing of $A_{\bar{z}} = 0$ and Constant Backgrounds $U_0, V_0$ -/

section ResidualGauge

private lemma spacetime_oneForm_ext {N : ℕ}
    {α β : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i : Fin 4, α ![Pi.single i 1] = β ![Pi.single i 1]) : α = β := by
  ext v i j
  have hv : v = ![v 0] := by ext k; fin_cases k; rfl
  have hdec : v 0 = (v 0 0) • (Pi.single 0 1 : Spacetime) + ((v 0 1) • (Pi.single 1 1 : Spacetime) +
      ((v 0 2) • (Pi.single 2 1 : Spacetime) + (v 0 3) • (Pi.single 3 1 : Spacetime))) := by
    ext k; fin_cases k <;> simp
  have hupd (w : Spacetime) : ![w] = Function.update ![v 0] 0 w := by ext k; fin_cases k; rfl
  have hadd (ω : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (x y : Spacetime) :
      ω ![x + y] = ω ![x] + ω ![y] := by rw [hupd (x + y), ω.map_update_add, ← hupd x, ← hupd y]
  have hsmul (ω : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (x : Spacetime) :
      ω ![c • x] = c • ω ![x] := by rw [hupd (c • x), ω.map_update_smul, ← hupd x]
  have hev (ω : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
      ω ![v 0] = (v 0 0) • ω ![Pi.single 0 1] + ((v 0 1) • ω ![Pi.single 1 1] +
        ((v 0 2) • ω ![Pi.single 2 1] + (v 0 3) • ω ![Pi.single 3 1])) := by
    conv_lhs => rw [hdec]; simp only [hadd, hsmul]
  rw [hv, hev α, hev β, h 0, h 1, h 2, h 3]

private def worldsheetProjCLM : Spacetime →L[ℝ] Worldsheet :=
  ContinuousLinearMap.pi fun k : Fin 2 ↦
    if k = 0 then ContinuousLinearMap.proj (R := ℝ) ηIdx
    else ContinuousLinearMap.proj (R := ℝ) ξIdx

private lemma worldsheetProjCLM_apply (p : Spacetime) :
    worldsheetProjCLM p = ![p ηIdx, p ξIdx] := by ext k; fin_cases k <;> simp [worldsheetProjCLM]

private lemma hasFDerivAt_comp_worldsheetProj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Worldsheet → F} {p : Spacetime} (hf : DifferentiableAt ℝ f ![p ηIdx, p ξIdx]) :
    HasFDerivAt (fun q : Spacetime ↦ f ![q ηIdx, q ξIdx])
      ((fderiv ℝ f ![p ηIdx, p ξIdx]).comp worldsheetProjCLM) p := by
  rw [show (fun q : Spacetime ↦ f ![q ηIdx, q ξIdx]) = f ∘ worldsheetProjCLM by
    ext q; simp [worldsheetProjCLM_apply]]
  exact (by simpa [worldsheetProjCLM_apply] using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f ![p ηIdx, p ξIdx]) (worldsheetProjCLM p)).comp p
    worldsheetProjCLM.hasFDerivAt

/-- Gauge preservation of $A_{\bar{z}} = 0$: if $A = A_\eta d\eta + A_\xi d\xi$ has vanishing
$d\bar{z}$-component and $\partial_{\bar{z}} g(p) = 0$, then the $d\bar{z}$-component of the
gauge-transformed connection ${}^g A = -dg\,g^{-1} + g A g^{-1}$ vanishes at $p$. -/
theorem gaugeTransformConn_zbar_eq_zero {N : ℕ}
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hgzb : partialZBar (fun q ↦ (g q).1) p = 0) :
    (2 : ℂ)⁻¹ •
      (gaugeTransformConn g (connOfComponents A_eta A_xi 0) p ![Pi.single xIdx 1] +
        Complex.I •
          gaugeTransformConn g (connOfComponents A_eta A_xi 0) p ![Pi.single yIdx 1]) = 0 := by
  have hx : connOfComponents A_eta A_xi 0 p ![Pi.single xIdx 1] = 0 := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def]
  have hy : connOfComponents A_eta A_xi 0 p ![Pi.single yIdx 1] = 0 := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, yIdx_def]
  rw [gaugeTransformConn_apply, gaugeTransformConn_apply, hx, hy, adjointOrbit_zero, add_zero,
    add_zero, Matrix.cons_val_zero, Matrix.cons_val_zero]
  have hlhs : (2 : ℂ)⁻¹ • (-(fderiv ℝ (fun q ↦ (g q).1) p (Pi.single xIdx 1) * (g p)⁻¹.1) +
        Complex.I • -(fderiv ℝ (fun q ↦ (g q).1) p (Pi.single yIdx 1) * (g p)⁻¹.1)) =
      -(partialZBar (fun q ↦ (g q).1) p * (g p)⁻¹.1) := by
    rw [partialZBar_def]
    simp only [Matrix.add_mul, smul_add, smul_neg, neg_add_rev, Matrix.smul_mul]
    rw [add_comm]; congr 1
  rw [hlhs, hgzb, Matrix.zero_mul, neg_zero]

/-- Any worldsheet-dependent gauge transformation $g(\eta, \xi, z) = h(\eta, \xi)$ satisfies
$\partial_{\bar{z}} g = 0$ and therefore preserves the $A_{\bar{z}} = 0$ gauge. -/
theorem gaugeTransformConn_zbar_eq_zero_of_worldsheet {N : ℕ}
    {h : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hh : DifferentiableAt ℝ (fun s ↦ (h s).1) ![p ηIdx, p ξIdx]) :
    (2 : ℂ)⁻¹ •
      (gaugeTransformConn (fun q ↦ h ![q ηIdx, q ξIdx])
        (connOfComponents A_eta A_xi 0) p ![Pi.single xIdx 1] +
      Complex.I • gaugeTransformConn (fun q ↦ h ![q ηIdx, q ξIdx])
        (connOfComponents A_eta A_xi 0) p ![Pi.single yIdx 1]) = 0 := by
  have hd := hasFDerivAt_comp_worldsheetProj (f := fun s ↦ (h s).1) hh
  have hx : worldsheetProjCLM (Pi.single xIdx 1) = 0 := by
    ext k; fin_cases k <;> simp [worldsheetProjCLM, ηIdx_def, ξIdx_def, xIdx_def]
  have hy : worldsheetProjCLM (Pi.single yIdx 1) = 0 := by
    ext k; fin_cases k <;> simp [worldsheetProjCLM, ηIdx_def, ξIdx_def, yIdx_def]
  exact gaugeTransformConn_zbar_eq_zero (by rw [partialZBar_def, hd.fderiv]; simp [hx, hy])

/-- Elimination of constant Lax backgrounds $U_0, V_0$: when $U_0 = \partial_\xi h\,h^{-1}$ and
$V_0 = \partial_\eta h\,h^{-1}$ for a differentiable worldsheet gauge parameter
$h : \Sigma \to GL_N(\mathbb{C})$, applying the residual gauge transformation $g = h^{-1}$ to the
Lax connection $\mathcal{L} = \mathcal{L}_\eta d\eta + \mathcal{L}_\xi d\xi$ cancels $U_0, V_0$ and
conjugates the defect residues to $h^{-1} U_m h$ and $h^{-1} V_n h$. -/
theorem gaugeTransform_lax_constant_terms_eq_zero {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    {h : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {U₀ V₀ : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    {p : Spacetime}
    (hh : DifferentiableAt ℝ (fun s ↦ (h s).1) ![p ηIdx, p ξIdx])
    (hU₀ : U₀ ![p ηIdx, p ξIdx] =
      partialXi (fun s ↦ (h s).1) ![p ηIdx, p ξIdx] * (h ![p ηIdx, p ξIdx])⁻¹.1)
    (hV₀ : V₀ ![p ηIdx, p ξIdx] =
      partialEta (fun s ↦ (h s).1) ![p ηIdx, p ξIdx] * (h ![p ηIdx, p ξIdx])⁻¹.1) :
    gaugeTransformConn (fun q ↦ (h ![q ηIdx, q ξIdx])⁻¹)
      (connOfComponents
        (fun q ↦ laxEta (V₀ ![q ηIdx, q ξIdx]) b_pts (fun n ↦ V n ![q ηIdx, q ξIdx]) (zOf q))
        (fun q ↦ laxXi (U₀ ![q ηIdx, q ξIdx]) a_pts (fun m ↦ U m ![q ηIdx, q ξIdx]) (zOf q))
        0) p =
      connOfComponents
        (fun q ↦ laxEta 0 b_pts
          (fun n ↦ adjointOrbit (h ![q ηIdx, q ξIdx])⁻¹ (V n ![q ηIdx, q ξIdx])) (zOf q))
        (fun q ↦ laxXi 0 a_pts
          (fun m ↦ adjointOrbit (h ![q ηIdx, q ξIdx])⁻¹ (U m ![q ηIdx, q ξIdx])) (zOf q))
        0 p := by
  set s : Worldsheet := ![p ηIdx, p ξIdx]
  have hd_inv : HasFDerivAt (fun q : Spacetime ↦ ((h ![q ηIdx, q ξIdx])⁻¹).1)
      ((fderiv ℝ (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) (h s).1).comp
        ((fderiv ℝ (fun t ↦ (h t).1) s).comp worldsheetProjCLM)) p := by
    rw [show (fun q : Spacetime ↦ ((h ![q ηIdx, q ξIdx])⁻¹).1) =
        (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘
          (fun q : Spacetime ↦ (h ![q ηIdx, q ξIdx]).1) by
      ext q i j
      exact (congrFun (congrFun (Ring.inverse_unit (h ![q ηIdx, q ξIdx] :
        (Matrix (Fin N) (Fin N) ℂ)ˣ)) i) j).symm]
    exact (differentiableAt_matrix_ringInverse (h s)).hasFDerivAt.comp p
      (hasFDerivAt_comp_worldsheetProj (f := fun t ↦ (h t).1) hh)
  have hdg (v : Spacetime) :
      -(fderiv ℝ (fun q : Spacetime ↦ ((h ![q ηIdx, q ξIdx])⁻¹).1) p v * (((h s)⁻¹)⁻¹).1) =
        (h s)⁻¹.1 * fderiv ℝ (fun t ↦ (h t).1) s (worldsheetProjCLM v) := by
    rw [hd_inv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderiv_matrix_ringInverse_apply, inv_inv,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hcc_η (B₁ B₂ : Spacetime → Matrix (Fin N) (Fin N) ℂ) :
      connOfComponents B₁ B₂ 0 p ![Pi.single ηIdx 1] = B₁ p := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hcc_ξ (B₁ B₂ : Spacetime → Matrix (Fin N) (Fin N) ℂ) :
      connOfComponents B₁ B₂ 0 p ![Pi.single ξIdx 1] = B₂ p := by
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  refine spacetime_oneForm_ext fun i ↦ ?_
  rw [gaugeTransformConn_apply, Matrix.cons_val_zero]
  fin_cases i <;> dsimp only
  · have hproj : worldsheetProjCLM (Pi.single ηIdx 1) = worldsheetEta := by
      ext k; fin_cases k <;> simp [worldsheetProjCLM, worldsheetEta_def, ηIdx_def, ξIdx_def]
    rw [show (Pi.single ⟨0, by decide⟩ (1 : ℝ) : Spacetime) = Pi.single ηIdx 1 from rfl,
      hdg (Pi.single ηIdx 1), hproj, hcc_η, hcc_η,
      show (fderiv ℝ (fun t ↦ (h t).1) s) worldsheetEta = partialEta (fun t ↦ (h t).1) s by
        rw [partialEta_def]; congr,
      adjointOrbit_laxEta, hV₀, adjointOrbit_def, inv_inv]
    dsimp only [s]; simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, laxEta_def]; abel
  · have hproj : worldsheetProjCLM (Pi.single ξIdx 1) = worldsheetXi := by
      ext k; fin_cases k <;> simp [worldsheetProjCLM, worldsheetXi_def, ηIdx_def, ξIdx_def]
    rw [show (Pi.single ⟨1, by decide⟩ (1 : ℝ) : Spacetime) = Pi.single ξIdx 1 from rfl,
      hdg (Pi.single ξIdx 1), hproj, hcc_ξ, hcc_ξ,
      show (fderiv ℝ (fun t ↦ (h t).1) s) worldsheetXi = partialXi (fun t ↦ (h t).1) s by
        rw [partialXi_def]; congr,
      adjointOrbit_laxXi, hU₀, adjointOrbit_def, inv_inv]
    dsimp only [s]; simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, laxXi_def]; abel
  · have hproj : worldsheetProjCLM (Pi.single xIdx 1) = 0 := by
      ext k; fin_cases k <;> simp [worldsheetProjCLM, ηIdx_def, ξIdx_def, xIdx_def]
    rw [show (Pi.single ⟨2, by decide⟩ (1 : ℝ) : Spacetime) = Pi.single xIdx 1 from rfl,
      hdg (Pi.single xIdx 1), hproj, map_zero, Matrix.mul_zero, zero_add]
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, xIdx_def, adjointOrbit_zero]
  · have hproj : worldsheetProjCLM (Pi.single yIdx 1) = 0 := by
      ext k; fin_cases k <;> simp [worldsheetProjCLM, ηIdx_def, ξIdx_def, yIdx_def]
    rw [show (Pi.single ⟨3, by decide⟩ (1 : ℝ) : Spacetime) = Pi.single yIdx 1 from rfl,
      hdg (Pi.single yIdx 1), hproj, map_zero, Matrix.mul_zero, zero_add]
    simp [connOfComponents_apply, ηIdx_def, ξIdx_def, yIdx_def, adjointOrbit_zero]

end ResidualGauge

end Papers.arxiv_2012_04431

end
