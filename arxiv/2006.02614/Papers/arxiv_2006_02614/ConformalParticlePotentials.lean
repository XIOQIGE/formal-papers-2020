module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.ConformalParticle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section V.A.2: Conformal Particle Potentials, Symmetries, and Stability

Formalization of Section V.A.2 (`arXiv:2006.02614v1`, lines 2500–2590) for the conformal particle
`S₁`: potential-symmetry equivalence and the spherical/angular separation theorem (with a 1D
sharpness counterexample), symmetric Cases 1 and 2, the Mexican hat potential with Erratum V.A.2,
and asymmetric potential stability, under standard Lean axioms. Cotangent Hamiltonian passage and
Erratum V.A.3 live in `ConformalParticleHamiltonian`.

## Main declarations

- **Symmetry equivalence and separation**: `lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff`,
  `isSymmetryGeneratorOn_conformalSymmSection_iff`, `conformalSymmSection_fullSymmetry_iff`,
  `isSymmetryGeneratorOn_conformalSymmSection_of_radialAngularGrad_eq_zero`,
  `conformalFirstConstraint_sph_add_as`, `radialAngularGrad_eq_zero_iff_exists_sph_add_as`,
  `fullSymmetry_conformalSymmSection_iff_exists_sph_add_as`,
  `isSymmetryGeneratorOn_conformalSymmSection_of_sph_add_as`, `oneDim_symm_no_sph_as_split`.
- **Symmetric Cases 1 & 2 and Mexican hat**: `fderiv_conformalFirstConstraint_soelvf_sph_add_as`,
  `symmetricPotential_case1_linear`, `symmetricPotential_case1_dynamics`,
  `symmetricPotential_case2_dynamics`, `symmetricPotential_case2_not_gaugeInvariant`,
  `mexicanHatPotential`, `mexicanHatPotential_def`, `mexicanHatPotential_apply`,
  `contDiff_mexicanHatPotential`, `isSymmetryGeneratorOn_mexicanHatPotential`,
  `conformalFirstConstraint_mexicanHatPotential`,
  `conformalFirstConstraint_mexicanHatPotential_eq_zero_iff`,
  `mexicanHatPotential_soelvf_stability_forces_zero`,
  `mexicanHatPotential_radius_typo_counterexample`.
- **Asymmetric potential**: `not_isSymmetryGeneratorOn_conformalSymmSection_of_ne_zero`,
  `asymmetric_soelvf_stability_iff`.

## Source correspondence & formalization notes

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2500–2590):
- **Erratum V.A.2** (line 2576): for the Mexican hat potential
  `V(q) = -(lam / 2) ‖q‖^2 + (beta / 4) ‖q‖^4`, the paper prints `|q| = (β / λ)^{1/2}` for
  the constraint surface `γ^{[1]} = 0`; the sharp radius is `‖q‖ = Real.sqrt (lam / beta)`
  (`conformalFirstConstraint_mexicanHatPotential_eq_zero_iff`), and the inverted formula is refuted
  in `mexicanHatPotential_radius_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff

private noncomputable def fromDualCLMP (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem is_const_on_Ioi_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hderiv : ∀ r : ℝ, 0 < r → HasDerivAt f 0 r)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : f r₁ = f r₂ := by
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hr₁ hr₂
  rw [(hderiv r hr).differentiableAt.fderivWithin (isOpen_Ioi.uniqueDiffOn r hr),
    (hderiv r hr).hasFDerivAt.fderiv]
  ext; simp

private theorem is_const_on_univ_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hderiv : ∀ s : ℝ, HasDerivAt f 0 s) (s₁ s₂ : ℝ) :
    f s₁ = f s₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) s₁ s₂

private theorem differentiableAt_deriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv f) r := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) r :=
    ((hf.contDiffAt (isOpen_Ioi.mem_nhds hr)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  rw [show deriv f = fun x : ℝ ↦ fderiv ℝ f x 1 from funext fun _ ↦ rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r hd

private theorem differentiableAt_radialAngularGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) :
    DifferentiableAt ℝ (fun x : E ↦
      ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q :=
  (hasFDerivAt_norm_of_ne_zero hq).differentiableAt.smul
    (((contDiffOn_angularProj.contDiffAt (isOpen_ne.mem_nhds hq)).differentiableAt
      (by simp)).clm_apply ((fromDualCLMP E).differentiableAt.comp q
        ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)))

private theorem norm_fin2_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num

/-! ### 1. Symmetric Potential Equivalence and Separation Theorem -/

section SymmetricPotentialEquivalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem differentiableOn_constraintOneForm_conformalSolvfBar {m : ℝ} {V : E → ℝ}
    (hm : m ≠ 0) (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    DifferentiableOn ℝ
      (constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V))
      conformalParticleDomain := by
  let inSL : E →L[ℝ] StrongDual ℝ E :=
    { toFun := innerSL ℝ, map_add' := map_add _,
      map_smul' := fun c x ↦ by ext y; simp, cont := (innerSL ℝ).continuous }
  let H : E →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (((compL ℝ (E × E) E ℝ).flip (fst ℝ E E)).comp inSL)
  intro u hu
  have hq : u.1 ≠ 0 := mem_conformalParticleDomain_iff.mp hu
  have hev : constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) =ᶠ[𝓝 u]
      fun x ↦ conformalFirstConstraint V x • H (radialUnit x.1) := by
    filter_upwards [isOpen_conformalParticleDomain.mem_nhds hu] with x hx
    rw [constraintOneForm_conformalSolvfBar hm hx
      (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp hx)))]
    ext w; simp [H, inSL, horizOneForm_apply]
  exact (hev.differentiableAt_iff.mpr ((hasFDerivAt_conformalFirstConstraint hq
    (hV.contDiffAt (isOpen_ne.mem_nhds hq)) u.2).differentiableAt.smul
    (H.differentiableAt.comp u ((hasFDerivAt_radialUnit hq).differentiableAt.comp u
      (differentiableAt_fst (𝕜 := ℝ)))))).differentiableWithinAt

private theorem extDeriv_iP_constraintOneForm_conformalSolvfBar {m : ℝ} {V : E → ℝ}
    (hm : m ≠ 0) (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) {q : E} (hq : q ≠ 0) (v δq δv : E) :
    extDeriv (zeroFormOfFun fun x ↦
        constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x
          ![conformalSymmSection x]) (q, v) ![(δq, δv)] =
      fderiv ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q δq := by
  have hev : (fun x : E × E ↦
      constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x
        ![conformalSymmSection x]) =ᶠ[𝓝 (q, v)] conformalFirstConstraint V := by
    filter_upwards [isOpen_conformalParticleDomain.mem_nhds
      (mem_conformalParticleDomain_iff.mpr hq)] with x hx
    have hxq : x.1 ≠ 0 := mem_conformalParticleDomain_iff.mp hx
    rw [constraintOneForm_conformalSolvfBar hm hx (hV.contDiffAt (isOpen_ne.mem_nhds hxq)),
      ContinuousAlternatingMap.smul_apply, horizOneForm_apply, Matrix.cons_val_zero,
      conformalSymmSection_def, innerSL_apply_apply, inner_radialUnit_self hxq, smul_eq_mul,
      mul_one]
  have hV2 := hV.contDiffAt (isOpen_ne.mem_nhds hq)
  rw [extDeriv_zeroFormOfFun_apply (hev.differentiableAt_iff.mpr
    (hasFDerivAt_conformalFirstConstraint hq hV2 v).differentiableAt),
    Matrix.cons_val_zero, hev.fderiv_eq, fderiv_conformalFirstConstraint_apply hq hV2]

/-- Pointwise symmetry condition for `conformalSymmSection` at `(q, v)` with `q ≠ 0`:
`L_{P_{(1)}} β[X̄_L] = d(i_{P_{(1)}} β[X̄_L])` at `(q, v)` iff the radial derivative of
`x ↦ ‖x‖ • angularProj x (gradV x)` vanishes at `q`. -/
theorem lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) {q : E} (hq : q ≠ 0) (v : E) :
    lieDerivOneForm conformalSymmSection
        (constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V)) (q, v) =
      extDeriv (zeroFormOfFun fun x ↦
        constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x
          ![conformalSymmSection x]) (q, v) ↔
      fderiv ℝ (fun x ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
        (radialUnit q) = 0 := by
  let W : E := fderiv ℝ (fun x ↦
    ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q (radialUnit q)
  have hβ : ∀ x ∈ conformalParticleDomain,
      constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x =
        conformalFirstConstraint V x • horizOneForm (innerSL ℝ (radialUnit x.1)) := fun x hx ↦
    constraintOneForm_conformalSolvfBar hm hx
      (hV.contDiffAt (isOpen_ne.mem_nhds (mem_conformalParticleDomain_iff.mp hx)))
  refine ⟨fun heq ↦ ?_, fun hW ↦ ?_⟩
  · have hval := congr_arg (fun η : (E × E) [⋀^Fin 1]→L[ℝ] ℝ ↦ η ![(W, 0)]) heq
    have hL := (lieDerivOneForm_conformalSymmSection_beta hV hβ hq v W 0).2
    have hR := extDeriv_iP_constraintOneForm_conformalSolvfBar hm hV hq v W 0
    dsimp only at hL hR
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp
      (show ‖q‖⁻¹ * ⟪W, W⟫_ℝ = 0 by linarith)).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hq)))
  · ext w
    rw [show w = ![((w 0).1, (w 0).2)] from funext fun i ↦ by fin_cases i; simp]
    have hL := (lieDerivOneForm_conformalSymmSection_beta hV hβ hq v (w 0).1 (w 0).2).2
    have hR := extDeriv_iP_constraintOneForm_conformalSolvfBar hm hV hq v (w 0).1 (w 0).2
    dsimp only at hL hR
    change fderiv ℝ (fun x ↦ ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ V x))) q (radialUnit q) = 0 at hW
    rw [hW, inner_zero_left, mul_zero, sub_zero] at hL; exact hL.trans hR.symm

/-- Characterization of `IsSymmetryGeneratorOn` for `conformalSymmSection` on
`conformalParticleDomain`: `P_{(1)} ∈ Sym` iff the radial derivative of `‖x‖ • Π(x) ∇V(x)`
vanishes at every configuration `q ≠ 0` satisfying `γ^{[1]}(q, 0) = 0`. -/
theorem isSymmetryGeneratorOn_conformalSymmSection_iff {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    IsSymmetryGeneratorOn (conformalParticleLagrangian m V) conformalParticleDomain
        (conformalSolvfBar m V) conformalSymmSection ↔
      ∀ q : E, q ≠ 0 → conformalFirstConstraint V (q, 0) = 0 →
        fderiv ℝ (fun x ↦
          ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
          (radialUnit q) = 0 := by
  have hP_diff : DifferentiableOn ℝ (conformalSymmSection : E × E → E × E)
      conformalParticleDomain := contDiffOn_conformalSymmSection.differentiableOn (by simp)
  have hβ_diff := differentiableOn_constraintOneForm_conformalSolvfBar hm hV
  have hVd := hV.differentiableOn (by simp)
  rw [isSymmetryGeneratorOn_iff_extDeriv isOpen_conformalParticleDomain hP_diff hβ_diff]
  refine ⟨fun ⟨_, h⟩ q hq hγ ↦ ?_,
    fun h ↦ ⟨isOmegaLBarKerSectionOn_conformalSymmSection hm hV, fun ⟨q, v⟩ hu Y ↦ ?_⟩⟩
  · have hu := (mem_firstOrderConstraintSet_conformalParticle_iff hm hVd).mpr ⟨hq, hγ⟩
    refine (lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff hm hV hq 0).mp (by
      ext w
      have hdom : (q, (0 : E)) ∈ conformalParticleDomain :=
        mem_conformalParticleDomain_iff.mpr hq
      rw [show w = ![w 0] from funext fun i ↦ by fin_cases i; simp, lieDerivOneForm_eq_extDeriv_add
        (hP_diff.differentiableAt (isOpen_conformalParticleDomain.mem_nhds hdom))
        (hβ_diff.differentiableAt (isOpen_conformalParticleDomain.mem_nhds hdom)) (w 0),
        h (q, 0) hu (w 0), add_zero])
  · rcases (mem_firstOrderConstraintSet_conformalParticle_iff hm hVd).mp hu with ⟨hq, hγ⟩
    have hL := (lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff hm hV hq v).mpr
      (h q hq (by simpa [conformalFirstConstraint_apply] using hγ))
    have hdom : (q, v) ∈ conformalParticleDomain := mem_conformalParticleDomain_iff.mpr hq
    have hc := lieDerivOneForm_eq_extDeriv_add
      (hP_diff.differentiableAt (isOpen_conformalParticleDomain.mem_nhds hdom))
      (hβ_diff.differentiableAt (isOpen_conformalParticleDomain.mem_nhds hdom)) Y
    linarith [congr_arg (fun η : (E × E) [⋀^Fin 1]→L[ℝ] ℝ ↦ η ![Y]) hL]

/-- Full-domain symmetry equivalence on `conformalParticleDomain` (lines 2505–2519):
`P_{(1)} ∈ ker̄ Ω_L` and `L_{P_{(1)}} β[X̄_L] = d(i_{P_{(1)}} β[X̄_L])` throughout
`conformalParticleDomain` iff the radial derivative of `‖x‖ • Π(x) ∇V(x)` vanishes for all
`q ≠ 0`. -/
theorem conformalSymmSection_fullSymmetry_iff {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    (IsOmegaLBarKerSectionOn (conformalParticleLagrangian m V) conformalParticleDomain
        conformalSymmSection ∧
      ∀ u ∈ conformalParticleDomain,
        lieDerivOneForm conformalSymmSection
            (constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V)) u =
          extDeriv (zeroFormOfFun fun x ↦
            constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x
              ![conformalSymmSection x]) u) ↔
      ∀ q : E, q ≠ 0 →
        fderiv ℝ (fun x ↦
          ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
          (radialUnit q) = 0 :=
  ⟨fun ⟨_, h⟩ q hq ↦ (lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff hm hV hq 0).mp
      (h (q, 0) (mem_conformalParticleDomain_iff.mpr hq)),
    fun h ↦ ⟨isOmegaLBarKerSectionOn_conformalSymmSection hm hV, fun ⟨q, v⟩ hu ↦
      (lieDerivOneForm_conformalSymmSection_eq_extDeriv_iff hm hV
        (mem_conformalParticleDomain_iff.mp hu) v).mpr
        (h q (mem_conformalParticleDomain_iff.mp hu))⟩⟩

/-- Sufficient condition for `IsSymmetryGeneratorOn` from vanishing radial derivative of
`‖x‖ • Π(x) ∇V(x)`. -/
theorem isSymmetryGeneratorOn_conformalSymmSection_of_radialAngularGrad_eq_zero {m : ℝ}
    (hm : m ≠ 0) {V : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    (hrad : ∀ q : E, q ≠ 0 →
      fderiv ℝ (fun x ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
        (radialUnit q) = 0) :
    IsSymmetryGeneratorOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvfBar m V) conformalSymmSection :=
  (isSymmetryGeneratorOn_conformalSymmSection_iff hm hV).mpr fun q hq _ ↦ hrad q hq

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_radialFun_of_ne_zero {V_Sph : ℝ → ℝ} {q : E} (hq : q ≠ 0) {d : ℝ}
    (hSph : HasDerivAt V_Sph d ‖q‖) :
    HasFDerivAt (fun x : E ↦ V_Sph ‖x‖) (d • innerSL ℝ (radialUnit q)) q := by
  refine (hSph.comp_hasFDerivAt q (hasFDerivAt_norm_of_ne_zero hq)).congr_fderiv ?_
  ext v; simp [smul_apply, innerSL_apply_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private theorem fderiv_radialUnit_eq_zero_of_scaleInv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {F : E → H} {q : E} (_hq : q ≠ 0) (hF : DifferentiableAt ℝ F q)
    (hF_hom : ∀ α : ℝ, 0 < α → F (α • q) = F q) :
    fderiv ℝ F q (radialUnit q) = 0 := by
  have hev : (fun α : ℝ ↦ F (α • q)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ F q := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)] with
      α hα using hF_hom α hα
  have hcurve : HasDerivAt (fun α : ℝ ↦ α • q) q 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
  have hF1 : HasFDerivAt F (fderiv ℝ F q) ((1 : ℝ) • q) := by simpa using hF.hasFDerivAt
  have hd : HasDerivAt (fun α : ℝ ↦ F (α • q)) (fderiv ℝ F q q) 1 := hF1.comp_hasDerivAt 1 hcurve
  have hd0 : fderiv ℝ F q q = 0 := by rw [← hd.deriv, hev.deriv_eq, deriv_const]
  rw [radialUnit_def, map_smul, hd0, smul_zero]

omit [FiniteDimensional ℝ E] in
/-- For a separated potential `V q = V_Sph ‖q‖ + V_AS q` with `0`-homogeneous `V_AS`,
`conformalFirstConstraint V (q, v) = deriv V_Sph ‖q‖` at every `q ≠ 0`. -/
theorem conformalFirstConstraint_sph_add_as {V : E → ℝ} {V_Sph : ℝ → ℝ} {V_AS : E → ℝ}
    (hSph : DifferentiableOn ℝ V_Sph (Set.Ioi 0))
    (hAS : DifferentiableOn ℝ V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q)
    {q : E} (hq : q ≠ 0) (v : E) :
    conformalFirstConstraint V (q, v) = deriv V_Sph ‖q‖ := by
  have hSph_d := hSph.differentiableAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hq))
  have hAS_d := hAS.differentiableAt (isOpen_ne.mem_nhds hq)
  have hev : V =ᶠ[𝓝 q] fun x ↦ V_Sph ‖x‖ + V_AS x := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx using hsplit x hx
  have hfd := ((hasFDerivAt_radialFun_of_ne_zero hq hSph_d.hasDerivAt).fun_add
    hAS_d.hasFDerivAt).fderiv
  rw [conformalFirstConstraint_apply, hev.fderiv_eq, hfd, add_apply, smul_apply,
    innerSL_apply_apply, inner_radialUnit_self hq, smul_eq_mul, mul_one,
    fderiv_radialUnit_eq_zero_of_scaleInv hq hAS_d (hAS_hom q hq), add_zero]

private theorem radialAngularGrad_eq_zero_of_sph_add_as {V : E → ℝ} {V_Sph : ℝ → ℝ}
    {V_AS : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    (hSph : DifferentiableOn ℝ V_Sph (Set.Ioi 0))
    (hAS : DifferentiableOn ℝ V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) :
    ∀ q : E, q ≠ 0 →
      fderiv ℝ (fun x ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
        (radialUnit q) = 0 := by
  let G : E → E := fun x ↦
    ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))
  have hG_hom (q : E) (hq : q ≠ 0) (α : ℝ) (hα : 0 < α) : G (α • q) = G q := by
    have haq : α • q ≠ 0 := smul_ne_zero hα.ne' hq
    have hV_eq : V =ᶠ[𝓝 q] fun x ↦ V_Sph ‖x‖ + V_AS x := by
      filter_upwards [isOpen_ne.mem_nhds hq] with x hx using hsplit x hx
    have hV_eq_a : V =ᶠ[𝓝 (α • q)] fun x ↦ V_Sph ‖x‖ + V_AS x := by
      filter_upwards [isOpen_ne.mem_nhds haq] with x hx using hsplit x hx
    have hSph_d := hSph.differentiableAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hq))
    have hSph_da := hSph.differentiableAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr haq))
    have hAS_d := hAS.differentiableAt (isOpen_ne.mem_nhds hq)
    have hAS_da := hAS.differentiableAt (isOpen_ne.mem_nhds haq)
    have hfd := ((hasFDerivAt_radialFun_of_ne_zero hq hSph_d.hasDerivAt).fun_add
      hAS_d.hasFDerivAt).fderiv
    have hfda := ((hasFDerivAt_radialFun_of_ne_zero haq hSph_da.hasDerivAt).fun_add
      hAS_da.hasFDerivAt).fderiv
    have hcomp_eq : V_AS ∘ HSMul.hSMul α =ᶠ[𝓝 q] V_AS := by
      filter_upwards [isOpen_ne.mem_nhds hq] with x hx using hAS_hom x hx α hα
    have hcomp_fd := (hAS_da.hasFDerivAt.comp q
      ((α • ContinuousLinearMap.id ℝ E).hasFDerivAt)).fderiv
    rw [hcomp_eq.fderiv_eq] at hcomp_fd
    refine ext_inner_right ℝ fun w ↦ ?_
    dsimp only [G]
    rw [real_inner_smul_left, real_inner_smul_left, inner_angularProj_left,
      inner_angularProj_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply, angularProj_smul_ne_zero hα.ne', norm_smul,
      Real.norm_eq_abs, abs_of_pos hα, hV_eq.fderiv_eq, hV_eq_a.fderiv_eq, hfd, hfda,
      add_apply, add_apply, smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply,
      radialUnit_smul_pos hα, inner_radialUnit_angularProj]
    simp only [smul_zero, zero_add]
    have hval := congr_arg (fun T : StrongDual ℝ E ↦ T (angularProj q w)) hcomp_fd
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hval
    rw [map_smul, smul_eq_mul] at hval
    rw [hval]; ring
  exact fun q hq ↦ fderiv_radialUnit_eq_zero_of_scaleInv hq
    (differentiableAt_radialAngularGrad hq (hV.contDiffAt (isOpen_ne.mem_nhds hq))) (hG_hom q hq)

/-- Separation theorem (lines 2505–2519): for `2 ≤ Module.finrank ℝ E` and `ContDiffOn ℝ 2 V`
on `{q ≠ 0}`, the radial derivative of `‖x‖ • Π(x) ∇V(x)` vanishes everywhere on `{q ≠ 0}` iff
`V q = V_Sph ‖q‖ + V_AS q` with `C^2` radial part `V_Sph` on `(0, ∞)` and `C^2`
`0`-homogeneous angular part `V_AS` on `{q ≠ 0}`. -/
theorem radialAngularGrad_eq_zero_iff_exists_sph_add_as (hdim : 2 ≤ Module.finrank ℝ E)
    {V : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    (∀ q : E, q ≠ 0 →
        fderiv ℝ (fun x ↦
          ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
          (radialUnit q) = 0) ↔
      ∃ (V_Sph : ℝ → ℝ) (V_AS : E → ℝ),
        ContDiffOn ℝ 2 V_Sph (Set.Ioi 0) ∧ ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0} ∧
          (∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q) ∧
          (∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) := by
  refine ⟨fun hrad ↦ ?_, fun ⟨V_Sph, V_AS, hSph, hAS, hAS_hom, hsplit⟩ ↦
    radialAngularGrad_eq_zero_of_sph_add_as hV (hSph.differentiableOn (by simp))
      (hAS.differentiableOn (by simp)) hAS_hom hsplit⟩
  have hnt : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : E)
  let u₀ : E := radialUnit q₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_radialUnit hq₀
  have hu₀_ne : u₀ ≠ 0 := radialUnit_ne_zero hq₀
  have hu₀_rad : radialUnit u₀ = u₀ := radialUnit_radialUnit q₀
  let G : E → E := fun x ↦
    ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))
  have hG_const (u : E) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 < t) : G (t • u) = G u := by
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have hderiv : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun r ↦ G (r • u)) 0 τ := fun τ hτ ↦ by
      have hτu : τ • u ≠ 0 := smul_ne_zero hτ.ne' hu_ne
      have hd := (differentiableAt_radialAngularGrad hτu
        (hV.contDiffAt (isOpen_ne.mem_nhds hτu))).hasFDerivAt.comp_hasDerivAt τ
        (by simpa using (hasDerivAt_id τ).smul_const u)
      have hrad_τu : radialUnit (τ • u) = u := by
        rw [radialUnit_smul_pos hτ, radialUnit_def, hu, inv_one, one_smul]
      have h0 : fderiv ℝ G (τ • u) u = 0 := by simpa [hrad_τu] using hrad (τ • u) hτu
      rwa [h0] at hd
    simpa [one_smul] using is_const_on_Ioi_of_hasDerivAt_zero hderiv ht zero_lt_one
  have hV_scale (u : E) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (w : E) :
      r * fderiv ℝ V (r • u) (angularProj u w) = fderiv ℝ V u (angularProj u w) := by
    have h := congr_arg (fun y : E ↦ ⟪y, w⟫_ℝ) (hG_const u hu r hr)
    dsimp only [G] at h
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one, one_smul,
      angularProj_smul_ne_zero hr.ne', real_inner_smul_left, inner_angularProj_left,
      inner_angularProj_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply] at h
  have hcircle (r : ℝ) (hr : 0 < r) (e : E) (he : ‖e‖ = 1) (horth : ⟪u₀, e⟫_ℝ = 0) (s : ℝ) :
      V (r • (Real.cos s • u₀ + Real.sin s • e)) - V (Real.cos s • u₀ + Real.sin s • e) =
        V (r • u₀) - V u₀ := by
    let γ : ℝ → E := fun τ ↦ Real.cos τ • u₀ + Real.sin τ • e
    let γ' : ℝ → E := fun τ ↦ -Real.sin τ • u₀ + Real.cos τ • e
    have horth' : ⟪e, u₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    have hγ_norm (τ : ℝ) : ‖γ τ‖ = 1 := by
      have hsq : ‖γ τ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          horth, horth']
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, he]
        nlinarith [Real.sin_sq_add_cos_sq τ]
      nlinarith [norm_nonneg (γ τ)]
    have hγ_ne (τ : ℝ) : γ τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hγ_norm τ]; exact one_ne_zero)
    have hγ_proj (τ : ℝ) : angularProj (γ τ) (γ' τ) = γ' τ := by
      rw [angularProj_eq_self_iff, radialUnit_def, hγ_norm τ, inv_one, one_smul]
      simp only [γ, γ', inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, horth, horth']
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, he]
      ring
    have hγ_deriv (τ : ℝ) : HasDerivAt γ (γ' τ) τ :=
      ((Real.hasDerivAt_cos τ).smul_const u₀).fun_add ((Real.hasDerivAt_sin τ).smul_const e)
    have hdiff_deriv (τ : ℝ) : HasDerivAt (fun t ↦ V (r • γ t) - V (γ t)) 0 τ := by
      have hd1 := ((hV.contDiffAt (isOpen_ne.mem_nhds
        (smul_ne_zero hr.ne' (hγ_ne τ)))).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
        τ ((hγ_deriv τ).const_smul r)
      have hd2 := ((hV.contDiffAt (isOpen_ne.mem_nhds (hγ_ne τ))).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
      have heq : fderiv ℝ V (r • γ τ) (r • γ' τ) = fderiv ℝ V (γ τ) (γ' τ) := by
        rw [map_smul, smul_eq_mul, ← hγ_proj τ, hV_scale (γ τ) (hγ_norm τ) hr (γ' τ)]
      have hsub := hd1.fun_sub hd2; rwa [heq, sub_self] at hsub
    simpa [γ, Real.cos_zero, Real.sin_zero] using
      is_const_on_univ_of_hasDerivAt_zero hdiff_deriv s 0
  let V_Sph : ℝ → ℝ := fun r ↦ V (r • u₀)
  let V_AS : E → ℝ := fun q ↦ V (radialUnit q) - V u₀
  have hSph_cd : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0) :=
    hV.comp (contDiff_id.smul contDiff_const).contDiffOn fun _ hr ↦
      smul_ne_zero (Set.mem_Ioi.mp hr).ne' hu₀_ne
  have hAS_cd : ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0} :=
    (hV.comp (contDiffOn_radialUnit.of_le (by simp)) fun _ hq ↦ radialUnit_ne_zero hq).sub
      contDiffOn_const
  refine ⟨V_Sph, V_AS, hSph_cd, hAS_cd, fun q _ α hα ↦ by simp [V_AS, radialUnit_smul_pos hα],
    fun q hq ↦ ?_⟩
  let r : ℝ := ‖q‖; let u₁ : E := radialUnit q
  have hr : 0 < r := norm_pos_iff.mpr hq
  have hu₁_norm : ‖u₁‖ = 1 := norm_radialUnit hq
  have hunit_eq : V (r • u₁) - V u₁ = V (r • u₀) - V u₀ := by
    by_cases hpos : u₁ = u₀
    · rw [hpos]
    · by_cases hneg : u₁ = -u₀
      · have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range (angularProj u₀).toLinearMap) := by
          rw [finrank_range_angularProj hu₀_ne]; omega
        obtain ⟨w, hw_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hrange_pos
        have hw0 : (w : E) ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
        have hw_orth : ⟪u₀, (w : E)⟫_ℝ = 0 := by
          simpa only [hu₀_rad] using (mem_range_angularProj_iff u₀ w).mp w.prop
        have he_orth : ⟪u₀, radialUnit (w : E)⟫_ℝ = 0 := by
          rw [radialUnit_def, real_inner_smul_right, hw_orth, mul_zero]
        simpa [hneg, Real.cos_pi, Real.sin_pi, neg_smul] using
          hcircle r hr (radialUnit (w : E)) (norm_radialUnit hw0) he_orth Real.pi
      · have hproj_ne : angularProj u₀ u₁ ≠ 0 := fun h0 ↦ by
          rcases (angularProj_eq_zero_iff u₀ u₁).mp h0 with ⟨c, hc⟩
          rw [hu₀_rad] at hc
          have hcn : |c| = 1 := by
            have h1 := congr_arg norm hc
            rwa [hu₁_norm, norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one, eq_comm] at h1
          rcases abs_eq zero_le_one |>.mp hcn with rfl | rfl
          · exact hpos (by simpa using hc)
          · exact hneg (by simpa using hc)
        have hp_orth : ⟪u₀, angularProj u₀ u₁⟫_ℝ = 0 := by
          simpa only [hu₀_rad] using inner_radialUnit_angularProj u₀ u₁
        have he_orth : ⟪u₀, radialUnit (angularProj u₀ u₁)⟫_ℝ = 0 := by
          rw [radialUnit_def, real_inner_smul_right, hp_orth, mul_zero]
        rcases abs_le.mp (by simpa [hu₀_norm, hu₁_norm] using abs_real_inner_le_norm u₀ u₁) with
          ⟨hm1, hp1⟩
        have hsin : Real.sin (Real.arccos ⟪u₀, u₁⟫_ℝ) = ‖angularProj u₀ u₁‖ := by
          have hsq : 1 - ⟪u₀, u₁⟫_ℝ ^ 2 = ‖angularProj u₀ u₁‖ ^ 2 := by
            have h := (norm_angularProj_radialUnit_sq u₀ (radialUnit_ne_zero hq)).symm
            rwa [hu₀_rad, radialUnit_radialUnit] at h
          rw [Real.sin_arccos, hsq, Real.sqrt_sq (norm_nonneg _)]
        have hγs : Real.cos (Real.arccos ⟪u₀, u₁⟫_ℝ) • u₀ +
            Real.sin (Real.arccos ⟪u₀, u₁⟫_ℝ) • radialUnit (angularProj u₀ u₁) = u₁ := by
          rw [Real.cos_arccos hm1 hp1, hsin, norm_smul_radialUnit, angularProj_apply, hu₀_rad]
          module
        simpa [hγs] using hcircle r hr (radialUnit (angularProj u₀ u₁))
          (norm_radialUnit hproj_ne) he_orth (Real.arccos ⟪u₀, u₁⟫_ℝ)
  rw [norm_smul_radialUnit q] at hunit_eq
  dsimp only [V_Sph, V_AS, r, u₁]; linarith

/-- Full-domain symmetry of `P_{(1)}` iff `V` separates into `V_Sph ‖q‖ + V_AS q` (for
`2 ≤ Module.finrank ℝ E`). -/
theorem fullSymmetry_conformalSymmSection_iff_exists_sph_add_as
    (hdim : 2 ≤ Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0) {V : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) :
    (IsOmegaLBarKerSectionOn (conformalParticleLagrangian m V) conformalParticleDomain
        conformalSymmSection ∧
      ∀ u ∈ conformalParticleDomain,
        lieDerivOneForm conformalSymmSection
            (constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V)) u =
          extDeriv (zeroFormOfFun fun x ↦
            constraintOneForm (conformalParticleLagrangian m V) (conformalSolvfBar m V) x
              ![conformalSymmSection x]) u) ↔
      ∃ (V_Sph : ℝ → ℝ) (V_AS : E → ℝ),
        ContDiffOn ℝ 2 V_Sph (Set.Ioi 0) ∧ ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0} ∧
          (∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q) ∧
          (∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) :=
  (conformalSymmSection_fullSymmetry_iff hm hV).trans
    (radialAngularGrad_eq_zero_iff_exists_sph_add_as hdim hV)

omit [FiniteDimensional ℝ E] in
/-- Separated potentials `V q = V_Sph ‖q‖ + V_AS q` generate a generalized Lie symmetry
`IsSymmetryGeneratorOn` along `conformalSymmSection` in every dimension. -/
theorem isSymmetryGeneratorOn_conformalSymmSection_of_sph_add_as [FiniteDimensional ℝ E]
    {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {V_Sph : ℝ → ℝ} {V_AS : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) (hSph : DifferentiableOn ℝ V_Sph (Set.Ioi 0))
    (hAS : DifferentiableOn ℝ V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) :
    IsSymmetryGeneratorOn (conformalParticleLagrangian m V) conformalParticleDomain
      (conformalSolvfBar m V) conformalSymmSection :=
  isSymmetryGeneratorOn_conformalSymmSection_of_radialAngularGrad_eq_zero hm hV
    (radialAngularGrad_eq_zero_of_sph_add_as hV hSph hAS hAS_hom hsplit)

/-- 1D sharpness counterexample (`E = ℝ`, `V x = x`): `angularProj = 0` on `{q ≠ 0}` so `P_{(1)}`
generates a symmetry everywhere, yet no `V_Sph ‖q‖ + V_AS` separation with `0 < α`
scale-invariant `V_AS` exists on `{q ≠ 0}`. -/
theorem oneDim_symm_no_sph_as_split {m : ℝ} (hm : m ≠ 0) :
    let V : ℝ → ℝ := id
    ContDiffOn ℝ 2 V {q : ℝ | q ≠ 0} ∧
      IsSymmetryGeneratorOn (conformalParticleLagrangian m V) conformalParticleDomain
        (conformalSolvfBar m V) conformalSymmSection ∧
      (∀ q : ℝ, q ≠ 0 →
        fderiv ℝ (fun x : ℝ ↦
          ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ V x))) q
          (radialUnit q) = 0) ∧
      ¬ ∃ (V_Sph : ℝ → ℝ) (V_AS : ℝ → ℝ),
        (∀ q : ℝ, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q) ∧
        (∀ q : ℝ, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) := by
  intro V
  have hV : ContDiffOn ℝ 2 V {q : ℝ | q ≠ 0} := contDiff_id.contDiffOn
  have hrad : ∀ q : ℝ, q ≠ 0 →
      fderiv ℝ (fun x : ℝ ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ V x))) q
        (radialUnit q) = 0 := fun q hq ↦ by
    have hev : (fun x : ℝ ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ V x))) =ᶠ[𝓝 q]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ne.mem_nhds hq] with x hx
      have hru : radialUnit x ^ 2 = 1 := by
        rw [← sq_abs (radialUnit x), ← Real.norm_eq_abs, norm_radialUnit hx, one_pow]
      have hproj0 : angularProj x = 0 := by
        ext; simp only [angularProj_apply, zero_apply, sub_eq_zero, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]; nlinarith [hru]
      rw [hproj0, zero_apply, smul_zero]
    rw [hev.fderiv_eq]; simp
  refine ⟨hV, isSymmetryGeneratorOn_conformalSymmSection_of_radialAngularGrad_eq_zero hm hV hrad,
    hrad, ?_⟩
  rintro ⟨V_Sph, V_AS, hhom, hsp⟩
  have h1 := hsp 1 one_ne_zero; have hm1 := hsp (-1) (by norm_num)
  have h2 := hsp 2 (by norm_num); have hm2 := hsp (-2) (by norm_num)
  have ha2 := hhom 1 one_ne_zero 2 (by norm_num)
  have ham2 := hhom (-1) (by norm_num) 2 (by norm_num)
  simp only [V, id_eq, Real.norm_eq_abs, abs_one, abs_neg, smul_eq_mul, mul_one, mul_neg]
    at h1 hm1 h2 hm2 ha2 ham2
  rw [ha2] at h2; rw [ham2] at hm2; linarith

end SymmetricPotentialEquivalence

/-! ### 2. Symmetric Cases 1 and 2 -/

section SymmetricCases
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Stability derivative `L_{X̄_{EL}} γ^{[1]} = mult * V_Sph'' ‖q‖` for separated potentials
(Eq. (123)). -/
theorem fderiv_conformalFirstConstraint_soelvf_sph_add_as (m : ℝ) {V : E → ℝ} {V_Sph : ℝ → ℝ}
    {V_AS : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    (hSph : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0))
    (hAS : ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q)
    {q : E} (hq : q ≠ 0) (v : E) (mult : E × E → ℝ) :
    fderiv ℝ (conformalFirstConstraint V) (q, v)
        (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) =
      mult (q, v) * deriv (deriv V_Sph) ‖q‖ := by
  have hV2 : ContDiffAt ℝ 2 V q := hV.contDiffAt (isOpen_ne.mem_nhds hq)
  rw [fderiv_conformalFirstConstraint_soelvf m hq hV2 v mult]
  have hev : (fun x : E ↦ fderiv ℝ V x (radialUnit x)) =ᶠ[𝓝 q]
      fun x : E ↦ deriv V_Sph ‖x‖ := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx
    simpa [conformalFirstConstraint_apply] using conformalFirstConstraint_sph_add_as
      (hSph.differentiableOn (by simp)) (hAS.differentiableOn (by simp)) hAS_hom hsplit hx v
  have hd_dSph := differentiableAt_deriv_of_contDiffOn_Ioi hSph (norm_pos_iff.mpr hq)
  have hfd : fderiv ℝ (fun x : E ↦ fderiv ℝ V x (radialUnit x)) q =
      deriv (deriv V_Sph) ‖q‖ • innerSL ℝ (radialUnit q) := by
    rw [hev.fderiv_eq, (hasFDerivAt_radialFun_of_ne_zero hq hd_dSph.hasDerivAt).fderiv]
  rw [fderiv_conformalFirstConstraint_apply hq hV2]
  simp_rw [conformalFirstConstraint_apply, hfd]
  simp [smul_apply, innerSL_apply_apply, inner_radialUnit_angularProj, norm_radialUnit hq]

omit [FiniteDimensional ℝ E] in
/-- Case 1 (lines 2529–2536): if `deriv (deriv V_Sph) r = 0` on `(0, ∞)` and `V_Sph` is `C^2` on
`(0, ∞)`, then `V_Sph r = a * r + b` on `(0, ∞)`. -/
theorem symmetricPotential_case1_linear {V_Sph : ℝ → ℝ} (hSph : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0))
    (h2 : ∀ r : ℝ, 0 < r → deriv (deriv V_Sph) r = 0) :
    ∃ a b : ℝ, ∀ r : ℝ, 0 < r → V_Sph r = a * r + b ∧ deriv V_Sph r = a := by
  let a : ℝ := deriv V_Sph 1
  have ha (r : ℝ) (hr : 0 < r) : deriv V_Sph r = a :=
    is_const_on_Ioi_of_hasDerivAt_zero (fun r hr ↦ by
      have hd := (differentiableAt_deriv_of_contDiffOn_Ioi hSph hr).hasDerivAt
      rwa [h2 r hr] at hd) hr zero_lt_one
  have hlin (r : ℝ) (hr : 0 < r) : V_Sph r - a * r = V_Sph 1 - a * 1 :=
    is_const_on_Ioi_of_hasDerivAt_zero (fun r hr ↦ by
      have hd1 := ((hSph.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hr)).hasDerivAt
      simpa [ha r hr] using hd1.sub ((hasDerivAt_id r).const_mul a)) hr zero_lt_one
  exact ⟨a, V_Sph 1 - a * 1, fun r hr ↦ ⟨by linarith [hlin r hr], ha r hr⟩⟩

/-- Case 1 dynamics (lines 2529–2543): when `deriv (deriv V_Sph) = 0` on `(0, ∞)` and `γ^{[1]} = 0`
at some `q₀ ≠ 0`, then `V q = b + V_AS q`, `γ^{[1]} = 0` everywhere, `L₁` is locally conformally
invariant (and for `V - b` exact `V_AS`), and `L_{X̄_L + mult • P_{(1)}} γ^{[1]} = 0` for
arbitrary `mult`. -/
theorem symmetricPotential_case1_dynamics (m : ℝ) {V : E → ℝ} {V_Sph : ℝ → ℝ} {V_AS : E → ℝ}
    (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0}) (hSph : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0))
    (hAS : ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q)
    (h2 : ∀ r : ℝ, 0 < r → deriv (deriv V_Sph) r = 0)
    (hnonempty : ∃ q₀ : E, q₀ ≠ 0 ∧ conformalFirstConstraint V (q₀, 0) = 0) :
    ∃ b : ℝ, (∀ r : ℝ, 0 < r → V_Sph r = b) ∧
      (∀ q : E, q ≠ 0 → V q = b + V_AS q) ∧
      (∀ q : E, q ≠ 0 → ∀ v : E, conformalFirstConstraint V (q, v) = 0) ∧
      (∀ {q v : E} {α : ℝ}, q ≠ 0 → 0 < α → ∀ α' : ℝ,
        conformalParticleLagrangian m V (α • q, α' • q + α • v) =
          conformalParticleLagrangian m V (q, v) ∧
        conformalParticleLagrangian m (fun x ↦ V x - b) (α • q, α' • q + α • v) =
          conformalParticleLagrangian m (fun x ↦ V x - b) (q, v)) ∧
      (∀ q : E, q ≠ 0 → ∀ v : E, ∀ mult : E × E → ℝ,
        fderiv ℝ (conformalFirstConstraint V) (q, v)
          (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) = 0) := by
  obtain ⟨a, b, hab⟩ := symmetricPotential_case1_linear hSph h2
  obtain ⟨q₀, hq₀, hγ₀⟩ := hnonempty
  have hcon := conformalFirstConstraint_sph_add_as (hSph.differentiableOn (by simp))
    (hAS.differentiableOn (by simp)) hAS_hom hsplit hq₀ 0
  have ha0 : a = 0 := by rw [hγ₀, (hab ‖q₀‖ (norm_pos_iff.mpr hq₀)).2] at hcon; exact hcon.symm
  refine ⟨b, fun r hr ↦ by simpa [ha0] using (hab r hr).1, fun q hq ↦ ?_, fun q hq v ↦ ?_,
    fun {q v α} hq hα α' ↦ ?_, fun q hq v mult ↦ ?_⟩
  · rw [hsplit q hq, (hab ‖q‖ (norm_pos_iff.mpr hq)).1, ha0]; ring
  · rw [conformalFirstConstraint_sph_add_as (hSph.differentiableOn (by simp))
      (hAS.differentiableOn (by simp)) hAS_hom hsplit hq v,
      (hab ‖q‖ (norm_pos_iff.mpr hq)).2, ha0]
  · have hVq : V (α • q) = V q := by
      rw [hsplit (α • q) (smul_ne_zero hα.ne' hq), hsplit q hq,
        (hab ‖α • q‖ (norm_pos_iff.mpr (smul_ne_zero hα.ne' hq))).1,
        (hab ‖q‖ (norm_pos_iff.mpr hq)).1, ha0, hAS_hom q hq α hα]; ring
    exact ⟨conformalParticleLagrangian_gaugeTransform m V hα α' hVq,
      conformalParticleLagrangian_gaugeTransform m (fun x ↦ V x - b) hα α' (by rw [hVq])⟩
  · rw [fderiv_conformalFirstConstraint_soelvf_sph_add_as m hV hSph hAS hAS_hom hsplit hq v mult,
      h2 ‖q‖ (norm_pos_iff.mpr hq), mul_zero]

/-- Case 2 dynamics (lines 2545–2567): if `deriv (deriv V_Sph) ‖q‖ ≠ 0`, then stability forces
`mult (q, v) = 0`; on constraint shells `‖q‖ = R` with `deriv V_Sph R = 0`, `γ^{[1]} = 0` and
`V q = V_Sph R + V_AS q`. -/
theorem symmetricPotential_case2_dynamics {m : ℝ} (hm : m ≠ 0) {V : E → ℝ} {V_Sph : ℝ → ℝ}
    {V_AS : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    (hSph : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0)) (hAS : ContDiffOn ℝ 2 V_AS {q : E | q ≠ 0})
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q) :
    (∀ {q : E}, q ≠ 0 → deriv (deriv V_Sph) ‖q‖ ≠ 0 → ∀ (v : E) (mult : E × E → ℝ),
      fderiv ℝ (conformalFirstConstraint V) (q, v)
        (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) = 0 ↔
        mult (q, v) = 0) ∧
    (∀ {R : ℝ}, 0 < R → deriv V_Sph R = 0 → ∀ {q : E}, ‖q‖ = R → ∀ v : E,
      q ≠ 0 ∧ (q, v) ∈ firstOrderConstraintSet (conformalParticleLagrangian m V)
        conformalParticleDomain ∧ V q = V_Sph R + V_AS q) := by
  refine ⟨fun {q} hq h2 v mult ↦ ?_, fun {R} hR hder {q} hnorm v ↦ ?_⟩
  · rw [fderiv_conformalFirstConstraint_soelvf_sph_add_as m hV hSph hAS hAS_hom hsplit hq v mult,
      mul_eq_zero, or_iff_left h2]
  · have hq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hR.ne')
    refine ⟨hq, (mem_firstOrderConstraintSet_conformalParticle_iff hm
      (hV.differentiableOn (by simp))).mpr ⟨hq, ?_⟩, ?_⟩
    · rw [conformalFirstConstraint_sph_add_as (hSph.differentiableOn (by simp))
        (hAS.differentiableOn (by simp)) hAS_hom hsplit hq v, hnorm, hder]
    · rw [hsplit q hq, hnorm]

omit [FiniteDimensional ℝ E] in
/-- Case 2 non-invariance: whenever `deriv V_Sph r₀ ≠ 0` at some `r₀ > 0` (`Nontrivial E`),
`L₁ m V` fails local conformal gauge invariance `q ↦ α • q` (`0 < α`). -/
theorem symmetricPotential_case2_not_gaugeInvariant [Nontrivial E] (m : ℝ) {V : E → ℝ}
    {V_Sph : ℝ → ℝ} {V_AS : E → ℝ} (_hSph : ContDiffOn ℝ 2 V_Sph (Set.Ioi 0))
    (hAS_hom : ∀ q : E, q ≠ 0 → ∀ α : ℝ, 0 < α → V_AS (α • q) = V_AS q)
    (hsplit : ∀ q : E, q ≠ 0 → V q = V_Sph ‖q‖ + V_AS q)
    (hnonconst : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv V_Sph r₀ ≠ 0) :
    ∃ (q v : E) (α α' : ℝ), q ≠ 0 ∧ 0 < α ∧
      conformalParticleLagrangian m V (α • q, α' • q + α • v) ≠
        conformalParticleLagrangian m V (q, v) := by
  obtain ⟨r₀, hr₀, hder⟩ := hnonconst
  have hex_ne : ∃ r₁ : ℝ, 0 < r₁ ∧ V_Sph r₁ ≠ V_Sph r₀ := by
    by_contra h; push Not at h
    have hev : V_Sph =ᶠ[𝓝 r₀] fun _ ↦ V_Sph r₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr₀] with r hr using h r hr
    apply hder; rw [hev.deriv_eq, deriv_const]
  obtain ⟨r₁, hr₁, hne⟩ := hex_ne
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let u : E := radialUnit x₀
  have hu_norm : ‖u‖ = 1 := norm_radialUnit hx₀
  have hu_ne : u ≠ 0 := radialUnit_ne_zero hx₀
  let q : E := r₀ • u
  let α : ℝ := r₁ / r₀
  have hq : q ≠ 0 := smul_ne_zero hr₀.ne' hu_ne
  have hα : 0 < α := div_pos hr₁ hr₀
  have haq : α • q = r₁ • u := by rw [smul_smul]; dsimp only [α]; field_simp [hr₀.ne']
  refine ⟨q, 0, α, 0, hq, hα, ?_⟩
  simp only [conformalParticleLagrangian_apply, zero_smul, smul_zero, add_zero, map_zero,
    inner_zero_left, mul_zero, zero_sub, ne_eq, neg_inj]
  rw [haq, hsplit (r₁ • u) (smul_ne_zero hr₁.ne' hu_ne), hsplit q hq]
  have hn1 : ‖r₁ • u‖ = r₁ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, hu_norm, mul_one]
  have hn0 : ‖q‖ = r₀ := by
    dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, hu_norm, mul_one]
  have has : V_AS (r₁ • u) = V_AS q := by
    rw [hAS_hom u hu_ne r₁ hr₁, show q = r₀ • u from rfl, hAS_hom u hu_ne r₀ hr₀]
  rw [hn1, hn0, has]; exact fun heq ↦ hne (add_right_cancel heq)

end SymmetricCases

/-! ### 3. Mexican Hat Potential and Erratum V.A.2 -/

section MexicanHat
section MexicanHatDef
variable {E : Type*} [NormedAddCommGroup E]

/-- Mexican hat potential `V(q) = -(lam / 2) * ‖q‖^2 + (beta / 4) * ‖q‖^4` (line 2570). -/
noncomputable def mexicanHatPotential (lam beta : ℝ) (q : E) : ℝ :=
  -(lam / 2) * ‖q‖ ^ 2 + (beta / 4) * ‖q‖ ^ 4

theorem mexicanHatPotential_def (lam beta : ℝ) (q : E) :
    mexicanHatPotential lam beta q = -(lam / 2) * ‖q‖ ^ 2 + (beta / 4) * ‖q‖ ^ 4 := by rfl

@[simp, grind =] theorem mexicanHatPotential_apply (lam beta : ℝ) (q : E) :
    mexicanHatPotential lam beta q = -(lam / 2) * ‖q‖ ^ 2 + (beta / 4) * ‖q‖ ^ 4 := by rfl

end MexicanHatDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `mexicanHatPotential lam beta` is `C^∞` on all of `E`. -/
theorem contDiff_mexicanHatPotential (lam beta : ℝ) :
    ContDiff ℝ ∞ (mexicanHatPotential (E := E) lam beta) := by
  have heq : (mexicanHatPotential (E := E) lam beta) =
      fun q ↦ -(lam / 2) * ⟪q, q⟫_ℝ + (beta / 4) * ⟪q, q⟫_ℝ ^ 2 := by
    ext q; simp only [mexicanHatPotential_def, real_inner_self_eq_norm_sq]; ring
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).add
    (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_id).pow 2))

/-- First-order constraint `γ^{[1]}` for the Mexican hat potential (Eq. (126)). -/
theorem conformalFirstConstraint_mexicanHatPotential (lam beta : ℝ) (q v : E) :
    conformalFirstConstraint (mexicanHatPotential lam beta) (q, v) =
      -lam * ‖q‖ + beta * ‖q‖ ^ 3 := by
  have heq : (mexicanHatPotential (E := E) lam beta) =
      fun x ↦ -(lam / 2) * ‖x‖ ^ 2 + (beta / 4) * (‖x‖ ^ 2) ^ 2 := by
    ext x; simp only [mexicanHatPotential_apply]; ring
  have h1 : HasFDerivAt (fun x : E ↦ -(lam / 2) * ‖x‖ ^ 2) (-lam • innerSL ℝ q) q := by
    refine ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_mul (-(lam / 2))).congr_fderiv ?_
    ext w; simp [smul_apply, innerSL_apply_apply]; ring
  have h2 : HasFDerivAt (fun x : E ↦ (beta / 4) * (‖x‖ ^ 2) ^ 2)
      ((beta * ‖q‖ ^ 2) • innerSL ℝ q) q := by
    refine (((hasStrictFDerivAt_norm_sq q).hasFDerivAt.pow 2).const_mul
      (beta / 4)).congr_fderiv ?_
    ext w; simp [smul_apply, innerSL_apply_apply]; ring
  have hfull : HasFDerivAt (mexicanHatPotential (E := E) lam beta)
      ((-lam + beta * ‖q‖ ^ 2) • innerSL ℝ q) q := by
    rw [heq]; refine (h1.add h2).congr_fderiv ?_; ext w; simp; ring
  rw [conformalFirstConstraint_apply, hfull.fderiv, smul_apply, innerSL_apply_apply,
    inner_self_radialUnit, smul_eq_mul]
  ring

/-- Corrected constraint surface for the Mexican hat potential (`0 < lam`, `0 < beta`, `q ≠ 0`):
`γ^{[1]}(q, v) = 0 ↔ ‖q‖ = Real.sqrt (lam / beta)` (repaired line 2576). -/
theorem conformalFirstConstraint_mexicanHatPotential_eq_zero_iff {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) {q : E} (hq : q ≠ 0) (v : E) :
    conformalFirstConstraint (mexicanHatPotential lam beta) (q, v) = 0 ↔
      ‖q‖ = Real.sqrt (lam / beta) := by
  have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [conformalFirstConstraint_mexicanHatPotential,
    show -lam * ‖q‖ + beta * ‖q‖ ^ 3 = ‖q‖ * (beta * ‖q‖ ^ 2 - lam) by ring,
    mul_eq_zero, or_iff_right hnq.ne', sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : ‖q‖ ^ 2 = lam / beta := by rw [← h]; field_simp [hbeta.ne']
    rw [← Real.sqrt_sq hnq.le, hsq]
  · rw [h, Real.sq_sqrt (div_pos hlam hbeta).le]; field_simp [hbeta.ne']

/-- Rotational invariance and generalized Lie symmetry `P_{(1)} ∈ Sym` of the Mexican hat
potential (with `[FiniteDimensional ℝ E]`). -/
theorem isSymmetryGeneratorOn_mexicanHatPotential [FiniteDimensional ℝ E] {m : ℝ} (hm : m ≠ 0)
    (lam beta : ℝ) :
    IsSymmetryGeneratorOn (conformalParticleLagrangian m (mexicanHatPotential (E := E) lam beta))
        conformalParticleDomain (conformalSolvfBar m (mexicanHatPotential lam beta))
        conformalSymmSection ∧
      (∀ (T : E ≃ₗᵢ[ℝ] E) (q : E),
        mexicanHatPotential lam beta (T q) = mexicanHatPotential lam beta q) := by
  let V_Sph : ℝ → ℝ := fun r ↦ -(lam / 2) * r ^ 2 + (beta / 4) * r ^ 4
  have hV : ContDiffOn ℝ 2 (mexicanHatPotential (E := E) lam beta) {q : E | q ≠ 0} :=
    (contDiff_mexicanHatPotential lam beta).contDiffOn.of_le (by simp)
  have hSph : DifferentiableOn ℝ V_Sph (Set.Ioi 0) :=
    ((differentiable_id.pow 2).const_mul _).add
      ((differentiable_id.pow 4).const_mul _) |>.differentiableOn
  refine ⟨isSymmetryGeneratorOn_conformalSymmSection_of_sph_add_as hm hV hSph
    (differentiableOn_const (0 : ℝ)) (fun _ _ _ _ ↦ rfl)
    (fun q _ ↦ by simp [mexicanHatPotential, V_Sph]), fun T q ↦ by simp [mexicanHatPotential]⟩

/-- Stability of the Mexican hat potential on `‖q‖ = Real.sqrt (lam / beta)` forces `mult = 0`
(Case 2). -/
theorem mexicanHatPotential_soelvf_stability_forces_zero [FiniteDimensional ℝ E] (m : ℝ)
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) {q : E} (hq : q ≠ 0)
    (hnorm : ‖q‖ = Real.sqrt (lam / beta)) (v : E) (mult : E × E → ℝ) :
    fderiv ℝ (conformalFirstConstraint (mexicanHatPotential lam beta)) (q, v)
        (conformalSolvfBar m (mexicanHatPotential lam beta) (q, v) +
          mult (q, v) • conformalSymmSection (q, v)) =
      mult (q, v) * (2 * lam) := by
  let V_Sph : ℝ → ℝ := fun r ↦ -(lam / 2) * r ^ 2 + (beta / 4) * r ^ 4
  have hV : ContDiffOn ℝ 2 (mexicanHatPotential (E := E) lam beta) {x : E | x ≠ 0} :=
    (contDiff_mexicanHatPotential lam beta).contDiffOn.of_le (by simp)
  have hSph_cd : ContDiff ℝ 2 V_Sph :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  have hder1 : deriv V_Sph = fun r ↦ -lam * r + beta * r ^ 3 := by
    ext r
    exact (((hasDerivAt_pow 2 r).const_mul (-(lam / 2))).add
      ((hasDerivAt_pow 4 r).const_mul (beta / 4))).congr_deriv (by ring) |>.deriv
  have hder2 (r : ℝ) : deriv (deriv V_Sph) r = -lam + 3 * beta * r ^ 2 := by
    rw [hder1]
    exact (((hasDerivAt_id r).const_mul (-lam)).add
      ((hasDerivAt_pow 3 r).const_mul beta)).congr_deriv (by ring) |>.deriv
  rw [fderiv_conformalFirstConstraint_soelvf_sph_add_as m hV hSph_cd.contDiffOn
    (contDiffOn_const (c := (0 : ℝ))) (fun _ _ _ _ ↦ rfl)
    (fun x _ ↦ by simp [mexicanHatPotential, V_Sph]) hq v mult,
    hder2 ‖q‖, hnorm, Real.sq_sqrt (div_pos hlam hbeta).le]
  congr 1; field_simp [hbeta.ne']; ring

/-- **Erratum V.A.2** (`CombConDyn_JOPC_PublishedVersion_20200519.tex`, line 2576): on
`EuclideanSpace ℝ (Fin 2)` (`lam = 4`, `beta = 1`), the sharp radius `‖q‖ = √(lam / beta) = 2`
lies on `γ^{[1]} = 0`, whereas the printed inverted radius `‖q‖ = √(beta / lam) = 1 / 2` gives
`γ^{[1]} = -15 / 8 ≠ 0`. -/
theorem mexicanHatPotential_radius_typo_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let lam : ℝ := 4
    let beta : ℝ := 1
    let q_true : E := !₂[2, 0]
    let q_typo : E := !₂[1 / 2, 0]
    ‖q_true‖ = Real.sqrt (lam / beta) ∧
      conformalFirstConstraint (mexicanHatPotential lam beta) (q_true, (0 : E)) = 0 ∧
      ‖q_typo‖ = Real.sqrt (beta / lam) ∧
      conformalFirstConstraint (mexicanHatPotential lam beta) (q_typo, (0 : E)) = (-15 / 8 : ℝ) ∧
      conformalFirstConstraint (mexicanHatPotential lam beta) (q_typo, (0 : E)) ≠ 0 := by
  intro E lam beta q_true q_typo
  have hnt : ‖q_true‖ = 2 := by nlinarith [norm_nonneg q_true, norm_fin2_sq 2 0]
  have hny : ‖q_typo‖ = 1 / 2 := by nlinarith [norm_nonneg q_typo, norm_fin2_sq (1 / 2) 0]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hnt]; simp [lam, beta, hs4]
  · rw [conformalFirstConstraint_mexicanHatPotential, hnt]; norm_num [lam, beta]
  · rw [hny]; simp [lam, beta, hs4]
  · rw [conformalFirstConstraint_mexicanHatPotential, hny]; norm_num [lam, beta]
  · rw [conformalFirstConstraint_mexicanHatPotential, hny]; norm_num [lam, beta]

end MexicanHat

/-! ### 4. Asymmetric Potential -/

section AsymmetricPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When a potential has a nonvanishing radial derivative of `‖x‖ • Π(x) ∇V(x)` at a constraint
point `q ≠ 0` (`γ^{[1]}(q, 0) = 0`), `P_{(1)}` fails to generate a symmetry (`∉ Sym`). -/
theorem not_isSymmetryGeneratorOn_conformalSymmSection_of_ne_zero {m : ℝ} (hm : m ≠ 0)
    {V : E → ℝ} (hV : ContDiffOn ℝ 2 V {q : E | q ≠ 0})
    (hfail : ∃ q : E, q ≠ 0 ∧ conformalFirstConstraint V (q, 0) = 0 ∧
      fderiv ℝ (fun x ↦
        ‖x‖ • angularProj x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x))) q
        (radialUnit q) ≠ 0) :
    ¬ IsSymmetryGeneratorOn (conformalParticleLagrangian m V) conformalParticleDomain
        (conformalSolvfBar m V) conformalSymmSection := by
  rw [isSymmetryGeneratorOn_conformalSymmSection_iff hm hV]; push Not; exact hfail

/-- Asymmetric potential stability equivalence (Eq. (127)): when `U^q_{(1)} γ^{[1]} ≠ 0`,
stability uniquely fixes `mult(q, v) = -(v · Π · ∇γ^{[1]}) / (U^q_{(1)} γ^{[1]})`. -/
theorem asymmetric_soelvf_stability_iff (m : ℝ) {V : E → ℝ} {q : E} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ 2 V q) (v : E) (mult : E × E → ℝ)
    (hU1 : fderiv ℝ (fun x : E ↦ conformalFirstConstraint V (x, v)) q (radialUnit q) ≠ 0) :
    fderiv ℝ (conformalFirstConstraint V) (q, v)
        (conformalSolvfBar m V (q, v) + mult (q, v) • conformalSymmSection (q, v)) = 0 ↔
      mult (q, v) =
        -(fderiv ℝ (conformalFirstConstraint V) (q, v) (angularProj q v, 0)) /
          fderiv ℝ (fun x : E ↦ conformalFirstConstraint V (x, v)) q (radialUnit q) := by
  rw [fderiv_conformalFirstConstraint_soelvf m hq hV v mult, add_comm, add_eq_zero_iff_eq_neg,
    ← eq_div_iff hU1]

end AsymmetricPotential

end Papers.arxiv_2006_02614
