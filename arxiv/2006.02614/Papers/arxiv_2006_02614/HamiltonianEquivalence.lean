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

public import Papers.arxiv_2006_02614.HamiltonianPassage

import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Primary Constraints, Total Hamiltonian, and Equivalence with the Constraint Algorithm

Formalization of Section IV (`\label{Passage}`, lines 2178–2376) of `arXiv:2006.02614v1`:
exterior closure of the Pfaff system `Pf(Prim^♭)` via pullback naturality `d(f^* α) = f^*(dα)`,
primary constraints `γ₀` and Lemma 11 (`\label{T-P}`) lifting cotangent flows tangent to
`P_C^{[0]}` back to `T̄P_L`, construction of the canonical Hamiltonian extension with
`X_{H_C} = L_* X̄_L`, the total Hamiltonian `H_T`, pushforward equivalence Eq. (106)
paired with a counterexample for the index typo in Eq. (108), Poisson-bracket equivalence
with first-order constraints `f_n {γ_n^{[0]}, H_T} = -γ_n^{[1]}`, preservation of `F̄` under
normalizer flows, single-step Dirac–Bergmann constraint stability equivalence, and a non-vacuous
witness on `singularBenchmarkLagrangian`, under standard Lean axioms.

## Main declarations

- **Pfaff closure, primary constraints, and Lemma 11**: `extDeriv_compContinuousLinearMap_fderiv`,
  `extDeriv_mem_pfaffIdeal_of_kerLegendrePullback`, `exists_local_primaryConstraint_symm_bridge`,
  `pushforward_normalizer_eq_tangent_primaryConstraint`, `exists_vertNullNormalizer_pushforward_eq`,
  `flowHTVecSet_subset_tangent_primaryConstraint`.
- **Canonical extension and total Hamiltonian `H_T`**:
  `pushforward_energySolution_sub_hamiltonianVectorField_mem_prim`,
  `exists_local_pushforward_energySolution_sub_hamiltonianVectorField_mem_prim`,
  `exists_extension_hamiltonianVectorField_eq`, `totalHamiltonian`, `totalHamiltonian_def`,
  `totalHamiltonian_apply`, `fderiv_totalHamiltonian_on_primaryConstraint`,
  `hamiltonianVectorField_totalHamiltonian_on_primaryConstraint`,
  `soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`,
  `totalHamiltonian_index_typo_counterexample`.
- **Dirac–Bergmann stability equivalence and benchmark**:
  `mul_poissonBracket_primaryConstraint_totalHamiltonian`,
  `poissonBracket_primaryConstraint_eq_zero_iff_firstOrderConstraint`,
  `fderiv_projFun_pushforward_eq`, `poissonBracket_projFun_totalHamiltonian_eq`,
  `isVertNullInvariantFunOn_fderiv_normalizer`, `constraintStability_step_equivalence`,
  `singularBenchmarkLagrangian_passage_witness`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section IV
(lines 2178–2376):
- Closure of `Pf(Prim^♭)`, primary constraints `γ₀`, and Lemma 11 (`\label{T-P}`, lines
  2178–2247).
- `Sol̄` and total Hamiltonian `H_T` (Eqs. (106), (108), lines 2248–2292).
- Equivalence of the Lagrangian constraint algorithm and canonical Hamiltonian stability analysis
  (lines 2293–2376).

## Formalization notes

- Eq. (108) (line 2279) prints `H_T = H_C + ∑_{m=1}^{N₀} u^m f_n γ_m^{[0]}` with index
  `f_n` instead of `f_m`; `totalHamiltonian` uses the corrected factor `f_m` required for
  Eq. (106), and `totalHamiltonian_index_typo_counterexample` refutes the literal `f_n`
  formula on `P_C^{[0]}`.
- In Section IV.B.3 (line 2301), the paper writes `{H_T, γ_n^{[0]}} = 0` for the time derivative
  `dγ_n^{[0]}/dt`; under `TauCeti`'s sign convention `ω.poissonBracket F G = ω(X_F, X_G) = dF(X_G)`,
  this equals `Ω_can.poissonBracket (γ₀ n) H_T` (`= -Ω_can.poissonBracket H_T (γ₀ n)`).
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

private theorem fderiv_comp_linearLegendreMap_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {u : E × E} (hu : u ∈ U) (hL2 : ContDiffAt ℝ 2 L u) {g : E × E → F}
    {g_C : E × StrongDual ℝ E → F} (hgC : DifferentiableAt ℝ g_C (linearLegendreMap L u))
    (hg_eq : ∀ x ∈ U, g x = g_C (linearLegendreMap L x)) :
    fderiv ℝ g u =
      (fderiv ℝ g_C (linearLegendreMap L u)).comp (fderiv ℝ (linearLegendreMap L) u) := by
  have hev : g =ᶠ[𝓝 u] g_C ∘ linearLegendreMap L := by
    filter_upwards [hU.mem_nhds hu] with x hx using hg_eq x hx
  have hcomp := (hgC.hasFDerivAt.comp u (hasFDerivAt_linearLegendreMap hL2)).fderiv
  rw [← (hasFDerivAt_linearLegendreMap hL2).fderiv] at hcomp
  exact hev.fderiv_eq.trans hcomp

/-! ### 4. Primary constraints `γ₀`, Lemma 11 (`\label{T-P}`), and `Flow_{H_T}` -/

section PrimaryConstraintsAndLemma11
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback commutes with exterior derivative for `1`-forms along a `C^2` map
(`d(f^* α) = f^*(dα)`). -/
theorem extDeriv_compContinuousLinearMap_fderiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → E₂} {x : E₁}
    (hf : ContDiffAt ℝ 2 f x) {α : E₂ → E₂ [⋀^Fin 1]→L[ℝ] ℝ} (hα : DifferentiableAt ℝ α (f x)) :
    extDeriv (fun y ↦ (α (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv α (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  let sub₂ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E₂) (F := ℝ) (0 : Fin 1)
  let sub₁ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E₁) (F := ℝ) (0 : Fin 1)
  let ev : (E₂ [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] StrongDual ℝ E₂ :=
    sub₂.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hev_app (η : E₂ [⋀^Fin 1]→L[ℝ] ℝ) (w : E₂) : ev η w = η (fun _ ↦ w) := rfl
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt two_ne_zero
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_diff : DifferentiableAt ℝ
      (fun y ↦ (α (f y)).compContinuousLinearMap (fderiv ℝ f y)) x := by
    rw [show (fun y ↦ (α (f y)).compContinuousLinearMap (fderiv ℝ f y)) =
        fun y ↦ sub₁ ((ev (α (f y))).comp (fderiv ℝ f y)) from funext fun y ↦ by
      ext v; change (α (f y)) (⇑(fderiv ℝ f y) ∘ v) = ev (α (f y)) (fderiv ℝ f y (v 0))
      rw [hev_app]; congr 1; ext i; fin_cases i; rfl]
    exact sub₁.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      (((ContinuousLinearMap.compL ℝ E₁ E₂ ℝ).differentiableAt.comp x
        (ev.differentiableAt.comp x (hα.comp x hf1))).clm_apply hdf1)
  have hdα_ev (U₁ U₂ : E₂) :
      fderiv ℝ (fun y ↦ α y (fun _ ↦ U₁)) (f x) U₂ = fderiv ℝ α (f x) U₂ (fun _ ↦ U₁) := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ U₁).hasFDerivAt.comp (f x)
      (ev.hasFDerivAt.comp (f x) hα.hasFDerivAt)
    rw [show (fun y ↦ α y (fun _ ↦ U₁)) = ⇑(ContinuousLinearMap.apply ℝ ℝ U₁) ∘ ⇑ev ∘ α from
      funext fun y ↦ (hev_app (α y) U₁).symm, hc.fderiv]; rfl
  have hval (Z W : E₁) :
      fderiv ℝ (fun y ↦ (α (f y)).compContinuousLinearMap (fderiv ℝ f y) (fun _ ↦ Z)) x W =
        fderiv ℝ α (f x) (fderiv ℝ f x W) (fun _ ↦ fderiv ℝ f x Z) +
          α (f x) (fun _ ↦ fderiv ℝ (fderiv ℝ f) x W Z) := by
    have hprod := (ev.hasFDerivAt.comp x (hα.comp x hf1).hasFDerivAt).clm_apply
      ((ContinuousLinearMap.apply ℝ E₂ Z).hasFDerivAt.comp x hdf1.hasFDerivAt)
    have heq :
        (fun y ↦ (α (f y)).compContinuousLinearMap (fderiv ℝ f y) (fun _ ↦ Z)) =
          fun y ↦ (⇑ev ∘ α ∘ f) y ((⇑(ContinuousLinearMap.apply ℝ E₂ Z) ∘ fderiv ℝ f) y) :=
      funext fun y ↦ by
        change (α (f y)) (⇑(fderiv ℝ f y) ∘ fun _ ↦ Z) = ev (α (f y)) (fderiv ℝ f y Z)
        rw [hev_app]; rfl
    rw [heq, hprod.fderiv, (hα.hasFDerivAt.comp x hf1.hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.apply_apply, hev_app]
    rw [add_comm]
  ext v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hcomp_v :
      (⇑(fderiv ℝ f x) ∘ ![v 0, v 1]) = ![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_v,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hcomp_diff,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hα, hval (v 1) (v 0), hval (v 0) (v 1),
    hdα_ev (fderiv ℝ f x (v 1)) (fderiv ℝ f x (v 0)),
    hdα_ev (fderiv ℝ f x (v 0)) (fderiv ℝ f x (v 1)),
    (hf.isSymmSndFDerivAt (by norm_num)).eq (v 0) (v 1)]
  ring

/-- Closure of `Pf(Prim^♭)`: if `π ∈ kerLegendrePullback 1 L U₀` on an open set `U₀`, `L` is `C^3`
at `u ∈ U₀`, `reducedForceBilin L u = 0`, and `π` is differentiable at `linearLegendreMap L u`,
then `extDeriv π (linearLegendreMap L u) ∈ kerLegendrePullbackAt 2 L u = pfaffIdeal L u 2`. -/
theorem extDeriv_mem_pfaffIdeal_of_kerLegendrePullback [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U₀ : Set (E × E)} (hU₀ : IsOpen U₀) (hL : ContDiffOn ℝ 3 L U₀)
    {π : E × StrongDual ℝ E → (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ}
    (hπ : π ∈ kerLegendrePullback 1 L U₀) {u : E × E} (hu : u ∈ U₀)
    (hF : reducedForceBilin L u = 0)
    (hπ_diff : DifferentiableAt ℝ π (linearLegendreMap L u)) :
    extDeriv π (linearLegendreMap L u) ∈ pfaffIdeal L u 2 ∧
      extDeriv π (linearLegendreMap L u) ∈ kerLegendrePullbackAt 2 L u := by
  have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt (hU₀.mem_nhds hu)
  have hFL2 : ContDiffAt ℝ 2 (linearLegendreMap L) u :=
    contDiffAt_linearLegendreMap hL3 (by norm_num)
  have hev0 : (fun y ↦ (π (linearLegendreMap L y)).compContinuousLinearMap
      (fderiv ℝ (linearLegendreMap L) y)) =ᶠ[𝓝 u] 0 := by
    filter_upwards [hU₀.mem_nhds hu] with y hy
    exact mem_kerLegendrePullbackAt_iff.mp (mem_kerLegendrePullback_iff.mp hπ y hy)
  have hexd : extDeriv (0 : E × E → (E × E) [⋀^Fin 1]→L[ℝ] ℝ) u = 0 := by
    ext v; rw [show (0 : E × E → (E × E) [⋀^Fin 1]→L[ℝ] ℝ) = fun _ ↦ 0 from rfl,
      extDeriv_apply (differentiableAt_const _)]; simp
  have hker : extDeriv π (linearLegendreMap L u) ∈ kerLegendrePullbackAt 2 L u := by
    rw [mem_kerLegendrePullbackAt_iff, ← extDeriv_compContinuousLinearMap_fderiv hFL2 hπ_diff,
      hev0.extDeriv_eq, hexd]
  rw [pfaffIdeal_eq_kerLegendrePullbackAt (hL3.of_le (by norm_num)) hF 2] at *
  exact ⟨hker, hker⟩

private theorem finrank_fiberPrimOneFormSubspace_aux [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {u : E × E} {N₀ : ℕ} (hL2 : ContDiffAt ℝ 2 L u) (hF : reducedForceBilin L u = 0)
    (hrank : Module.finrank ℝ (hessianKer L u) = N₀) :
    Module.finrank ℝ (fiberPrimOneFormSubspace L u) = N₀ := by
  have hdim_range := finrank_range_fderiv_linearLegendreMap hL2
  have horth := (strongDualCotangentSymplecticForm (V := E)).finrank_add_finrank_orthogonal
    (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap)
  rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at horth
  have hNle : N₀ ≤ Module.finrank ℝ E := by rw [← hrank]; exact Submodule.finrank_le _
  have hdim_fib : Module.finrank ℝ (fiberPrimVecSubspace L u) = N₀ := by
    rw [fiberPrimVecSubspace_def,
      map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2 hF]
    rw [hdim_range, hrank] at horth; omega
  rw [fiberPrimOneFormSubspace_def, (Submodule.equivMapOfInjective _
    (bijective_cotangentSymplecticOneFormCLM (E := E)).1 _).finrank_eq.symm, hdim_fib]

private theorem fderiv_linearLegendreMap_lift_adapted [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {u₀ u : E × E} {W : Submodule ℝ E} {projK₀ : E →L[ℝ] hessianKer L u₀}
    {e : OpenPartialHomeomorph (E × E) ((E × StrongDual ℝ W) × hessianKer L u₀)}
    (hL2u : ContDiffAt ℝ 2 L u) (hW : IsCompl (hessianKer L u₀) W)
    (hrank : Module.finrank ℝ (hessianKer L u) = Module.finrank ℝ (hessianKer L u₀))
    (hinv : (fderiv ℝ (adaptedLegendreMap L W projK₀) u).comp
      (fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u)) =
        ContinuousLinearMap.id ℝ ((E × StrongDual ℝ W) × hessianKer L u₀))
    {v : E × StrongDual ℝ E}
    (hv : v ∈ LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) :
    fderiv ℝ (linearLegendreMap L) u
      (fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) (cotangentRestrictCLM W v, 0)) = v := by
  rcases hv with ⟨Z, hZ⟩
  change fderiv ℝ (linearLegendreMap L) u Z = v at hZ
  let X_u := fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) (cotangentRestrictCLM W v, 0)
  have hdΦ := congr_arg (· (cotangentRestrictCLM W v, 0)) hinv
  change fderiv ℝ (adaptedLegendreMap L W projK₀) u X_u = _ at hdΦ
  rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL2u).fderiv] at hdΦ
  have hsurj : Function.Surjective (fderiv ℝ (adaptedLegendreMap L W projK₀) u) := fun z ↦
    ⟨fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) z, congr_arg (· z) hinv⟩
  have hπ_eq : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u (X_u - Z)) = 0 := by
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hdΦ
    have hdΦ₁ : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u X_u) =
        cotangentRestrictCLM W v := congr_arg Prod.fst hdΦ
    rw [map_sub, map_sub, hdΦ₁, hZ, sub_self]
  have hdiff0 := cotangentRestrict_injOn_range_fderiv_linearLegendreMap hL2u hW hrank hsurj hπ_eq
  rw [map_sub] at hdiff0; exact (sub_eq_zero.mp hdiff0).trans hZ

/-- Primary-constraint bridge: on a local chart neighborhood `U₀ ⊆ U` around `u₀`, `(P, G)` is a
local frame of `omegaLKer L u` (Lemma 5 `\label{basis}`) with `G` spanning `vertNullSubspace L u`,
the differentials `dγ₀^i` of the primary constraints `γ₀` form a basis of
`fiberPrimOneFormSubspace L u`, dual to
`Ω_can.hamiltonianVectorField (γ₀ i) = d(FL)_u (P i u)`, and every local
`IsOmegaLBarKerSectionOn` section `Q` expands as `∑ m, A m • dγ₀^m`. -/
theorem exists_local_primaryConstraint_symm_bridge [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (_hU₀ : IsOpen U₀) (W : Submodule ℝ E)
      (V_base : Set (E × StrongDual ℝ W))
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ) (P G : Fin N₀ → E × E → E × E),
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V_base ∧ IsOpen V_cot ∧
      (∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot) ∧
      linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
      (∀ i, ContDiffOn ℝ ∞ (P i) U₀) ∧ (∀ i, ContDiffOn ℝ ∞ (G i) U₀) ∧
      (∀ i, IsOmegaLBarKerSectionOn L U₀ (P i)) ∧ (∀ i, IsVertNullSectionOn L U₀ (G i)) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (fun i ↦ G i u)) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range fun i ↦ G i u) = vertNullSubspace L u) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u) ∧
      (∀ i, ∀ u ∈ U₀, fderiv ℝ (linearLegendreMap L) u (P i u) =
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (γ₀ i)
          (linearLegendreMap L u)) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (fun i ↦
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
          (F := ℝ) (0 : Fin 1)) (fderiv ℝ (γ₀ i) (linearLegendreMap L u)))) ∧
      (∀ u ∈ U₀, ∀ Q : E × E → E × E, DifferentiableOn ℝ Q U₀ → IsOmegaLBarKerSectionOn L U₀ Q →
        ∃ A : Fin N₀ → ℝ,
          cotangentSymplecticOneFormCLM (fderiv ℝ (linearLegendreMap L) u (Q u)) =
            ∑ m : Fin N₀, A m •
              (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
                (F := ℝ) (0 : Fin 1)) (fderiv ℝ (γ₀ m) (linearLegendreMap L u))) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  obtain ⟨W, hW, projK₀, r, e, bK, -, -, γ₀, -, -, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, hderiv_inv, hfiber_null, -, -, hV_base_open, hV_cot_open, -, -, -, -, -, -, -,
      hγ₀_smooth, himg_zero, hγ₀_li, hrange_ker⟩ := exists_local_chart_pkg hU hL_inf hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  have hFL_mem : ∀ u ∈ e.source, linearLegendreMap L u ∈ V_cot := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' e.source := ⟨u, hu, rfl⟩
    rw [himg_zero] at hm; exact hm.1
  let Ω_can := strongDualCotangentSymplecticForm (V := E)
  let X_ham := fun i ↦ Ω_can.hamiltonianVectorField (γ₀ i)
  have hX_ham_smooth : ∀ i, ContDiffOn ℝ ∞ (X_ham i) V_cot := fun i ↦
    contDiffOn_hamiltonianVectorField_of_isOpen Ω_can hV_cot_open (hγ₀_smooth i) (by simp)
  let P : Fin N₀ → E × E → E × E := fun i u ↦
    fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u)
      (cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)), 0)
  let G : Fin N₀ → E × E → E × E := fun i u ↦
    fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) (0, bK i)
  have hdsymm_smooth : ContDiffOn ℝ ∞ (fderiv ℝ e.symm) e.target :=
    he_symm_smooth.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have hΦ_maps : MapsTo (adaptedLegendreMap L W projK₀) e.source e.target := he_coe ▸ e.mapsTo
  have hΦ_src_smooth : ContDiffOn ℝ ∞ (adaptedLegendreMap L W projK₀) e.source :=
    (contDiffOn_adaptedLegendreMap hU W projK₀ hL_inf (by simp)).mono he_src_U
  have hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply
      (((cotangentRestrictCLM W).contDiff.comp_contDiffOn ((hX_ham_smooth i).comp
        ((contDiffOn_linearLegendreMap hU hL_inf (by simp)).mono he_src_U) hFL_mem)).prodMk
          contDiffOn_const)
  have hG_smooth : ∀ i, ContDiffOn ℝ ∞ (G i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply contDiffOn_const
  have hX_orth (i : Fin N₀) (u : E × E) (hu : u ∈ e.source) : X_ham i (linearLegendreMap L u) ∈
      Ω_can.orthogonal (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) :=
    Ω_can.mem_orthogonal_iff'.mpr fun _ hw ↦ by
      rw [Ω_can.apply_hamiltonianVectorField]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hrange_ker u hu ▸ hw) i)
  have hdL_P : ∀ i, ∀ u ∈ e.source,
      fderiv ℝ (linearLegendreMap L) u (P i u) = X_ham i (linearLegendreMap L u) := by
    intro i u hu; have hu_U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    have horth := hX_orth i u hu
    rw [← map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2u (hF u hu_U)]
      at horth
    rcases horth with ⟨Z, _, hZ⟩
    exact fderiv_linearLegendreMap_lift_adapted hL2u hW ((hrank u hu_U).trans (hrank u₀ hu₀).symm)
      (hderiv_inv u hu).1 ⟨Z, hZ⟩
  have hP_ker : ∀ i, ∀ u ∈ e.source, P i u ∈ omegaLKer L u := fun i u hu ↦
    mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ by
      have hL2u : ContDiffAt ℝ 2 L u :=
        (hL_inf.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
      rw [omegaLFlat_apply, lagrangianOmega_eq_pullback_symplectic hL2u, hdL_P i u hu]
      exact Ω_can.mem_orthogonal_iff'.mp (hX_orth i u hu) _ ⟨Y, rfl⟩)
  have hP_bar : ∀ i, IsOmegaLBarKerSectionOn L e.source (P i) := fun i ↦
    isOmegaLBarKerSectionOn_iff.mpr
      ⟨e.open_source, (hP_smooth i).differentiableOn (by simp), hP_ker i,
        fun G'' hGd hG'' u hu ↦
          mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
            (lieBracket_vertNull_mem_of_pushforward_comp e.open_source
              ((hL_inf.of_le (by simp)).mono he_src_U)
              ((hP_smooth i).differentiableOn (by simp))
              hGd hG'' (hdL_P i) hu (((hX_ham_smooth i).contDiffAt (hV_cot_open.mem_nhds
                (hFL_mem u hu))).differentiableAt (by simp)))).1⟩
  have hG_null : ∀ i, IsVertNullSectionOn L e.source (G i) := fun i ↦
    isVertNullSectionOn_iff.mpr fun u hu ↦ by
      have hp := he_target ▸ hΦ_maps hu
      have h1 := hfiber_null _ hp.1 _ hp.2 (bK i)
      have hsymm_u : e.symm (adaptedLegendreMap L W projK₀ u) = u := by
        rw [← he_app]; exact e.left_inv hu
      rwa [Prod.eta (adaptedLegendreMap L W projK₀ u), hsymm_u] at h1
  have hG_li : ∀ u ∈ e.source, LinearIndependent ℝ (fun i ↦ G i u) := fun u hu ↦
    Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp bK.linearIndependent c <| by
        have hdΦG (j : Fin N₀) :
            fderiv ℝ (adaptedLegendreMap L W projK₀) u (G j u) = (0, bK j) :=
          congr_arg (· (0, bK j)) (hderiv_inv u hu).1
        simpa only [map_sum, map_smul, hdΦG, map_zero, Prod.snd_zero, Prod.snd_sum,
          Prod.smul_snd] using
            congr_arg (fun x ↦ (fderiv ℝ (adaptedLegendreMap L W projK₀) u x).2) hc
  have hG_span : ∀ u ∈ e.source,
      Submodule.span ℝ (Set.range fun i ↦ G i u) = vertNullSubspace L u := fun u hu ↦
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
        isVertNullSectionOn_iff.mp (hG_null i) u hu))
      (by rw [finrank_span_eq_card (hG_li u hu), Fintype.card_fin, finrank_vertNullSubspace,
        hrank u (he_src_U hu)])
  have hPG_li : ∀ u ∈ e.source,
      LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u)) := fun u hu ↦ by
    have hL2u : ContDiffAt ℝ 2 L u :=
      (hL_inf.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type] at hc
    have hdL_G (j : Fin N₀) : fderiv ℝ (linearLegendreMap L) u (G j u) = 0 :=
      LinearMap.mem_ker.mp (ker_fderiv_linearLegendreMap hL2u ▸
        isVertNullSectionOn_iff.mp (hG_null j) u hu)
    have hdL_sum : ∑ i, c (Sum.inl i) • X_ham i (linearLegendreMap L u) = 0 := by
      have h1 := congr_arg (fderiv ℝ (linearLegendreMap L) u) hc
      simpa only [Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul, hdL_P _ u hu, hdL_G,
        smul_zero, Finset.sum_const_zero, add_zero, map_zero] using h1
    have hdγ_sum : ∑ i, c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u) = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 := congr_arg (Ω_can.toBilinForm.flip v) hdL_sum
      have hterm (i : Fin N₀) :
          Ω_can.toBilinForm.flip v (c (Sum.inl i) • X_ham i (linearLegendreMap L u)) =
            (c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u)) v := by
        rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul]
        exact congr_arg (c (Sum.inl i) * ·)
          (Ω_can.apply_hamiltonianVectorField (γ₀ i) (linearLegendreMap L u) v)
      simp only [map_sum, map_zero, hterm] at h1
      simpa using h1
    have hc_inl : ∀ i, c (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp
      (hγ₀_li _ (hFL_mem u hu)) (fun i ↦ c (Sum.inl i)) hdγ_sum
    have hc_inr : ∀ j, c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp (hG_li u hu)
      (fun j ↦ c (Sum.inr j)) (by simpa [hc_inl] using hc)
    rintro (i | j); exacts [hc_inl i, hc_inr j]
  have hPG_span : ∀ u ∈ e.source,
      Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u := fun u hu ↦ by
    have hu_U : u ∈ U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i | j, rfl⟩
      · exact hP_ker i u hu
      · exact vertNullSubspace_le_omegaLKer hL2u (isVertNullSectionOn_iff.mp (hG_null j) u hu)
    · rw [finrank_span_eq_card (hPG_li u hu), Fintype.card_sum, Fintype.card_fin,
        (finrank_omegaLKer_eq_two_mul_iff hL2u).mpr (hF u hu_U), hrank u hu_U, two_mul]
  let lieEquiv := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := E × StrongDual ℝ E) (F := ℝ) (0 : Fin 1)).toLinearEquiv
  have hli_fun : ∀ u ∈ e.source, LinearIndependent ℝ (fun i ↦
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
        (F := ℝ) (0 : Fin 1)) (fderiv ℝ (γ₀ i) (linearLegendreMap L u))) := fun u hu ↦
    (hγ₀_li _ (hFL_mem u hu)).map' lieEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr lieEquiv.injective)
  refine ⟨e.source, e.open_source, W, V_base, γ₀, P, G, hu₀_src, he_src_U, hV_base_open,
    hV_cot_open, hγ₀_smooth, himg_zero, hP_smooth, hG_smooth, hP_bar, hG_null, hG_li, hG_span,
    hPG_li, hPG_span, hdL_P, hli_fun, fun u hu Q _ hQ ↦ ?_⟩
  have hL2 : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
  have hmem_one (m : Fin N₀) : (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := E × StrongDual ℝ E) (F := ℝ) (0 : Fin 1))
      (fderiv ℝ (γ₀ m) (linearLegendreMap L u)) ∈ fiberPrimOneFormSubspace L u := by
    rw [← cotangentSymplecticOneFormCLM_hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)]
    change cotangentSymplecticOneFormCLM (X_ham m (linearLegendreMap L u)) ∈ _
    rw [← hdL_P m u hu]
    exact mem_fiberPrimOneFormSubspace_iff.mpr
      ⟨P m u, (isOmegaLBarKerSectionOn_iff.mp (hP_bar m)).2.2.1 u hu, rfl⟩
  have hspan_one : Submodule.span ℝ (Set.range fun m ↦
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
        (F := ℝ) (0 : Fin 1)) (fderiv ℝ (γ₀ m) (linearLegendreMap L u))) =
      fiberPrimOneFormSubspace L u :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem_one))
      (by rw [finrank_span_eq_card (hli_fun u hu), Fintype.card_fin,
        finrank_fiberPrimOneFormSubspace_aux hL2 (hF u (he_src_U hu)) (hrank u (he_src_U hu))])
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan_one ▸
    mem_fiberPrimOneFormSubspace_iff.mpr
      ⟨Q u, (isOmegaLBarKerSectionOn_iff.mp hQ).2.2.1 u hu, rfl⟩) with ⟨A, hA⟩
  exact ⟨A, hA.symm⟩

private theorem exists_local_normalizer_chart [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (W : Submodule ℝ E) (V_base : Set (E × StrongDual ℝ W))
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ)
      (Y : Fin (2 * Module.finrank ℝ E) → E × E → E × E),
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V_base ∧ IsOpen V_cot ∧
      (∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot) ∧
      (∀ A, ContDiffOn ℝ ∞ (Y A) U₀) ∧ (∀ A, IsVertNullNormalizerOn L U₀ (Y A)) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range fun A ↦ Y A u) = ⊤) ∧
      (∀ u ∈ U₀, LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) ∧
      linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
      (∀ X_C : E × StrongDual ℝ E → E × StrongDual ℝ E,
        DifferentiableOn ℝ X_C V_cot →
        (∀ u ∈ U₀, ∀ i,
          fderiv ℝ (γ₀ i) (linearLegendreMap L u) (X_C (linearLegendreMap L u)) = 0) →
        ∃ X : E × E → E × E, DifferentiableOn ℝ X U₀ ∧ IsVertNullNormalizerOn L U₀ X ∧
          ∀ u ∈ U₀, fderiv ℝ (linearLegendreMap L) u (X u) = X_C (linearLegendreMap L u)) := by
  obtain ⟨W, hW, projK₀, r, e, -, -, ψ, γ₀, -, -, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, hderiv_inv, -, -, -, hV_base_open, hV_cot_open, -, -, -, hψ_smooth, -,
      hψ_target, -, hγ₀_smooth, himg_zero, -, hrange_ker⟩ := exists_local_chart_pkg hU hL hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  let Tgt := (E × StrongDual ℝ W) × hessianKer L u₀
  let b_tgt : Module.Basis (Fin (2 * Module.finrank ℝ E)) ℝ Tgt :=
    Module.finBasisOfFinrankEq ℝ Tgt
      (by rw [finrank_adaptedLegendreTarget hW, Module.finrank_prod, two_mul])
  let Y : Fin (2 * Module.finrank ℝ E) → E × E → E × E := fun A u ↦
    fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) (b_tgt A)
  have hΦ_maps : MapsTo (adaptedLegendreMap L W projK₀) e.source e.target := he_coe ▸ e.mapsTo
  have hdsymm_smooth : ContDiffOn ℝ ∞ (fderiv ℝ e.symm) e.target :=
    he_symm_smooth.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have hΦ_smooth : ContDiffOn ℝ ∞ (adaptedLegendreMap L W projK₀) e.source :=
    (contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)).mono he_src_U
  have hY_smooth : ∀ A, ContDiffOn ℝ ∞ (Y A) e.source := fun A ↦
    (hdsymm_smooth.comp hΦ_smooth hΦ_maps).clm_apply contDiffOn_const
  let Ψ : E × StrongDual ℝ W → E × StrongDual ℝ E := fun b ↦ (b.1, ψ b)
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ V_base := contDiff_fst.contDiffOn.prodMk hψ_smooth
  have hpush_Y : ∀ A, ∀ x ∈ e.source,
      fderiv ℝ (linearLegendreMap L) x (Y A x) =
        fderiv ℝ Ψ (cotangentRestrictCLM W (linearLegendreMap L x)) (b_tgt A).1 := by
    intro A x hx; let p := adaptedLegendreMap L W projK₀ x
    have hp_tgt : p ∈ e.target := hΦ_maps hx
    have hsymm_x : e.symm p = x := by dsimp only [p]; rw [← he_app]; exact e.left_inv hx
    have hev : linearLegendreMap L ∘ e.symm =ᶠ[𝓝 p] Ψ ∘ Prod.fst := by
      filter_upwards [e.open_target.mem_nhds hp_tgt] with q hq; exact hψ_target q hq
    have hL2x : ContDiffAt ℝ 2 L x := (hL.contDiffAt (hU.mem_nhds (he_src_U hx))).of_le (by simp)
    have hFL_d : DifferentiableAt ℝ (linearLegendreMap L) (e.symm p) := by
      rw [hsymm_x]; exact (hasFDerivAt_linearLegendreMap hL2x).differentiableAt
    have hsymm_d : DifferentiableAt ℝ e.symm p :=
      (he_symm_smooth.contDiffAt (e.open_target.mem_nhds hp_tgt)).differentiableAt (by simp)
    have hΨ_d : DifferentiableAt ℝ Ψ p.1 :=
      (hΨ_smooth.contDiffAt (hV_base_open.mem_nhds (he_target ▸ hp_tgt).1)).differentiableAt
        (by simp)
    have heq_fd : (fderiv ℝ (linearLegendreMap L) x).comp (fderiv ℝ e.symm p) =
        (fderiv ℝ Ψ p.1).comp (ContinuousLinearMap.fst ℝ _ _) := by
      rw [← hsymm_x, ← (hFL_d.hasFDerivAt.comp p hsymm_d.hasFDerivAt).fderiv, hev.fderiv_eq,
        (hΨ_d.hasFDerivAt.comp p hasFDerivAt_fst).fderiv]
    have hval := congr_arg (fun T : Tgt →L[ℝ] E × StrongDual ℝ E ↦ T (b_tgt A)) heq_fd
    change fderiv ℝ (linearLegendreMap L) x (Y A x) = fderiv ℝ Ψ p.1 (b_tgt A).1 at hval
    simpa [p, adaptedLegendreMap_apply] using hval
  have hY_norm : ∀ A, IsVertNullNormalizerOn L e.source (Y A) := fun A ↦
    isVertNullNormalizerOn_iff.mpr
      ⟨e.open_source, (hY_smooth A).differentiableOn (by simp), fun G hG_diff hG u hu ↦ by
        have h1 : cotangentRestrictCLM W (linearLegendreMap L u) ∈ V_base := by
          simpa [adaptedLegendreMap_apply] using
            (show adaptedLegendreMap L W projK₀ u ∈
              V_base ×ˢ Metric.ball (adaptedLegendreMap L W projK₀ u₀).2 r from
                he_target ▸ hΦ_maps hu).1
        have hF_d : DifferentiableAt ℝ
            (fun s ↦ fderiv ℝ Ψ (cotangentRestrictCLM W s) (b_tgt A).1)
            (linearLegendreMap L u) :=
          DifferentiableAt.comp (linearLegendreMap L u)
            ((((hΨ_smooth.fderiv_of_isOpen hV_base_open (m := ∞) (by simp)).clm_apply
              contDiffOn_const).contDiffAt (hV_base_open.mem_nhds h1)).differentiableAt (by simp))
            (cotangentRestrictCLM W).differentiableAt
        rw [VectorField.lieBracket_swap]
        exact Submodule.neg_mem _ (lieBracket_vertNull_mem_of_pushforward_comp e.open_source
          ((hL.of_le (by simp)).mono he_src_U) ((hY_smooth A).differentiableOn (by simp))
          hG_diff hG (hpush_Y A) hu hF_d)⟩
  have hY_span : ∀ u ∈ e.source, Submodule.span ℝ (Set.range fun A ↦ Y A u) = ⊤ := fun u hu ↦ by
    let b_u := b_tgt.map (LinearEquiv.ofLinearMap
      (fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u)).toLinearMap
      (fderiv ℝ (adaptedLegendreMap L W projK₀) u).toLinearMap
      (LinearMap.ext fun z ↦ congr_arg (· z) (hderiv_inv u hu).2)
      (LinearMap.ext fun z ↦ congr_arg (· z) (hderiv_inv u hu).1))
    exact b_u.span_eq
  have hFL_mem : ∀ u ∈ e.source, linearLegendreMap L u ∈ V_cot := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' e.source := ⟨u, hu, rfl⟩
    rw [himg_zero] at hm; exact hm.1
  refine ⟨e.source, W, V_base, γ₀, Y, e.open_source, hu₀_src, he_src_U, hV_base_open, hV_cot_open,
    hγ₀_smooth, hY_smooth, hY_norm, hY_span, hrange_ker, himg_zero, fun X_C hXC_diff htan ↦ ?_⟩
  let X : E × E → E × E := fun u ↦
    fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u)
      (cotangentRestrictCLM W (X_C (linearLegendreMap L u)), 0)
  have hX_diff : DifferentiableOn ℝ X e.source :=
    ((hdsymm_smooth.comp hΦ_smooth hΦ_maps).differentiableOn (by simp)).clm_apply
      (((cotangentRestrictCLM W).differentiable.comp_differentiableOn
        (hXC_diff.comp (((contDiffOn_linearLegendreMap hU hL (m := 2) (by norm_num)).mono
          he_src_U).differentiableOn two_ne_zero) hFL_mem)).prodMk (differentiableOn_const 0))
  have hpush_X : ∀ u ∈ e.source,
      fderiv ℝ (linearLegendreMap L) u (X u) = X_C (linearLegendreMap L u) := by
    intro u hu; have hu_U := he_src_U hu
    exact fderiv_linearLegendreMap_lift_adapted
      ((hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)) hW
      ((hrank u hu_U).trans (hrank u₀ hu₀).symm) (hderiv_inv u hu).1
      (hrange_ker u hu ▸ (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr (htan u hu i))
  refine ⟨X, hX_diff, isVertNullNormalizerOn_iff.mpr ⟨e.open_source, hX_diff,
    fun G hG_diff hG u hu ↦ by
      rw [VectorField.lieBracket_swap]
      exact Submodule.neg_mem _ (lieBracket_vertNull_mem_of_pushforward_comp e.open_source
        ((hL.of_le (by simp)).mono he_src_U) hX_diff hG_diff hG hpush_X hu
        (hXC_diff.differentiableAt (hV_cot_open.mem_nhds (hFL_mem u hu))))⟩, hpush_X⟩

/-- **Lemma 11 (`\label{T-P}`)** (tangent space equality): on the primary constraint chart domain
`U₀`, `L_*(T̄P_L / G) = range (d(FL)_u) = T_{FL u} P_C^{[0]}` (the common kernel of `dγ₀^i`), and
locally around `u₀` every direction in `⊤` is spanned by smooth `IsVertNullNormalizerOn`
sections. -/
theorem pushforward_normalizer_eq_tangent_primaryConstraint [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (W : Submodule ℝ E) (V_base : Set (E × StrongDual ℝ W))
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ)
      (Y : Fin (2 * Module.finrank ℝ E) → E × E → E × E),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ A, ContDiffOn ℝ ∞ (Y A) U₀) ∧
      (∀ A, IsVertNullNormalizerOn L U₀ (Y A)) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range fun A ↦ Y A u) = ⊤) ∧
      (∀ u ∈ U₀,
        Submodule.map (fderiv ℝ (linearLegendreMap L) u).toLinearMap (⊤ : Submodule ℝ (E × E)) =
          ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) ∧
      (∀ u ∈ U₀, LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) ∧
      (let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
       linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0}) := by
  obtain ⟨U₀, W, V_base, γ₀, Y, hU₀, hu₀_U₀, hU₀_U, -, -, -, hY_s, hY_n, hY_sp, hrg, himg, -⟩ :=
    exists_local_normalizer_chart hU hL hrank hu₀
  exact ⟨U₀, W, V_base, γ₀, Y, hU₀, hu₀_U₀, hU₀_U, hY_s, hY_n, hY_sp,
    fun u hu ↦ by rw [Submodule.map_top]; exact hrg u hu, hrg, himg⟩

/-- Converse of Theorem 8 via Lemma 11 (`\label{T-P}`): on the local chart domain `U₀` around
`u₀`, every differentiable vector field `X_C` on `V_cot` tangent to the primary constraint
submanifold `P_C^{[0]}` lifts to a differentiable `X ∈ T̄P_L` (`IsVertNullNormalizerOn L U₀ X`)
pushing forward to `X_C`. -/
theorem exists_vertNullNormalizer_pushforward_eq [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (W : Submodule ℝ E) (V_base : Set (E × StrongDual ℝ W))
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ),
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V_cot ∧
      linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
      ∀ X_C : E × StrongDual ℝ E → E × StrongDual ℝ E,
        DifferentiableOn ℝ X_C V_cot →
        (∀ u ∈ U₀, ∀ i,
          fderiv ℝ (γ₀ i) (linearLegendreMap L u) (X_C (linearLegendreMap L u)) = 0) →
        ∃ X : E × E → E × E, DifferentiableOn ℝ X U₀ ∧ IsVertNullNormalizerOn L U₀ X ∧
          ∀ u ∈ U₀, fderiv ℝ (linearLegendreMap L) u (X u) = X_C (linearLegendreMap L u) := by
  obtain ⟨U₀, W, V_base, γ₀, -, hU₀, hu₀_U₀, hU₀_U, -, hV_cot, -, -, -, -, -, himg, hlift⟩ :=
    exists_local_normalizer_chart hU hL hrank hu₀
  exact ⟨U₀, W, V_base, γ₀, hU₀, hu₀_U₀, hU₀_U, hV_cot, himg, hlift⟩

/-- Every `X_C ∈ flowHTVecSet L U (FL u)` is tangent to `P_C^{[0]}` along `U₀`, and integral curves
of `X_EL` inside `U₀` push forward to integral curves of `X_C` lying on `P_C^{[0]}`. -/
theorem flowHTVecSet_subset_tangent_primaryConstraint [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U U₀ : Set (E × E)} {V_cot : Set (E × StrongDual ℝ E)} {N₀ N₁ : ℕ}
    (hL : IsAlmostRegularLagrangianOn L U N₀) (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ U)
    {γ₀ : Fin N₁ → E × StrongDual ℝ E → ℝ} (hV_cot : IsOpen V_cot)
    (hγ₀_diff : ∀ i, DifferentiableOn ℝ (γ₀ i) V_cot)
    (himg : linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0}) :
    (∀ u ∈ U₀, ∀ X_C ∈ flowHTVecSet L U (linearLegendreMap L u),
      ∀ i, fderiv ℝ (γ₀ i) (linearLegendreMap L u) X_C = 0) ∧
    (∀ {X_EL : E × E → E × E} {I : Set ℝ} {q : ℝ → E × E},
      DifferentiableOn ℝ X_EL U → IsVertNullNormalizerOn L U X_EL →
      (∀ t ∈ I, q t ∈ U₀) → (∀ t ∈ I, HasDerivAt q (X_EL (q t)) t) →
      (∀ t ∈ I, HasDerivAt (linearLegendreMap L ∘ q)
        (legendreProjectedVec L U X_EL (linearLegendreMap L (q t))) t) ∧
      (∀ t ∈ I, linearLegendreMap L (q t) ∈ {s ∈ V_cot | ∀ i, γ₀ i s = 0})) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, -, -, -, -⟩
  refine ⟨fun u hu X_C hXC i ↦ ?_,
    fun {X_EL I q} hXd hnorm hqI hqderiv ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [mem_flowHTVecSet_iff] at hXC
    rcases hXC with ⟨X_EL, hXd, _, hnorm, hXC⟩
    have hL2 : ContDiffAt ℝ 2 L u :=
      (hL_inf.contDiffAt (hU.mem_nhds (hU₀_sub hu))).of_le (by simp)
    rw [hXC, legendreProjectedVec_comp_linearLegendreMap
      ((isLegendreProjectableVecOn_iff_isVertNullNormalizerOn hL hXd).mpr hnorm) (hU₀_sub hu)]
    have hs_mem : linearLegendreMap L u ∈ linearLegendreMap L '' U₀ := ⟨u, hu, rfl⟩
    rw [himg] at hs_mem
    have h0 := fderiv_comp_linearLegendreMap_eq hU₀ hu hL2
      ((hγ₀_diff i).differentiableAt (hV_cot.mem_nhds hs_mem.1))
      (g := fun _ : E × E ↦ (0 : ℝ)) fun x hx ↦ by
        have hm : linearLegendreMap L x ∈ linearLegendreMap L '' U₀ := ⟨x, hx, rfl⟩
        rw [himg] at hm; exact (hm.2 i).symm
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv] at h0
    exact congr_arg (fun α : StrongDual ℝ (E × E) ↦ α (X_EL u)) h0.symm
  · have hL2 : ContDiffAt ℝ 2 L (q t) :=
      (hL_inf.contDiffAt (hU.mem_nhds (hU₀_sub (hqI t ht)))).of_le (by simp)
    exact hasDerivAt_linearLegendreMap_comp_legendreProjectedVec
      ((isLegendreProjectableVecOn_iff_isVertNullNormalizerOn hL hXd).mpr hnorm)
      (hU₀_sub (hqI t ht)) hL2 (hqderiv t ht)
  · have hm : linearLegendreMap L (q t) ∈ linearLegendreMap L '' U₀ := ⟨q t, hqI t ht, rfl⟩
    rwa [himg] at hm

end PrimaryConstraintsAndLemma11

/-! ### 5. Canonical Hamiltonian extension, total Hamiltonian `H_T`, and Dirac–Bergmann equivalence
-/

section TotalHamiltonianAndEquivalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any cotangent extension `H_C` of `E ∘ L⁻¹` differentiable at `FL u` with
`reducedForceBilin L u = 0`, the discrepancy between the pushforward of an energy-equation
solution `Xbar` (`β[Xbar](u) = 0`) and `Ω_can.hamiltonianVectorField H_C (FL u)` belongs to
`fiberPrimVecSubspace L u`. -/
theorem pushforward_energySolution_sub_hamiltonianVectorField_mem_prim [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U)
    {Xbar : E × E → E × E} {H_C : E × StrongDual ℝ E → ℝ} {u : E × E} (hu : u ∈ U)
    (hF : reducedForceBilin L u = 0) (hXbar : constraintOneForm L Xbar u = 0)
    (hHC_diff : DifferentiableAt ℝ H_C (linearLegendreMap L u))
    (hHC_eq : ∀ x ∈ U, H_C (linearLegendreMap L x) = lagrangianLinearEnergy L x) :
    fderiv ℝ (linearLegendreMap L) u (Xbar u) -
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H_C
          (linearLegendreMap L u) ∈ fiberPrimVecSubspace L u := by
  let Ω_can := strongDualCotangentSymplecticForm (V := E)
  have hL2 : ContDiffAt ℝ 2 L u := hL.contDiffAt (hU.mem_nhds hu)
  have hcomp := (fderiv_comp_linearLegendreMap_eq hU hu hL2 hHC_diff fun x hx ↦
    (hHC_eq x hx).symm).symm
  rw [fiberPrimVecSubspace_def,
    map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2 hF]
  refine Ω_can.mem_orthogonal_iff'.mpr ?_; rintro _ ⟨Y, rfl⟩
  have h1 : Ω_can (fderiv ℝ (linearLegendreMap L) u (Xbar u))
      (fderiv ℝ (linearLegendreMap L) u Y) = fderiv ℝ (lagrangianLinearEnergy L) u Y := by
    rw [← lagrangianOmega_eq_pullback_symplectic hL2]
    have h0 : constraintOneForm L Xbar u ![Y] = 0 := by rw [hXbar]; rfl
    rw [constraintOneForm_apply, Matrix.cons_val_zero, sub_eq_zero] at h0; exact h0.symm
  have h2 : Ω_can (Ω_can.hamiltonianVectorField H_C (linearLegendreMap L u))
      (fderiv ℝ (linearLegendreMap L) u Y) = fderiv ℝ (lagrangianLinearEnergy L) u Y := by
    rw [Ω_can.apply_hamiltonianVectorField]
    exact congr_arg (fun α : StrongDual ℝ (E × E) ↦ α Y) hcomp
  change Ω_can.toBilinForm (fderiv ℝ (linearLegendreMap L) u (Xbar u) -
    Ω_can.hamiltonianVectorField H_C (linearLegendreMap L u))
    (fderiv ℝ (linearLegendreMap L) u Y) = 0
  rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h1.trans h2.symm)

/-- Local version of `pushforward_energySolution_sub_hamiltonianVectorField_mem_prim` landing in
`primVecSubspace L hU₀ (linearLegendreMap L u)`. -/
theorem exists_local_pushforward_energySolution_sub_hamiltonianVectorField_mem_prim
    [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)} {N₀ : ℕ}
    (hL : IsAlmostRegularLagrangianOn L U N₀) (hF : ∀ u ∈ U, reducedForceBilin L u = 0)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (hU₀ : IsOpen U₀),
      u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsAlmostRegularLagrangianOn L U₀ N₀ ∧
      ∀ {Xbar : E × E → E × E} {H_C : E × StrongDual ℝ E → ℝ} {u : E × E},
        u ∈ firstOrderConstraintSet L U₀ → IsEnergySolutionOn L U₀ Xbar →
        DifferentiableAt ℝ H_C (linearLegendreMap L u) →
        (∀ x ∈ U₀, H_C (linearLegendreMap L x) = lagrangianLinearEnergy L x) →
        fderiv ℝ (linearLegendreMap L) u (Xbar u) -
            (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H_C
              (linearLegendreMap L u) ∈ primVecSubspace L hU₀ (linearLegendreMap L u) := by
  obtain ⟨U₀, hU₀, hu₀_U₀, hU₀_U, hL_U₀, hprim, -⟩ := exists_local_primSubspace_eq_fiber hL hF hu₀
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨_, -, hL_inf, -, -, -, -⟩
  refine ⟨U₀, hU₀, hu₀_U₀, hU₀_U, hL_U₀, fun {Xbar H_C u} hu hXbar hHC_diff hHC_eq ↦ ?_⟩
  have hu0 := (mem_firstOrderConstraintSet_iff.mp hu).1
  rw [hprim u hu0]
  exact pushforward_energySolution_sub_hamiltonianVectorField_mem_prim hU₀
    ((hL_inf.of_le (by simp)).mono hU₀_U) hu0 (hF u (hU₀_U hu0))
    (isEnergySolutionOn_iff.mp hXbar u hu) hHC_diff hHC_eq

/-- Existence of a local `C^n` cotangent Hamiltonian `H_C` extending `canonicalHamiltonian L U`
on `U₀` whose Hamiltonian vector field equals the Legendre pushforward `d(FL)_u (Xbar u)` on
`firstOrderConstraintSet L U₀`, for any `C^n` (`1 ≤ n`) projectable energy solution `Xbar`. -/
theorem exists_extension_hamiltonianVectorField_eq [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {n : ℕ∞} (hn : 1 ≤ n)
    {Xbar : E × E → E × E} (hXbar_smooth : ContDiffOn ℝ n Xbar U)
    (hXbar_sol : IsEnergySolutionOn L U Xbar) (hXbar_norm : IsVertNullNormalizerOn L U Xbar)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (V_cot : Set (E × StrongDual ℝ E)) (H_C : E × StrongDual ℝ E → ℝ),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V_cot ∧ MapsTo (linearLegendreMap L) U₀ V_cot ∧
      ContDiffOn ℝ n H_C V_cot ∧
      (∀ u ∈ U₀, H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u) ∧
      (∀ u ∈ U₀, H_C (linearLegendreMap L u) =
        canonicalHamiltonian L U (linearLegendreMap L u)) ∧
      (∀ u ∈ firstOrderConstraintSet L U₀,
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H_C
          (linearLegendreMap L u) = fderiv ℝ (linearLegendreMap L) u (Xbar u)) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  obtain ⟨W, hW, projK₀, r, e, bK, σ, ψ, -, -, -, -, hu₀_src, he_src_U, -, -, -, -, -, -,
      hV_base_open, hV_cot_open, hσ_smooth, hσ_maps, hσ_sec, hψ_smooth, -, -, himg_graph,
      -, -, -, -⟩ := exists_local_chart_pkg hU hL_inf hrank hu₀
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  have hmaps : MapsTo (linearLegendreMap L) e.source V_cot := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' e.source := ⟨u, hu, rfl⟩
    rw [himg_graph] at hm; exact hm.1
  let γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ := fun i ↦ localPrimaryConstraintFun ψ (bK i : E)
  have hγ₀_eq (i : Fin N₀) : γ₀ i = fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E) :=
    funext (localPrimaryConstraintFun_def ψ (bK i : E))
  have hγ₀_smooth : ∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot := fun i ↦ by
    rw [hγ₀_eq i]
    exact (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).contDiff.comp_contDiffOn
      (contDiff_snd.contDiffOn.sub (hψ_smooth.comp (cotangentRestrictCLM W).contDiff.contDiffOn
        fun _ hs ↦ hs))
  have hγ₀_zero : ∀ u ∈ e.source, ∀ i, γ₀ i (linearLegendreMap L u) = 0 := fun u hu i ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' e.source := ⟨u, hu, rfl⟩
    rw [himg_graph] at hm; rw [hγ₀_eq i]; dsimp; rw [hm.2, sub_self]; simp
  let η_dual : Fin N₀ → StrongDual ℝ E := fun j ↦
    (bK.coord j).toContinuousLinearMap.comp
      ((hessianKer L u₀).projectionOnto W hW).toContinuousLinearMap
  have hdual : ∀ s ∈ V_cot, ∀ i j : Fin N₀,
      fderiv ℝ (γ₀ i) s (0, η_dual j) = if i = j then 1 else 0 := fun s hs i j ↦ by
    have hηW : (η_dual j).comp W.subtypeL = 0 := by
      ext ⟨w, hw⟩; simp [η_dual, LinearMap.mem_ker.mp
        (by rw [Submodule.ker_projectionOnto hW]; exact hw)]
    have hcw : cotangentRestrictCLM W (0, η_dual j) = 0 := by
      rw [cotangentRestrictCLM_apply]; exact Prod.ext rfl hηW
    have hψ_at := (hψ_smooth.contDiffAt (hV_base_open.mem_nhds hs)).differentiableAt (by simp)
    have hγ_hd := (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).hasFDerivAt.comp s
      (hasFDerivAt_snd.sub (hψ_at.hasFDerivAt.comp s (cotangentRestrictCLM W).hasFDerivAt))
    rw [hγ₀_eq i, show (fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E)) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (bK i : E)) ∘ (Prod.snd - ψ ∘ ⇑(cotangentRestrictCLM W))
        from rfl, hγ_hd.fderiv]
    simp only [comp_apply, sub_apply, coe_snd', apply_apply, hcw, map_zero, sub_zero]
    change bK.coord j ((hessianKer L u₀).projectionOnto W hW (bK i)) = _
    rw [Submodule.projectionOnto_apply_left hW (bK i), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hrange_ker : ∀ u ∈ e.source,
      LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := fun u hu ↦ by
    have hL2u : ContDiffAt ℝ 2 L u :=
      (hL_inf.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨Y, rfl⟩; refine (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr ?_
      have h0 := fderiv_comp_linearLegendreMap_eq e.open_source hu hL2u
        (((hγ₀_smooth i).contDiffAt (hV_cot_open.mem_nhds (hmaps hu))).differentiableAt
          (by simp)) (g := fun _ : E × E ↦ (0 : ℝ)) fun x hx ↦ (hγ₀_zero x hx i).symm
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv] at h0
      exact congr_arg (fun α : StrongDual ℝ (E × E) ↦ α Y) h0.symm) ?_
    let ev : (E × StrongDual ℝ E) →ₗ[ℝ] (Fin N₀ → ℝ) :=
      LinearMap.pi fun i ↦ (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap
    have hsurj : Function.Surjective ev := fun y ↦ ⟨(0, ∑ j, y j • η_dual j), funext fun i ↦ by
      change ((fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap.comp
        (LinearMap.inr ℝ E (StrongDual ℝ E))) (∑ j, y j • η_dual j) = y i
      simp [map_sum, hdual _ (hmaps hu) i]⟩
    have hker_ev : LinearMap.ker ev =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := by
      ext v; simp [ev, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
      hker_ev, Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at hrn
    have hrn_dL := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (linearLegendreMap L) u).toLinearMap
    rw [ker_fderiv_linearLegendreMap hL2u, finrank_vertNullSubspace, hrank u (he_src_U hu),
      Module.finrank_prod] at hrn_dL; omega
  have hE_inf : ContDiffOn ℝ ∞ (lagrangianLinearEnergy L) U := by
    rw [show lagrangianLinearEnergy L = fun x : E × E ↦ (linearLegendreMap L x).2 x.2 - L x from
      funext (lagrangianLinearEnergy_def L)]
    exact ((contDiff_snd.comp_contDiffOn (contDiffOn_linearLegendreMap hU hL_inf
      (by simp))).clm_apply contDiffOn_snd).sub hL_inf
  let σ_cot : E × StrongDual ℝ E → E × E := fun s ↦ σ (cotangentRestrictCLM W s)
  have hσ_cot_smooth : ContDiffOn ℝ ∞ σ_cot V_cot :=
    hσ_smooth.comp (cotangentRestrictCLM W).contDiff.contDiffOn (fun _ hs ↦ hs)
  have hσ_cot_maps : MapsTo σ_cot V_cot U := fun s hs ↦ he_src_U (hσ_maps hs)
  let H_C₀ : E × StrongDual ℝ E → ℝ := fun s ↦ lagrangianLinearEnergy L (σ_cot s)
  have hHC₀_inf : ContDiffOn ℝ ∞ H_C₀ V_cot := hE_inf.comp hσ_cot_smooth hσ_cot_maps
  have hHC₀_eq : ∀ u ∈ e.source, H_C₀ (linearLegendreMap L u) = lagrangianLinearEnergy L u :=
    fun u hu ↦ isLegendreProjectableFunOn_iff.mp
      (isLegendreProjectableFunOn_lagrangianLinearEnergy hL) _
      (he_src_U (hσ_maps (hmaps hu))) u (he_src_U hu) (hσ_sec u hu)
  let Ω_can := strongDualCotangentSymplecticForm (V := E)
  let X_push : E × StrongDual ℝ E → E × StrongDual ℝ E :=
    fun s ↦ fderiv ℝ (linearLegendreMap L) (σ_cot s) (Xbar (σ_cot s))
  have hdFL_inf := (contDiffOn_linearLegendreMap hU hL_inf (m := ∞) (by simp)).fderiv_of_isOpen hU
    (m := ∞) (by simp)
  have hn_inf : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hn_ne : (n : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (WithTop.coe_le_coe.mpr hn))
  have hX_push_smooth : ContDiffOn ℝ n X_push V_cot :=
    ((hdFL_inf.of_le hn_inf).comp (hσ_cot_smooth.of_le hn_inf) hσ_cot_maps).clm_apply
      (hXbar_smooth.comp (hσ_cot_smooth.of_le hn_inf) hσ_cot_maps)
  have hXHC₀_inf : ContDiffOn ℝ ∞ (Ω_can.hamiltonianVectorField H_C₀) V_cot :=
    contDiffOn_hamiltonianVectorField_of_isOpen Ω_can hV_cot_open hHC₀_inf (by simp)
  let a : Fin N₀ → E × StrongDual ℝ E → ℝ := fun m s ↦
    Ω_can (X_push s - Ω_can.hamiltonianVectorField H_C₀ s) (0, η_dual m)
  have ha_smooth : ∀ m, ContDiffOn ℝ n (a m) V_cot := fun m ↦
    ((Ω_can.toBilinForm.toContinuousBilinearMap.flip (0, η_dual m)).contDiff.comp_contDiffOn
      (hX_push_smooth.sub (hXHC₀_inf.of_le hn_inf)))
  let H_C : E × StrongDual ℝ E → ℝ := fun s ↦ H_C₀ s + ∑ m : Fin N₀, a m s * γ₀ m s
  have hHC_smooth : ContDiffOn ℝ n H_C V_cot := (hHC₀_inf.of_le hn_inf).add
    (ContDiffOn.sum fun m _ ↦ (ha_smooth m).mul ((hγ₀_smooth m).of_le hn_inf))
  have hHC_eq : ∀ u ∈ e.source, H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u :=
    fun u hu ↦ by simp [H_C, hγ₀_zero u hu, hHC₀_eq u hu]
  have hX_push_eq : ∀ u ∈ e.source, X_push (linearLegendreMap L u) =
      fderiv ℝ (linearLegendreMap L) u (Xbar u) := fun u hu ↦
    isLegendreProjectableVecOn_iff.mp ((isLegendreProjectableVecOn_iff_isVertNullNormalizerOn hL
      (hXbar_smooth.differentiableOn hn_ne)).mpr hXbar_norm) _
      (he_src_U (hσ_maps (hmaps hu))) u (he_src_U hu) (hσ_sec u hu)
  refine ⟨e.source, V_cot, H_C, e.open_source, hu₀_src, he_src_U, hV_cot_open, hmaps, hHC_smooth,
    hHC_eq, fun u hu ↦ (hHC_eq u hu).trans
      (canonicalHamiltonian_comp_linearLegendreMap hL (he_src_U hu)).symm, fun u hu ↦ ?_⟩
  rcases mem_firstOrderConstraintSet_iff.mp hu with ⟨hu_src, hcon⟩
  have hnhds_s := hV_cot_open.mem_nhds (hmaps hu_src)
  have hHC₀_d := (hHC₀_inf.contDiffAt hnhds_s).differentiableAt (by simp)
  have ha_d (m : Fin N₀) := ((ha_smooth m).contDiffAt hnhds_s).differentiableAt hn_ne
  have hγ_d (m : Fin N₀) := ((hγ₀_smooth m).contDiffAt hnhds_s).differentiableAt (by simp)
  have hfd_HC : fderiv ℝ H_C (linearLegendreMap L u) =
      fderiv ℝ H_C₀ (linearLegendreMap L u) +
        ∑ m : Fin N₀, a m (linearLegendreMap L u) • fderiv ℝ (γ₀ m) (linearLegendreMap L u) := by
    have hterm (m : Fin N₀) (_ : m ∈ (Finset.univ : Finset (Fin N₀))) :
        HasFDerivAt (fun s ↦ a m s * γ₀ m s)
          (a m (linearLegendreMap L u) • fderiv ℝ (γ₀ m) (linearLegendreMap L u))
          (linearLegendreMap L u) :=
      ((ha_d m).hasFDerivAt.mul (hγ_d m).hasFDerivAt).congr_fderiv
        (by simp [hγ₀_zero u hu_src m])
    rw [show H_C = H_C₀ + ∑ m : Fin N₀, fun s ↦ a m s * γ₀ m s from
      funext fun s ↦ by simp [H_C]]
    exact (hHC₀_d.hasFDerivAt.add (HasFDerivAt.sum hterm)).fderiv
  have hX_HC_eq : Ω_can.hamiltonianVectorField H_C (linearLegendreMap L u) =
      Ω_can.hamiltonianVectorField H_C₀ (linearLegendreMap L u) +
        ∑ m : Fin N₀, a m (linearLegendreMap L u) •
          Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u) := by
    rw [eq_comm, Ω_can.eq_hamiltonianVectorField_iff]; intro v
    rw [hfd_HC]; simp [map_add, map_sum, map_smul, Ω_can.apply_hamiltonianVectorField]
  let D := fderiv ℝ (linearLegendreMap L) u (Xbar u) -
    Ω_can.hamiltonianVectorField H_C₀ (linearLegendreMap L u)
  have hD_orth : D ∈ Ω_can.orthogonal
      (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) := by
    have hL2u : ContDiffAt ℝ 2 L u :=
      (hL_inf.contDiffAt (hU.mem_nhds (he_src_U hu_src))).of_le (by simp)
    rw [← map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2u
      (hF u (he_src_U hu_src)), ← fiberPrimVecSubspace_def]
    exact pushforward_energySolution_sub_hamiltonianVectorField_mem_prim e.open_source
      ((hL_inf.of_le (by simp)).mono he_src_U) hu_src (hF u (he_src_U hu_src))
      (isEnergySolutionOn_iff.mp hXbar_sol u
        (mem_firstOrderConstraintSet_iff.mpr ⟨he_src_U hu_src, hcon⟩)) hHC₀_d hHC₀_eq
  have hD_sum : D = ∑ m : Fin N₀, a m (linearLegendreMap L u) •
      Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u) := by
    refine eq_of_sub_eq_zero (Ω_can.separatingLeft _ fun v ↦ ?_)
    let w := v - ∑ j : Fin N₀, fderiv ℝ (γ₀ j) (linearLegendreMap L u) v • (0, η_dual j)
    have hw_ker (i : Fin N₀) : fderiv ℝ (γ₀ i) (linearLegendreMap L u) w = 0 := by
      dsimp only [w]; rw [map_sub, map_sum]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [map_smul, hdual _ (hmaps hu_src) i j]; simp [hj.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [map_smul, hdual _ (hmaps hu_src) i i]; simp
    have hv_eq : v = w + ∑ j : Fin N₀, fderiv ℝ (γ₀ j) (linearLegendreMap L u) v • (0, η_dual j) :=
      by simp [w]
    have hDw : Ω_can.toBilinForm D w = 0 := Ω_can.mem_orthogonal_iff'.mp hD_orth w
      (hrange_ker u hu_src ▸ (Submodule.mem_iInf _).mpr fun i ↦ hw_ker i)
    have hXγw (m : Fin N₀) :
        Ω_can (Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)) w = 0 := by
      rw [Ω_can.apply_hamiltonianVectorField, hw_ker m]
    have hsum_j (j : Fin N₀) :
        Ω_can.toBilinForm (∑ m : Fin N₀, a m (linearLegendreMap L u) •
          Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)) (0, η_dual j) =
          Ω_can.toBilinForm D (0, η_dual j) := by
      change Ω_can (∑ m : Fin N₀, a m (linearLegendreMap L u) •
        Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)) (0, η_dual j) =
        Ω_can D (0, η_dual j)
      simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Ω_can.apply_hamiltonianVectorField, hdual _ (hmaps hu_src),
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [a, D, hX_push_eq u hu_src]
    have hsum_w : Ω_can.toBilinForm (∑ m : Fin N₀, a m (linearLegendreMap L u) •
        Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)) w = 0 := by
      change Ω_can _ w = 0; simp [hXγw]
    let S := ∑ m : Fin N₀, a m (linearLegendreMap L u) •
      Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L u)
    change Ω_can.toBilinForm (D - S) v = 0
    rw [map_sub, LinearMap.sub_apply, hv_eq, map_add, map_add, hDw, hsum_w, zero_add, zero_add,
      map_sum, map_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact congr_arg (fderiv ℝ (γ₀ j) (linearLegendreMap L u) v * ·) (hsum_j j).symm
  rw [hX_HC_eq, ← hD_sum]; simp [D]

/-- Total Hamiltonian `H_T = H_C + ∑ m, u_C^m * f_m * γ_m^{[0]}` (corrected Eq. (108)). -/
noncomputable def totalHamiltonian {V : Type*} {N₀ : ℕ} (H_C : V → ℝ)
    (u_C f γ₀ : Fin N₀ → V → ℝ) (s : V) : ℝ :=
  H_C s + ∑ m : Fin N₀, u_C m s * f m s * γ₀ m s

theorem totalHamiltonian_def {V : Type*} {N₀ : ℕ} (H_C : V → ℝ)
    (u_C f γ₀ : Fin N₀ → V → ℝ) (s : V) :
    totalHamiltonian H_C u_C f γ₀ s = H_C s + ∑ m : Fin N₀, u_C m s * f m s * γ₀ m s := by rfl

@[simp, grind =]
theorem totalHamiltonian_apply {V : Type*} {N₀ : ℕ} (H_C : V → ℝ)
    (u_C f γ₀ : Fin N₀ → V → ℝ) (s : V) :
    totalHamiltonian H_C u_C f γ₀ s = H_C s + ∑ m : Fin N₀, u_C m s * f m s * γ₀ m s := by rfl

/-- Differential of `totalHamiltonian` at a primary-constraint point `s` (`∀ m, γ₀ m s = 0`):
`dH_T(s) = dH_C(s) + ∑ m, (u_C^m(s) * f_m(s)) • dγ₀^m(s)`. -/
theorem fderiv_totalHamiltonian_on_primaryConstraint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {N₀ : ℕ} {H_C : V → ℝ} {u_C f γ₀ : Fin N₀ → V → ℝ} {s : V}
    (hHC : DifferentiableAt ℝ H_C s) (hu_C : ∀ m, DifferentiableAt ℝ (u_C m) s)
    (hf : ∀ m, DifferentiableAt ℝ (f m) s) (hγ₀ : ∀ m, DifferentiableAt ℝ (γ₀ m) s)
    (hprim : ∀ m, γ₀ m s = 0) :
    fderiv ℝ (totalHamiltonian H_C u_C f γ₀) s =
      fderiv ℝ H_C s + ∑ m : Fin N₀, (u_C m s * f m s) • fderiv ℝ (γ₀ m) s := by
  have hterm (m : Fin N₀) (_ : m ∈ (Finset.univ : Finset (Fin N₀))) :
      HasFDerivAt (fun y ↦ u_C m y * f m y * γ₀ m y)
        ((u_C m s * f m s) • fderiv ℝ (γ₀ m) s) s :=
    (((hu_C m).hasFDerivAt.mul (hf m).hasFDerivAt).mul (hγ₀ m).hasFDerivAt).congr_fderiv
      (by simp [hprim m])
  rw [show totalHamiltonian H_C u_C f γ₀ =
      H_C + ∑ m : Fin N₀, fun y ↦ u_C m y * f m y * γ₀ m y from
    funext fun y ↦ by simp [totalHamiltonian_apply]]
  exact (hHC.hasFDerivAt.add (HasFDerivAt.sum hterm)).fderiv

/-- Hamiltonian vector field of `totalHamiltonian` on `P_C^{[0]}`:
`X_{H_T}(s) = X_{H_C}(s) + ∑ m, (u_C^m(s) * f_m(s)) • X_{γ₀^m}(s)`. -/
theorem hamiltonianVectorField_totalHamiltonian_on_primaryConstraint {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Ω : SymplecticForm V)
    {N₀ : ℕ} {H_C : V → ℝ} {u_C f γ₀ : Fin N₀ → V → ℝ} {s : V}
    (hHC : DifferentiableAt ℝ H_C s) (hu_C : ∀ m, DifferentiableAt ℝ (u_C m) s)
    (hf : ∀ m, DifferentiableAt ℝ (f m) s) (hγ₀ : ∀ m, DifferentiableAt ℝ (γ₀ m) s)
    (hprim : ∀ m, γ₀ m s = 0) :
    Ω.hamiltonianVectorField (totalHamiltonian H_C u_C f γ₀) s =
      Ω.hamiltonianVectorField H_C s +
        ∑ m : Fin N₀, (u_C m s * f m s) • Ω.hamiltonianVectorField (γ₀ m) s := by
  rw [eq_comm, Ω.eq_hamiltonianVectorField_iff]; intro v
  rw [fderiv_totalHamiltonian_on_primaryConstraint hHC hu_C hf hγ₀ hprim]
  simp [map_add, map_sum, map_smul, Ω.apply_hamiltonianVectorField]

/-- Pushforward equivalence Eq. (106) and `Flow_{H_T}` / `Flow_{H_T}^♭` diagram:
for `X_EL = Xbar + ∑ m, u_coeff m • P m + G₀` with `d(FL)_u(Xbar u) = X_{H_C}(FL u)`,
`d(FL)_u(P m u) = f m (FL u) • X_{γ₀ m}(FL u)`, `G₀ u ∈ G(u)`, and `u_coeff m u = u_C m (FL u)`,
when `γ₀ m ∘ FL = 0` and `H_C ∘ FL = E` on open `U`, we have `d(FL)_u(X_EL u) = X_{H_T}(FL u)`,
`ω^♭(X_{H_T}) = dH_T`, and `(FL)^* (ω^♭(X_{H_T})) = dE`. -/
theorem soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian [FiniteDimensional ℝ E]
    {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) {u : E × E} (hu : u ∈ U)
    (hL2 : ContDiffAt ℝ 2 L u) {Xbar G₀ : E × E → E × E} {P : Fin N₀ → E × E → E × E}
    {u_coeff : Fin N₀ → E × E → ℝ} {H_C : E × StrongDual ℝ E → ℝ}
    {u_C f γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ}
    (hXbar : fderiv ℝ (linearLegendreMap L) u (Xbar u) =
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H_C
        (linearLegendreMap L u))
    (hP : ∀ m, fderiv ℝ (linearLegendreMap L) u (P m u) =
      f m (linearLegendreMap L u) •
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (γ₀ m)
          (linearLegendreMap L u))
    (hG₀ : G₀ u ∈ vertNullSubspace L u)
    (hu_eq : ∀ m, u_coeff m u = u_C m (linearLegendreMap L u))
    (hHC : DifferentiableAt ℝ H_C (linearLegendreMap L u))
    (hu_C : ∀ m, DifferentiableAt ℝ (u_C m) (linearLegendreMap L u))
    (hf : ∀ m, DifferentiableAt ℝ (f m) (linearLegendreMap L u))
    (hγ₀ : ∀ m, DifferentiableAt ℝ (γ₀ m) (linearLegendreMap L u))
    (hprim_on : ∀ x ∈ U, ∀ m, γ₀ m (linearLegendreMap L x) = 0)
    (hHC_eq : ∀ x ∈ U, H_C (linearLegendreMap L x) = lagrangianLinearEnergy L x) :
    let X_EL := Xbar + (fun x ↦ ∑ m : Fin N₀, u_coeff m x • P m x) + G₀
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u) ∧
    cotangentSymplecticOneFormCLM (fderiv ℝ (linearLegendreMap L) u (X_EL u)) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
        (F := ℝ) (0 : Fin 1))
        (fderiv ℝ H_C (linearLegendreMap L u) +
          ∑ m : Fin N₀, (u_C m (linearLegendreMap L u) * f m (linearLegendreMap L u)) •
            fderiv ℝ (γ₀ m) (linearLegendreMap L u)) ∧
    (cotangentSymplecticOneFormCLM
      (Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u))).compContinuousLinearMap
        (fderiv ℝ (linearLegendreMap L) u) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        (fderiv ℝ (lagrangianLinearEnergy L) u) := by
  intro X_EL H_T Ω_can
  have hprim : ∀ m, γ₀ m (linearLegendreMap L u) = 0 := hprim_on u hu
  have hG0 : fderiv ℝ (linearLegendreMap L) u (G₀ u) = 0 :=
    LinearMap.mem_ker.mp (by rw [ker_fderiv_linearLegendreMap hL2]; exact hG₀)
  have hpush : fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u) := by
    rw [show X_EL u = Xbar u + (∑ m : Fin N₀, u_coeff m u • P m u) + G₀ u from rfl,
      map_add, map_add, map_sum, hG0, add_zero, hXbar,
      hamiltonianVectorField_totalHamiltonian_on_primaryConstraint Ω_can hHC hu_C hf hγ₀ hprim]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, hP m, hu_eq m, smul_smul]
  refine ⟨hpush, by rw [hpush, cotangentSymplecticOneFormCLM_hamiltonianVectorField,
    fderiv_totalHamiltonian_on_primaryConstraint hHC hu_C hf hγ₀ hprim], ?_⟩
  have hHT_d : DifferentiableAt ℝ H_T (linearLegendreMap L u) := by
    rw [show H_T = fun y ↦ H_C y + ∑ m : Fin N₀, u_C m y * f m y * γ₀ m y from
      funext (totalHamiltonian_def H_C u_C f γ₀)]
    exact hHC.add (DifferentiableAt.fun_sum fun m _ ↦ ((hu_C m).mul (hf m)).mul (hγ₀ m))
  have hcomp := (fderiv_comp_linearLegendreMap_eq hU hu hL2 hHT_d
    (g := lagrangianLinearEnergy L) fun x hx ↦ by
    simp [H_T, hprim_on x hx, hHC_eq x hx]).symm
  rw [cotangentSymplecticOneFormCLM_hamiltonianVectorField]
  ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply]
  exact congr_arg (fun α : StrongDual ℝ (E × E) ↦ α (v 0)) hcomp

/-- Erratum / Counterexample for Eq. (108) (line 2279): on `E = ℝ × ℝ` with `L = 0`,
`N₀ = 2`, `γ₀ 0 s = s.2 (1, 0)`, `γ₀ 1 s = s.2 (0, 1)`, `f 0 = 1`, `f 1 = 2`, and `u_C = 1`,
the corrected total Hamiltonian `H_T = H_C + ∑ m, u_C^m f_m γ₀^m` satisfies Eq. (106),
whereas the literal printed formula `H_C + ∑ m, u_C^m f_n γ₀^m` (for either fixed `n : Fin 2`)
has a different differential on `P_C^{[0]}` and fails Eq. (106). -/
theorem totalHamiltonian_index_typo_counterexample :
    let E := ℝ × ℝ
    let L : E × E → ℝ := fun _ ↦ 0
    let H_C : E × StrongDual ℝ E → ℝ := fun _ ↦ 0
    let γ₀ : Fin 2 → E × StrongDual ℝ E → ℝ :=
      ![fun s ↦ s.2 (1, 0), fun s ↦ s.2 (0, 1)]
    let f : Fin 2 → E × StrongDual ℝ E → ℝ := ![fun _ ↦ 1, fun _ ↦ 2]
    let u_C : Fin 2 → E × StrongDual ℝ E → ℝ := fun _ _ ↦ 1
    let P : Fin 2 → E × E → E × E := ![fun _ ↦ ((1, 0), (0, 0)), fun _ ↦ ((0, 2), (0, 0))]
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    (∀ x : E × E, ∀ m : Fin 2, γ₀ m (linearLegendreMap L x) = 0) ∧
    (∀ m : Fin 2, fderiv ℝ (linearLegendreMap L) 0 (P m 0) =
      f m (linearLegendreMap L 0) •
        Ω_can.hamiltonianVectorField (γ₀ m) (linearLegendreMap L 0)) ∧
    fderiv ℝ (linearLegendreMap L) 0 (P 0 0 + P 1 0) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L 0) ∧
    ∀ n : Fin 2,
      let H_T_typo := totalHamiltonian H_C u_C (fun _ ↦ f n) γ₀
      fderiv ℝ H_T_typo (linearLegendreMap L 0) ≠ fderiv ℝ H_T (linearLegendreMap L 0) ∧
      Ω_can.hamiltonianVectorField H_T_typo (linearLegendreMap L 0) ≠
        fderiv ℝ (linearLegendreMap L) 0 (P 0 0 + P 1 0) := by
  intro E L H_C γ₀ f u_C P H_T Ω_can
  let φ₀ : E × StrongDual ℝ E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  let φ₁ : E × StrongDual ℝ E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  have hγ₀_0 : γ₀ 0 = φ₀ := rfl
  have hγ₀_1 : γ₀ 1 = φ₁ := rfl
  have hFL_eq (x : E × E) : linearLegendreMap L x = (x.1, 0) :=
    Prod.ext (linearLegendreMap_fst L x) (by rw [linearLegendreMap_snd]; simp [L])
  have hFL_clm : linearLegendreMap L =
      ⇑((ContinuousLinearMap.fst ℝ E E).prod (0 : (E × E) →L[ℝ] StrongDual ℝ E)) :=
    funext fun x ↦ by rw [hFL_eq x]; rfl
  have hdFL (δq δv : E) : fderiv ℝ (linearLegendreMap L) 0 (δq, δv) = (δq, 0) := by
    rw [hFL_clm, ContinuousLinearMap.fderiv]; rfl
  have hXγ0 (s : E × StrongDual ℝ E) : Ω_can.hamiltonianVectorField (γ₀ 0) s = ((1, 0), 0) := by
    rw [eq_comm, Ω_can.eq_hamiltonianVectorField_iff]; intro ⟨δq, δp⟩
    rw [strongDualCotangentSymplecticForm_apply, hγ₀_0, φ₀.fderiv]; simp [φ₀]
  have hXγ1 (s : E × StrongDual ℝ E) : Ω_can.hamiltonianVectorField (γ₀ 1) s = ((0, 1), 0) := by
    rw [eq_comm, Ω_can.eq_hamiltonianVectorField_iff]; intro ⟨δq, δp⟩
    rw [strongDualCotangentSymplecticForm_apply, hγ₀_1, φ₁.fderiv]; simp [φ₁]
  have hHT_eq : H_T = ⇑(φ₀ + (2 : ℝ) • φ₁) := funext fun s ↦ by
    simp [H_T, Fin.sum_univ_two, hγ₀_0, hγ₀_1, H_C, u_C, f, φ₀, φ₁]
  have hXHT (s : E × StrongDual ℝ E) : Ω_can.hamiltonianVectorField H_T s = ((1, 2), 0) := by
    rw [eq_comm, Ω_can.eq_hamiltonianVectorField_iff]; intro ⟨δq, δp⟩
    have h12 : ((1 : ℝ), (2 : ℝ)) = (1, 0) + (2 : ℝ) • (0, 1) := by ext <;> simp
    rw [strongDualCotangentSymplecticForm_apply, hHT_eq, (φ₀ + (2 : ℝ) • φ₁).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, φ₀, φ₁, comp_apply, coe_snd', apply_apply,
      zero_apply, sub_zero]
    rw [h12, map_add, map_smul, smul_eq_mul]
  have hP01 : fderiv ℝ (linearLegendreMap L) 0 (P 0 0 + P 1 0) = ((1, 2), 0) := by
    have hsum : P 0 0 + P 1 0 = ((1, 2), (0, 0)) :=
      Prod.ext (Prod.ext (add_zero 1) (zero_add 2)) (Prod.ext (add_zero 0) (add_zero 0))
    rw [hsum, hdFL]
  refine ⟨fun x m ↦ by fin_cases m <;> simp [γ₀, hFL_eq], fun m ↦ ?_, hP01.trans (hXHT _).symm,
    fun n ↦ ?_⟩
  · fin_cases m
    · change fderiv ℝ (linearLegendreMap L) 0 ((1, 0), (0, 0)) =
        (1 : ℝ) • Ω_can.hamiltonianVectorField (γ₀ 0) (linearLegendreMap L 0)
      rw [hdFL, hXγ0, one_smul]
    · change fderiv ℝ (linearLegendreMap L) 0 ((0, 2), (0, 0)) =
        (2 : ℝ) • Ω_can.hamiltonianVectorField (γ₀ 1) (linearLegendreMap L 0)
      rw [hdFL, hXγ1]; ext <;> simp
  · intro H_T_typo
    have hcheck (F' : (E × StrongDual ℝ E) →L[ℝ] ℝ) (hF' : H_T_typo = ⇑F')
        (e_test : E × StrongDual ℝ E)
        (hfd_ne_ev : F' e_test ≠ (φ₀ + (2 : ℝ) • φ₁) e_test)
        (hX_ne_ev : F' e_test ≠ e_test.2 (1, 2)) :
        fderiv ℝ H_T_typo (linearLegendreMap L 0) ≠ fderiv ℝ H_T (linearLegendreMap L 0) ∧
        Ω_can.hamiltonianVectorField H_T_typo (linearLegendreMap L 0) ≠
          fderiv ℝ (linearLegendreMap L) 0 (P 0 0 + P 1 0) := by
      refine ⟨fun h ↦ hfd_ne_ev ?_, fun hX ↦ hX_ne_ev ?_⟩
      · have hv := congr_arg (fun α : StrongDual ℝ (E × StrongDual ℝ E) ↦ α e_test) h
        rwa [hF', hHT_eq, F'.fderiv, (φ₀ + (2 : ℝ) • φ₁).fderiv] at hv
      · rw [hP01] at hX
        have hv := congr_arg (fun v ↦ Ω_can v e_test) hX
        rw [Ω_can.apply_hamiltonianVectorField, strongDualCotangentSymplecticForm_apply,
          hF', F'.fderiv] at hv
        simpa using hv
    have hfst12 : ContinuousLinearMap.fst ℝ ℝ ℝ (1, 2) = 1 := rfl
    have hsnd12 : ContinuousLinearMap.snd ℝ ℝ ℝ (1, 2) = 2 := rfl
    fin_cases n
    · refine hcheck (φ₀ + φ₁) (funext fun s ↦ by
        simp [H_T_typo, Fin.sum_univ_two, hγ₀_0, hγ₀_1, H_C, u_C, f, φ₀, φ₁])
        (0, ContinuousLinearMap.snd ℝ ℝ ℝ) (by simp [φ₀, φ₁]) (by simp [φ₀, φ₁, hsnd12])
    · refine hcheck ((2 : ℝ) • φ₀ + (2 : ℝ) • φ₁) (funext fun s ↦ by
        simp [H_T_typo, Fin.sum_univ_two, hγ₀_0, hγ₀_1, H_C, u_C, f, φ₀, φ₁])
        (0, ContinuousLinearMap.fst ℝ ℝ ℝ) (by simp [φ₀, φ₁]) (by simp [φ₀, φ₁, hfst12])

/-- Poisson-bracket identity relating primary constraints to first-order Lagrangian constraints:
under `γ₀ m ∘ FL = 0` and `H_C ∘ FL = E` on open `U`, if `P n u ∈ omegaLKer L u` pushes forward
to `f n (FL u) • X_{γ₀ n}(FL u)`, then `f_n {γ₀^n, H_T} = -γ_n^{[1]}` (and
`-f_n {H_T, γ₀^n} = -γ_n^{[1]}`). -/
theorem mul_poissonBracket_primaryConstraint_totalHamiltonian [FiniteDimensional ℝ E]
    {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) {u : E × E} (hu : u ∈ U)
    (hL2 : ContDiffAt ℝ 2 L u) {P : Fin N₀ → E × E → E × E}
    {H_C : E × StrongDual ℝ E → ℝ} {u_C f γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ}
    (n : Fin N₀) (hP_ker : P n u ∈ omegaLKer L u)
    (hP : fderiv ℝ (linearLegendreMap L) u (P n u) =
      f n (linearLegendreMap L u) •
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (γ₀ n)
          (linearLegendreMap L u))
    (hHC : DifferentiableAt ℝ H_C (linearLegendreMap L u))
    (hu_C : ∀ m, DifferentiableAt ℝ (u_C m) (linearLegendreMap L u))
    (hf : ∀ m, DifferentiableAt ℝ (f m) (linearLegendreMap L u))
    (hγ₀ : ∀ m, DifferentiableAt ℝ (γ₀ m) (linearLegendreMap L u))
    (hprim_on : ∀ x ∈ U, ∀ m, γ₀ m (linearLegendreMap L x) = 0)
    (hHC_eq : ∀ x ∈ U, H_C (linearLegendreMap L x) = lagrangianLinearEnergy L x) :
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    f n (linearLegendreMap L u) * Ω_can.poissonBracket (γ₀ n) H_T (linearLegendreMap L u) =
      -firstOrderConstraintFun L (fun x ↦ (P n x).1) u ∧
    -(f n (linearLegendreMap L u) * Ω_can.poissonBracket H_T (γ₀ n) (linearLegendreMap L u)) =
      -firstOrderConstraintFun L (fun x ↦ (P n x).1) u := by
  intro H_T Ω_can
  have hHT_d : DifferentiableAt ℝ H_T (linearLegendreMap L u) := by
    rw [show H_T = fun y ↦ H_C y + ∑ m : Fin N₀, u_C m y * f m y * γ₀ m y from
      funext (totalHamiltonian_def H_C u_C f γ₀)]
    exact hHC.add (DifferentiableAt.fun_sum fun m _ ↦ ((hu_C m).mul (hf m)).mul (hγ₀ m))
  have hcomp := (fderiv_comp_linearLegendreMap_eq hU hu hL2 hHT_d
    (g := lagrangianLinearEnergy L) fun x hx ↦ by
    simp [H_T, hprim_on x hx, hHC_eq x hx]).symm
  have hpb : f n (linearLegendreMap L u) *
      Ω_can.poissonBracket (γ₀ n) H_T (linearLegendreMap L u) =
        -firstOrderConstraintFun L (fun x ↦ (P n x).1) u := by
    rw [Ω_can.poissonBracket_eq_neg_fderiv, mul_neg, ← smul_eq_mul, ← map_smul, ← hP]
    have hcomp_app := congr_arg (fun α : StrongDual ℝ (E × E) ↦ α (P n u)) hcomp
    change fderiv ℝ H_T (linearLegendreMap L u) (fderiv ℝ (linearLegendreMap L) u (P n u)) =
      fderiv ℝ (lagrangianLinearEnergy L) u (P n u) at hcomp_app
    rw [hcomp_app, fderiv_lagrangianLinearEnergy_apply_omegaLKer hL2 hP_ker,
      firstOrderConstraintFun_def]
  exact ⟨hpb, by rw [← mul_neg, Ω_can.neg_poissonBracket, hpb]⟩

/-- Stability condition equivalence for primary constraints: when `f_n(FL u) ≠ 0`,
`{γ₀^n, H_T}(FL u) = 0 ↔ γ_n^{[1]}(u) = 0` (and `{H_T, γ₀^n}(FL u) = 0 ↔ γ_n^{[1]}(u) = 0`).
-/
theorem poissonBracket_primaryConstraint_eq_zero_iff_firstOrderConstraint [FiniteDimensional ℝ E]
    {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) {u : E × E} (hu : u ∈ U)
    (hL2 : ContDiffAt ℝ 2 L u) {P : Fin N₀ → E × E → E × E}
    {H_C : E × StrongDual ℝ E → ℝ} {u_C f γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ}
    (n : Fin N₀) (hf_ne : f n (linearLegendreMap L u) ≠ 0) (hP_ker : P n u ∈ omegaLKer L u)
    (hP : fderiv ℝ (linearLegendreMap L) u (P n u) =
      f n (linearLegendreMap L u) •
        (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (γ₀ n)
          (linearLegendreMap L u))
    (hHC : DifferentiableAt ℝ H_C (linearLegendreMap L u))
    (hu_C : ∀ m, DifferentiableAt ℝ (u_C m) (linearLegendreMap L u))
    (hf : ∀ m, DifferentiableAt ℝ (f m) (linearLegendreMap L u))
    (hγ₀ : ∀ m, DifferentiableAt ℝ (γ₀ m) (linearLegendreMap L u))
    (hprim_on : ∀ x ∈ U, ∀ m, γ₀ m (linearLegendreMap L x) = 0)
    (hHC_eq : ∀ x ∈ U, H_C (linearLegendreMap L x) = lagrangianLinearEnergy L x) :
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    (Ω_can.poissonBracket (γ₀ n) H_T (linearLegendreMap L u) = 0 ↔
      firstOrderConstraintFun L (fun x ↦ (P n x).1) u = 0) ∧
    (Ω_can.poissonBracket H_T (γ₀ n) (linearLegendreMap L u) = 0 ↔
      firstOrderConstraintFun L (fun x ↦ (P n x).1) u = 0) := by
  intro H_T Ω_can
  rcases mul_poissonBracket_primaryConstraint_totalHamiltonian hU hu hL2 n hP_ker hP hHC hu_C hf
    hγ₀ hprim_on hHC_eq with ⟨h1, h2⟩
  exact ⟨by rw [← mul_eq_zero_iff_left hf_ne, h1, neg_eq_zero],
    by rw [← mul_eq_zero_iff_left hf_ne, ← neg_eq_zero, h2, neg_eq_zero]⟩

/-- Chain-rule transport of directional derivative along Legendre pushforward: if `g = g_C ∘ FL`
on open `U`, then `dg_u(X) = dg_C(FL u)(d(FL)_u X)`. -/
theorem fderiv_projFun_pushforward_eq {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {u : E × E} (hu : u ∈ U) (hL2 : ContDiffAt ℝ 2 L u) {g : E × E → ℝ}
    {g_C : E × StrongDual ℝ E → ℝ} (hgC : DifferentiableAt ℝ g_C (linearLegendreMap L u))
    (hg_eq : ∀ x ∈ U, g x = g_C (linearLegendreMap L x)) (X : E × E) :
    fderiv ℝ g u X =
      fderiv ℝ g_C (linearLegendreMap L u) (fderiv ℝ (linearLegendreMap L) u X) := by
  rw [fderiv_comp_linearLegendreMap_eq hU hu hL2 hgC hg_eq]; rfl

/-- Higher-order constraint derivative equivalence: whenever `d(FL)_u (X_EL u) = X_{H_T}(FL u)`
and `g = g_C ∘ FL` on open `U`, `{g_C, H_T}(FL u) = dg_u(X_EL u)` (and
`-{H_T, g_C}(FL u) = dg_u(X_EL u)`). -/
theorem poissonBracket_projFun_totalHamiltonian_eq [FiniteDimensional ℝ E] {N₀ : ℕ}
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) {u : E × E} (hu : u ∈ U)
    (hL2 : ContDiffAt ℝ 2 L u) {g : E × E → ℝ} {g_C H_C : E × StrongDual ℝ E → ℝ}
    {u_C f γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ} {X_EL : E × E → E × E}
    (hgC : DifferentiableAt ℝ g_C (linearLegendreMap L u))
    (hg_eq : ∀ x ∈ U, g x = g_C (linearLegendreMap L x))
    (hX_push : fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (totalHamiltonian H_C u_C f γ₀) (linearLegendreMap L u)) :
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    Ω_can.poissonBracket g_C H_T (linearLegendreMap L u) = fderiv ℝ g u (X_EL u) ∧
    -Ω_can.poissonBracket H_T g_C (linearLegendreMap L u) = fderiv ℝ g u (X_EL u) := by
  intro H_T Ω_can
  have h1 : Ω_can.poissonBracket g_C H_T (linearLegendreMap L u) = fderiv ℝ g u (X_EL u) := by
    rw [Ω_can.poissonBracket_eq_fderiv, ← hX_push,
      fderiv_projFun_pushforward_eq hU hu hL2 hgC hg_eq (X_EL u)]
  exact ⟨h1, by rw [Ω_can.neg_poissonBracket, h1]⟩

/-- Invariance of `dg(X_EL)` under `vertNullSubspace L` (`F̄`-closure): if `g ∈ F̄` is `C^2` on
open `U` and `X_EL ∈ T̄P_L` (`IsVertNullNormalizerOn L U X_EL`) is differentiable on `U`, then
`fun x ↦ fderiv ℝ g x (X_EL x)` lies in `F̄` on `U`. -/
theorem isVertNullInvariantFunOn_fderiv_normalizer [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {g : E × E → ℝ} (hg_smooth : ContDiffOn ℝ 2 g U) (hg_inv : IsVertNullInvariantFunOn L U g)
    {X_EL : E × E → E × E} (hX_diff : DifferentiableOn ℝ X_EL U)
    (hX_norm : IsVertNullNormalizerOn L U X_EL) :
    IsVertNullInvariantFunOn L U (fun x ↦ fderiv ℝ g x (X_EL x)) := by
  rcases isVertNullInvariantFunOn_iff.mp hg_inv with ⟨_, _, hg_inv⟩
  refine isVertNullInvariantFunOn_iff.mpr
    ⟨hU, ((hg_smooth.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).clm_apply hX_diff, fun u hu v hv ↦ ?_⟩
  obtain ⟨G, hG_diff, hG_sec, hGu⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hu (hrank u hu) hv
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hev_Gg : (fun x ↦ fderiv ℝ g x (G x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with x hx
    exact hg_inv x hx (G x) (isVertNullSectionOn_iff.mp hG_sec x hx)
  have hcomm := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := G) (W := X_EL)
    (hg_smooth.contDiffAt hnhds) (by simp) (hG_diff.differentiableAt hnhds)
    (hX_diff.differentiableAt hnhds)
  have hg_GX : fderiv ℝ g u (VectorField.lieBracket ℝ G X_EL u) = 0 := by
    refine hg_inv u hu _ ?_
    rw [VectorField.lieBracket_swap]
    exact Submodule.neg_mem _
      ((isVertNullNormalizerOn_iff.mp hX_norm).2.2 G hG_diff hG_sec u hu)
  have hX_Gg : fderiv ℝ (fun x ↦ fderiv ℝ g x (G x)) u (X_EL u) = 0 := by
    rw [hev_Gg.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv, zero_apply]
  rw [← hGu]; linarith

/-- Single-step Dirac–Bergmann constraint stability equivalence: for any `C^2` function
`g = g_C ∘ FL` on `U₀` (where `L` is almost regular) and differentiable normalizer
`X_EL ∈ T̄P_L` whose pushforward matches `X_{H_T}` on `S ⊆ U₀`, canonical Poisson stability
`{g_C, H_T} = 0` on `S` equals Lagrangian stability `dg(X_EL) = 0`, and `dg(X_EL)` belongs to
`F̄` and descends to a Legendre-projected cotangent constraint `g'_C`. -/
theorem constraintStability_step_equivalence [FiniteDimensional ℝ E] {N₀ : ℕ} {L : E × E → ℝ}
    {U₀ S : Set (E × E)} (hL : IsAlmostRegularLagrangianOn L U₀ N₀) (hSU₀ : S ⊆ U₀)
    {g : E × E → ℝ} {g_C H_C : E × StrongDual ℝ E → ℝ}
    {u_C f γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ} {X_EL : E × E → E × E}
    (hg_smooth : ContDiffOn ℝ 2 g U₀)
    (hgC_diff : ∀ u ∈ S, DifferentiableAt ℝ g_C (linearLegendreMap L u))
    (hg_eq : ∀ u ∈ U₀, g u = g_C (linearLegendreMap L u))
    (hX_diff : DifferentiableOn ℝ X_EL U₀) (hX_norm : IsVertNullNormalizerOn L U₀ X_EL)
    (hX_push : ∀ u ∈ S, fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (totalHamiltonian H_C u_C f γ₀) (linearLegendreMap L u)) :
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    let dgX : E × E → ℝ := fun x ↦ fderiv ℝ g x (X_EL x)
    (∀ u ∈ S,
      Ω_can.poissonBracket g_C H_T (linearLegendreMap L u) = dgX u ∧
      -Ω_can.poissonBracket H_T g_C (linearLegendreMap L u) = dgX u) ∧
    (∀ u ∈ S,
      (Ω_can.poissonBracket g_C H_T (linearLegendreMap L u) = 0 ↔ dgX u = 0) ∧
      (Ω_can.poissonBracket H_T g_C (linearLegendreMap L u) = 0 ↔ dgX u = 0)) ∧
    IsVertNullInvariantFunOn L U₀ dgX ∧
    IsLegendreProjectableFunOn L U₀ dgX ∧
    (∃ g'_C : E × StrongDual ℝ E → ℝ, ∀ u ∈ U₀, g'_C (linearLegendreMap L u) = dgX u) := by
  intro H_T Ω_can dgX
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU₀, -, hL_inf, hrank, -, -, -⟩
  have hpb : ∀ u ∈ S, Ω_can.poissonBracket g_C H_T (linearLegendreMap L u) = dgX u ∧
      -Ω_can.poissonBracket H_T g_C (linearLegendreMap L u) = dgX u := fun u hu ↦
    poissonBracket_projFun_totalHamiltonian_eq hU₀ (hSU₀ hu)
      ((hL_inf.contDiffAt (hU₀.mem_nhds (hSU₀ hu))).of_le (by simp))
      (hgC_diff u hu) hg_eq (hX_push u hu)
  have hg_inv := (isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn hL
    (hg_smooth.differentiableOn two_ne_zero)).mp (isLegendreProjectableFunOn_iff.mpr
      fun u₁ hu₁ u₂ hu₂ hFL ↦ by rw [hg_eq u₁ hu₁, hFL, ← hg_eq u₂ hu₂])
  have hdgX_inv := isVertNullInvariantFunOn_fderiv_normalizer hU₀ (hL_inf.of_le (by simp))
    (fun u hu ↦ by
      filter_upwards [hU₀.mem_nhds hu] with x hx using (hrank x hx).trans (hrank u hu).symm)
    hg_smooth hg_inv hX_diff hX_norm
  have hdgX_proj := (isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn hL
    (((hg_smooth.fderiv_of_isOpen hU₀ (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).clm_apply hX_diff)).mpr hdgX_inv
  exact ⟨hpb, fun u hu ↦ ⟨by rw [(hpb u hu).1], by rw [← neg_eq_zero, (hpb u hu).2]⟩,
    hdgX_inv, hdgX_proj, exists_legendreProjectedFun hdgX_proj⟩

/-- Non-vacuous global cotangent Hamiltonian passage witness on `singularBenchmarkLagrangian`:
`FL '' univ = {s | γ₀ 0 s = 0}`, `Xbar ∈ Sol̄`, `X_EL ∈ Sol̄`, `P₀ ∈ ker̄ Ω_L`, `H_C ∘ FL = E`,
`d(FL)(Xbar) = X_{H_C}`, `d(FL)(X_EL) = X_{H_T}`, `f 0 * {γ₀ 0, H_T} = -γ₁ = 0`, and
`{s.1.1, H_T}(FL u) = u.2.1`. -/
theorem singularBenchmarkLagrangian_passage_witness :
    let E := ℝ × ℝ
    let L := singularBenchmarkLagrangian
    let H_C : E × StrongDual ℝ E → ℝ := fun s ↦ (1 / 2 : ℝ) * (s.2 (1, 0)) ^ 2 + s.1.1 ^ 2
    let γ₀ : Fin 1 → E × StrongDual ℝ E → ℝ := fun _ s ↦ s.2 (0, 1)
    let u_C : Fin 1 → E × StrongDual ℝ E → ℝ := fun _ _ ↦ 1
    let f : Fin 1 → E × StrongDual ℝ E → ℝ := fun _ _ ↦ 1
    let Xbar : E × E → E × E := fun u ↦ ((u.2.1, 0), (-2 * u.1.1, 0))
    let P₀ : Fin 1 → E × E → E × E := fun _ _ ↦ ((0, 1), (0, 0))
    let X_EL : E × E → E × E := Xbar + (fun x ↦ ∑ m : Fin 1, (1 : ℝ) • P₀ m x)
    let H_T := totalHamiltonian H_C u_C f γ₀
    let Ω_can := strongDualCotangentSymplecticForm (V := E)
    IsAlmostRegularLagrangianOn L Set.univ 1 ∧
    linearLegendreMap L '' Set.univ = {s : E × StrongDual ℝ E | γ₀ 0 s = 0} ∧
    IsEulerLagrangeEnergySolutionOn L Set.univ Xbar ∧
    IsEulerLagrangeEnergySolutionOn L Set.univ X_EL ∧
    IsOmegaLBarKerSectionOn L Set.univ (P₀ 0) ∧
    (∀ u : E × E, H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u) ∧
    (∀ u : E × E, fderiv ℝ (linearLegendreMap L) u (Xbar u) =
      Ω_can.hamiltonianVectorField H_C (linearLegendreMap L u)) ∧
    (∀ u : E × E, fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u)) ∧
    (∀ u : E × E,
      f 0 (linearLegendreMap L u) * Ω_can.poissonBracket (γ₀ 0) H_T (linearLegendreMap L u) =
        -firstOrderConstraintFun L (fun x ↦ (P₀ 0 x).1) u ∧
      firstOrderConstraintFun L (fun x ↦ (P₀ 0 x).1) u = 0) ∧
    (∀ u : E × E, Ω_can.poissonBracket (fun s ↦ s.1.1) H_T (linearLegendreMap L u) = u.2.1) := by
  intro E L H_C γ₀ u_C f Xbar P₀ X_EL H_T Ω_can
  have hL := isAlmostRegularLagrangianOn_singularBenchmarkLagrangian
  have hL2 (u : E × E) : ContDiffAt ℝ 2 L u :=
    contDiff_singularBenchmarkLagrangian.contDiffAt.of_le (by simp)
  have hfst1 : ContinuousLinearMap.fst ℝ ℝ ℝ (1, 0) = 1 := rfl
  have hfst0 : ContinuousLinearMap.fst ℝ ℝ ℝ (0, 1) = 0 := rfl
  have hFL_eq (u : E × E) :
      linearLegendreMap L u = (u.1, u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    Prod.ext (linearLegendreMap_fst L u) (linearLegendreMap_singularBenchmarkLagrangian_snd u)
  let FL_clm : (E × E) →L[ℝ] (E × StrongDual ℝ E) := (ContinuousLinearMap.fst ℝ E E).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E E)).smulRight
      (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hdFL (u d : E × E) :
      fderiv ℝ (linearLegendreMap L) u d = (d.1, d.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    rw [show linearLegendreMap L = ⇑FL_clm from funext fun x ↦ by rw [hFL_eq x]; rfl,
      FL_clm.fderiv]; rfl
  have himg : linearLegendreMap L '' Set.univ = {s : E × StrongDual ℝ E | γ₀ 0 s = 0} := by
    ext s; refine ⟨?_, fun hs ↦ ⟨(s.1, (s.2 (1, 0), 0)), Set.mem_univ _, ?_⟩⟩
    · rintro ⟨u, -, rfl⟩; change (linearLegendreMap L u).2 (0, 1) = 0; rw [hFL_eq u]; simp [hfst0]
    · rw [hFL_eq]; refine Prod.ext rfl (ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ ↦ ?_)
      have hw : (w₁, w₂) = w₁ • ((1 : ℝ), (0 : ℝ)) + w₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hs0 : s.2 (0, 1) = 0 := hs
      simp only [hw, map_add, map_smul, smul_apply, smul_eq_mul, hs0, hfst0, hfst1]; ring
  have hE_eq (u : E × E) : lagrangianLinearEnergy L u = (1 / 2 : ℝ) * u.2.1 ^ 2 + u.1.1 ^ 2 := by
    rw [lagrangianLinearEnergy_def, hFL_eq u]; dsimp only [L]
    rw [singularBenchmarkLagrangian_apply]; simp; ring
  have hHC_eq (u : E × E) : H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u := by
    rw [hFL_eq u, hE_eq u]; simp [H_C, hfst1]
  let φq : (E × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ E E)
  let φv : (E × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E E)
  have hdE (u d : E × E) :
      fderiv ℝ (lagrangianLinearEnergy L) u d = 2 * u.1.1 * d.1.1 + u.2.1 * d.2.1 := by
    have hd := (((φv.hasFDerivAt (x := u)).fun_mul (φv.hasFDerivAt (x := u))).const_mul
      (1 / 2 : ℝ)).fun_add ((φq.hasFDerivAt (x := u)).fun_mul (φq.hasFDerivAt (x := u)))
    rw [show lagrangianLinearEnergy L = fun x ↦ (1 / 2 : ℝ) * (φv x * φv x) + φq x * φq x from
      funext fun x ↦ by rw [hE_eq x]; simp [φq, φv]; ring, hd.fderiv]; simp [φq, φv]; ring
  have hXbar_sol : IsEnergySolutionOn L Set.univ Xbar := isEnergySolutionOn_iff.mpr fun u _ ↦ by
    ext v; rw [constraintOneForm_apply]
    change fderiv ℝ (lagrangianLinearEnergy L) u (v 0) - lagrangianOmega L u ![Xbar u, v 0] = 0
    rw [lagrangianOmega_eq_pullback_symplectic (hL2 u), hdFL, hdFL,
      strongDualCotangentSymplecticForm_apply, hdE]; simp [Xbar]; ring
  have hXbar_diff : DifferentiableOn ℝ Xbar Set.univ := by
    rw [show Xbar = ⇑(((ContinuousLinearMap.inl ℝ ℝ ℝ).comp φv).prod
        ((((-2 : ℝ) • ContinuousLinearMap.inl ℝ ℝ ℝ).comp φq))) from
      funext fun u ↦ by ext <;> simp [Xbar, φq, φv]]
    exact ContinuousLinearMap.differentiableOn _
  have hXbar_bar : IsEulerLagrangeEnergySolutionOn L Set.univ Xbar := by
    refine isEulerLagrangeEnergySolutionOn_iff.mpr
      ⟨isOpen_univ, hXbar_diff, hXbar_sol, fun G hGd hG u _ ↦ ?_⟩
    have hGu21 : (G u).2.1 = 0 := by
      have hm : lagrangianHessian L u (G u).2 (1, 0) = 0 := by
        rw [mem_hessianKer_iff.mp (mem_vertNullSubspace_iff.mp
          (isVertNullSectionOn_iff.mp hG u (Set.mem_univ u))).2, zero_apply]
      rwa [lagrangianHessian_singularBenchmarkLagrangian_apply, mul_one] at hm
    rw [mem_vertSubspace_iff, fst_lieBracket_of_vert isOpen_univ (Set.mem_univ u)
      (hGd.differentiableAt Filter.univ_mem) (hXbar_diff.differentiableAt Filter.univ_mem)
      fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1,
      show (fun x ↦ (Xbar x).1) = ⇑((ContinuousLinearMap.inl ℝ ℝ ℝ).comp φv) from
        funext fun x ↦ by simp [Xbar, φv], ContinuousLinearMap.fderiv]
    simp [φv, hGu21]
  have hN0 (u : E × E) : lagrangianMixedDeriv L u = 0 := by
    rw [lagrangianMixedDeriv_def, show (fun q ↦ (linearLegendreMap L (q, u.2)).2) =
        fun _ ↦ u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from
      funext fun q ↦ linearLegendreMap_singularBenchmarkLagrangian_snd (q, u.2),
      (hasFDerivAt_const (𝕜 := ℝ) (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1).fderiv]
  have hP0_ker (u : E × E) : P₀ 0 u ∈ omegaLKer L u := (mem_omegaLKer_iff (hL2 u)).mpr
    ⟨by rw [hessianKer_singularBenchmarkLagrangian]
        exact Submodule.subset_span (Set.mem_singleton _),
      fun w ↦ by
        have hp2 : (P₀ 0 u).2 = (0 : E) := rfl
        simp [lagrangianForceBilin_apply, hN0, hp2]⟩
  have hP0_diff : DifferentiableOn ℝ (P₀ 0) Set.univ := differentiableOn_const _
  have hP0_bar : IsOmegaLBarKerSectionOn L Set.univ (P₀ 0) :=
    isOmegaLBarKerSectionOn_iff.mpr
      ⟨isOpen_univ, hP0_diff, fun u _ ↦ hP0_ker u, fun G hGd hG u _ ↦ by
        rw [mem_vertSubspace_iff, fst_lieBracket_of_vert isOpen_univ (Set.mem_univ u)
          (hGd.differentiableAt Filter.univ_mem) (hP0_diff.differentiableAt Filter.univ_mem)
          fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1]
        change fderiv ℝ (fun _ ↦ ((0 : ℝ), (1 : ℝ))) u (G u) = 0
        rw [(hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) u).fderiv, zero_apply]⟩
  have hXEL_eq : X_EL = Xbar + P₀ 0 := funext fun x ↦ by simp [X_EL]
  have hXEL_diff : DifferentiableOn ℝ X_EL Set.univ := by
    rw [hXEL_eq]; exact hXbar_diff.add hP0_diff
  have hXEL_bar : IsEulerLagrangeEnergySolutionOn L Set.univ X_EL :=
    isEulerLagrangeEnergySolutionOn_iff.mpr
      ⟨isOpen_univ, hXEL_diff, isEnergySolutionOn_iff.mpr fun u hu ↦ by
          rw [hXEL_eq, constraintOneForm_add_omegaLKer (hP0_ker u)]
          exact isEnergySolutionOn_iff.mp hXbar_sol u hu,
        fun G hGd hG u hu ↦ by
          rw [hXEL_eq, VectorField.lieBracket_add_right
            (hXbar_diff.differentiableAt Filter.univ_mem)
            (hP0_diff.differentiableAt Filter.univ_mem)]
          exact Submodule.add_mem _ ((isEulerLagrangeEnergySolutionOn_iff.mp hXbar_bar).2.2.2
            G hGd hG u hu) ((isOmegaLBarKerSectionOn_iff.mp hP0_bar).2.2.2 G hGd hG u hu)⟩
  let ψq : (E × StrongDual ℝ E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))
  let ψp : (E × StrongDual ℝ E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  have hHC_hd (s : E × StrongDual ℝ E) :
      HasFDerivAt H_C (ψp s • ψp + (2 : ℝ) • ψq s • ψq) s := by
    rw [show H_C = fun s ↦ (1 / 2 : ℝ) * (ψp s * ψp s) + ψq s * ψq s from
      funext fun y ↦ by simp [H_C, ψp, ψq]; ring]
    exact ((((ψp.hasFDerivAt (x := s)).fun_mul (ψp.hasFDerivAt (x := s))).const_mul
      (1 / 2 : ℝ)).fun_add
      ((ψq.hasFDerivAt (x := s)).fun_mul (ψq.hasFDerivAt (x := s)))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [ψp, ψq]; ring)
  have hXbar_push (u : E × E) : fderiv ℝ (linearLegendreMap L) u (Xbar u) =
      Ω_can.hamiltonianVectorField H_C (linearLegendreMap L u) := by
    rw [Ω_can.eq_hamiltonianVectorField_iff]; intro ⟨δq, δp⟩
    rw [strongDualCotangentSymplecticForm_apply, hdFL, (hHC_hd (linearLegendreMap L u)).fderiv,
      hFL_eq u]
    have hq_eq : (u.2.1, (0 : ℝ)) = u.2.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    have hfst_q : ContinuousLinearMap.fst ℝ ℝ ℝ δq = δq.1 := rfl
    calc (δq, δp).2 ((Xbar u).1, (Xbar u).2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).1 -
          ((Xbar u).1, (Xbar u).2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).2 (δq, δp).1
        = δp (u.2.1, (0 : ℝ)) - (-2 * u.1.1) * δq.1 := by simp [Xbar, hfst_q]
      _ = u.2.1 * δp (1, 0) + 2 * u.1.1 * δq.1 := by rw [hq_eq, map_smul, smul_eq_mul]; ring
      _ = (ψp (u.1, u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) • ψp +
          (2 : ℝ) • ψq (u.1, u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) • ψq) (δq, δp) := by
          simp [ψp, ψq, hfst1, hfst_q, mul_assoc]
  let ψγ : (E × StrongDual ℝ E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  have hP0_push (u : E × E) : fderiv ℝ (linearLegendreMap L) u (P₀ 0 u) =
      f 0 (linearLegendreMap L u) •
        Ω_can.hamiltonianVectorField (γ₀ 0) (linearLegendreMap L u) := by
    have hXγ (s : E × StrongDual ℝ E) : Ω_can.hamiltonianVectorField (γ₀ 0) s = ((0, 1), 0) := by
      rw [eq_comm, Ω_can.eq_hamiltonianVectorField_iff]; intro ⟨δq, δp⟩
      rw [strongDualCotangentSymplecticForm_apply, show γ₀ 0 = ⇑ψγ from rfl, ψγ.fderiv]
      simp [ψγ]
    rw [hdFL, hXγ]; simp [P₀, f]
  have hγ_d (m : Fin 1) (s : E × StrongDual ℝ E) : DifferentiableAt ℝ (γ₀ m) s := by
    fin_cases m; exact ψγ.differentiableAt
  have hγ_on : ∀ x ∈ (Set.univ : Set (E × E)), ∀ m : Fin 1,
      γ₀ m (linearLegendreMap L x) = 0 := fun x _ m ↦ by
    fin_cases m; change (linearLegendreMap L x).2 (0, 1) = 0; rw [hFL_eq x]; simp [hfst0]
  have hXEL_push (u : E × E) : fderiv ℝ (linearLegendreMap L) u (X_EL u) =
      Ω_can.hamiltonianVectorField H_T (linearLegendreMap L u) := by
    rw [show X_EL u = (Xbar + (fun x ↦ ∑ m : Fin 1, (1 : ℝ) • P₀ m x) + 0) u by simp [X_EL]]
    exact (soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian isOpen_univ
      (Set.mem_univ u) (hL2 u) (hXbar_push u) (fun m ↦ by fin_cases m; exact hP0_push u)
      (Submodule.zero_mem _) (fun _ ↦ rfl) (hHC_hd _).differentiableAt
      (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _) (fun m ↦ hγ_d m _)
      hγ_on (fun x _ ↦ hHC_eq x)).1
  have hpb_γ (u : E × E) := mul_poissonBracket_primaryConstraint_totalHamiltonian isOpen_univ
    (Set.mem_univ u) (hL2 u) (u_C := u_C) 0 (hP0_ker u) (hP0_push u)
    (hHC_hd _).differentiableAt (fun _ ↦ differentiableAt_const 1)
    (fun _ ↦ differentiableAt_const 1) (fun m ↦ hγ_d m _) hγ_on (fun x _ ↦ hHC_eq x)
  have hγ₁_zero (u : E × E) : firstOrderConstraintFun L (fun x ↦ (P₀ 0 x).1) u = 0 := by
    rw [firstOrderConstraintFun_def,
      ← fderiv_lagrangianLinearEnergy_apply_omegaLKer (hL2 u) (hP0_ker u), hdE]; simp [P₀]
  have hpb_q1 (u : E × E) :
      Ω_can.poissonBracket (fun s ↦ s.1.1) H_T (linearLegendreMap L u) = u.2.1 := by
    have hq_eq : (fun s : E × StrongDual ℝ E ↦ s.1.1) = ⇑ψq := rfl
    have hpb := (poissonBracket_projFun_totalHamiltonian_eq isOpen_univ (Set.mem_univ u) (hL2 u)
      (g := fun x : E × E ↦ x.1.1) (hq_eq ▸ ψq.differentiableAt)
      (fun x _ ↦ by rw [hFL_eq x]) (hXEL_push u)).1
    rw [hpb, show (fun x : E × E ↦ x.1.1) = ⇑φq from rfl, φq.fderiv]
    have hx : φq (X_EL u) = (Xbar u + P₀ 0 u).1.1 := by simp [φq, X_EL]
    rw [hx]; exact add_zero u.2.1
  exact ⟨hL, himg, hXbar_bar, hXEL_bar, hP0_bar, hHC_eq, hXbar_push, hXEL_push,
    fun u ↦ ⟨(hpb_γ u).1, hγ₁_zero u⟩, hpb_q1⟩

end TotalHamiltonianAndEquivalence
end Papers.arxiv_2006_02614
