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

public import Papers.arxiv_2006_02614.LegendreProjectability
public import Papers.arxiv_2006_02614.EulerLagrangeSymmetry
public import Papers.arxiv_2006_02614.JetSymmetry
public import PaperLib.Geometry.Manifold.ChartForm

import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# The Passage to Hamiltonian Mechanics: Projected Subspaces, Lemma 9, and Lemma 10

Formalization of Section IV (`\label{Passage}`, lines 1808–2177) of `arXiv:2006.02614v1`:
canonical Hamiltonian `H_C`, projected primary/flow distributions (`Prim`, `Flow_{H_T}`, `Prim^♭`,
`Flow_{H_T}^♭`), pullback kernel `ker L^*`, Lemma 9 (`\label{kerLstar}`) with both the
`reducedForceBilin ≠ 0` counterexample on `secondClassAlmostRegularLagrangian` and the sharp
`reducedForceBilin = 0` theorem, and Lemma 10 (`\label{ideal}`) identifying
`I[Pf(Prim^♭)] = ker L^*` at every form degree, under standard Lean axioms. Primary constraints,
Lemma 11 (`\label{T-P}`), the total Hamiltonian `H_T`, and Dirac–Bergmann equivalence live in
`HamiltonianEquivalence`.

## Main declarations

- **Projected Hamiltonian structures**: `canonicalHamiltonian`,
  `exists_local_smooth_canonicalHamiltonian`, `cotangentSymplecticOneFormCLM`,
  `bijective_cotangentSymplecticOneFormCLM`, `cotangentSymplecticOneFormCLM_hamiltonianVectorField`,
  `primVecSubspace`, `legendreProjectedVec_mem_primVecSubspace_congr`, `fiberPrimVecSubspace`,
  `primVecSubspace_le_fiberPrimVecSubspace`, `primOneFormSubspace`, `fiberPrimOneFormSubspace`,
  `flowHTVecSet`, `flowHTOneFormSet`, `kerLegendrePullbackAt`, `kerLegendrePullback`.
- **Lemma 9 and counterexample**: `exists_local_primSubspace_eq_fiber`,
  `kerLstar_counterexample_secondClass`, `fiberPrimOneFormSubspace_le_kerLegendrePullbackAt`,
  `kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace`,
  `exists_local_kerLegendrePullback_one_eq_primOneFormSubspace`.
- **Pfaff ideal and Lemma 10**: `pfaffIdeal`, `mem_pfaffIdeal_succ_iff_exists_sum`,
  `pfaffIdeal_eq_kerLegendrePullbackAt`, `exists_local_kerLegendrePullback_eq_sum_wedge`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section IV
(`\label{Passage}`, lines 1808–2177):
- Canonical Hamiltonian, `Prim`, `Flow_{H_T}`, `Prim^♭`, `Flow_{H_T}^♭`, `ker L^*` (lines
  1995–2086).
- Lemma 9 (`\label{kerLstar}`, lines 2087–2113) and Pfaff ideal Lemma 10 (`\label{ideal}`, lines
  2116–2177).

## Formalization notes

- Lemma 9 (`\label{kerLstar}`, lines 2087–2113) fails when `reducedForceBilin ≠ 0`, as shown on
  `secondClassAlmostRegularLagrangian` (`kerLstar_counterexample_secondClass`); the sharp theorem
  holds under `reducedForceBilin L u = 0`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. Canonical Hamiltonian, projected subspaces, and pullback kernel -/

section ProjectedHamiltonianStructures
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical Hamiltonian `H_C = E ∘ L⁻¹` induced on cotangent space by
`lagrangianLinearEnergy L`. -/
noncomputable def canonicalHamiltonian (L : E × E → ℝ) (U : Set (E × E))
    (s : E × StrongDual ℝ E) : ℝ :=
  legendreProjectedFun L U (lagrangianLinearEnergy L) s

theorem canonicalHamiltonian_def (L : E × E → ℝ) (U : Set (E × E)) (s : E × StrongDual ℝ E) :
    canonicalHamiltonian L U s = legendreProjectedFun L U (lagrangianLinearEnergy L) s := by rfl

/-- Evaluation `H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u` for almost regular `L`.
-/
theorem canonicalHamiltonian_comp_linearLegendreMap [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀) {u : E × E}
    (hu : u ∈ U) :
    canonicalHamiltonian L U (linearLegendreMap L u) = lagrangianLinearEnergy L u :=
  legendreProjectedFun_comp_linearLegendreMap
    (isLegendreProjectableFunOn_lagrangianLinearEnergy hL) hu

/-- Existence of a local `C^∞` cotangent extension `H_C` of `canonicalHamiltonian L U` on
`V_cot` for any almost regular Lagrangian `L` on `U`. -/
theorem exists_local_smooth_canonicalHamiltonian [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀) {u₀ : E × E}
    (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (V_cot : Set (E × StrongDual ℝ E)) (H_C : E × StrongDual ℝ E → ℝ),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V_cot ∧ MapsTo (linearLegendreMap L) U₀ V_cot ∧
      ContDiffOn ℝ ∞ H_C V_cot ∧
      (∀ u ∈ U₀, H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u) ∧
      (∀ u ∈ U₀, H_C (linearLegendreMap L u) =
        canonicalHamiltonian L U (linearLegendreMap L u)) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  obtain ⟨U₀, W, V_base, σ, ψ, -, hU₀_open, hu₀_U₀, hU₀_U, -, -, hV_cot_open,
      hσ_smooth, hσ_maps, hσ_sec, -, -, himg_graph, -, _, _, -⟩ :=
    exists_local_primaryConstraints hU hL_inf hrank hu₀
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  have hmaps : MapsTo (linearLegendreMap L) U₀ V_cot := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' U₀ := ⟨u, hu, rfl⟩
    rw [himg_graph] at hm; exact hm.1
  have hE_inf : ContDiffOn ℝ ∞ (lagrangianLinearEnergy L) U := by
    rw [show lagrangianLinearEnergy L = fun x : E × E ↦ (linearLegendreMap L x).2 x.2 - L x from
      funext (lagrangianLinearEnergy_def L)]
    exact ((contDiff_snd.comp_contDiffOn (contDiffOn_linearLegendreMap hU hL_inf
      (by simp))).clm_apply contDiffOn_snd).sub hL_inf
  let H_C : E × StrongDual ℝ E → ℝ :=
    fun s ↦ lagrangianLinearEnergy L (σ (cotangentRestrictCLM W s))
  have hHC_eq : ∀ u ∈ U₀, H_C (linearLegendreMap L u) = lagrangianLinearEnergy L u := fun u hu ↦
    isLegendreProjectableFunOn_iff.mp (isLegendreProjectableFunOn_lagrangianLinearEnergy hL) _
      (hU₀_U (hσ_maps (hmaps hu))) u (hU₀_U hu) (hσ_sec u hu)
  exact ⟨U₀, V_cot, H_C, hU₀_open, hu₀_U₀, hU₀_U, hV_cot_open, hmaps,
    (hE_inf.comp hσ_smooth (hσ_maps.mono_right hU₀_U)).comp
      (cotangentRestrictCLM W).contDiff.contDiffOn (fun _ hs ↦ hs), hHC_eq,
    fun u hu ↦ (hHC_eq u hu).trans (canonicalHamiltonian_comp_linearLegendreMap hL (hU₀_U hu)).symm⟩

/-- Symplectic lowering map `v ↦ ω^♭ v` sending cotangent tangent vectors to continuous
alternating 1-forms via `strongDualCotangentSymplecticForm`. -/
noncomputable def cotangentSymplecticOneFormCLM [FiniteDimensional ℝ E] :
    (E × StrongDual ℝ E) →L[ℝ] ((E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (strongDualCotangentSymplecticForm (V := E)).toBilinForm.toContinuousBilinearMap

theorem cotangentSymplecticOneFormCLM_def [FiniteDimensional ℝ E] :
    cotangentSymplecticOneFormCLM (E := E) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (strongDualCotangentSymplecticForm (V := E)).toBilinForm.toContinuousBilinearMap := by
  rfl

@[simp, grind =]
theorem cotangentSymplecticOneFormCLM_apply [FiniteDimensional ℝ E]
    (v : E × StrongDual ℝ E) (w : Fin 1 → E × StrongDual ℝ E) :
    cotangentSymplecticOneFormCLM v w = strongDualCotangentSymplecticForm v (w 0) := by
  rw [cotangentSymplecticOneFormCLM_def]; simp

/-- Bijectivity of `cotangentSymplecticOneFormCLM` on `E × StrongDual ℝ E`. -/
theorem bijective_cotangentSymplecticOneFormCLM [FiniteDimensional ℝ E] :
    Function.Bijective (cotangentSymplecticOneFormCLM (E := E)) := by
  rw [cotangentSymplecticOneFormCLM_def]
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.bijective).comp
    (strongDualCotangentSymplecticForm (V := E)).isInvertible_toContinuousBilinearMap.bijective

/-- `cotangentSymplecticOneFormCLM` sends `Ω_can.hamiltonianVectorField H s` to `dH_s`. -/
@[simp]
theorem cotangentSymplecticOneFormCLM_hamiltonianVectorField [FiniteDimensional ℝ E]
    (H : E × StrongDual ℝ E → ℝ) (s : E × StrongDual ℝ E) :
    cotangentSymplecticOneFormCLM
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H s) =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E) (F := ℝ)
        (0 : Fin 1)) (fderiv ℝ H s) := by
  ext v; rw [cotangentSymplecticOneFormCLM_apply, SymplecticForm.apply_hamiltonianVectorField]; simp

private theorem lieBracket_add_isOmegaLBarKerSectionOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {P₁ P₂ : E × E → E × E} (hP₁d : DifferentiableOn ℝ P₁ U)
    (hP₂d : DifferentiableOn ℝ P₂ U) (hP₁ : IsOmegaLBarKerSectionOn L U P₁)
    (hP₂ : IsOmegaLBarKerSectionOn L U P₂) : IsOmegaLBarKerSectionOn L U (P₁ + P₂) := by
  rw [isOmegaLBarKerSectionOn_iff] at hP₁ hP₂ ⊢
  refine ⟨hU, hP₁d.add hP₂d, fun u hu ↦ Submodule.add_mem _ (hP₁.2.2.1 u hu) (hP₂.2.2.1 u hu),
    fun G hGd hG u hu ↦ ?_⟩
  rw [VectorField.lieBracket_add_right (hP₁d.differentiableAt (hU.mem_nhds hu))
    (hP₂d.differentiableAt (hU.mem_nhds hu))]
  exact Submodule.add_mem _ (hP₁.2.2.2 G hGd hG u hu) (hP₂.2.2.2 G hGd hG u hu)

private theorem lieBracket_smul_isOmegaLBarKerSectionOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {P : E × E → E × E} (hPd : DifferentiableOn ℝ P U)
    (hP : IsOmegaLBarKerSectionOn L U P) (c : ℝ) : IsOmegaLBarKerSectionOn L U (c • P) := by
  rw [isOmegaLBarKerSectionOn_iff] at hP ⊢
  refine ⟨hU, hPd.const_smul c, fun u hu ↦ Submodule.smul_mem _ c (hP.2.2.1 u hu),
    fun G hGd hG u hu ↦ ?_⟩
  rw [VectorField.lieBracket_const_smul_right (hPd.differentiableAt (hU.mem_nhds hu))]
  exact Submodule.smul_mem _ c (hP.2.2.2 G hGd hG u hu)

private theorem legendreProjectedVec_zero (L : E × E → ℝ) (U : Set (E × E))
    (s : E × StrongDual ℝ E) : legendreProjectedVec L U (0 : E × E → E × E) s = 0 := by
  classical
  rw [legendreProjectedVec_def]; split_ifs <;> simp

private theorem legendreProjectedVec_add (L : E × E → ℝ) (U : Set (E × E))
    (X Y : E × E → E × E) (s : E × StrongDual ℝ E) :
    legendreProjectedVec L U (X + Y) s =
      legendreProjectedVec L U X s + legendreProjectedVec L U Y s := by
  classical
  rw [legendreProjectedVec_def, legendreProjectedVec_def, legendreProjectedVec_def]
  split_ifs <;> simp

private theorem legendreProjectedVec_smul (L : E × E → ℝ) (U : Set (E × E)) (c : ℝ)
    (X : E × E → E × E) (s : E × StrongDual ℝ E) :
    legendreProjectedVec L U (c • X) s = c • legendreProjectedVec L U X s := by
  classical
  rw [legendreProjectedVec_def, legendreProjectedVec_def]; split_ifs <;> simp

/-- Primary projected vector subspace `Prim(s) = L_*(ker̄ Ω_L / G)` at `s : E × StrongDual ℝ E`.
-/
noncomputable def primVecSubspace (L : E × E → ℝ) {U : Set (E × E)} (hU : IsOpen U)
    (s : E × StrongDual ℝ E) : Submodule ℝ (E × StrongDual ℝ E) where
  carrier := {v | ∃ P : E × E → E × E,
    DifferentiableOn ℝ P U ∧ IsOmegaLBarKerSectionOn L U P ∧ v = legendreProjectedVec L U P s}
  zero_mem' := ⟨0, differentiableOn_const 0,
    isOmegaLBarKerSectionOn_iff.mpr
      ⟨hU, differentiableOn_const 0, fun _ _ ↦ Submodule.zero_mem _, fun _ _ _ _ _ ↦ by simp⟩,
    (legendreProjectedVec_zero L U s).symm⟩
  add_mem' := by
    rintro _ _ ⟨P₁, hP₁d, hP₁, rfl⟩ ⟨P₂, hP₂d, hP₂, rfl⟩
    exact ⟨P₁ + P₂, hP₁d.add hP₂d, lieBracket_add_isOmegaLBarKerSectionOn hU hP₁d hP₂d hP₁ hP₂,
      (legendreProjectedVec_add L U P₁ P₂ s).symm⟩
  smul_mem' c := by
    rintro _ ⟨P, hPd, hP, rfl⟩
    exact ⟨c • P, hPd.const_smul c, lieBracket_smul_isOmegaLBarKerSectionOn hU hPd hP c,
      (legendreProjectedVec_smul L U c P s).symm⟩

theorem primVecSubspace_def (L : E × E → ℝ) {U : Set (E × E)} (hU : IsOpen U)
    (s : E × StrongDual ℝ E) :
    (primVecSubspace L hU s : Set (E × StrongDual ℝ E)) =
      {v | ∃ P : E × E → E × E, DifferentiableOn ℝ P U ∧ IsOmegaLBarKerSectionOn L U P ∧
        v = legendreProjectedVec L U P s} := by rfl

@[simp, grind =]
theorem mem_primVecSubspace_iff {L : E × E → ℝ} {U : Set (E × E)} {hU : IsOpen U}
    {s v : E × StrongDual ℝ E} :
    v ∈ primVecSubspace L hU s ↔
      ∃ P : E × E → E × E, DifferentiableOn ℝ P U ∧ IsOmegaLBarKerSectionOn L U P ∧
        v = legendreProjectedVec L U P s := Iff.rfl

/-- `VertNullEquivOn` sections of `ker̄ Ω_L` push forward to the same vector in `primVecSubspace`.
-/
theorem legendreProjectedVec_mem_primVecSubspace_congr {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) {P₁ P₂ : E × E → E × E}
    (hP₁d : DifferentiableOn ℝ P₁ U) (hP₁ : IsOmegaLBarKerSectionOn L U P₁)
    (hXY : VertNullEquivOn L U P₁ P₂) (s : E × StrongDual ℝ E) :
    legendreProjectedVec L U P₂ s = legendreProjectedVec L U P₁ s ∧
      legendreProjectedVec L U P₂ s ∈ primVecSubspace L hU s := by
  have heq := (legendreProjectedVec_congr_of_vertNullEquivOn hU hL hXY).symm
  exact ⟨congrFun heq s, mem_primVecSubspace_iff.mpr ⟨P₁, hP₁d, hP₁, congrFun heq s⟩⟩

/-- Pointwise pushforward subspace `L_*(ker Ω_L(u))` at `u : E × E`. -/
noncomputable def fiberPrimVecSubspace (L : E × E → ℝ) (u : E × E) :
    Submodule ℝ (E × StrongDual ℝ E) :=
  Submodule.map (fderiv ℝ (linearLegendreMap L) u).toLinearMap (omegaLKer L u)

theorem fiberPrimVecSubspace_def (L : E × E → ℝ) (u : E × E) :
    fiberPrimVecSubspace L u =
      Submodule.map (fderiv ℝ (linearLegendreMap L) u).toLinearMap (omegaLKer L u) := by rfl

@[simp, grind =]
theorem mem_fiberPrimVecSubspace_iff {L : E × E → ℝ} {u : E × E} {v : E × StrongDual ℝ E} :
    v ∈ fiberPrimVecSubspace L u ↔
      ∃ P ∈ omegaLKer L u, fderiv ℝ (linearLegendreMap L) u P = v := Submodule.mem_map

/-- Global inclusion `primVecSubspace L hU (FL u) ≤ fiberPrimVecSubspace L u` for almost regular
`L`. -/
theorem primVecSubspace_le_fiberPrimVecSubspace [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hU : IsOpen U) {u : E × E} (hu : u ∈ U) :
    primVecSubspace L hU (linearLegendreMap L u) ≤ fiberPrimVecSubspace L u := by
  rintro v hv; rcases mem_primVecSubspace_iff.mp hv with ⟨P, hPd, hP, rfl⟩
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨-, -, hL_inf, -, -, -, -⟩
  have hnorm := isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn hU (hL_inf.of_le (by simp)) hPd hP
  rw [legendreProjectedVec_comp_linearLegendreMap
    ((isLegendreProjectableVecOn_iff_isVertNullNormalizerOn hL hPd).mpr hnorm) hu]
  exact mem_fiberPrimVecSubspace_iff.mpr
    ⟨P u, (isOmegaLBarKerSectionOn_iff.mp hP).2.2.1 u hu, rfl⟩

/-- Primary 1-form subspace `Prim^♭(s) = ω^♭(Prim(s))`. -/
noncomputable def primOneFormSubspace [FiniteDimensional ℝ E] (L : E × E → ℝ)
    {U : Set (E × E)} (hU : IsOpen U) (s : E × StrongDual ℝ E) :
    Submodule ℝ ((E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (primVecSubspace L hU s).map (cotangentSymplecticOneFormCLM (E := E)).toLinearMap

theorem primOneFormSubspace_def [FiniteDimensional ℝ E] (L : E × E → ℝ)
    {U : Set (E × E)} (hU : IsOpen U) (s : E × StrongDual ℝ E) :
    primOneFormSubspace L hU s =
      (primVecSubspace L hU s).map (cotangentSymplecticOneFormCLM (E := E)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_primOneFormSubspace_iff [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {hU : IsOpen U} {s : E × StrongDual ℝ E}
    {σ : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ} :
    σ ∈ primOneFormSubspace L hU s ↔
      ∃ v ∈ primVecSubspace L hU s, cotangentSymplecticOneFormCLM v = σ := Submodule.mem_map

/-- Pointwise primary 1-form subspace `ω^♭(L_*(ker Ω_L(u)))`. -/
noncomputable def fiberPrimOneFormSubspace [FiniteDimensional ℝ E] (L : E × E → ℝ) (u : E × E) :
    Submodule ℝ ((E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (fiberPrimVecSubspace L u).map (cotangentSymplecticOneFormCLM (E := E)).toLinearMap

theorem fiberPrimOneFormSubspace_def [FiniteDimensional ℝ E] (L : E × E → ℝ) (u : E × E) :
    fiberPrimOneFormSubspace L u =
      (fiberPrimVecSubspace L u).map (cotangentSymplecticOneFormCLM (E := E)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_fiberPrimOneFormSubspace_iff [FiniteDimensional ℝ E] {L : E × E → ℝ} {u : E × E}
    {σ : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ} :
    σ ∈ fiberPrimOneFormSubspace L u ↔
      ∃ P ∈ omegaLKer L u,
        cotangentSymplecticOneFormCLM (fderiv ℝ (linearLegendreMap L) u P) = σ := by
  rw [fiberPrimOneFormSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, h⟩ ↦ ⟨P, hP, h⟩, fun ⟨P, hP, h⟩ ↦ ⟨_, ⟨P, hP, rfl⟩, h⟩⟩

/-- Projected Hamiltonian flow vector set `Flow_{H_T}(s) = L_*(Sol̄)`. -/
def flowHTVecSet (L : E × E → ℝ) (U : Set (E × E)) (s : E × StrongDual ℝ E) :
    Set (E × StrongDual ℝ E) :=
  {X_C | ∃ X_EL : E × E → E × E, DifferentiableOn ℝ X_EL U ∧ IsEnergySolutionOn L U X_EL ∧
    IsVertNullNormalizerOn L U X_EL ∧ X_C = legendreProjectedVec L U X_EL s}

theorem flowHTVecSet_def (L : E × E → ℝ) (U : Set (E × E)) (s : E × StrongDual ℝ E) :
    flowHTVecSet L U s = {X_C | ∃ X_EL : E × E → E × E, DifferentiableOn ℝ X_EL U ∧
      IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
      X_C = legendreProjectedVec L U X_EL s} := by rfl

@[simp, grind =]
theorem mem_flowHTVecSet_iff {L : E × E → ℝ} {U : Set (E × E)} {s X_C : E × StrongDual ℝ E} :
    X_C ∈ flowHTVecSet L U s ↔
      ∃ X_EL : E × E → E × E, DifferentiableOn ℝ X_EL U ∧ IsEnergySolutionOn L U X_EL ∧
        IsVertNullNormalizerOn L U X_EL ∧ X_C = legendreProjectedVec L U X_EL s := Iff.rfl

/-- Projected Hamiltonian flow 1-form set `Flow_{H_T}^♭(s) = ω^♭(Flow_{H_T}(s))`. -/
noncomputable def flowHTOneFormSet [FiniteDimensional ℝ E] (L : E × E → ℝ) (U : Set (E × E))
    (s : E × StrongDual ℝ E) : Set ((E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  cotangentSymplecticOneFormCLM '' flowHTVecSet L U s

theorem flowHTOneFormSet_def [FiniteDimensional ℝ E] (L : E × E → ℝ) (U : Set (E × E))
    (s : E × StrongDual ℝ E) :
    flowHTOneFormSet L U s = cotangentSymplecticOneFormCLM '' flowHTVecSet L U s := by rfl

@[simp, grind =]
theorem mem_flowHTOneFormSet_iff [FiniteDimensional ℝ E] {L : E × E → ℝ} {U : Set (E × E)}
    {s : E × StrongDual ℝ E} {α : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ} :
    α ∈ flowHTOneFormSet L U s ↔
      ∃ X_C ∈ flowHTVecSet L U s, cotangentSymplecticOneFormCLM X_C = α := Iff.rfl

/-- Pointwise Legendre pullback kernel `(ker L^*_u)^k` on `k`-forms at `s = linearLegendreMap L u`.
-/
noncomputable def kerLegendrePullbackAt (k : ℕ) (L : E × E → ℝ) (u : E × E) :
    Submodule ℝ ((E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | σ.compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) = 0}
  zero_mem' := by ext v; simp
  add_mem' {σ₁ σ₂} h₁ h₂ := by
    ext v; have ha := congr_arg (· v) h₁; have hb := congr_arg (· v) h₂
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at ha hb
    change (σ₁ + σ₂).compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) v = 0; simp [ha, hb]
  smul_mem' c {σ} h := by
    ext v; have ha := congr_arg (· v) h
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at ha
    change (c • σ).compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) v = 0; simp [ha]

theorem kerLegendrePullbackAt_def (k : ℕ) (L : E × E → ℝ) (u : E × E) :
    (kerLegendrePullbackAt k L u : Set ((E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ)) =
      {σ | σ.compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) = 0} := by rfl

@[simp, grind =]
theorem mem_kerLegendrePullbackAt_iff {k : ℕ} {L : E × E → ℝ} {u : E × E}
    {σ : (E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ} :
    σ ∈ kerLegendrePullbackAt k L u ↔
      σ.compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) = 0 := Iff.rfl

/-- Cotangent differential `k`-form fields annihilated by Legendre pullback along `U` (`ker L^*`).
-/
noncomputable def kerLegendrePullback (k : ℕ) (L : E × E → ℝ) (U : Set (E × E)) :
    Submodule ℝ ((E × StrongDual ℝ E) → (E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | ∀ u ∈ U,
    (σ (linearLegendreMap L u)).compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) = 0}
  zero_mem' _ _ := by ext v; simp
  add_mem' {_ _} h₁ h₂ u hu := (kerLegendrePullbackAt k L u).add_mem (h₁ u hu) (h₂ u hu)
  smul_mem' c {_} h u hu := (kerLegendrePullbackAt k L u).smul_mem c (h u hu)

theorem kerLegendrePullback_def (k : ℕ) (L : E × E → ℝ) (U : Set (E × E)) :
    (kerLegendrePullback k L U :
        Set ((E × StrongDual ℝ E) → (E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ)) =
      {σ | ∀ u ∈ U,
        (σ (linearLegendreMap L u)).compContinuousLinearMap (fderiv ℝ (linearLegendreMap L) u) =
          0} := by rfl

@[simp, grind =]
theorem mem_kerLegendrePullback_iff {k : ℕ} {L : E × E → ℝ} {U : Set (E × E)}
    {σ : (E × StrongDual ℝ E) → (E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ} :
    σ ∈ kerLegendrePullback k L U ↔
      ∀ u ∈ U, σ (linearLegendreMap L u) ∈ kerLegendrePullbackAt k L u := Iff.rfl

end ProjectedHamiltonianStructures

/-! ### 2. Local Hamiltonian chart package and Lemma 9 (`\label{kerLstar}`) with counterexample -/

section LocalPackageAndLemma9
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isOmegaLBarKerSectionOn_finset_sum {ι : Type*} {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) {P : ι → E × E → E × E} (c : ι → ℝ) (s : Finset ι)
    (hPd : ∀ i ∈ s, DifferentiableOn ℝ (P i) U) (hP : ∀ i ∈ s, IsOmegaLBarKerSectionOn L U (P i)) :
    IsOmegaLBarKerSectionOn L U (∑ i ∈ s, c i • P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact isOmegaLBarKerSectionOn_iff.mpr
      ⟨hU, differentiableOn_const 0, fun _ _ ↦ Submodule.zero_mem _, fun _ _ _ _ _ ↦ by simp⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lieBracket_add_isOmegaLBarKerSectionOn hU
      ((hPd a (Finset.mem_insert_self a t)).const_smul _)
      (DifferentiableOn.sum fun i hi ↦ (hPd i (Finset.mem_insert_of_mem hi)).const_smul _)
      (lieBracket_smul_isOmegaLBarKerSectionOn hU (hPd a (Finset.mem_insert_self a t))
        (hP a (Finset.mem_insert_self a t)) _)
      (ih (fun i hi ↦ hPd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)))

private theorem exists_local_hamiltonian_chart_pkg [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (W : Submodule ℝ E) (V_base : Set (E × StrongDual ℝ W))
      (σ : E × StrongDual ℝ W → E × E) (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ)
      (P G : Fin N₀ → E × E → E × E) (η_dual : Fin N₀ → StrongDual ℝ E),
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      (IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsAlmostRegularLagrangianOn L U₀ N₀) ∧
      (IsOpen V_base ∧ IsOpen V_cot ∧ ContDiffOn ℝ ∞ σ V_base ∧ MapsTo σ V_base U₀ ∧
        ∀ u ∈ U₀, linearLegendreMap L (σ (cotangentRestrictCLM W (linearLegendreMap L u))) =
          linearLegendreMap L u) ∧
      ((∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot) ∧
        linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
        (∀ s ∈ V_cot, LinearIndependent ℝ (fun i ↦ fderiv ℝ (γ₀ i) s)) ∧
        (∀ s ∈ V_cot, ∀ i j : Fin N₀,
          fderiv ℝ (γ₀ i) s (0, η_dual j) = if i = j then 1 else 0) ∧
        ∀ u ∈ U₀, LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
          ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) ∧
      ((∀ i, ContDiffOn ℝ ∞ (P i) U₀) ∧ (∀ i, ContDiffOn ℝ ∞ (G i) U₀) ∧
        (∀ i, IsOmegaLBarKerSectionOn L U₀ (P i)) ∧ (∀ i, IsVertNullSectionOn L U₀ (G i)) ∧
        (∀ u ∈ U₀, Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
          omegaLKer L u) ∧
        ∀ i, ∀ u ∈ U₀, fderiv ℝ (linearLegendreMap L) u (P i u) =
          (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (γ₀ i)
            (linearLegendreMap L u)) := by
  obtain ⟨W, hW, projK₀, r, e, bK, σ, ψ, -, -, hr, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, hderiv_inv, hfiber_null, -, hfiber_iff, hV_base_open, hV_cot_open,
      hσ_smooth, hσ_maps, hσ_sec, hψ_smooth, hψ_comp, -, himg_graph, -, -, -, -⟩ :=
    exists_local_chart_pkg hU hL hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let V_fiber := Metric.ball (adaptedLegendreMap L W projK₀ u₀).2 r
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  have hFL_mem : ∀ u ∈ e.source, linearLegendreMap L u ∈ V_cot := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' e.source := ⟨u, hu, rfl⟩
    rw [himg_graph] at hm
    exact hm.1
  have hconn : ∀ s ∈ linearLegendreMap L '' e.source,
      IsConnected {x ∈ e.source | linearLegendreMap L x = s} := by
    rintro _ ⟨u, hu, rfl⟩; let b := (adaptedLegendreMap L W projK₀ u).1
    have hbu : b ∈ V_base := (he_target ▸ (he_app u ▸ e.map_source hu)).1
    have hsub : Prod.mk b '' V_fiber ⊆ e.target := by
      rintro _ ⟨ξ, hξ, rfl⟩; exact he_target ▸ ⟨hbu, hξ⟩
    have hfib : {x ∈ e.source | linearLegendreMap L x = linearLegendreMap L u} =
        e.symm '' (Prod.mk b '' V_fiber) := by
      ext x; constructor
      · rintro ⟨hx, hFL⟩
        refine ⟨(b, (adaptedLegendreMap L W projK₀ x).2),
          ⟨_, (he_target ▸ (he_app x ▸ e.map_source hx)).2, rfl⟩, ?_⟩
        change e.symm ((adaptedLegendreMap L W projK₀ u).1,
          (adaptedLegendreMap L W projK₀ x).2) = x
        rw [← (hfiber_iff x hx u hu).mp hFL, Prod.eta, ← he_app, e.left_inv hx]
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
        have hxs := e.map_target (hsub ⟨ξ, hξ, rfl⟩)
        refine ⟨hxs, (hfiber_iff _ hxs u hu).mpr ?_⟩
        rw [show adaptedLegendreMap L W projK₀ (e.symm (b, ξ)) = (b, ξ) by
          rw [← he_app]; exact e.right_inv (hsub ⟨ξ, hξ, rfl⟩)]
    rw [hfib]
    exact (((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hr)).image _
      (continuousOn_const.prodMk continuousOn_id)).image e.symm (e.continuousOn_symm.mono hsub)
  have hL_U₀ : IsAlmostRegularLagrangianOn L e.source N₀ := isAlmostRegularLagrangianOn_iff.mpr
    ⟨e.open_source, ⟨u₀, hu₀_src⟩, hL.mono he_src_U, fun u hu ↦ hrank u (he_src_U hu),
      ⟨2 * N₀, fun u hu ↦ by
        rw [(finrank_omegaLKer_eq_two_mul_iff
          ((hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp))).mpr
            (hF u (he_src_U hu)),
          hrank u (he_src_U hu)]⟩, hconn, inferInstance⟩
  let γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ := fun i ↦ localPrimaryConstraintFun ψ (bK i : E)
  have hγ₀_eq (i : Fin N₀) : γ₀ i = fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E) :=
    funext (localPrimaryConstraintFun_def ψ (bK i : E))
  have hγ₀_smooth : ∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot := fun i ↦ by
    rw [hγ₀_eq i]
    exact (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).contDiff.comp_contDiffOn
      (contDiff_snd.contDiffOn.sub (hψ_smooth.comp (cotangentRestrictCLM W).contDiff.contDiffOn
        fun _ hs ↦ hs))
  have himg_zero : linearLegendreMap L '' e.source = {s ∈ V_cot | ∀ i, γ₀ i s = 0} := by
    rw [himg_graph]; ext s
    refine ⟨fun ⟨hs, hseq⟩ ↦ ⟨hs, fun i ↦ by rw [hγ₀_eq i]; dsimp; rw [hseq, sub_self]; simp⟩,
      fun ⟨hs, hzero⟩ ↦ ⟨hs, sub_eq_zero.mp (ContinuousLinearMap.ext fun x ↦ ?_)⟩⟩
    let α := s.2 - ψ (cotangentRestrictCLM W s)
    have hαK : ∀ z ∈ hessianKer L u₀, α z = 0 := fun z hz ↦ by
      have hrp := congr_arg (hessianKer L u₀).subtype (bK.sum_repr ⟨z, hz⟩).symm
      simp only [map_sum, map_smul, Submodule.coe_subtype] at hrp; rw [hrp, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul, mul_eq_zero]
        exact Or.inr (by simpa [α, hγ₀_eq i] using hzero i)
    rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
      ⟨z, hz, w, hw, rfl⟩
    have hw0 : α w = 0 := by
      change s.2 w - (ψ (cotangentRestrictCLM W s)).comp W.subtypeL ⟨w, hw⟩ = 0
      rw [hψ_comp _ hs, cotangentRestrictCLM_apply]; exact sub_self _
    change α (z + w) = 0; rw [map_add, hαK z hz, hw0, add_zero]
  let projK₀' : E →L[ℝ] hessianKer L u₀ :=
    ((hessianKer L u₀).projectionOnto W hW).toContinuousLinearMap
  let η_dual : Fin N₀ → StrongDual ℝ E := fun j ↦ (bK.coord j).toContinuousLinearMap.comp projK₀'
  have hdual : ∀ s ∈ V_cot, ∀ i j : Fin N₀,
      fderiv ℝ (γ₀ i) s (0, η_dual j) = if i = j then 1 else 0 := fun s hs i j ↦ by
    have hηW : (η_dual j).comp W.subtypeL = 0 := by
      ext ⟨w, hw⟩
      have hpw : (hessianKer L u₀).projectionOnto W hW w = 0 :=
        LinearMap.mem_ker.mp (by rw [Submodule.ker_projectionOnto hW]; exact hw)
      simp [η_dual, projK₀', hpw]
    have hcw : cotangentRestrictCLM W (0, η_dual j) = 0 := by
      rw [cotangentRestrictCLM_apply]; exact Prod.ext rfl hηW
    have hψ_at : DifferentiableAt ℝ ψ (cotangentRestrictCLM W s) :=
      (hψ_smooth.contDiffAt (hV_base_open.mem_nhds hs)).differentiableAt (by simp)
    have hγ_hd : HasFDerivAt (fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E))
        ((ContinuousLinearMap.apply ℝ ℝ (bK i : E)).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) -
            (fderiv ℝ ψ (cotangentRestrictCLM W s)).comp (cotangentRestrictCLM W))) s :=
      (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).hasFDerivAt.comp s
        (hasFDerivAt_snd.sub (hψ_at.hasFDerivAt.comp s (cotangentRestrictCLM W).hasFDerivAt))
    rw [hγ₀_eq i, hγ_hd.fderiv]
    simp only [comp_apply, sub_apply, coe_snd', apply_apply, hcw, map_zero, sub_zero]
    change bK.coord j ((hessianKer L u₀).projectionOnto W hW (bK i)) = _
    rw [Submodule.projectionOnto_apply_left hW (bK i), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hγ₀_li : ∀ s ∈ V_cot, LinearIndependent ℝ (fun i ↦ fderiv ℝ (γ₀ i) s) := fun s hs ↦
    Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      simpa [map_sum, smul_eq_mul, hdual s hs] using
        congr_arg (ContinuousLinearMap.apply ℝ ℝ (0, η_dual j)) hc
  have hrange_ker : ∀ u ∈ e.source,
      LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := fun u hu ↦ by
    have hs_mem : linearLegendreMap L u ∈ {s ∈ V_cot | ∀ i, γ₀ i s = 0} :=
      himg_zero ▸ ⟨u, hu, rfl⟩
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨Y, rfl⟩; refine (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr ?_
      have hev0 : γ₀ i ∘ linearLegendreMap L =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [e.open_source.mem_nhds hu] with x hx
        have hs_x : linearLegendreMap L x ∈ linearLegendreMap L '' e.source := ⟨x, hx, rfl⟩
        rw [himg_zero] at hs_x
        exact hs_x.2 i
      have hγ_d := ((hγ₀_smooth i).contDiffAt (hV_cot_open.mem_nhds hs_mem.1)).differentiableAt
        (by simp)
      have hcomp := (hγ_d.hasFDerivAt.comp u (hasFDerivAt_linearLegendreMap hL2u)).fderiv
      rw [← (hasFDerivAt_linearLegendreMap hL2u).fderiv] at hcomp
      simpa using congr_arg (fun α : StrongDual ℝ (E × E) ↦ α Y)
        (hcomp.symm.trans (hev0.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv)))
      ?_
    let evMap : (E × StrongDual ℝ E) →ₗ[ℝ] (Fin N₀ → ℝ) :=
      LinearMap.pi fun i ↦ (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap
    have hsurj : Function.Surjective evMap := fun y ↦ ⟨(0, ∑ j, y j • η_dual j), funext fun i ↦ by
      change ((fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap.comp
        (LinearMap.inr ℝ E (StrongDual ℝ E))) (∑ j, y j • η_dual j) = y i
      simp [map_sum, hdual _ hs_mem.1 i]⟩
    have hker_ev : LinearMap.ker evMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := by
      ext v; simp [evMap, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker evMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
      hker_ev, Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at hrn
    have hrn_dL := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (linearLegendreMap L) u).toLinearMap
    rw [ker_fderiv_linearLegendreMap hL2u, finrank_vertNullSubspace, hrank u (he_src_U hu),
      Module.finrank_prod] at hrn_dL; omega
  let Ω_can := strongDualCotangentSymplecticForm (V := E)
  let X_ham : Fin N₀ → E × StrongDual ℝ E → E × StrongDual ℝ E :=
    fun i ↦ Ω_can.hamiltonianVectorField (γ₀ i)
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
    (contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)).mono he_src_U
  have hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply
      (((cotangentRestrictCLM W).contDiff.comp_contDiffOn ((hX_ham_smooth i).comp
        ((contDiffOn_linearLegendreMap hU hL (by simp)).mono he_src_U) hFL_mem)).prodMk
          contDiffOn_const)
  have hG_smooth : ∀ i, ContDiffOn ℝ ∞ (G i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply contDiffOn_const
  have hX_orth : ∀ i, ∀ u ∈ e.source, X_ham i (linearLegendreMap L u) ∈
      Ω_can.orthogonal (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) :=
    fun i u hu ↦ Ω_can.mem_orthogonal_iff'.mpr fun w hw ↦ by
      rw [Ω_can.apply_hamiltonianVectorField]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hrange_ker u hu ▸ hw) i)
  have hdL_P : ∀ i, ∀ u ∈ e.source,
      fderiv ℝ (linearLegendreMap L) u (P i u) = X_ham i (linearLegendreMap L u) := by
    intro i u hu; have hu_U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    rcases (map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2u (hF u hu_U)).symm ▸
      hX_orth i u hu with ⟨Z, _, hZ⟩
    change fderiv ℝ (linearLegendreMap L) u Z = _ at hZ
    have hdΦP := congr_arg (· (cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)), 0))
      (hderiv_inv u hu).1
    change fderiv ℝ (adaptedLegendreMap L W projK₀) u (P i u) = _ at hdΦP
    rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL2u).fderiv] at hdΦP
    have hπ1 : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u (P i u)) =
        cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)) := (Prod.ext_iff.mp hdΦP).1
    have hsurj_u : Function.Surjective (fderiv ℝ (adaptedLegendreMap L W projK₀) u) := fun z ↦
      ⟨fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) z, congr_arg (· z) (hderiv_inv u hu).1⟩
    have hπ_eq : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u (P i u - Z)) = 0 := by
      rw [map_sub, map_sub, hπ1, hZ, sub_self]
    have hdiff0 := cotangentRestrict_injOn_range_fderiv_linearLegendreMap hL2u hW
      ((hrank u hu_U).trans (hrank u₀ hu₀).symm) hsurj_u hπ_eq
    rw [map_sub] at hdiff0; exact (sub_eq_zero.mp hdiff0).trans hZ
  have hP_ker : ∀ i, ∀ u ∈ e.source, P i u ∈ omegaLKer L u := fun i u hu ↦
    mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ by
      have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
      rw [omegaLFlat_apply, lagrangianOmega_eq_pullback_symplectic hL2u, hdL_P i u hu]
      exact Ω_can.mem_orthogonal_iff'.mp (hX_orth i u hu) _ ⟨Y, rfl⟩)
  have hP_bar : ∀ i, IsOmegaLBarKerSectionOn L e.source (P i) := fun i ↦
    isOmegaLBarKerSectionOn_iff.mpr
      ⟨e.open_source, (hP_smooth i).differentiableOn (by simp), hP_ker i,
        fun G'' hGd hG'' u hu ↦
          mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
            (lieBracket_vertNull_mem_of_pushforward_comp e.open_source
              ((hL.of_le (by simp)).mono he_src_U) ((hP_smooth i).differentiableOn (by simp))
              hGd hG'' (hdL_P i) hu (((hX_ham_smooth i).contDiffAt (hV_cot_open.mem_nhds
                (hFL_mem u hu))).differentiableAt (by simp)))).1⟩
  have hG_null : ∀ i, IsVertNullSectionOn L e.source (G i) := fun i ↦
    isVertNullSectionOn_iff.mpr fun u hu ↦ by
      have hp := he_target ▸ hΦ_maps hu
      have h1 := hfiber_null _ hp.1 _ hp.2 (bK i)
      have hsymm_u : e.symm (adaptedLegendreMap L W projK₀ u) = u := by
        rw [← he_app]; exact e.left_inv hu
      rwa [Prod.eta (adaptedLegendreMap L W projK₀ u), hsymm_u] at h1
  have hPG_span : ∀ u ∈ e.source,
      Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u := fun u hu ↦ by
    have hu_U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    have hPG_li : LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u)) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_; rw [Fintype.sum_sum_type] at hc
      have hdL_G (j) : fderiv ℝ (linearLegendreMap L) u (G j u) = 0 := LinearMap.mem_ker.mp (by
        rw [ker_fderiv_linearLegendreMap hL2u]; exact isVertNullSectionOn_iff.mp (hG_null j) u hu)
      have hdL_sum : ∑ i, c (Sum.inl i) • X_ham i (linearLegendreMap L u) = 0 := by
        simpa only [Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul, hdL_P _ u hu, hdL_G,
          smul_zero, Finset.sum_const_zero, add_zero, map_zero] using
            congr_arg (fderiv ℝ (linearLegendreMap L) u) hc
      have hdγ_sum : ∑ i, c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u) = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have h1 := congr_arg (Ω_can.toBilinForm.flip v) hdL_sum; rw [map_sum, map_zero] at h1
        have hterm (i) :
            Ω_can.toBilinForm.flip v (c (Sum.inl i) • X_ham i (linearLegendreMap L u)) =
            (ContinuousLinearMap.apply ℝ ℝ v)
              (c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u)) := by
          rw [map_smul, smul_eq_mul]
          change c (Sum.inl i) * Ω_can (X_ham i (linearLegendreMap L u)) v =
            c (Sum.inl i) * fderiv ℝ (γ₀ i) (linearLegendreMap L u) v
          rw [Ω_can.apply_hamiltonianVectorField]
        simp only [hterm, ← map_sum] at h1; simpa using h1
      have hc_inl : ∀ i, c (Sum.inl i) = 0 :=
        Fintype.linearIndependent_iff.mp (hγ₀_li _ (hFL_mem u hu)) (fun i ↦ c (Sum.inl i)) hdγ_sum
      have hdΦG (j) : fderiv ℝ (adaptedLegendreMap L W projK₀) u (G j u) = (0, bK j) :=
        congr_arg (· (0, bK j)) (hderiv_inv u hu).1
      have hbK_sum : ∑ j, c (Sum.inr j) • bK j = 0 := by
        have h1 := congr_arg (fun x ↦ (fderiv ℝ (adaptedLegendreMap L W projK₀) u x).2)
          (by simpa [hc_inl] using hc : ∑ j, c (Sum.inr j) • G j u = 0)
        simpa only [map_sum, map_smul, hdΦG, map_zero, Prod.snd_zero, Prod.snd_sum,
          Prod.smul_snd] using h1
      have hc_inr : ∀ j, c (Sum.inr j) = 0 :=
        Fintype.linearIndependent_iff.mp bK.linearIndependent (fun j ↦ c (Sum.inr j)) hbK_sum
      rintro (i | j); exacts [hc_inl i, hc_inr j]
    let v_sub : Fin N₀ ⊕ Fin N₀ → omegaLKer L u := Sum.elim (fun i ↦ ⟨P i u, hP_ker i u hu⟩)
      (fun i ↦ ⟨G i u, vertNullSubspace_le_omegaLKer hL2u
        (isVertNullSectionOn_iff.mp (hG_null i) u hu)⟩)
    have hcoe_v : (omegaLKer L u).subtype ∘ v_sub = Sum.elim (fun i ↦ P i u) (fun i ↦ G i u) :=
      funext fun k ↦ by cases k <;> rfl
    have hli_sub := LinearIndependent.of_comp (omegaLKer L u).subtype (hcoe_v.symm ▸ hPG_li)
    have hcard : Fintype.card (Fin N₀ ⊕ Fin N₀) = Module.finrank ℝ (omegaLKer L u) := by
      rw [Fintype.card_sum, Fintype.card_fin, (finrank_omegaLKer_eq_two_mul_iff hL2u).mpr
        (hF u hu_U), hrank u hu_U, two_mul]
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v_sub) := (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli_sub).trans hcard)).ge
    let b_u := Module.Basis.mk hli_sub hsp
    have hb_coe : (omegaLKer L u).subtype ∘ ⇑b_u = Sum.elim (fun i ↦ P i u) (fun i ↦ G i u) :=
      funext fun k ↦ by simp [b_u, ← hcoe_v]
    have hmap := congr_arg (Submodule.map (omegaLKer L u).subtype) b_u.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
      hb_coe] at hmap
  exact ⟨e.source, W, V_base, σ, γ₀, P, G, η_dual, ⟨e.open_source, hu₀_src, he_src_U, hL_U₀⟩,
    ⟨hV_base_open, hV_cot_open, hσ_smooth, hσ_maps, hσ_sec⟩,
    ⟨hγ₀_smooth, himg_zero, hγ₀_li, hdual, hrange_ker⟩,
    ⟨hP_smooth, hG_smooth, hP_bar, hG_null, hPG_span, hdL_P⟩⟩

/-- Local equality `primVecSubspace L hU₀ (FL u) = fiberPrimVecSubspace L u` and
`primOneFormSubspace L hU₀ (FL u) = fiberPrimOneFormSubspace L u` under `reducedForceBilin = 0`. -/
theorem exists_local_primSubspace_eq_fiber [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (hU₀ : IsOpen U₀),
      u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsAlmostRegularLagrangianOn L U₀ N₀ ∧
      (∀ u ∈ U₀, primVecSubspace L hU₀ (linearLegendreMap L u) = fiberPrimVecSubspace L u) ∧
      (∀ u ∈ U₀, primOneFormSubspace L hU₀ (linearLegendreMap L u) =
        fiberPrimOneFormSubspace L u) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  obtain ⟨U₀, -, -, -, -, P, G, -, ⟨hU₀, hu₀_U₀, hU₀_U, hL_U₀⟩, -, -,
      ⟨hP_smooth, -, hP_bar, hG_null, hPG_span, -⟩⟩ :=
    exists_local_hamiltonian_chart_pkg hU hL_inf hrank hF hu₀
  have hvec : ∀ u ∈ U₀,
      primVecSubspace L hU₀ (linearLegendreMap L u) = fiberPrimVecSubspace L u := by
    intro u hu; refine le_antisymm (primVecSubspace_le_fiberPrimVecSubspace hL_U₀ hU₀ hu) ?_
    rintro _ ⟨K, hK, rfl⟩; rw [← hPG_span u hu] at hK
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hK with ⟨c, hc⟩
    rw [Fintype.sum_sum_type] at hc
    have hc' : ∑ i, c (Sum.inl i) • P i u + ∑ i, c (Sum.inr i) • G i u = K := by
      simpa only [Sum.elim_inl, Sum.elim_inr] using hc
    let P_sec : E × E → E × E := ∑ i : Fin N₀, c (Sum.inl i) • P i
    have hP_diff : DifferentiableOn ℝ P_sec U₀ := DifferentiableOn.sum fun i _ ↦
      ((hP_smooth i).differentiableOn (by simp)).const_smul (c (Sum.inl i))
    have hP_sec_bar : IsOmegaLBarKerSectionOn L U₀ P_sec := isOmegaLBarKerSectionOn_finset_sum hU₀
      (fun i ↦ c (Sum.inl i)) Finset.univ (fun i _ ↦ (hP_smooth i).differentiableOn (by simp))
      fun i _ ↦ hP_bar i
    have hproj := (isLegendreProjectableVecOn_iff_isVertNullNormalizerOn hL_U₀ hP_diff).mpr
      (isVertNullNormalizerOn_of_isOmegaLBarKerSectionOn hU₀
        ((hL_inf.of_le (by simp)).mono hU₀_U) hP_diff hP_sec_bar)
    have hL2u : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds (hU₀_U hu))).of_le (by simp)
    have hG_ker : fderiv ℝ (linearLegendreMap L) u (∑ i : Fin N₀, c (Sum.inr i) • G i u) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
        have hGi : fderiv ℝ (linearLegendreMap L) u (G i u) = 0 := LinearMap.mem_ker.mp (by
          rw [ker_fderiv_linearLegendreMap hL2u]; exact isVertNullSectionOn_iff.mp (hG_null i) u hu)
        rw [map_smul, hGi, smul_zero]
    have hP_sec_u : P_sec u = ∑ i : Fin N₀, c (Sum.inl i) • P i u := by simp [P_sec]
    exact mem_primVecSubspace_iff.mpr ⟨P_sec, hP_diff, hP_sec_bar, by
      rw [legendreProjectedVec_comp_linearLegendreMap hproj hu, hP_sec_u]
      have hK_eq : fderiv ℝ (linearLegendreMap L) u K =
          fderiv ℝ (linearLegendreMap L) u (∑ i : Fin N₀, c (Sum.inl i) • P i u) := by
        rw [← hc', map_add, hG_ker, add_zero]
      exact hK_eq⟩
  exact ⟨U₀, hU₀, hu₀_U₀, hU₀_U, hL_U₀, hvec, fun u hu ↦ by
    rw [primOneFormSubspace_def, fiberPrimOneFormSubspace_def, hvec u hu]⟩

private theorem linearLegendreMap_secondClass_snd (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (linearLegendreMap secondClassAlmostRegularLagrangian u).2 =
      u.2.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-(1 / 2 : ℝ) * u.1.2.2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        ((1 / 2 : ℝ) * u.1.2.1) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
  rw [linearLegendreMap_snd]
  let φ₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let φ₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let φ₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hfn : (fun v : ℝ × ℝ × ℝ ↦ secondClassAlmostRegularLagrangian (u.1, v)) = fun v ↦
      (1 / 2 : ℝ) * (φ₁ v * φ₁ v) + ((1 / 2 : ℝ) * u.1.2.1) * φ₃ v -
        ((1 / 2 : ℝ) * u.1.2.2) * φ₂ v := funext fun v ↦ by
    simp only [secondClassAlmostRegularLagrangian_apply, φ₁, φ₂, φ₃, comp_apply, coe_fst',
      coe_snd']; ring
  have hd : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * (φ₁ v * φ₁ v) +
        ((1 / 2 : ℝ) * u.1.2.1) * φ₃ v - ((1 / 2 : ℝ) * u.1.2.2) * φ₂ v)
      (u.2.1 • φ₁ + (-(1 / 2 : ℝ) * u.1.2.2) • φ₂ + ((1 / 2 : ℝ) * u.1.2.1) • φ₃) u.2 :=
    (((((φ₁.hasFDerivAt (x := u.2)).mul (φ₁.hasFDerivAt (x := u.2))).const_mul (1 / 2 : ℝ)).add
      ((φ₃.hasFDerivAt (x := u.2)).const_mul ((1 / 2 : ℝ) * u.1.2.1))).sub
      ((φ₂.hasFDerivAt (x := u.2)).const_mul ((1 / 2 : ℝ) * u.1.2.2))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, φ₁, φ₂, φ₃, comp_apply,
          coe_fst', coe_snd']; ring)
  rw [hfn, hd.fderiv]

/-- Erratum / Counterexample to Lemma 9 (`\label{kerLstar}`) without `reducedForceBilin = 0`:
on `secondClassAlmostRegularLagrangian`, `Prim = ⊥` and `Prim^♭ = ⊥` at every `u`, whereas the
explicit 1-form `σ = dp₂ + (1/2) dq₃` belongs to `ker L^*` (both pointwise and globally on `univ`)
and is nonzero, so `σ ∈ ker L^*` yet `σ ∉ Prim^♭`. -/
theorem kerLstar_counterexample_secondClass (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    let L := secondClassAlmostRegularLagrangian
    let σ₀ : StrongDual ℝ ((ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (StrongDual ℝ (ℝ × ℝ × ℝ)))) +
      (1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (StrongDual ℝ (ℝ × ℝ × ℝ)))))
    let σ : ((ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
        (E := (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) (F := ℝ) (0 : Fin 1)) σ₀
    fiberPrimVecSubspace L u = ⊥ ∧
      fiberPrimOneFormSubspace L u = ⊥ ∧
      primOneFormSubspace L isOpen_univ (linearLegendreMap L u) = ⊥ ∧
      σ ≠ 0 ∧
      σ ∈ kerLegendrePullbackAt 1 L u ∧
      (fun _ ↦ σ) ∈ kerLegendrePullback 1 L Set.univ ∧
      σ ∉ fiberPrimOneFormSubspace L u ∧
      σ ∉ primOneFormSubspace L isOpen_univ (linearLegendreMap L u) := by
  intro L σ₀ σ
  have hL_smooth : ContDiff ℝ ∞ L := by
    rw [show L = fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      (1 / 2 : ℝ) * x.2.1 ^ 2 + (1 / 2 : ℝ) * (x.1.2.1 * x.2.2.2 - x.1.2.2 * x.2.2.1) from
      funext secondClassAlmostRegularLagrangian_def]
    fun_prop
  have hfib_bot (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : fiberPrimVecSubspace L x = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨K, hK, rfl⟩
    have hL2 : ContDiffAt ℝ 2 L x := hL_smooth.contDiffAt.of_le (by simp)
    have hK1 : K.1 = 0 := by
      have hm := fst_mem_reducedHessianKer_of_mem_omegaLKer hL2 hK
      have hrf : reducedHessianKer L x = ⊥ :=
        Submodule.finrank_eq_zero.mp
          (finrank_reducedHessianKer_secondClassAlmostRegularLagrangian x)
      rwa [hrf, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact LinearMap.mem_ker.mp (by
      rw [ker_fderiv_linearLegendreMap hL2]
      exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hK).mp
        (mem_vertSubspace_iff.mpr hK1))
  have hfib_one_bot : fiberPrimOneFormSubspace L u = ⊥ := by
    rw [fiberPrimOneFormSubspace_def, hfib_bot u, Submodule.map_bot]
  have hprim_one_bot : primOneFormSubspace L isOpen_univ (linearLegendreMap L u) = ⊥ := by
    have hle := primVecSubspace_le_fiberPrimVecSubspace
      isAlmostRegularLagrangianOn_secondClassAlmostRegularLagrangian isOpen_univ (Set.mem_univ u)
    rw [hfib_bot u, le_bot_iff] at hle; rw [primOneFormSubspace_def, hle, Submodule.map_bot]
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun η : ((ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) [⋀^Fin 1]→L[ℝ] ℝ ↦
      η ![((0, 0, 1), 0)]) h0
    simp only [σ, ContinuousAlternatingMap.ofSubsingletonLIE_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hval
    have hval' : σ₀ ((0, 0, 1), 0) = 0 := hval
    have hσ0 : σ₀ ((0, 0, 1), 0) = 1 / 2 := by simp [σ₀]
    linarith
  have hpull (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : σ ∈ kerLegendrePullbackAt 1 L x := by
    rw [mem_kerLegendrePullbackAt_iff]; ext v
    have hL2 : ContDiffAt ℝ 2 L x := hL_smooth.contDiffAt.of_le (by simp)
    have hFL_d := (hasFDerivAt_linearLegendreMap hL2).differentiableAt
    let eval2 : ((ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (StrongDual ℝ (ℝ × ℝ × ℝ)))
    have hcomp_eq : eval2 ∘ linearLegendreMap L =
        fun y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ -(1 / 2 : ℝ) * y.1.2.2 := funext fun y ↦ by
      dsimp only [Function.comp_apply, eval2, L]
      rw [comp_apply, coe_snd', apply_apply, linearLegendreMap_secondClass_snd]
      simp [comp_apply, coe_fst', coe_snd']
    let d3 : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)))
    have hd_ev : fderiv ℝ (eval2 ∘ linearLegendreMap L) x = (-(1 / 2 : ℝ)) • d3 := by
      rw [hcomp_eq]
      exact ((d3.hasFDerivAt.const_mul (-(1 / 2 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [d3])).fderiv
    have hdp : eval2 (fderiv ℝ (linearLegendreMap L) x (v 0)) = -(1 / 2 : ℝ) * (v 0).1.2.2 := by
      simpa [d3] using congr_arg (fun T : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ ↦ T (v 0))
        ((eval2.hasFDerivAt.comp x hFL_d.hasFDerivAt).fderiv.symm.trans hd_ev)
    have hdq : (fderiv ℝ (linearLegendreMap L) x (v 0)).1 = (v 0).1 := by
      rw [← Prod.eta (v 0), fderiv_linearLegendreMap_apply hL2]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, σ,
      ContinuousAlternatingMap.ofSubsingletonLIE_apply]
    change eval2 (fderiv ℝ (linearLegendreMap L) x (v 0)) +
      (1 / 2 : ℝ) * (fderiv ℝ (linearLegendreMap L) x (v 0)).1.2.2 = 0
    rw [hdp, hdq]; ring
  refine ⟨hfib_bot u, hfib_one_bot, hprim_one_bot, hσ_ne, hpull u, fun x _ ↦ hpull x, ?_, ?_⟩
  · rw [hfib_one_bot, Submodule.mem_bot]; exact hσ_ne
  · rw [hprim_one_bot, Submodule.mem_bot]; exact hσ_ne

/-- Easy inclusion of Lemma 9: `fiberPrimOneFormSubspace L u ≤ kerLegendrePullbackAt 1 L u`
whenever `L` is `C^2` at `u` (holds even without `reducedForceBilin = 0`). -/
theorem fiberPrimOneFormSubspace_le_kerLegendrePullbackAt [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    fiberPrimOneFormSubspace L u ≤ kerLegendrePullbackAt 1 L u := by
  rintro _ hσ; rcases mem_fiberPrimOneFormSubspace_iff.mp hσ with ⟨P, hP, rfl⟩
  rw [mem_kerLegendrePullbackAt_iff]; ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    cotangentSymplecticOneFormCLM_apply, Function.comp_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  change strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) u P)
    (fderiv ℝ (linearLegendreMap L) u (v 0)) = 0
  rw [← lagrangianOmega_eq_pullback_symplectic hL, ← omegaLFlat_apply,
    mem_omegaLKer_iff_flat.mp hP, zero_apply]

/-- Sharp pointwise Lemma 9 (`\label{kerLstar}`): for `L` `C^2` at `u` with
`reducedForceBilin L u = 0`, `kerLegendrePullbackAt 1 L u = fiberPrimOneFormSubspace L u`. -/
theorem kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) (hF : reducedForceBilin L u = 0) :
    kerLegendrePullbackAt 1 L u = fiberPrimOneFormSubspace L u := by
  refine le_antisymm ?_ (fiberPrimOneFormSubspace_le_kerLegendrePullbackAt hL)
  intro σ hσ; rw [mem_kerLegendrePullbackAt_iff] at hσ
  obtain ⟨X, hX⟩ := (bijective_cotangentSymplecticOneFormCLM (E := E)).2 σ
  have hX_orth : X ∈ (strongDualCotangentSymplecticForm (V := E)).orthogonal
      (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) :=
    SymplecticForm.mem_orthogonal_iff'.mpr fun _ ⟨Y, hY⟩ ↦ by
      have h1 := congr_arg (fun η : (E × E) [⋀^Fin 1]→L[ℝ] ℝ ↦ η ![Y]) hσ
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hX,
        cotangentSymplecticOneFormCLM_apply] at h1
      simpa [← hY] using h1
  rw [← map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL hF] at hX_orth
  rcases hX_orth with ⟨P, hP, rfl⟩; exact mem_fiberPrimOneFormSubspace_iff.mpr ⟨P, hP, hX⟩

/-- Local Lemma 9 (`\label{kerLstar}`): under `IsAlmostRegularLagrangianOn L U N₀` and
`reducedForceBilin = 0`, around every `u₀ ∈ U` there is an open `U₀ ⊆ U` on which
`kerLegendrePullbackAt 1 L u = primOneFormSubspace L hU₀ (linearLegendreMap L u)` and
`σ ∈ kerLegendrePullback 1 L U₀ ↔
∀ u ∈ U₀, σ (linearLegendreMap L u) ∈ primOneFormSubspace L hU₀ (linearLegendreMap L u)`. -/
theorem exists_local_kerLegendrePullback_one_eq_primOneFormSubspace [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (hU₀ : IsOpen U₀),
      u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ u ∈ U₀, kerLegendrePullbackAt 1 L u = primOneFormSubspace L hU₀ (linearLegendreMap L u)) ∧
      (∀ σ : (E × StrongDual ℝ E) → (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ,
        σ ∈ kerLegendrePullback 1 L U₀ ↔
          ∀ u ∈ U₀, σ (linearLegendreMap L u) ∈
            primOneFormSubspace L hU₀ (linearLegendreMap L u)) := by
  obtain ⟨U₀, hU₀, hu₀_U₀, hU₀_U, -, -, hprim⟩ := exists_local_primSubspace_eq_fiber hL hF hu₀
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, -, -, -, -⟩
  have heq : ∀ u ∈ U₀,
      kerLegendrePullbackAt 1 L u = primOneFormSubspace L hU₀ (linearLegendreMap L u) :=
    fun u hu ↦ by
      have hu_U := hU₀_U hu
      have hL2 : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
      rw [kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace hL2 (hF u hu_U), hprim u hu]
  refine ⟨U₀, hU₀, hu₀_U₀, hU₀_U, heq, fun σ ↦ ?_⟩
  rw [mem_kerLegendrePullback_iff]; exact forall₂_congr fun u hu ↦ by rw [heq u hu]

end LocalPackageAndLemma9

/-! ### 3. Exterior ideal of Pfaff system and Lemma 10 (`\label{ideal}`) -/

section Lemma10PfaffIdeal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Algebraic exterior ideal `I[Pf(Prim^♭)]` of `k`-forms at `s = linearLegendreMap L u`
generated by `fiberPrimOneFormSubspace L u` (`⊥` for `k = 0`, span of `ξ ∧ π` for `k = n + 1`).
-/
noncomputable def pfaffIdeal [FiniteDimensional ℝ E] (L : E × E → ℝ) (u : E × E) :
    (k : ℕ) → Submodule ℝ ((E × StrongDual ℝ E) [⋀^Fin k]→L[ℝ] ℝ)
  | 0 => ⊥
  | n + 1 => Submodule.span ℝ {η : (E × StrongDual ℝ E) [⋀^Fin (n + 1)]→L[ℝ] ℝ |
      ∃ (ξ : (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ) (π : fiberPrimOneFormSubspace L u),
        η = ContinuousAlternatingMap.wedge ξ (π : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ)}

theorem pfaffIdeal_zero [FiniteDimensional ℝ E] (L : E × E → ℝ) (u : E × E) :
    pfaffIdeal L u 0 = ⊥ := by rfl

theorem pfaffIdeal_succ [FiniteDimensional ℝ E] (L : E × E → ℝ) (u : E × E) (n : ℕ) :
    pfaffIdeal L u (n + 1) =
      Submodule.span ℝ {η : (E × StrongDual ℝ E) [⋀^Fin (n + 1)]→L[ℝ] ℝ |
        ∃ (ξ : (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ) (π : fiberPrimOneFormSubspace L u),
          η = ContinuousAlternatingMap.wedge ξ
            (π : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ)} := by rfl

/-- Characterization of `pfaffIdeal L u (n + 1)` as finite sums `∑ m, ξ m ∧ π m` for any basis `π`
of `fiberPrimOneFormSubspace L u`. -/
theorem mem_pfaffIdeal_succ_iff_exists_sum [FiniteDimensional ℝ E] {L : E × E → ℝ} {u : E × E}
    {N₀ n : ℕ} (π : Module.Basis (Fin N₀) ℝ (fiberPrimOneFormSubspace L u))
    {σ : (E × StrongDual ℝ E) [⋀^Fin (n + 1)]→L[ℝ] ℝ} :
    σ ∈ pfaffIdeal L u (n + 1) ↔
      ∃ ξ : Fin N₀ → (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ,
        σ = ∑ m : Fin N₀,
          ContinuousAlternatingMap.wedge (ξ m) (π m : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) := by
  let S : Submodule ℝ ((E × StrongDual ℝ E) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
    { carrier := {η | ∃ ξ : Fin N₀ → (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ,
        η = ∑ m : Fin N₀,
          ContinuousAlternatingMap.wedge (ξ m) (π m : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ)}
      zero_mem' := ⟨0, symm <| Finset.sum_eq_zero fun m _ ↦ by
        rw [Pi.zero_apply, ContinuousAlternatingMap.wedge_def,
          ContinuousAlternatingMap.pairedWedge_zero_left]⟩
      add_mem' := by
        rintro _ _ ⟨ξ₁, rfl⟩ ⟨ξ₂, rfl⟩
        exact ⟨ξ₁ + ξ₂, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦
          (ContinuousAlternatingMap.wedge_add_left (ξ₁ m) (ξ₂ m) _).symm⟩
      smul_mem' c := by
        rintro _ ⟨ξ, rfl⟩
        exact ⟨c • ξ, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦
          (ContinuousAlternatingMap.wedge_smul_left c (ξ m) _).symm⟩ }
  have hS_eq : pfaffIdeal L u (n + 1) = S := le_antisymm
    (by
      rw [pfaffIdeal_succ, Submodule.span_le]; rintro _ ⟨ξ₀, π₀, rfl⟩
      have hrepr : (π₀ : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) =
          ∑ m : Fin N₀, (π.repr π₀ m) • (π m : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using
          congr_arg (fiberPrimOneFormSubspace L u).subtype (π.sum_repr π₀).symm
      refine ⟨fun m ↦ (π.repr π₀ m) • ξ₀, ?_⟩
      change ContinuousAlternatingMap.wedge ξ₀ _ = _
      rw [hrepr, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_sum_right]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_smul_right,
          ContinuousAlternatingMap.wedge_smul_left])
    (fun _ ⟨ξ, h⟩ ↦ h ▸ Submodule.sum_mem _ fun m _ ↦ Submodule.subset_span ⟨ξ m, π m, rfl⟩)
  rw [hS_eq]; rfl

private theorem basisForm_eq_wedge_omitLast {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {m n : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (I : Fin (n + 1) ↪o Fin m) :
    ContinuousAlternatingMap.basisForm b I =
      ContinuousAlternatingMap.wedge
        (ContinuousAlternatingMap.basisForm b (I.omitIndex (Fin.last n)))
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1))
          (b.coord (I (Fin.last n))).toContinuousLinearMap) := by
  have hw := ContinuousAlternatingMap.wedgeCovector_coord_basisForm_of_omitIndex_eq b
    (σ := I) (p := Fin.last n) (I := I.omitIndex (Fin.last n)) (s := I (Fin.last n)) rfl rfl
  ext v
  have hof : (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1))
      (b.coord (I (Fin.last n))).toContinuousLinearMap =
      ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
        (b.coord (I (Fin.last n))).toContinuousLinearMap := rfl
  rw [hof, ContinuousAlternatingMap.wedge_comm,
    ← ContinuousAlternatingMap.wedgeCovector_eq_wedge_apply, congr_arg (· v) hw]
  simp [smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- **Lemma 10 (`\label{ideal}`)**: for `L` `C^2` at `u` with `reducedForceBilin L u = 0`, the
exterior ideal generated by `Prim^♭` coincides with `ker L^*` at every form degree `k`:
`pfaffIdeal L u k = kerLegendrePullbackAt k L u`. -/
theorem pfaffIdeal_eq_kerLegendrePullbackAt [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {u : E × E} (hL : ContDiffAt ℝ 2 L u) (hF : reducedForceBilin L u = 0) (k : ℕ) :
    pfaffIdeal L u k = kerLegendrePullbackAt k L u := by
  cases k with
  | zero =>
    rw [pfaffIdeal_zero]; symm; rw [eq_bot_iff]; intro σ hσ; rw [Submodule.mem_bot]; ext v
    have h0 := congr_arg (fun η : (E × E) [⋀^Fin 0]→L[ℝ] ℝ ↦ η Fin.elim0)
      (mem_kerLegendrePullbackAt_iff.mp hσ)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0
    rwa [show (fderiv ℝ (linearLegendreMap L) u ∘ Fin.elim0) = v from
      funext fun i ↦ Fin.elim0 i] at h0
  | succ n =>
    let V := E × StrongDual ℝ E
    let dL : (E × E) →L[ℝ] V := fderiv ℝ (linearLegendreMap L) u
    let R : Submodule ℝ V := LinearMap.range dL.toLinearMap
    refine le_antisymm ?_ ?_
    · rw [pfaffIdeal_succ, Submodule.span_le]; rintro _ ⟨ξ, π, rfl⟩
      rw [SetLike.mem_coe, mem_kerLegendrePullbackAt_iff,
        ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
      have hπ : (π : V [⋀^Fin 1]→L[ℝ] ℝ).compContinuousLinearMap dL = 0 :=
        mem_kerLegendrePullbackAt_iff.mp
          (fiberPrimOneFormSubspace_le_kerLegendrePullbackAt hL π.prop)
      rw [hπ, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_right]
    · intro σ hσ; rw [mem_kerLegendrePullbackAt_iff] at hσ
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
      let bR := Module.finBasis ℝ R; let bC := Module.finBasis ℝ C
      let r := Module.finrank ℝ R; let c := Module.finrank ℝ C
      let v_fun : Fin (r + c) → V :=
        (Sum.elim (fun i ↦ (bR i : V)) (fun j ↦ (bC j : V))) ∘ finSumFinEquiv.symm
      have hli : LinearIndependent ℝ v_fun := by
        rw [Fintype.linearIndependent_iff]; intro a ha idx
        have hsum : (∑ i : Fin r, a (finSumFinEquiv (Sum.inl i)) • (bR i : V)) +
            (∑ j : Fin c, a (finSumFinEquiv (Sum.inr j)) • (bC j : V)) = 0 := by
          rw [← ha, ← Fintype.sum_equiv finSumFinEquiv _ (fun k ↦ a k • v_fun k) (fun _ ↦ rfl),
            Fintype.sum_sum_type]; simp [v_fun]
        have hR0 : (∑ i : Fin r, a (finSumFinEquiv (Sum.inl i)) • (bR i : V)) = 0 :=
          (Submodule.mem_bot ℝ).mp (hC.inf_eq_bot ▸ ⟨Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (bR i).prop, (eq_neg_of_add_eq_zero_left hsum) ▸
            C.neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bC j).prop)⟩)
        have hC0 : (∑ j : Fin c, a (finSumFinEquiv (Sum.inr j)) • (bC j : V)) = 0 := by
          rw [hR0, zero_add] at hsum; exact hsum
        rcases finSumFinEquiv.surjective idx with ⟨i | j, rfl⟩
        · exact Fintype.linearIndependent_iff.mp bR.linearIndependent _ (Subtype.ext <| by
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero]
              using hR0) i
        · exact Fintype.linearIndependent_iff.mp bC.linearIndependent _ (Subtype.ext <| by
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero]
              using hC0) j
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v_fun) := (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hli).trans (by
          rw [Fintype.card_fin]; exact Submodule.finrank_add_eq_of_isCompl hC))).ge
      let b : Module.Basis (Fin (r + c)) ℝ V := Module.Basis.mk hli hsp
      have hb_coe (idx : Fin (r + c)) : b idx = v_fun idx := by simp [b]
      have hbR (idx : Fin (r + c)) (hidx : (idx : ℕ) < r) : b idx ∈ R := by
        have hsym : finSumFinEquiv.symm idx = Sum.inl ⟨idx, hidx⟩ :=
          (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext (by simp [finSumFinEquiv_apply_left]))
        rw [hb_coe]; simp [v_fun, hsym, (bR ⟨idx, hidx⟩).prop]
      have hcoord_prim (idx : Fin (r + c)) (hidx : r ≤ (idx : ℕ)) :
          (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1))
            (b.coord idx).toContinuousLinearMap ∈ fiberPrimOneFormSubspace L u := by
        rw [← kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace hL hF,
          mem_kerLegendrePullbackAt_iff]
        ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.ofSubsingletonLIE_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        have hdLv : dL (v 0) ∈ R := LinearMap.mem_range_self _ (v 0)
        have hdLv_eq : dL (v 0) = ∑ i : Fin r, (bR.repr ⟨dL (v 0), hdLv⟩ i) • (bR i : V) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
            congr_arg Subtype.val (bR.sum_repr ⟨dL (v 0), hdLv⟩).symm
        change (b.coord idx) (dL (v 0)) = 0
        rw [hdLv_eq, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hbi : (bR i : V) = b (Fin.castAdd c i) := by
          have hsym : finSumFinEquiv.symm (Fin.castAdd c i) = Sum.inl i :=
            (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext (by simp [finSumFinEquiv_apply_left]))
          rw [hb_coe]; simp [v_fun, hsym]
        have hne : Fin.castAdd c i ≠ idx := fun heq ↦ by
          have : (i : ℕ) = (idx : ℕ) := congr_arg Fin.val heq; omega
        rw [hbi, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
      rw [ContinuousAlternatingMap.eq_sum_basisForm b σ]
      refine Submodule.sum_mem _ fun I _ ↦ ?_
      by_cases hlast : (I (Fin.last n) : ℕ) < r
      · choose y hy using fun j : Fin (n + 1) ↦
          hbR (I j) (lt_of_le_of_lt (I.monotone (Fin.le_last j)) hlast)
        have hσ0 : σ (fun j ↦ b (I j)) = 0 := by
          have hcomp := congr_arg (fun η : (E × E) [⋀^Fin (n + 1)]→L[ℝ] ℝ ↦ η y) hσ
          rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hcomp
          rwa [show (fun j ↦ b (I j)) = fun j ↦ dL (y j) from funext fun j ↦ (hy j).symm]
        rw [hσ0, zero_smul]; exact Submodule.zero_mem _
      · rw [basisForm_eq_wedge_omitLast b I, pfaffIdeal_succ,
          ← ContinuousAlternatingMap.wedge_smul_left]
        exact Submodule.subset_span
          ⟨_, ⟨_, hcoord_prim (I (Fin.last n)) (not_lt.mp hlast)⟩, rfl⟩

private theorem finrank_fiberPrimOneFormSubspace [FiniteDimensional ℝ E] {L : E × E → ℝ}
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

/-- Local cotangent form-field version of Lemma 10 (`\label{ideal}`): on `U₀` with a local
primary 1-form frame `π m s = dγ₀^m`, every `(n + 1)`-form field
`σ ∈ kerLegendrePullback (n + 1) L U₀` factors along `linearLegendreMap L '' U₀` as
`∑ m, ξ m (FL u) ∧ π m (FL u)`. -/
theorem exists_local_kerLegendrePullback_eq_sum_wedge [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E))
      (π : Fin N₀ → E × StrongDual ℝ E → (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ m, π m ∈ kerLegendrePullback 1 L U₀) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (fun m ↦ π m (linearLegendreMap L u))) ∧
      ∀ (n : ℕ) (σ : E × StrongDual ℝ E → (E × StrongDual ℝ E) [⋀^Fin (n + 1)]→L[ℝ] ℝ),
        σ ∈ kerLegendrePullback (n + 1) L U₀ →
        ∃ ξ : Fin N₀ → E × StrongDual ℝ E → (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ,
          ∀ u ∈ U₀, σ (linearLegendreMap L u) =
            ∑ m : Fin N₀, ContinuousAlternatingMap.wedge
              (ξ m (linearLegendreMap L u)) (π m (linearLegendreMap L u)) := by
  classical
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  obtain ⟨U₀, W, V_base, -, γ₀, P, -, -, ⟨hU₀, hu₀_U₀, hU₀_U, -⟩, -,
      ⟨-, himg_zero, hγ₀_li, -, -⟩, ⟨-, -, hP_bar, -, -, hdL_P⟩⟩ :=
    exists_local_hamiltonian_chart_pkg hU hL_inf hrank hF hu₀
  let π : Fin N₀ → E × StrongDual ℝ E → (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun m s ↦ (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × StrongDual ℝ E)
      (F := ℝ) (0 : Fin 1)) (fderiv ℝ (γ₀ m) s)
  have hπ_ker : ∀ m, π m ∈ kerLegendrePullback 1 L U₀ := fun m ↦ by
    rw [mem_kerLegendrePullback_iff]; intro u hu
    have hL2 : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds (hU₀_U hu))).of_le (by simp)
    rw [show π m (linearLegendreMap L u) =
        cotangentSymplecticOneFormCLM (fderiv ℝ (linearLegendreMap L) u (P m u)) from by
      rw [hdL_P m u hu, cotangentSymplecticOneFormCLM_hamiltonianVectorField]]
    exact fiberPrimOneFormSubspace_le_kerLegendrePullbackAt hL2
      (mem_fiberPrimOneFormSubspace_iff.mpr
        ⟨P m u, (isOmegaLBarKerSectionOn_iff.mp (hP_bar m)).2.2.1 u hu, rfl⟩)
  let lieEquiv := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := E × StrongDual ℝ E) (F := ℝ) (0 : Fin 1)).toLinearEquiv
  have hπ_li : ∀ u ∈ U₀, LinearIndependent ℝ (fun m ↦ π m (linearLegendreMap L u)) := fun u hu ↦ by
    have hm : linearLegendreMap L u ∈ linearLegendreMap L '' U₀ := ⟨u, hu, rfl⟩
    rw [himg_zero] at hm
    exact (hγ₀_li _ hm.1).map' lieEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr lieEquiv.injective)
  refine ⟨U₀, π, hU₀, hu₀_U₀, hU₀_U, hπ_ker, hπ_li, fun n σ hσ ↦ ?_⟩
  have hex_at : ∀ s ∈ linearLegendreMap L '' U₀,
      ∃ ξs : Fin N₀ → (E × StrongDual ℝ E) [⋀^Fin n]→L[ℝ] ℝ,
        σ s = ∑ m : Fin N₀, ContinuousAlternatingMap.wedge (ξs m) (π m s) := by
    rintro s ⟨u, hu, rfl⟩; have hu_U := hU₀_U hu
    have hL2 : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    have hmem_fib : ∀ m, π m (linearLegendreMap L u) ∈ fiberPrimOneFormSubspace L u := fun m ↦ by
      rw [← kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace hL2 (hF u hu_U)]
      exact mem_kerLegendrePullback_iff.mp (hπ_ker m) u hu
    have hcard : Fintype.card (Fin N₀) = Module.finrank ℝ (fiberPrimOneFormSubspace L u) := by
      rw [Fintype.card_fin, finrank_fiberPrimOneFormSubspace hL2 (hF u hu_U) (hrank u hu_U)]
    let π_sub : Fin N₀ → fiberPrimOneFormSubspace L u := fun m ↦ ⟨_, hmem_fib m⟩
    have hcoe_π : (fiberPrimOneFormSubspace L u).subtype ∘ π_sub =
        fun m ↦ π m (linearLegendreMap L u) := rfl
    have hli_sub := LinearIndependent.of_comp (fiberPrimOneFormSubspace L u).subtype
      (hcoe_π.symm ▸ hπ_li u hu)
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range π_sub) :=
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_sub).trans hcard)).ge
    let bπ := Module.Basis.mk hli_sub hsp
    have hbπ_coe (m : Fin N₀) : (bπ m : (E × StrongDual ℝ E) [⋀^Fin 1]→L[ℝ] ℝ) =
        π m (linearLegendreMap L u) := by simp [bπ, π_sub]
    have hσ_pfaff : σ (linearLegendreMap L u) ∈ pfaffIdeal L u (n + 1) := by
      rw [pfaffIdeal_eq_kerLegendrePullbackAt hL2 (hF u hu_U) (n + 1)]
      exact mem_kerLegendrePullback_iff.mp hσ u hu
    obtain ⟨ξs, hξs⟩ := (mem_pfaffIdeal_succ_iff_exists_sum bπ).mp hσ_pfaff
    exact ⟨ξs, by simpa only [hbπ_coe] using hξs⟩
  refine ⟨fun m s ↦ if hs : s ∈ linearLegendreMap L '' U₀ then Classical.choose (hex_at s hs) m
      else 0, fun u hu ↦ ?_⟩
  have hs : linearLegendreMap L u ∈ linearLegendreMap L '' U₀ := ⟨u, hu, rfl⟩
  simp only [hs, ↓reduceDIte]; exact Classical.choose_spec (hex_at _ hs)

end Lemma10PfaffIdeal

end Papers.arxiv_2006_02614
