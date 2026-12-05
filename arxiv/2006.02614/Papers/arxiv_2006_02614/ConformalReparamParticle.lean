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

public import Papers.arxiv_2006_02614.RadialProjector
public import Papers.arxiv_2006_02614.HamiltonianEquivalence

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Conformal and Time-Reparametrization Invariant Particle `S₃`: Lagrangian Geometry

Formalization of the Lagrangian geometry and kernel structure of Section V.C
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, lines 2905–2946) of `arXiv:2006.02614v1`: the
locally conformal and time-reparametrization invariant particle `S₃`, its unit angular velocity `u`,
the rank-`(D - 2)` projector `P_u`, the Legendre map, Hessian `M`, symmetric mixed derivative `N`
(`Ω_F = 0`), the 4-dimensional kernel `ker Ω_L` (`N₀ = 2`), `ker̄ Ω_L` sections `U^q_{(1,2)}`, and
almost regularity, under standard Lean axioms. Energy, `X_L`, `X̄_L = 0`, SOELVF, `Sym`,
Hamiltonian passage, Erratum V.C.1, and the Euclidean witness live in
`ConformalReparamHamiltonian`.

## Main declarations

- **Domain, Lagrangian `L₃`, unit angular velocity, and projector**: `conformalReparamDomain`,
  `isOpen_conformalReparamDomain`, `conformalReparamDomain_eq_empty_of_nonpos`,
  `conformalReparamDomain_neg_one_eq_empty`, `conformalReparamDomain_eq_empty_of_finrank_le_one`,
  `nonempty_conformalReparamDomain_iff`, `conformalReparamLagrangian`,
  `contDiffOn_conformalReparamLagrangian`, `conformalReparamLagrangian_conformal_invariant`,
  `conformalReparamLagrangian_reparam_invariant`, `unitAngularVel`, `hasFDerivAt_unitAngularVel`,
  `conformalReparamProjector`, `ker_conformalReparamProjector`,
  `finrank_ker_conformalReparamProjector`, `finrank_range_conformalReparamProjector`.
- **Legendre map, Hessian, `Ω_F = 0`, and almost regularity**:
  `linearLegendreMap_conformalReparamLagrangian`, `lagrangianHessian_conformalReparamLagrangian`,
  `lagrangianMixedDeriv_conformalReparamLagrangian_apply`,
  `lagrangianForceBilin_conformalReparamLagrangian`, `lagrangianOmegaF_conformalReparamLagrangian`,
  `lagrangianOmega_conformalReparamLagrangian`, `hessianKer_conformalReparamLagrangian`,
  `reparamHorizNull₁`, `reparamHorizNull₂`, `reparamVertNull₁`, `reparamVertNull₂`,
  `omegaLKer_conformalReparamLagrangian`, `finrank_omegaLKer_conformalReparamLagrangian`,
  `isOmegaLBarKerSectionOn_reparamHorizNull₁`, `isOmegaLBarKerSectionOn_reparamHorizNull₂`,
  `isAlmostRegularLagrangianOn_conformalReparamLagrangian`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`), Section V.C
(lines 2905–2946):
- Action `S₃`, `L₃`, invariances, `u_a`, and `P_{ab}(u)` (lines 2908–2935).
- `ker Ω_L`, `U^q_{(1,2)}`, `U^v_{(1,2)}`, and almost regularity (lines 2931–2946).

## Formalization notes

None for the Lagrangian definitions and kernel identities in this module (see
`ConformalReparamHamiltonian` for Note V.C.1 in Eq. (152), lines 2971–2974).
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

/-! ### 1. Domain, Lagrangian `L₃`, Invariances, `u`, and Projector `P_u` -/

section DomainAndProjector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open domain `{u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ}` for `S₃`. -/
def conformalReparamDomain (s : ℝ) : Set (E × E) :=
  {u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ}
theorem conformalReparamDomain_def (s : ℝ) : conformalReparamDomain (E := E) s =
    {u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_conformalReparamDomain_iff (s : ℝ) (u : E × E) :
    u ∈ conformalReparamDomain s ↔ u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ := Iff.rfl

theorem isOpen_conformalReparamDomain (s : ℝ) :
    IsOpen (conformalReparamDomain (E := E) s) := isOpen_conformalReparamCone s

/-- For `s ≤ 0`, `conformalReparamDomain s` is empty on a real inner product space. -/
theorem conformalReparamDomain_eq_empty_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    conformalReparamDomain (E := E) s = ∅ := by
  ext u
  simp only [mem_conformalReparamDomain_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs (inner_angularProj_nonneg u.1 u.2))

/-- For `s = -1`, `conformalReparamDomain (-1)` is empty on a real inner product space. -/
theorem conformalReparamDomain_neg_one_eq_empty :
    conformalReparamDomain (E := E) (-1) = ∅ :=
  conformalReparamDomain_eq_empty_of_nonpos (by norm_num)

/-- When `Module.finrank ℝ E ≤ 1`, every velocity is collinear with `q`, so
`conformalReparamDomain s` is empty for every `s`. -/
theorem conformalReparamDomain_eq_empty_of_finrank_le_one [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) (s : ℝ) :
    conformalReparamDomain (E := E) s = ∅ := by
  ext ⟨q, v⟩
  simp only [mem_conformalReparamDomain_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq
  have hspan_top : (ℝ ∙ q) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have h1 : Module.finrank ℝ (ℝ ∙ q) = 1 := finrank_span_singleton hq
      have hle : Module.finrank ℝ (ℝ ∙ q) ≤ Module.finrank ℝ E := Submodule.finrank_le _
      omega)
  have hv_mem : v ∈ ℝ ∙ q := by rw [hspan_top]; exact Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hv_mem with ⟨c, rfl⟩
  rw [map_smul, angularProj_self, smul_zero, inner_zero_right, mul_zero]
  exact lt_irrefl 0

/-- For `s ^ 2 = 1` in finite dimensions, `conformalReparamDomain s` is nonempty if and only if
`s = 1` and `2 ≤ Module.finrank ℝ E`. -/
theorem nonempty_conformalReparamDomain_iff [FiniteDimensional ℝ E] {s : ℝ} (hs : s ^ 2 = 1) :
    (conformalReparamDomain (E := E) s).Nonempty ↔ s = 1 ∧ 2 ≤ Module.finrank ℝ E := by
  constructor
  · rintro ⟨u, hu⟩
    have hs1 : s = 1 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · rfl
      · exfalso; rw [conformalReparamDomain_neg_one_eq_empty] at hu; exact hu
    refine ⟨hs1, ?_⟩
    by_contra hlt
    push Not at hlt
    rw [conformalReparamDomain_eq_empty_of_finrank_le_one (by omega) s] at hu
    exact hu
  · rintro ⟨rfl, hdim⟩
    let b := stdOrthonormalBasis ℝ E
    let q₀ : E := b ⟨0, by omega⟩
    let v₀ : E := b ⟨1, by omega⟩
    have hq₀ : q₀ ≠ 0 := b.orthonormal.ne_zero ⟨0, by omega⟩
    have hv₀_norm : ‖v₀‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
    have hqv : ⟪q₀, v₀⟫_ℝ = 0 :=
      b.orthonormal.2 (by simp : (⟨0, by omega⟩ : Fin (Module.finrank ℝ E)) ≠ ⟨1, by omega⟩)
    have hrad_v : ⟪radialUnit q₀, v₀⟫_ℝ = 0 := by
      rw [inner_radialUnit_left, hqv, mul_zero]
    have hproj : angularProj q₀ v₀ = v₀ := (angularProj_eq_self_iff q₀ v₀).mpr hrad_v
    refine ⟨(q₀, v₀), hq₀, ?_⟩
    rw [hproj, one_mul, real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
    exact zero_lt_one

private theorem eq_one_of_mem_conformalReparamDomain {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : s = 1 := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rfl
  · exfalso; rw [conformalReparamDomain_neg_one_eq_empty] at hu; exact hu

/-- Lagrangian `L₃(q, v) = s * m * √(s * ⟪v, Π(q) v⟫) / ‖q‖` for the conformal and
time-reparametrization invariant particle `S₃`. -/
noncomputable def conformalReparamLagrangian (s m : ℝ) (u : E × E) : ℝ :=
  s * m * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖
theorem conformalReparamLagrangian_def (s m : ℝ) (u : E × E) : conformalReparamLagrangian s m u =
    s * m * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖ := by rfl
@[simp, grind =] theorem conformalReparamLagrangian_apply (s m : ℝ) (u : E × E) :
    conformalReparamLagrangian s m u =
      s * m * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖ := by rfl

theorem contDiffOn_conformalReparamLagrangian (s m : ℝ) :
    ContDiffOn ℝ ∞ (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s) := by
  rw [show conformalReparamLagrangian (E := E) s m =
      fun u ↦ (s * m) * (Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖) from
    funext fun u ↦ by simp [mul_div_assoc]]
  exact contDiffOn_const.mul (contDiffOn_sqrt_angularProj_div_norm s)

/-- Local conformal invariance of `L₃`: `L₃ (α • q, α' • q + α • v) = L₃ (q, v)` for `0 < α`. -/
theorem conformalReparamLagrangian_conformal_invariant (s m α α' : ℝ) (hα : 0 < α) (q v : E) :
    conformalReparamLagrangian s m (α • q, α' • q + α • v) =
      conformalReparamLagrangian s m (q, v) := by
  have hproj : angularProj (α • q) (α' • q + α • v) = α • angularProj q v := by
    rw [angularProj_smul_ne_zero hα.ne', map_add, map_smul, map_smul, angularProj_self, smul_zero,
      zero_add]
  have hquad : ⟪α' • q + α • v, angularProj (α • q) (α' • q + α • v)⟫_ℝ =
      α ^ 2 * ⟪v, angularProj q v⟫_ℝ := by
    rw [hproj]; simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      inner_self_angularProj]; ring
  rw [conformalReparamLagrangian_apply, conformalReparamLagrangian_apply, hquad, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα, ← mul_assoc s (α ^ 2), mul_comm s (α ^ 2), mul_assoc (α ^ 2),
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le,
    show s * m * (α * Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ)) =
      α * (s * m * Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ)) by ring, mul_div_mul_left _ _ hα.ne']

/-- Time-reparametrization homogeneity `L₃ (q, c • v) = c * L₃ (q, v)` for `0 ≤ c`. -/
theorem conformalReparamLagrangian_reparam_invariant (s m c : ℝ) (hc : 0 ≤ c) (q v : E) :
    conformalReparamLagrangian s m (q, c • v) = c * conformalReparamLagrangian s m (q, v) := by
  have hquad : ⟪c • v, angularProj q (c • v)⟫_ℝ = c ^ 2 * ⟪v, angularProj q v⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [conformalReparamLagrangian_apply, conformalReparamLagrangian_apply, hquad,
    ← mul_assoc s (c ^ 2), mul_comm s (c ^ 2), mul_assoc (c ^ 2), Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]
  ring

/-- Unit angular velocity vector `u(q, v) = (√(s * ⟪v, Π(q) v⟫))⁻¹ • Π(q) v`. -/
noncomputable def unitAngularVel (s : ℝ) (u : E × E) : E :=
  (Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ • angularProj u.1 u.2
theorem unitAngularVel_def (s : ℝ) (u : E × E) : unitAngularVel s u =
    (Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ • angularProj u.1 u.2 := by rfl
@[simp, grind =] theorem unitAngularVel_apply (s : ℝ) (u : E × E) : unitAngularVel s u =
    (Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ • angularProj u.1 u.2 := by rfl

theorem inner_radialUnit_unitAngularVel (s : ℝ) (u : E × E) :
    ⟪radialUnit u.1, unitAngularVel s u⟫_ℝ = 0 := by
  rw [unitAngularVel_apply, real_inner_smul_right, inner_radialUnit_angularProj, mul_zero]

theorem inner_unitAngularVel_radialUnit (s : ℝ) (u : E × E) :
    ⟪unitAngularVel s u, radialUnit u.1⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_radialUnit_unitAngularVel]

theorem angularProj_unitAngularVel (s : ℝ) (u : E × E) :
    angularProj u.1 (unitAngularVel s u) = unitAngularVel s u :=
  (angularProj_eq_self_iff u.1 (unitAngularVel s u)).mpr (inner_radialUnit_unitAngularVel s u)

theorem inner_unitAngularVel_self {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : ⟪unitAngularVel s u, unitAngularVel s u⟫_ℝ = s := by
  have hs1 : s = 1 := eq_one_of_mem_conformalReparamDomain hs hu; subst hs1
  have hpos : 0 < ⟪u.2, angularProj u.1 u.2⟫_ℝ := by simpa using hu.2
  rw [unitAngularVel_apply, real_inner_smul_left, real_inner_smul_right, inner_angularProj_self,
    one_mul]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  exact (Real.sq_sqrt hpos.le).symm

theorem norm_unitAngularVel {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : ‖unitAngularVel s u‖ = 1 := by
  have hs1 : s = 1 := eq_one_of_mem_conformalReparamDomain hs hu
  have hsq : ‖unitAngularVel s u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitAngularVel_self hs hu, hs1]
  nlinarith [norm_nonneg (unitAngularVel s u)]

theorem unitAngularVel_ne_zero {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : unitAngularVel s u ≠ 0 := by
  intro h0; have hnorm := norm_unitAngularVel hs hu; rw [h0, norm_zero] at hnorm; norm_num at hnorm

theorem inner_unitAngularVel_snd {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    ⟪unitAngularVel s u, u.2⟫_ℝ = Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) := by
  have hs1 : s = 1 := eq_one_of_mem_conformalReparamDomain hs hu; subst hs1
  have hpos : 0 < ⟪u.2, angularProj u.1 u.2⟫_ℝ := by simpa using hu.2
  have hpos' : 0 < ⟪angularProj u.1 u.2, u.2⟫_ℝ := by rwa [real_inner_comm]
  rw [unitAngularVel_apply, real_inner_smul_left, real_inner_comm (angularProj u.1 u.2) u.2,
    one_mul, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hpos').ne', ← sq]
  exact (Real.sq_sqrt hpos'.le).symm

theorem contDiffOn_unitAngularVel (s : ℝ) :
    ContDiffOn ℝ ∞ (unitAngularVel (E := E) s) (conformalReparamDomain s) := by
  let U : Set (E × E) := conformalReparamDomain (E := E) s
  have hU_ne : ∀ u ∈ U, u.1 ≠ 0 := fun _ hu ↦ (mem_conformalReparamDomain_iff _ _).mp hu |>.1
  have hU_pos : ∀ u ∈ U, 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ :=
    fun _ hu ↦ (mem_conformalReparamDomain_iff _ _).mp hu |>.2
  have hsig_inv : ContDiffOn ℝ ∞
      (fun u : E × E ↦ (Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹) U :=
    ((contDiffOn_const.mul (contDiffOn_inner_angularProj_prod.mono hU_ne)).sqrt
      fun u hu ↦ (hU_pos u hu).ne').inv fun u hu ↦ (Real.sqrt_pos.mpr (hU_pos u hu)).ne'
  have hproj : ContDiffOn ℝ ∞ (fun u : E × E ↦ angularProj u.1 u.2) U :=
    (contDiffOn_angularProj.comp (contDiff_fst.contDiffOn (s := U)) hU_ne).clm_apply
      contDiff_snd.contDiffOn
  exact hsig_inv.smul hproj

/-- Transverse rank-`(D - 2)` projector `P_u = Π(q) - s u ⊗ u` on `E`. -/
noncomputable def conformalReparamProjector (s : ℝ) (u : E × E) : E →L[ℝ] E :=
  angularProj u.1 - s • (innerSL ℝ (unitAngularVel s u)).smulRight (unitAngularVel s u)
theorem conformalReparamProjector_def (s : ℝ) (u : E × E) : conformalReparamProjector s u =
    angularProj u.1 - s • (innerSL ℝ (unitAngularVel s u)).smulRight (unitAngularVel s u) := by rfl
@[simp, grind =] theorem conformalReparamProjector_apply (s : ℝ) (u : E × E) (w : E) :
    conformalReparamProjector s u w =
      angularProj u.1 w - (s * ⟪unitAngularVel s u, w⟫_ℝ) • unitAngularVel s u := by
  rw [conformalReparamProjector_def, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

theorem inner_conformalReparamProjector_left (s : ℝ) (u : E × E) (x y : E) :
    ⟪conformalReparamProjector s u x, y⟫_ℝ = ⟪x, conformalReparamProjector s u y⟫_ℝ := by
  simp only [conformalReparamProjector_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_angularProj_left]
  rw [real_inner_comm (unitAngularVel s u) x, real_inner_comm x (unitAngularVel s u)]; ring

theorem conformalReparamProjector_radialUnit (s : ℝ) (u : E × E) :
    conformalReparamProjector s u (radialUnit u.1) = 0 := by
  rw [conformalReparamProjector_apply, angularProj_radialUnit, inner_unitAngularVel_radialUnit,
    mul_zero, zero_smul, sub_zero]

theorem conformalReparamProjector_self_fst (s : ℝ) (u : E × E) :
    conformalReparamProjector s u u.1 = 0 := by
  rw [← norm_smul_radialUnit u.1, map_smul, conformalReparamProjector_radialUnit, smul_zero]

theorem conformalReparamProjector_unitAngularVel {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    conformalReparamProjector s u (unitAngularVel s u) = 0 := by
  rw [conformalReparamProjector_apply, angularProj_unitAngularVel, inner_unitAngularVel_self hs hu,
    ← sq, hs, one_smul, sub_self]

theorem conformalReparamProjector_snd {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) : conformalReparamProjector s u u.2 = 0 := by
  have hne : Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu.2).ne'
  have hdecomp : u.2 = ⟪radialUnit u.1, u.2⟫_ℝ • radialUnit u.1 +
      Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) • unitAngularVel s u := by
    rw [unitAngularVel_apply, smul_smul, mul_inv_cancel₀ hne, one_smul, angularProj_apply]; abel
  nth_rw 1 [hdecomp]
  rw [map_add, map_smul, map_smul, conformalReparamProjector_radialUnit,
    conformalReparamProjector_unitAngularVel hs hu, smul_zero, smul_zero, add_zero]

theorem conformalReparamProjector_comp {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    (conformalReparamProjector s u).comp (conformalReparamProjector s u) =
      conformalReparamProjector s u := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, conformalReparamProjector_apply, map_sub, map_smul,
    angularProj_angularProj, angularProj_unitAngularVel, inner_unitAngularVel_self hs hu]
  have h1 : ⟪unitAngularVel s u, angularProj u.1 w⟫_ℝ = ⟪unitAngularVel s u, w⟫_ℝ := by
    rw [← inner_angularProj_left, angularProj_unitAngularVel]
  rw [h1, eq_one_of_mem_conformalReparamDomain hs hu]; module

theorem ker_conformalReparamProjector {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    LinearMap.ker (conformalReparamProjector s u).toLinearMap =
      ℝ ∙ radialUnit u.1 ⊔ ℝ ∙ unitAngularVel s u := by
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, conformalReparamProjector_apply,
      sub_eq_zero, angularProj_apply, sub_eq_iff_eq_add'] at hz
    rw [hz]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine sup_le ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exacts [conformalReparamProjector_radialUnit s u,
      conformalReparamProjector_unitAngularVel hs hu]

theorem finrank_ker_conformalReparamProjector {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    Module.finrank ℝ (LinearMap.ker (conformalReparamProjector s u).toLinearMap) = 2 := by
  rw [ker_conformalReparamProjector hs hu]
  have hdisj : Disjoint (ℝ ∙ radialUnit u.1) (ℝ ∙ unitAngularVel s u) := by
    rw [Submodule.disjoint_def]; rintro z hz1 hz2
    rcases Submodule.mem_span_singleton.mp hz1 with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz2 with ⟨b, hb⟩
    have h0 := congr_arg (fun x : E ↦ ⟪radialUnit u.1, x⟫_ℝ) hb
    rw [real_inner_smul_right, inner_radialUnit_unitAngularVel, mul_zero,
      real_inner_smul_right, inner_radialUnit_self hu.1, mul_one] at h0
    rw [← h0, zero_smul]
  have hadd :=
    Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ radialUnit u.1) (ℝ ∙ unitAngularVel s u)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (radialUnit_ne_zero hu.1),
    finrank_span_singleton (unitAngularVel_ne_zero hs hu)] at hadd
  exact hadd

theorem finrank_range_conformalReparamProjector [FiniteDimensional ℝ E] {s : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    Module.finrank ℝ (LinearMap.range (conformalReparamProjector s u).toLinearMap) =
      Module.finrank ℝ E - 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (conformalReparamProjector s u).toLinearMap
  rw [finrank_ker_conformalReparamProjector hs hu] at hrn; omega

/-- Joint Fréchet derivative of `unitAngularVel s` on `conformalReparamDomain s`. -/
theorem hasFDerivAt_unitAngularVel {s : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    HasFDerivAt (unitAngularVel s)
      (((-‖u.1‖⁻¹ • ((innerSL ℝ (unitAngularVel s u)).smulRight (radialUnit u.1) +
            ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ *
                ⟪radialUnit u.1, u.2⟫_ℝ) •
              conformalReparamProjector s u))).comp (ContinuousLinearMap.fst ℝ E E) +
        (((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ •
            conformalReparamProjector s u).comp (ContinuousLinearMap.snd ℝ E E)))
      u := by
  rcases u with ⟨q, v⟩
  have hs1 : s = 1 := eq_one_of_mem_conformalReparamDomain hs hu; subst hs1
  have hq : q ≠ 0 := hu.1; have hpos : 0 < 1 * ⟪v, angularProj q v⟫_ℝ := hu.2
  set σ : ℝ := Real.sqrt (1 * ⟪v, angularProj q v⟫_ℝ)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hσ_sq : σ ^ 2 = ⟪v, angularProj q v⟫_ℝ := by simpa [σ] using Real.sq_sqrt hpos.le
  have hquad_d : HasFDerivAt (fun x : E × E ↦ 1 * ⟪x.2, angularProj x.1 x.2⟫_ℝ)
      (((-((2 : ℝ) * ‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ) • innerSL ℝ (angularProj q v)).comp
          (ContinuousLinearMap.fst ℝ E E) +
        ((2 : ℝ) • innerSL ℝ (angularProj q v)).comp (ContinuousLinearMap.snd ℝ E E))) (q, v) := by
    simpa only [one_mul] using hasFDerivAt_inner_angularProj_prod hq
  have hσ_inv_d := (hasDerivAt_inv hσ_ne).comp_hasFDerivAt (q, v) (hquad_d.sqrt hpos.ne')
  have hrad_fst : HasFDerivAt (fun x : E × E ↦ radialUnit x.1)
      ((‖q‖⁻¹ • angularProj q).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) :=
    (hasFDerivAt_radialUnit hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))
  have hproj_d := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).sub
    ((hrad_fst.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ))).smul hrad_fst)
  have hproj_d' :=
    hproj_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ angularProj_apply x.1 x.2)
  have hfun_u : unitAngularVel (E := E) 1 =
      fun x : E × E ↦ (Real.sqrt (1 * ⟪x.2, angularProj x.1 x.2⟫_ℝ))⁻¹ •
        angularProj x.1 x.2 := funext fun x ↦ unitAngularVel_apply 1 x
  rw [hfun_u]
  refine (hσ_inv_d.smul hproj_d').congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    conformalReparamProjector_apply, unitAngularVel_apply, real_inner_smul_left, smul_eq_mul,
    one_mul, Function.comp_apply]
  rw [inner_angularProj_left q dq v, real_inner_comm dq (angularProj q v)]
  have hrt : Real.sqrt ⟪v, angularProj q v⟫_ℝ = σ := by simp [σ, one_mul]
  rw [hrt]
  have hsub_dv : σ⁻¹ • (dv - (⟪radialUnit q, v⟫_ℝ • ‖q‖⁻¹ • angularProj q dq +
      (⟪radialUnit q, dv⟫_ℝ + ‖q‖⁻¹ * ⟪dq, angularProj q v⟫_ℝ) • radialUnit q)) =
    σ⁻¹ • (angularProj q dv - ⟪radialUnit q, v⟫_ℝ • ‖q‖⁻¹ • angularProj q dq -
      (‖q‖⁻¹ * ⟪dq, angularProj q v⟫_ℝ) • radialUnit q) := by
    congr 1; rw [angularProj_apply q dv]; module
  rw [hsub_dv]
  simp only [smul_sub, smul_smul]
  have h1 : -(σ ^ 2)⁻¹ * (1 / (2 * σ) *
      (-(2 * ‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ) * ⟪dq, angularProj q v⟫_ℝ +
        2 * ⟪angularProj q v, dv⟫_ℝ)) =
      ‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ * ⟪dq, angularProj q v⟫_ℝ * σ⁻¹ ^ 3 -
        ⟪angularProj q v, dv⟫_ℝ * σ⁻¹ ^ 3 := by field_simp [hσ_ne]; ring
  rw [h1]; module

end DomainAndProjector

/-! ### 2. Legendre Map, Hessian, Vanishing `Ω_F = 0`, `ker Ω_L`, and Almost Regularity -/

section LegendreAndKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical Legendre map `FL(q, v) = (q, (m / ‖q‖) • innerSL ℝ u)` on
`conformalReparamDomain s`. -/
theorem linearLegendreMap_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    linearLegendreMap (conformalReparamLagrangian s m) u =
      (u.1, (m / ‖u.1‖) • innerSL ℝ (unitAngularVel s u)) := by
  rcases u with ⟨q, v⟩
  refine Prod.ext (linearLegendreMap_fst _ _) ?_
  rw [linearLegendreMap_snd]
  have hcomp := (hasFDerivAt_sqrt_angularProj_div_norm s hu.1 hu.2).comp v
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
  have hmul := hcomp.const_mul (s * m)
  have hfun : (fun w ↦ conformalReparamLagrangian s m (q, w)) =
      fun y ↦ (s * m) * ((fun x : E × E ↦ Real.sqrt (s * ⟪x.2, angularProj x.1 x.2⟫_ℝ) / ‖x.1‖)
        ∘ Prod.mk q) y := funext fun w ↦ by simp [mul_div_assoc]
  rw [hfun, hmul.fderiv]; ext δv
  simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, zero_apply, zero_add, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    unitAngularVel_apply, real_inner_smul_left, smul_eq_mul]
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hu.1
  have hsig : Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu.2).ne'
  field_simp [hnq, hsig]; rw [hs, one_mul]

private noncomputable def innerDualCLM : E →L[ℝ] StrongDual ℝ E where
  toFun := innerSL ℝ
  map_add' := map_add _
  map_smul' c x := by ext y; simp
  cont := (innerSL ℝ).continuous
@[simp] private theorem innerDualCLM_apply (x : E) : innerDualCLM x = innerSL ℝ x := rfl

private noncomputable def reparamMomentumMap (s m : ℝ) (x : E × E) : StrongDual ℝ E :=
  (m / ‖x.1‖) • innerSL ℝ (unitAngularVel s x)

private theorem hasFDerivAt_reparamMomentumMap {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    HasFDerivAt (reparamMomentumMap s m)
      (((-(m / ‖u.1‖ ^ 2) • ((innerSL ℝ (radialUnit u.1)).smulRight
            (innerSL ℝ (unitAngularVel s u)) +
          (innerSL ℝ (unitAngularVel s u)).smulRight (innerSL ℝ (radialUnit u.1)) +
          ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ * ⟪radialUnit u.1, u.2⟫_ℝ) •
            ((innerDualCLM (E := E)).comp (conformalReparamProjector s u)))).comp
          (ContinuousLinearMap.fst ℝ E E)) +
        (((m / (‖u.1‖ * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))) •
            ((innerDualCLM (E := E)).comp (conformalReparamProjector s u))).comp
          (ContinuousLinearMap.snd ℝ E E)))
      u := by
  rcases u with ⟨q, v⟩
  have hq : q ≠ 0 := hu.1; have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hsig : Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu.2).ne'
  have hscalar : HasFDerivAt (fun x : E × E ↦ m / ‖x.1‖)
      ((-(m / ‖q‖ ^ 2) • innerSL ℝ (radialUnit q)).comp (ContinuousLinearMap.fst ℝ E E))
      (q, v) := by
    have h := ((hasFDerivAt_inv_norm hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))).const_mul m
    refine (show (fun x : E × E ↦ m / ‖x.1‖) = fun x ↦ m * ‖x.1‖⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _) ▸ h.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply,
      smul_eq_mul]
    ring
  have hdual : HasFDerivAt (fun x : E × E ↦ innerSL ℝ (unitAngularVel s x))
      ((innerDualCLM (E := E)).comp
        (((-‖q‖⁻¹ • ((innerSL ℝ (unitAngularVel s (q, v))).smulRight (radialUnit q) +
              ((Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ))⁻¹ * ⟪radialUnit q, v⟫_ℝ) •
                conformalReparamProjector s (q, v))).comp (ContinuousLinearMap.fst ℝ E E)) +
          (((Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ))⁻¹ •
              conformalReparamProjector s (q, v)).comp (ContinuousLinearMap.snd ℝ E E))))
      (q, v) :=
    (innerDualCLM (E := E)).hasFDerivAt.comp (q, v) (hasFDerivAt_unitAngularVel hs hu)
  refine (hscalar.smul hdual).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩; ext δw
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, innerDualCLM_apply,
    innerSL_apply_apply, map_add, map_smul, smul_eq_mul]
  field_simp [hnq, hsig]; ring

/-- Fiber Hessian of `L₃` on `conformalReparamDomain s` (Eq. (149)):
`M(q, v) w = (m / (‖q‖ * √(s * ⟪v, Π(q) v⟫))) • innerSL ℝ (P_u w)`. -/
theorem lagrangianHessian_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) (w : E) :
    lagrangianHessian (conformalReparamLagrangian s m) u w =
      (m / (‖u.1‖ * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))) •
        innerSL ℝ (conformalReparamProjector s u w) := by
  rcases u with ⟨q, v⟩
  have hev : (fun y : E ↦ (linearLegendreMap (conformalReparamLagrangian s m) (q, y)).2) =ᶠ[𝓝 v]
      reparamMomentumMap s m ∘ Prod.mk q := by
    filter_upwards [(isOpen_conformalReparamDomain s).preimage
      (continuous_const.prodMk continuous_id) |>.mem_nhds hu] with y hy
    rw [linearLegendreMap_conformalReparamLagrangian hs
      (show (q, y) ∈ conformalReparamDomain s from hy)]; rfl
  have hcomp := (hasFDerivAt_reparamMomentumMap (m := m) hs hu).comp v
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
  rw [lagrangianHessian_def, hev.fderiv_eq, hcomp.fderiv]; ext δw
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, zero_apply, zero_add,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, innerDualCLM_apply, innerSL_apply_apply]

/-- Mixed position-velocity derivative `N(q, v)` of `L₃` on `conformalReparamDomain s`. -/
theorem lagrangianMixedDeriv_conformalReparamLagrangian_apply {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) (δq₁ δq₂ : E) :
    lagrangianMixedDeriv (conformalReparamLagrangian s m) u δq₁ δq₂ =
      -(m / ‖u.1‖ ^ 2) *
        (⟪radialUnit u.1, δq₁⟫_ℝ * ⟪unitAngularVel s u, δq₂⟫_ℝ +
          ⟪unitAngularVel s u, δq₁⟫_ℝ * ⟪radialUnit u.1, δq₂⟫_ℝ +
          ((Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))⁻¹ * ⟪radialUnit u.1, u.2⟫_ℝ) *
            ⟪conformalReparamProjector s u δq₁, δq₂⟫_ℝ) := by
  rcases u with ⟨q, v⟩
  have hev : (fun x : E ↦ (linearLegendreMap (conformalReparamLagrangian s m) (x, v)).2) =ᶠ[𝓝 q]
      reparamMomentumMap s m ∘ (fun x ↦ (id x, v)) := by
    filter_upwards [(isOpen_conformalReparamDomain s).preimage
      (continuous_id.prodMk continuous_const) |>.mem_nhds hu] with x hx
    rw [linearLegendreMap_conformalReparamLagrangian hs
      (show (x, v) ∈ conformalReparamDomain s from hx)]; rfl
  have hcomp := (hasFDerivAt_reparamMomentumMap (m := m) hs hu).comp q
    ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) v q))
  rw [lagrangianMixedDeriv_def, hev.fderiv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply, map_zero,
    zero_apply, add_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerDualCLM_apply, innerSL_apply_apply, smul_eq_mul]

/-- Symmetry of `lagrangianMixedDeriv (L₃ s m) u`, forcing `F = 0` and `Ω_F = 0`. -/
theorem lagrangianMixedDeriv_conformalReparamLagrangian_symm {s m : ℝ} (hs : s ^ 2 = 1)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) (δq₁ δq₂ : E) :
    lagrangianMixedDeriv (conformalReparamLagrangian s m) u δq₁ δq₂ =
      lagrangianMixedDeriv (conformalReparamLagrangian s m) u δq₂ δq₁ := by
  rw [lagrangianMixedDeriv_conformalReparamLagrangian_apply hs hu,
    lagrangianMixedDeriv_conformalReparamLagrangian_apply hs hu,
    inner_conformalReparamProjector_left, real_inner_comm δq₁ (conformalReparamProjector s u δq₂)]
  ring

theorem lagrangianForceBilin_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    lagrangianForceBilin (conformalReparamLagrangian s m) u = 0 := by
  ext δq₁ δq₂
  rw [lagrangianForceBilin_apply,
    lagrangianMixedDeriv_conformalReparamLagrangian_symm hs hu δq₂ δq₁, sub_self]; rfl

theorem lagrangianOmegaF_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    lagrangianOmegaF (conformalReparamLagrangian s m) u = 0 := by
  ext v; rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl,
    lagrangianOmegaF_apply, lagrangianForceBilin_conformalReparamLagrangian hs hu]; rfl

theorem reducedForceBilin_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    reducedForceBilin (conformalReparamLagrangian s m) u = 0 := by
  ext ⟨x, _⟩ ⟨y, _⟩
  simp [reducedForceBilin_apply, lagrangianForceBilin_conformalReparamLagrangian hs hu]

theorem lagrangianOmega_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    lagrangianOmega (conformalReparamLagrangian s m) u =
      lagrangianOmegaM (conformalReparamLagrangian s m) u := by
  have hL2 : ContDiffAt ℝ 2 (conformalReparamLagrangian (E := E) s m) u :=
    ((contDiffOn_conformalReparamLagrangian s m).contDiffAt
      ((isOpen_conformalReparamDomain s).mem_nhds hu)).of_le (by simp)
  rw [lagrangianOmega_eq_add hL2, lagrangianOmegaF_conformalReparamLagrangian hs hu, zero_add]

theorem lagrangianOmega_conformalReparamLagrangian_apply {s m : ℝ} (hs : s ^ 2 = 1) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) (X Y : E × E) :
    lagrangianOmega (conformalReparamLagrangian s m) u ![X, Y] =
      (m / (‖u.1‖ * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ))) *
        (⟪conformalReparamProjector s u Y.2, X.1⟫_ℝ -
          ⟪conformalReparamProjector s u X.2, Y.1⟫_ℝ) := by
  rw [lagrangianOmega_conformalReparamLagrangian hs hu, lagrangianOmegaM_apply,
    lagrangianHessian_conformalReparamLagrangian hs hu,
    lagrangianHessian_conformalReparamLagrangian hs hu]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private theorem innerSL_injective : Function.Injective (innerSL ℝ : E → StrongDual ℝ E) := by
  intro x y h; rw [← sub_eq_zero]; by_contra hne
  have h0 := congr_arg (fun α : StrongDual ℝ E ↦ α (x - y)) h
  simp only [innerSL_apply_apply] at h0
  have hsq : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h0, sub_self]
  exact hne (by rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, hsq])

theorem hessianKer_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    hessianKer (conformalReparamLagrangian s m) u =
      ℝ ∙ radialUnit u.1 ⊔ ℝ ∙ unitAngularVel s u := by
  rw [← ker_conformalReparamProjector hs hu]; ext z
  rw [mem_hessianKer_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    lagrangianHessian_conformalReparamLagrangian hs hu]
  have hcoeff : m / (‖u.1‖ * Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ)) ≠ 0 :=
    div_ne_zero hm (mul_ne_zero (norm_ne_zero_iff.mpr hu.1) (Real.sqrt_pos.mpr hu.2).ne')
  rw [smul_eq_zero, or_iff_right hcoeff]
  exact ⟨fun h ↦ innerSL_injective (by simpa using h), fun h ↦ by simp [h]⟩

theorem finrank_hessianKer_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    Module.finrank ℝ (hessianKer (conformalReparamLagrangian s m) u) = 2 := by
  rw [hessianKer_conformalReparamLagrangian hs hm hu, ← ker_conformalReparamProjector hs hu,
    finrank_ker_conformalReparamProjector hs hu]

/-- Horizontal null vector field `U^q_{(1)}(q, v) = (q̂, 0)` (Eq. (151), lines 2936–2937). -/
noncomputable def reparamHorizNull₁ (u : E × E) : E × E := (radialUnit u.1, 0)
theorem reparamHorizNull₁_def (u : E × E) : reparamHorizNull₁ u = (radialUnit u.1, 0) := by rfl
@[simp, grind =] theorem reparamHorizNull₁_apply (u : E × E) :
    reparamHorizNull₁ u = (radialUnit u.1, 0) := by rfl

/-- Horizontal null vector field `U^q_{(2)}(q, v) = (u, 0)` (Eq. (151), lines 2938–2939). -/
noncomputable def reparamHorizNull₂ (s : ℝ) (u : E × E) : E × E := (unitAngularVel s u, 0)
theorem reparamHorizNull₂_def (s : ℝ) (u : E × E) :
    reparamHorizNull₂ s u = (unitAngularVel s u, 0) := by rfl
@[simp, grind =] theorem reparamHorizNull₂_apply (s : ℝ) (u : E × E) :
    reparamHorizNull₂ s u = (unitAngularVel s u, 0) := by rfl

/-- Vertical null vector field `U^v_{(1)}(q, v) = (0, q̂)` (Eq. (151), lines 2941–2942). -/
noncomputable def reparamVertNull₁ (u : E × E) : E × E := (0, radialUnit u.1)
theorem reparamVertNull₁_def (u : E × E) : reparamVertNull₁ u = (0, radialUnit u.1) := by rfl
@[simp, grind =] theorem reparamVertNull₁_apply (u : E × E) :
    reparamVertNull₁ u = (0, radialUnit u.1) := by rfl

/-- Vertical null vector field `U^v_{(2)}(q, v) = (0, u)` (Eq. (151), lines 2943–2944). -/
noncomputable def reparamVertNull₂ (s : ℝ) (u : E × E) : E × E := (0, unitAngularVel s u)
theorem reparamVertNull₂_def (s : ℝ) (u : E × E) :
    reparamVertNull₂ s u = (0, unitAngularVel s u) := by rfl
@[simp, grind =] theorem reparamVertNull₂_apply (s : ℝ) (u : E × E) :
    reparamVertNull₂ s u = (0, unitAngularVel s u) := by rfl

theorem contDiffOn_reparamHorizNull₁ (s : ℝ) :
    ContDiffOn ℝ ∞ (reparamHorizNull₁ (E := E)) (conformalReparamDomain s) :=
  (contDiffOn_radialUnit.comp (contDiff_fst.contDiffOn (s := conformalReparamDomain s))
    fun _ hu ↦ hu.1).prodMk contDiffOn_const

theorem contDiffOn_reparamHorizNull₂ (s : ℝ) :
    ContDiffOn ℝ ∞ (reparamHorizNull₂ (E := E) s) (conformalReparamDomain s) :=
  (contDiffOn_unitAngularVel s).prodMk contDiffOn_const

theorem contDiffOn_reparamVertNull₁ (s : ℝ) :
    ContDiffOn ℝ ∞ (reparamVertNull₁ (E := E)) (conformalReparamDomain s) :=
  contDiffOn_const.prodMk
    (contDiffOn_radialUnit.comp (contDiff_fst.contDiffOn (s := conformalReparamDomain s))
      fun _ hu ↦ hu.1)

theorem contDiffOn_reparamVertNull₂ (s : ℝ) :
    ContDiffOn ℝ ∞ (reparamVertNull₂ (E := E) s) (conformalReparamDomain s) :=
  contDiffOn_const.prodMk (contDiffOn_unitAngularVel s)

theorem isVertNullSectionOn_reparamVertNull₁ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsVertNullSectionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamVertNull₁ :=
  isVertNullSectionOn_iff.mpr fun u hu ↦ by
    rw [mem_vertNullSubspace_iff, reparamVertNull₁_apply,
      hessianKer_conformalReparamLagrangian hs hm hu]
    exact ⟨rfl, Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))⟩

theorem isVertNullSectionOn_reparamVertNull₂ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsVertNullSectionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      (reparamVertNull₂ s) :=
  isVertNullSectionOn_iff.mpr fun u hu ↦ by
    rw [mem_vertNullSubspace_iff, reparamVertNull₂_apply,
      hessianKer_conformalReparamLagrangian hs hm hu]
    exact ⟨rfl, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩

theorem omegaLKer_conformalReparamLagrangian {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) {u : E × E}
    (hu : u ∈ conformalReparamDomain s) :
    omegaLKer (conformalReparamLagrangian s m) u =
      Submodule.span ℝ {reparamHorizNull₁ u, reparamHorizNull₂ s u,
        reparamVertNull₁ u, reparamVertNull₂ s u} := by
  have hL2 : ContDiffAt ℝ 2 (conformalReparamLagrangian (E := E) s m) u :=
    ((contDiffOn_conformalReparamLagrangian s m).contDiffAt
      ((isOpen_conformalReparamDomain s).mem_nhds hu)).of_le (by simp)
  apply le_antisymm
  · rintro ⟨K₁, K₂⟩ hK
    rcases (mem_omegaLKer_iff hL2).mp hK with ⟨h1, h2⟩
    have hK2 : K₂ ∈ hessianKer (conformalReparamLagrangian s m) u :=
      mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun w ↦ by
        simpa [lagrangianForceBilin_conformalReparamLagrangian hs hu] using h2 w)
    rw [hessianKer_conformalReparamLagrangian hs hm hu] at h1 hK2
    rcases Submodule.mem_sup.mp h1 with ⟨_, h1q, _, h1u, h1eq⟩
    rcases Submodule.mem_span_singleton.mp h1q with ⟨a₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp h1u with ⟨a₂, rfl⟩
    rcases Submodule.mem_sup.mp hK2 with ⟨_, h2q, _, h2u, h2eq⟩
    rcases Submodule.mem_span_singleton.mp h2q with ⟨b₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp h2u with ⟨b₂, rfl⟩
    have hsplit : (K₁, K₂) = a₁ • reparamHorizNull₁ u + a₂ • reparamHorizNull₂ s u +
        b₁ • reparamVertNull₁ u + b₂ • reparamVertNull₂ s u :=
      Prod.ext
        (by simp only [Prod.fst_add, Prod.smul_fst, reparamHorizNull₁_apply,
          reparamHorizNull₂_apply, reparamVertNull₁_apply, reparamVertNull₂_apply, smul_zero,
          add_zero, h1eq])
        (by simp only [Prod.snd_add, Prod.smul_snd, reparamHorizNull₁_apply,
          reparamHorizNull₂_apply, reparamVertNull₁_apply, reparamVertNull₂_apply, smul_zero,
          zero_add, h2eq])
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · refine Submodule.span_le.mpr ?_
    rintro K (rfl | rfl | rfl | rfl) <;> refine (mem_omegaLKer_iff hL2).mpr ⟨?_, fun w ↦ ?_⟩
    · rw [reparamHorizNull₁_apply, hessianKer_conformalReparamLagrangian hs hm hu]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · simp [lagrangianForceBilin_conformalReparamLagrangian hs hu]
    · rw [reparamHorizNull₂_apply, hessianKer_conformalReparamLagrangian hs hm hu]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · simp [lagrangianForceBilin_conformalReparamLagrangian hs hu]
    · simp
    · simp only [reparamVertNull₁_apply, lagrangianForceBilin_conformalReparamLagrangian hs hu,
        lagrangianHessian_conformalReparamLagrangian hs hu, conformalReparamProjector_radialUnit,
        zero_apply, map_zero, smul_zero, neg_zero]
    · simp
    · simp only [reparamVertNull₂_apply, lagrangianForceBilin_conformalReparamLagrangian hs hu,
        lagrangianHessian_conformalReparamLagrangian hs hu,
        conformalReparamProjector_unitAngularVel hs hu, zero_apply, map_zero, smul_zero, neg_zero]

theorem finrank_omegaLKer_conformalReparamLagrangian [FiniteDimensional ℝ E] {s m : ℝ}
    (hs : s ^ 2 = 1) (hm : m ≠ 0) {u : E × E} (hu : u ∈ conformalReparamDomain s) :
    Module.finrank ℝ (omegaLKer (conformalReparamLagrangian s m) u) = 4 := by
  have hL2 : ContDiffAt ℝ 2 (conformalReparamLagrangian (E := E) s m) u :=
    ((contDiffOn_conformalReparamLagrangian s m).contDiffAt
      ((isOpen_conformalReparamDomain s).mem_nhds hu)).of_le (by simp)
  rw [(finrank_omegaLKer_eq_two_mul_iff hL2).mpr
      (reducedForceBilin_conformalReparamLagrangian hs hu),
    finrank_hessianKer_conformalReparamLagrangian hs hm hu]

theorem isOmegaLBarKerSectionOn_reparamHorizNull₁ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      reparamHorizNull₁ := by
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s,
      (contDiffOn_reparamHorizNull₁ (E := E) s).differentiableOn (by simp),
      fun u hu ↦ ?_, fun G hGd hG u hu ↦ ?_⟩
  · rw [omegaLKer_conformalReparamLagrangian hs hm hu]; exact Submodule.subset_span (by simp)
  · have hnhds := (isOpen_conformalReparamDomain s).mem_nhds hu
    have hPd := ((contDiffOn_reparamHorizNull₁ (E := E) s).contDiffAt hnhds).differentiableAt
      (by simp)
    have hG1 : ∀ x ∈ conformalReparamDomain s, (G x).1 = 0 := fun x hx ↦
      (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
    rw [mem_vertSubspace_iff, fst_lieBracket_of_vert (isOpen_conformalReparamDomain s) hu
      (hGd.differentiableAt hnhds) hPd hG1]
    have hrad : HasFDerivAt (fun x : E × E ↦ radialUnit x.1)
        ((‖u.1‖⁻¹ • angularProj u.1).comp (ContinuousLinearMap.fst ℝ E E)) u :=
      (hasFDerivAt_radialUnit hu.1).comp u (hasFDerivAt_fst (𝕜 := ℝ))
    change fderiv ℝ (fun x : E × E ↦ radialUnit x.1) u (G u) = 0
    rw [hrad.fderiv]; simp [hG1 u hu]

theorem isOmegaLBarKerSectionOn_reparamHorizNull₂ {s m : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0) :
    IsOmegaLBarKerSectionOn (conformalReparamLagrangian (E := E) s m) (conformalReparamDomain s)
      (reparamHorizNull₂ s) := by
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s,
      (contDiffOn_reparamHorizNull₂ (E := E) s).differentiableOn (by simp),
      fun u hu ↦ ?_, fun G hGd hG u hu ↦ ?_⟩
  · rw [omegaLKer_conformalReparamLagrangian hs hm hu]; exact Submodule.subset_span (by simp)
  · have hnhds := (isOpen_conformalReparamDomain s).mem_nhds hu
    have hPd := ((contDiffOn_reparamHorizNull₂ (E := E) s).contDiffAt hnhds).differentiableAt
      (by simp)
    have hG1 : ∀ x ∈ conformalReparamDomain s, (G x).1 = 0 := fun x hx ↦
      (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x hx)).1
    have hG2 : (G u).2 ∈ LinearMap.ker (conformalReparamProjector s u).toLinearMap := by
      rw [ker_conformalReparamProjector hs hu, ← hessianKer_conformalReparamLagrangian hs hm hu]
      exact (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u hu)).2
    rw [mem_vertSubspace_iff, fst_lieBracket_of_vert (isOpen_conformalReparamDomain s) hu
      (hGd.differentiableAt hnhds) hPd hG1]
    change fderiv ℝ (unitAngularVel s) u (G u) = 0
    rw [(hasFDerivAt_unitAngularVel hs hu).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hG1 u hu, map_zero, zero_add, smul_apply]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hG2
    rw [hG2, smul_zero]

theorem isAlmostRegularLagrangianOn_conformalReparamLagrangian [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {s m : ℝ} (hs : s = 1) (hm : m ≠ 0) :
    IsAlmostRegularLagrangianOn (conformalReparamLagrangian (E := E) s m)
      (conformalReparamDomain s) 2 := by
  have hs2 : s ^ 2 = 1 := by simp [hs]
  have hne : (conformalReparamDomain (E := E) s).Nonempty :=
    (nonempty_conformalReparamDomain_iff hs2).mpr ⟨hs, hdim⟩
  refine isAlmostRegularLagrangianOn_iff.mpr
    ⟨isOpen_conformalReparamDomain s, hne, contDiffOn_conformalReparamLagrangian s m,
      fun u hu ↦ finrank_hessianKer_conformalReparamLagrangian hs2 hm hu,
      ⟨4, fun u hu ↦ finrank_omegaLKer_conformalReparamLagrangian hs2 hm hu⟩, ?_, inferInstance⟩
  rintro _ ⟨u₀, hu₀, rfl⟩
  have hs1 : s = 1 := hs
  set q₀ := u₀.1; set uvec₀ := unitAngularVel s u₀
  let φ : ℝ × ℝ → E × E := fun p ↦ (q₀, p.1 • radialUnit q₀ + p.2 • uvec₀)
  have hφ_cont : Continuous φ := continuous_const.prodMk
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have hconn_dom : IsConnected (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).prod (convex_Ioi (0 : ℝ))).isConnected
      ⟨(0, 1), Set.mem_univ _, by norm_num⟩
  have himg : φ '' (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      {u ∈ conformalReparamDomain s |
        linearLegendreMap (conformalReparamLagrangian s m) u =
          linearLegendreMap (conformalReparamLagrangian s m) u₀} := by
    ext u; refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
      have hproj_φ : angularProj q₀ (a • radialUnit q₀ + b • uvec₀) = b • uvec₀ := by
        rw [map_add, map_smul, map_smul, angularProj_radialUnit, smul_zero, zero_add,
          angularProj_unitAngularVel]
      have hquad_φ : ⟪a • radialUnit q₀ + b • uvec₀,
          angularProj q₀ (a • radialUnit q₀ + b • uvec₀)⟫_ℝ = b ^ 2 := by
        rw [hproj_φ, inner_add_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right]
        dsimp only [uvec₀, q₀]
        rw [inner_radialUnit_unitAngularVel, inner_unitAngularVel_self hs2 hu₀, hs1]; ring
      have hu_mem : (q₀, a • radialUnit q₀ + b • uvec₀) ∈ conformalReparamDomain s :=
        ⟨hu₀.1, by rw [hquad_φ, hs1, one_mul]; exact sq_pos_of_pos hb⟩
      refine ⟨hu_mem, ?_⟩
      rw [linearLegendreMap_conformalReparamLagrangian hs2 hu_mem,
        linearLegendreMap_conformalReparamLagrangian hs2 hu₀]
      have huvec : unitAngularVel s (q₀, a • radialUnit q₀ + b • uvec₀) = uvec₀ := by
        rw [unitAngularVel_apply, hquad_φ, hs1, one_mul, Real.sqrt_sq hb.le, hproj_φ, smul_smul,
          inv_mul_cancel₀ hb.ne', one_smul]
      exact Prod.ext rfl (by rw [huvec])
    · rintro ⟨hu, hFL⟩
      rw [linearLegendreMap_conformalReparamLagrangian hs2 hu,
        linearLegendreMap_conformalReparamLagrangian hs2 hu₀] at hFL
      have hq_eq : u.1 = q₀ := (Prod.ext_iff.mp hFL).1
      have hp_eq := (Prod.ext_iff.mp hFL).2
      have hcoeff : m / ‖q₀‖ ≠ 0 := div_ne_zero hm (norm_ne_zero_iff.mpr hu₀.1)
      have huvec_eq : unitAngularVel s u = uvec₀ := by
        rw [hq_eq, ← sub_eq_zero, ← smul_sub, smul_eq_zero] at hp_eq
        rcases hp_eq with hc | hs0
        · exact absurd hc hcoeff
        · rw [← map_sub] at hs0
          exact sub_eq_zero.mp (innerSL_injective (hs0.trans (map_zero _).symm))
      let σ := Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ)
      have hσ : 0 < σ := Real.sqrt_pos.mpr hu.2
      refine ⟨(⟪radialUnit q₀, u.2⟫_ℝ, σ), ⟨Set.mem_univ _, hσ⟩, Prod.ext hq_eq.symm ?_⟩
      dsimp only [φ]
      have hpu : angularProj q₀ u.2 = σ • uvec₀ := by
        rw [← huvec_eq, ← hq_eq, unitAngularVel_apply, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      rw [← hpu, angularProj_apply]; abel
  rw [← himg]; exact hconn_dom.image φ hφ_cont.continuousOn

end LegendreAndKernel

end Papers.arxiv_2006_02614
