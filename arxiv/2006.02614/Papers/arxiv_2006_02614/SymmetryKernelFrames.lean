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

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Papers.arxiv_2006_02614.AdaptedLegendreChart

import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Symmetry Kernel Frames and Normalizer Algebra

Symplectic orthogonal characterization of the Legendre pushforward of `ker Ω_L`, existence of
local smooth symmetry-kernel frames for `ker̄ Ω_L` (Lemma 5), and involutivity and local bases of
the normalizer distribution `T̄P_L`, under standard Lean axioms.

## Main declarations

- `contDiffOn_hamiltonianVectorField_of_isOpen`,
  `map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero`,
  `exists_local_basis_omegaLBarKer`, `exists_local_basis_omegaLBarKer_of_almostRegular`,
  `exists_local_basis_vertNullNormalizer`,
  `isVertNullNormalizerOn_iff_fderiv_pushforward_vertNull`,
  `lieBracket_isVertNullNormalizerOn`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Lemma 5 (`\label{basis}`, lines 1249–1316): `exists_local_basis_omegaLBarKer`,
  `exists_local_basis_omegaLBarKer_of_almostRegular`.
- Normalizer algebra `T̄P_L` (`\label{Proj-V}`, line 2002):
  `exists_local_basis_vertNullNormalizer`, `lieBracket_isVertNullNormalizerOn`.

## Implementation notes

Lemma 5 (`\label{basis}`) requires `dim(ker Ω_L) = 2 N_0` (equivalently
`reducedForceBilin L u = 0`), stated explicitly.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. Symplectic orthogonal pushforward, Lemma 5, and normalizer algebra -/

section SymplecticAndFrames
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smoothness (`ContDiffOn ℝ m`) of `Ω.hamiltonianVectorField H` on an open set `S`. -/
theorem contDiffOn_hamiltonianVectorField_of_isOpen {V_sp : Type*} [NormedAddCommGroup V_sp]
    [NormedSpace ℝ V_sp] [FiniteDimensional ℝ V_sp] (Ω : SymplecticForm V_sp) {S : Set V_sp}
    (hS : IsOpen S) {H : V_sp → ℝ} {m n : ℕ∞ω} (hH : ContDiffOn ℝ n H S) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (Ω.hamiltonianVectorField H) S := by
  rw [show Ω.hamiltonianVectorField H =
      fun x ↦ Ω.toBilinForm.toContinuousBilinearMap.inverse (fderiv ℝ H x) from
    funext (Ω.hamiltonianVectorField_def H)]
  exact Ω.toBilinForm.toContinuousBilinearMap.inverse.contDiff.comp_contDiffOn
    (hH.fderiv_of_isOpen hS hmn)

/-- Under `reducedForceBilin L u = 0`, the Legendre pushforward of `omegaLKer L u` equals the
symplectic orthogonal complement of `range (fderiv ℝ (linearLegendreMap L) u)`. -/
theorem map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero {L : E × E → ℝ}
    {u : E × E} (hL : ContDiffAt ℝ 2 L u) (hF : reducedForceBilin L u = 0) :
    Submodule.map (fderiv ℝ (linearLegendreMap L) u).toLinearMap (omegaLKer L u) =
      (strongDualCotangentSymplecticForm (V := E)).orthogonal
        (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) := by
  let Ω_can := strongDualCotangentSymplecticForm (V := E)
  let dL := (fderiv ℝ (linearLegendreMap L) u).toLinearMap
  have hle : Submodule.map dL (omegaLKer L u) ≤ Ω_can.orthogonal (LinearMap.range dL) := by
    rintro _ ⟨K, hK, rfl⟩
    refine Ω_can.mem_orthogonal_iff'.mpr ?_
    rintro _ ⟨Y, rfl⟩
    change strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) u K)
      (fderiv ℝ (linearLegendreMap L) u Y) = 0
    rw [← lagrangianOmega_eq_pullback_symplectic hL, ← omegaLFlat_apply,
      mem_omegaLKer_iff_flat.mp hK, zero_apply]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  let fK : omegaLKer L u →ₗ[ℝ] E × StrongDual ℝ E := dL.comp (omegaLKer L u).subtype
  have hrange_fK : LinearMap.range fK = Submodule.map dL (omegaLKer L u) := by ext z; simp [fK]
  have hmap_ker : Submodule.map (omegaLKer L u).subtype (LinearMap.ker fK) =
      vertNullSubspace L u := by
    ext X; refine ⟨?_, fun hX ↦ ⟨⟨X, vertNullSubspace_le_omegaLKer hL hX⟩, ?_, rfl⟩⟩
    · rintro ⟨⟨_, _⟩, h0, rfl⟩; rw [← ker_fderiv_linearLegendreMap hL]; exact h0
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; change X ∈ LinearMap.ker dL
      rwa [ker_fderiv_linearLegendreMap hL]
  have hker_fK : Module.finrank ℝ (LinearMap.ker fK) = Module.finrank ℝ (hessianKer L u) := by
    rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype (omegaLKer L u))
      _).finrank_eq, hmap_ker, finrank_vertNullSubspace]
  have hrn_fK := LinearMap.finrank_range_add_finrank_ker fK
  rw [hrange_fK, hker_fK, (finrank_omegaLKer_eq_two_mul_iff hL).mpr hF] at hrn_fK
  have hrn_dL := LinearMap.finrank_range_add_finrank_ker dL
  rw [ker_fderiv_linearLegendreMap hL, finrank_vertNullSubspace, Module.finrank_prod] at hrn_dL
  have horth := Ω_can.finrank_add_finrank_orthogonal (LinearMap.range dL)
  rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at horth
  dsimp only [Ω_can, dL] at horth hrn_dL hrn_fK ⊢; omega

/-- Local symmetry-kernel frame theorem (Lemma 5): under constant Hessian nullity `N₀` and
`reducedForceBilin L u = 0`, constructs an open neighborhood `U₀ ⊆ U` around `u₀` and smooth
vector fields `P G : Fin N₀ → E × E → E × E` spanning `omegaLKer L u` with `P i` in `ker̄ Ω_L`
and `G i` in `vertNullSubspace L`. -/
theorem exists_local_basis_omegaLBarKer {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (P G : Fin N₀ → E × E → E × E),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ i, ContDiffOn ℝ ∞ (P i) U₀) ∧ (∀ i, ContDiffOn ℝ ∞ (G i) U₀) ∧
      (∀ i, IsOmegaLBarKerSectionOn L U₀ (P i)) ∧
      (∀ i, IsVertNullSectionOn L U₀ (G i)) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u) ∧
      (∀ u ∈ U₀, ∃ b : Module.Basis (Fin N₀ ⊕ Fin N₀) ℝ (omegaLKer L u),
        ∀ i : Fin N₀, (b (Sum.inl i) : E × E) = P i u ∧ (b (Sum.inr i) : E × E) = G i u) := by
  obtain ⟨W, hW, projK₀, r, e, bK, -, -, γ₀, -, -, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, hderiv_inv, hfiber_null, -, -, -, hV_cot_open, -, -, -, -, -, -, -,
      hγ₀_smooth, himg_zero, hγ₀_li, hrange_ker⟩ := exists_local_chart_pkg hU hL hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let V_cot := {s : E × StrongDual ℝ E |
    cotangentRestrictCLM W s ∈ Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r}
  have hFL_mem : ∀ u ∈ e.source, linearLegendreMap L u ∈ V_cot := fun u hu ↦
    (himg_zero ▸ ⟨u, hu, rfl⟩ : linearLegendreMap L u ∈ {s ∈ V_cot | ∀ i, γ₀ i s = 0}).1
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
    he_symm_smooth.fderiv_of_isOpen e.open_target (by simp)
  have hΦ_maps : MapsTo (adaptedLegendreMap L W projK₀) e.source e.target := he_coe ▸ e.mapsTo
  have hΦ_src_smooth : ContDiffOn ℝ ∞ (adaptedLegendreMap L W projK₀) e.source :=
    (contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)).mono he_src_U
  have hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply
      (((cotangentRestrictCLM W).contDiff.comp_contDiffOn
        ((hX_ham_smooth i).comp ((contDiffOn_linearLegendreMap hU hL (by simp)).mono he_src_U)
          hFL_mem)).prodMk contDiffOn_const)
  have hG_smooth : ∀ i, ContDiffOn ℝ ∞ (G i) e.source := fun i ↦
    (hdsymm_smooth.comp hΦ_src_smooth hΦ_maps).clm_apply contDiffOn_const
  have hX_orth : ∀ i, ∀ u ∈ e.source, X_ham i (linearLegendreMap L u) ∈
      Ω_can.orthogonal (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) := by
    intro i u hu
    refine Ω_can.mem_orthogonal_iff'.mpr fun w hw ↦ ?_
    rw [Ω_can.apply_hamiltonianVectorField]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hrange_ker u hu ▸ hw) i)
  have hdL_P : ∀ i, ∀ u ∈ e.source,
      fderiv ℝ (linearLegendreMap L) u (P i u) = X_ham i (linearLegendreMap L u) := by
    intro i u hu
    have hu_U : u ∈ U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    have horth := hX_orth i u hu
    rw [← map_omegaLKer_eq_orthogonal_range_of_reducedForceBilin_eq_zero hL2u (hF u hu_U)]
      at horth
    rcases horth with ⟨Z, _, hZ⟩
    change fderiv ℝ (linearLegendreMap L) u Z = _ at hZ
    have hdΦP : fderiv ℝ (adaptedLegendreMap L W projK₀) u (P i u) =
        (cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)), 0) :=
      congr_arg (· (cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)), 0))
        (hderiv_inv u hu).1
    rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL2u).fderiv] at hdΦP
    have hπ1 : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u (P i u)) =
        cotangentRestrictCLM W (X_ham i (linearLegendreMap L u)) := (Prod.ext_iff.mp hdΦP).1
    have hπ_eq : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u (P i u - Z)) = 0 := by
      rw [map_sub, map_sub, hπ1, hZ, sub_self]
    have hsurj_u : Function.Surjective (fderiv ℝ (adaptedLegendreMap L W projK₀) u) := fun z ↦
      ⟨fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) z, congr_arg (· z) (hderiv_inv u hu).1⟩
    have hdiff0 := cotangentRestrict_injOn_range_fderiv_linearLegendreMap hL2u hW
      ((hrank u hu_U).trans (hrank u₀ hu₀).symm) hsurj_u hπ_eq
    rw [map_sub] at hdiff0; exact (sub_eq_zero.mp hdiff0).trans hZ
  have hP_ker : ∀ i, ∀ u ∈ e.source, P i u ∈ omegaLKer L u := fun i u hu ↦ by
    have hL2u : ContDiffAt ℝ 2 L u :=
      (hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    refine mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ ?_)
    rw [omegaLFlat_apply, lagrangianOmega_eq_pullback_symplectic hL2u, hdL_P i u hu]
    exact Ω_can.mem_orthogonal_iff'.mp (hX_orth i u hu) _ ⟨Y, rfl⟩
  have hP_bar : ∀ i, IsOmegaLBarKerSectionOn L e.source (P i) := fun i ↦
    isOmegaLBarKerSectionOn_iff.mpr
      ⟨e.open_source, (hP_smooth i).differentiableOn (by simp), hP_ker i,
        fun G' hG'_diff hG' u hu ↦
          mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
            (lieBracket_vertNull_mem_of_pushforward_comp e.open_source
              ((hL.of_le (by simp)).mono he_src_U) ((hP_smooth i).differentiableOn (by simp))
              hG'_diff hG' (hdL_P i) hu
              (((hX_ham_smooth i).contDiffAt (hV_cot_open.mem_nhds (hFL_mem u hu)))
                |>.differentiableAt (by simp)))).1⟩
  have hG_null : ∀ i, IsVertNullSectionOn L e.source (G i) := fun i ↦
    isVertNullSectionOn_iff.mpr fun u hu ↦ by
      have hp := he_target ▸ hΦ_maps hu
      have h1 := hfiber_null _ hp.1 _ hp.2 (bK i)
      have hsymm_u : e.symm (adaptedLegendreMap L W projK₀ u) = u := by
        rw [← he_app]; exact e.left_inv hu
      rwa [Prod.eta (adaptedLegendreMap L W projK₀ u), hsymm_u] at h1
  have hPG_li : ∀ u ∈ e.source,
      LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u)) := by
    intro u hu
    have hL2u : ContDiffAt ℝ 2 L u :=
      (hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type] at hc
    have hdL_G : ∀ j, fderiv ℝ (linearLegendreMap L) u (G j u) = 0 := fun j ↦
      LinearMap.mem_ker.mp (by
        rw [ker_fderiv_linearLegendreMap hL2u]; exact isVertNullSectionOn_iff.mp (hG_null j) u hu)
    have hdL_sum : ∑ i, c (Sum.inl i) • X_ham i (linearLegendreMap L u) = 0 := by
      have h1 := congr_arg (fderiv ℝ (linearLegendreMap L) u) hc
      simpa only [Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul, hdL_P _ u hu, hdL_G,
        smul_zero, Finset.sum_const_zero, add_zero, map_zero] using h1
    have hdγ_sum : ∑ i, c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u) = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      let ev_v : (E × StrongDual ℝ E) →ₗ[ℝ] ℝ := Ω_can.toBilinForm.flip v
      have h1 := congr_arg ev_v hdL_sum
      rw [map_sum, map_zero] at h1
      have hterm : ∀ i, ev_v (c (Sum.inl i) • X_ham i (linearLegendreMap L u)) =
          (ContinuousLinearMap.apply ℝ ℝ v)
            (c (Sum.inl i) • fderiv ℝ (γ₀ i) (linearLegendreMap L u)) := fun i ↦ by
        rw [map_smul, smul_eq_mul]
        change c (Sum.inl i) * Ω_can (X_ham i (linearLegendreMap L u)) v =
          c (Sum.inl i) * fderiv ℝ (γ₀ i) (linearLegendreMap L u) v
        rw [Ω_can.apply_hamiltonianVectorField]
      simp only [hterm, ← map_sum] at h1; simpa using h1
    have hc_inl : ∀ i, c (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp (hγ₀_li _ (hFL_mem u hu)) (fun i ↦ c (Sum.inl i)) hdγ_sum
    have hG_sum : ∑ j, c (Sum.inr j) • G j u = 0 := by simpa [hc_inl] using hc
    have hdΦG : ∀ j, fderiv ℝ (adaptedLegendreMap L W projK₀) u (G j u) = (0, bK j) := fun j ↦
      congr_arg (· (0, bK j)) (hderiv_inv u hu).1
    have hbK_sum : ∑ j, c (Sum.inr j) • bK j = 0 := by
      have h1 := congr_arg (fun x ↦ (fderiv ℝ (adaptedLegendreMap L W projK₀) u x).2) hG_sum
      simpa only [map_sum, map_smul, hdΦG, map_zero, Prod.snd_zero, Prod.snd_sum,
        Prod.smul_snd] using h1
    have hc_inr : ∀ j, c (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent (fun j ↦ c (Sum.inr j)) hbK_sum
    rintro (i | j); · exact hc_inl i
    · exact hc_inr j
  have hPG_basis : ∀ u ∈ e.source,
      (∃ b : Module.Basis (Fin N₀ ⊕ Fin N₀) ℝ (omegaLKer L u),
        ∀ i : Fin N₀, (b (Sum.inl i) : E × E) = P i u ∧ (b (Sum.inr i) : E × E) = G i u) ∧
      Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u := by
    intro u hu
    have hu_U : u ∈ U := he_src_U hu
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    let v_sub : Fin N₀ ⊕ Fin N₀ → omegaLKer L u :=
      Sum.elim (fun i ↦ ⟨P i u, hP_ker i u hu⟩)
        (fun i ↦ ⟨G i u, vertNullSubspace_le_omegaLKer hL2u
          (isVertNullSectionOn_iff.mp (hG_null i) u hu)⟩)
    have hcoe_v : (omegaLKer L u).subtype ∘ v_sub = Sum.elim (fun i ↦ P i u) (fun i ↦ G i u) := by
      funext k; cases k <;> rfl
    have hli_sub : LinearIndependent ℝ v_sub :=
      LinearIndependent.of_comp (omegaLKer L u).subtype (hcoe_v.symm ▸ hPG_li u hu)
    have hcard : Fintype.card (Fin N₀ ⊕ Fin N₀) = Module.finrank ℝ (omegaLKer L u) := by
      rw [Fintype.card_sum, Fintype.card_fin, (finrank_omegaLKer_eq_two_mul_iff hL2u).mpr
        (hF u hu_U), hrank u hu_U, two_mul]
    let b_u := basisOfLinearIndependentOfCardEqFinrank' v_sub hli_sub hcard
    have hb_coe : ∀ k, (b_u k : E × E) = Sum.elim (fun i ↦ P i u) (fun i ↦ G i u) k := fun k ↦ by
      change ((omegaLKer L u).subtype ∘ ⇑b_u) k = _
      rw [coe_basisOfLinearIndependentOfCardEqFinrank', hcoe_v]
    have hspan : Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u := by
      have hmap := congr_arg (Submodule.map (omegaLKer L u).subtype) b_u.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
        show ((omegaLKer L u).subtype ∘ ⇑b_u) = Sum.elim (fun i ↦ P i u) (fun i ↦ G i u) from
          funext hb_coe] at hmap
      exact hmap
    exact ⟨⟨b_u, fun i ↦ ⟨hb_coe (Sum.inl i), hb_coe (Sum.inr i)⟩⟩, hspan⟩
  exact ⟨e.source, P, G, e.open_source, hu₀_src, he_src_U, hP_smooth, hG_smooth, hP_bar, hG_null,
    hPG_li, fun u hu ↦ (hPG_basis u hu).2, fun u hu ↦ (hPG_basis u hu).1⟩

/-- Specialization of `exists_local_basis_omegaLBarKer` to `IsAlmostRegularLagrangianOn`. -/
theorem exists_local_basis_omegaLBarKer_of_almostRegular {L : E × E → ℝ} {U : Set (E × E)}
    {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (P G : Fin N₀ → E × E → E × E),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ i, ContDiffOn ℝ ∞ (P i) U₀) ∧ (∀ i, ContDiffOn ℝ ∞ (G i) U₀) ∧
      (∀ i, IsOmegaLBarKerSectionOn L U₀ (P i)) ∧
      (∀ i, IsVertNullSectionOn L U₀ (G i)) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ P i u) (fun i ↦ G i u))) =
        omegaLKer L u) ∧
      (∀ u ∈ U₀, ∃ b : Module.Basis (Fin N₀ ⊕ Fin N₀) ℝ (omegaLKer L u),
        ∀ i : Fin N₀, (b (Sum.inl i) : E × E) = P i u ∧ (b (Sum.inr i) : E × E) = G i u) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_smooth, hrank, -, -, -⟩
  exact exists_local_basis_omegaLBarKer hU hL_smooth hrank hF hu₀

/-- Local `2 D`-dimensional coordinate basis of `IsVertNullNormalizerOn` (`dim T̄P_L = 2 D`). -/
theorem exists_local_basis_vertNullNormalizer {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (Y : Fin (2 * Module.finrank ℝ E) → E × E → E × E),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ A, ContDiffOn ℝ ∞ (Y A) U₀) ∧
      (∀ A, IsVertNullNormalizerOn L U₀ (Y A)) ∧
      (∀ u ∈ U₀, ∃ b : Module.Basis (Fin (2 * Module.finrank ℝ E)) ℝ (E × E),
        ∀ A, b A = Y A u) := by
  obtain ⟨W, hW, projK₀, r, e, -, -, ψ, -, -, -, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, hderiv_inv, -, -, -, hV_base_open, -, -, -, -, hψ_smooth, -, hψ_target,
      -, -, -, -, -⟩ := exists_local_chart_pkg hU hL hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let Tgt := (E × StrongDual ℝ W) × hessianKer L u₀
  have hfin_tgt : Module.finrank ℝ Tgt = 2 * Module.finrank ℝ E := by
    rw [finrank_adaptedLegendreTarget hW, Module.finrank_prod, two_mul]
  let b_tgt : Module.Basis (Fin (2 * Module.finrank ℝ E)) ℝ Tgt :=
    Module.finBasisOfFinrankEq ℝ Tgt hfin_tgt
  let Y : Fin (2 * Module.finrank ℝ E) → E × E → E × E := fun A u ↦
    fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u) (b_tgt A)
  have hΦ_maps : MapsTo (adaptedLegendreMap L W projK₀) e.source e.target := he_coe ▸ e.mapsTo
  have hY_smooth : ∀ A, ContDiffOn ℝ ∞ (Y A) e.source := fun A ↦
    ((he_symm_smooth.fderiv_of_isOpen e.open_target (by simp)).comp
      ((contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)).mono he_src_U)
      hΦ_maps).clm_apply contDiffOn_const
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let Ψ : E × StrongDual ℝ W → E × StrongDual ℝ E := fun b ↦ (b.1, ψ b)
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ V_base := contDiff_fst.contDiffOn.prodMk hψ_smooth
  have hpush_Y : ∀ A, ∀ x ∈ e.source,
      fderiv ℝ (linearLegendreMap L) x (Y A x) =
        fderiv ℝ Ψ (cotangentRestrictCLM W (linearLegendreMap L x)) (b_tgt A).1 := by
    intro A x hx
    let p := adaptedLegendreMap L W projK₀ x
    have hp_tgt : p ∈ e.target := hΦ_maps hx
    have hsymm_x : e.symm p = x := by dsimp only [p]; rw [← he_app]; exact e.left_inv hx
    have hev : linearLegendreMap L ∘ e.symm =ᶠ[𝓝 p] Ψ ∘ Prod.fst := by
      filter_upwards [e.open_target.mem_nhds hp_tgt] with q hq; exact hψ_target q hq
    have hL2x : ContDiffAt ℝ 2 L x := (hL.contDiffAt (hU.mem_nhds (he_src_U hx))).of_le (by simp)
    have hFL_d : DifferentiableAt ℝ (linearLegendreMap L) (e.symm p) := by
      rw [hsymm_x]; exact (hasFDerivAt_linearLegendreMap hL2x).differentiableAt
    have hsymm_d : DifferentiableAt ℝ e.symm p :=
      (he_symm_smooth.contDiffAt (e.open_target.mem_nhds hp_tgt)).differentiableAt (by simp)
    have hlhs := (hFL_d.hasFDerivAt.comp p hsymm_d.hasFDerivAt).fderiv
    have hΨ_d : DifferentiableAt ℝ Ψ p.1 :=
      (hΨ_smooth.contDiffAt (hV_base_open.mem_nhds (he_target ▸ hp_tgt).1)).differentiableAt
        (by simp)
    have hrhs := (hΨ_d.hasFDerivAt.comp p hasFDerivAt_fst).fderiv
    have heq_fderiv : (fderiv ℝ (linearLegendreMap L) x).comp (fderiv ℝ e.symm p) =
        (fderiv ℝ Ψ p.1).comp (ContinuousLinearMap.fst ℝ _ _) := by
      rw [← hsymm_x, ← hlhs, hev.fderiv_eq, hrhs]
    have hval := congr_arg (fun T : Tgt →L[ℝ] E × StrongDual ℝ E ↦ T (b_tgt A)) heq_fderiv
    have hp1_eq : p.1 = cotangentRestrictCLM W (linearLegendreMap L x) := by
      simp [p, adaptedLegendreMap_apply]
    change fderiv ℝ (linearLegendreMap L) x (Y A x) = fderiv ℝ Ψ p.1 (b_tgt A).1 at hval
    rwa [hp1_eq] at hval
  have hY_norm : ∀ A, IsVertNullNormalizerOn L e.source (Y A) := fun A ↦
    isVertNullNormalizerOn_iff.mpr
      ⟨e.open_source, (hY_smooth A).differentiableOn (by simp), fun G hG_diff hG u hu ↦ by
        let F_A : E × StrongDual ℝ E → E × StrongDual ℝ E :=
          fun s ↦ fderiv ℝ Ψ (cotangentRestrictCLM W s) (b_tgt A).1
        have hb_u : cotangentRestrictCLM W (linearLegendreMap L u) ∈ V_base := by
          have h1 : (adaptedLegendreMap L W projK₀ u).1 ∈ V_base := (he_target ▸ hΦ_maps hu).1
          rwa [adaptedLegendreMap_apply] at h1
        have hF_d : DifferentiableAt ℝ F_A (linearLegendreMap L u) :=
          ((((hΨ_smooth.fderiv_of_isOpen hV_base_open (m := ∞) (by simp)).clm_apply
            contDiffOn_const).contDiffAt (hV_base_open.mem_nhds hb_u)).differentiableAt
            (by simp)).comp _ (cotangentRestrictCLM W).differentiableAt
        have hGY := lieBracket_vertNull_mem_of_pushforward_comp e.open_source
          ((hL.of_le (by simp)).mono he_src_U) ((hY_smooth A).differentiableOn (by simp))
          hG_diff hG (hpush_Y A) hu hF_d
        rw [VectorField.lieBracket_swap]; exact Submodule.neg_mem _ hGY⟩
  have hY_basis : ∀ u ∈ e.source,
      ∃ b : Module.Basis (Fin (2 * Module.finrank ℝ E)) ℝ (E × E), ∀ A, b A = Y A u :=
    fun u hu ↦ ⟨b_tgt.map (LinearEquiv.ofLinearMap
      (fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ u)).toLinearMap
      (fderiv ℝ (adaptedLegendreMap L W projK₀) u).toLinearMap
      (LinearMap.ext fun z ↦ congr_arg (· z) (hderiv_inv u hu).2)
      (LinearMap.ext fun z ↦ congr_arg (· z) (hderiv_inv u hu).1)), fun _ ↦ rfl⟩
  exact ⟨e.source, Y, e.open_source, hu₀_src, he_src_U, hY_smooth, hY_norm, hY_basis⟩

private theorem exists_smooth_vertNullSection_eq_at {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) {u₀ : E × E} (hu₀ : u₀ ∈ U)
    {v : E × E} (hv : v ∈ vertNullSubspace L u₀) :
    ∃ G : E × E → E × E, ContDiff ℝ ∞ G ∧ IsVertNullSectionOn L U G ∧ G u₀ = v := by
  classical
  obtain ⟨W, _, projK₀, _, e, -, -, -, -, -, -, he_coe, hu₀_src, he_src_U, he_target,
      he_symm_smooth, -, hfiber_null, hvert_eq, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_local_chart_pkg hU hL hrank hu₀
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  rcases (hvert_eq u₀ hu₀_src ▸ hv : v ∈ _) with ⟨⟨b₀, δξ⟩, hb₀_mem, hv_eq⟩
  rcases (Submodule.mem_bot ℝ).mp (Submodule.mem_prod.mp hb₀_mem).1 with rfl
  let G_loc : E × E → E × E := fun x ↦ fderiv ℝ e.symm (adaptedLegendreMap L W projK₀ x) (0, δξ)
  have hΦ_maps : MapsTo (adaptedLegendreMap L W projK₀) e.source e.target := he_coe ▸ e.mapsTo
  have hG_loc_smooth : ContDiffOn ℝ ∞ G_loc e.source :=
    ((he_symm_smooth.fderiv_of_isOpen e.open_target (by simp)).comp
      ((contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)).mono he_src_U)
      hΦ_maps).clm_apply contDiffOn_const
  obtain ⟨c, K, hc_smooth, hc1, hK_closed, hK_sub, hc0⟩ :=
    exists_smooth_cutoff e.open_source hu₀_src
  let G : E × E → E × E := fun x ↦ if x ∈ e.source then c x • G_loc x else 0
  have hG_smooth : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ e.source
    · have hev : G =ᶠ[𝓝 x] fun y ↦ c y • G_loc y := by
        filter_upwards [e.open_source.mem_nhds hx] with y hy; simp [G, hy]
      exact (hc_smooth.contDiffAt.smul (hG_loc_smooth.contDiffAt (e.open_source.mem_nhds hx)))
        |>.congr_of_eventuallyEq hev
    · have hev : G =ᶠ[𝓝 x] fun _ ↦ (0 : E × E) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun hm ↦ hx (hK_sub hm))] with y hy
        simp [G, hc0 y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_null : IsVertNullSectionOn L U G := isVertNullSectionOn_iff.mpr fun x _ ↦ by
    simp only [G]; split_ifs with hx
    · have hp := he_target ▸ hΦ_maps hx
      have h1 := hfiber_null _ hp.1 _ hp.2 δξ
      have hsymm_x : e.symm (adaptedLegendreMap L W projK₀ x) = x := by
        rw [← he_app]; exact e.left_inv hx
      rw [Prod.eta (adaptedLegendreMap L W projK₀ x), hsymm_x] at h1
      exact Submodule.smul_mem _ _ h1
    · exact Submodule.zero_mem _
  have hc_u₀ : c u₀ = 1 := hc1.self_of_nhds
  refine ⟨G, hG_smooth, hG_null, ?_⟩
  change (if u₀ ∈ e.source then c u₀ • G_loc u₀ else 0) = v
  simp only [hu₀_src, ↓reduceIte, hc_u₀, one_smul]
  exact hv_eq

/-- Pointwise directional-derivative characterization of `IsVertNullNormalizerOn` under constant
Hessian nullity `N₀`. -/
theorem isVertNullNormalizerOn_iff_fderiv_pushforward_vertNull {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ}
    (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) {X : E × E → E × E}
    (hX : DifferentiableOn ℝ X U) :
    IsVertNullNormalizerOn L U X ↔
      ∀ u ∈ U, ∀ v ∈ vertNullSubspace L u,
        fderiv ℝ (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) u v = 0 := by
  have hL3 : ContDiffOn ℝ 3 L U := hL.of_le (by simp)
  refine ⟨fun hnorm u₀ hu₀ v hv ↦ ?_, fun hpush ↦ isVertNullNormalizerOn_iff.mpr
      ⟨hU, hX, fun G hG_diff hG u hu ↦ ?_⟩⟩
  · obtain ⟨G, hG_smooth, hG_null, rfl⟩ :=
      exists_smooth_vertNullSection_eq_at hU hL hrank hu₀ hv
    have hXG := (isVertNullNormalizerOn_iff.mp hnorm).2.2 G
      (hG_smooth.differentiable (by simp)).differentiableOn hG_null u₀ hu₀
    have hGX : VectorField.lieBracket ℝ G X u₀ ∈ vertNullSubspace L u₀ := by
      rw [VectorField.lieBracket_swap]; exact Submodule.neg_mem _ hXG
    exact (lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero hU hL3 hX
      (hG_smooth.differentiable (by simp)).differentiableOn hG_null hu₀).mp hGX
  · have hGX := (lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero hU hL3 hX hG_diff
      hG hu).mpr (hpush u hu (G u) (isVertNullSectionOn_iff.mp hG u hu))
    rw [VectorField.lieBracket_swap]; exact Submodule.neg_mem _ hGX

/-- Involutivity of `IsVertNullNormalizerOn` (`T̄P_L`) on `U` under constant Hessian nullity `N₀`
for `C^2` vector fields `X, Y`. -/
theorem lieBracket_isVertNullNormalizerOn {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    {X Y : E × E → E × E} (hX_diff : ContDiffOn ℝ 2 X U) (hY_diff : ContDiffOn ℝ 2 Y U)
    (hX : IsVertNullNormalizerOn L U X) (hY : IsVertNullNormalizerOn L U Y) :
    IsVertNullNormalizerOn L U (VectorField.lieBracket ℝ X Y) := by
  have hXY_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ X Y) U := fun u hu ↦
    (((hX_diff.contDiffAt (hU.mem_nhds hu)).lieBracket_vectorField
      (hY_diff.contDiffAt (hU.mem_nhds hu)) (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).differentiableWithinAt
  rw [isVertNullNormalizerOn_iff_fderiv_pushforward_vertNull hU hL hrank hXY_diff]
  intro u₀ hu₀ v hv
  obtain ⟨G, hG_smooth, hG_null, rfl⟩ := exists_smooth_vertNullSection_eq_at hU hL hrank hu₀ hv
  have hXYG := lieBracket_vertNullNormalizer_of_contDiffOn hU hX_diff hY_diff
    (hG_smooth.contDiffOn.of_le (by simp)) hG_null hX hY hu₀
  have hGXY : VectorField.lieBracket ℝ G (VectorField.lieBracket ℝ X Y) u₀ ∈
      vertNullSubspace L u₀ := by
    rw [VectorField.lieBracket_swap]; exact Submodule.neg_mem _ hXYG
  exact (lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero hU (hL.of_le (by simp))
    hXY_diff (hG_smooth.differentiable (by simp)).differentiableOn hG_null hu₀).mp hGXY

end SymplecticAndFrames

end Papers.arxiv_2006_02614
