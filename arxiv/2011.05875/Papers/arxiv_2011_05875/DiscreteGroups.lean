module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.Analysis.VonNeumannAlgebra.GroupTensorCommutant
public import Papers.arxiv_2011_05875.WeakOVF

/-!
# Frames and Discrete Group Representations

Discrete group regular representations, factorable and Parseval operator-valued frame generators for
unitary representations of discrete groups, intertwining and von Neumann commutant relations, the
translation-invariance characterization of group-generated Parseval and general factorable weak
operator-valued frames, and concrete non-abelian witnesses and statement-discrepancy counterexamples
for Section 4 of `arXiv:2011.05875v1` (*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna
and P. Sam Johnson).

## Main declarations

- Regular representations on $\ell^2(G, \mathbb{K})$ and bridges to $\mathscr{L}(G)$ and
  $\mathscr{R}(G)$: `l2ReindexEquiv`, `l2LeftRegular`, `l2LeftRegularRep`,
  `l2RightRegular`, `l2RightRegularRep`, `mapL_l2LeftRegular_comp_ovfEmbed`,
  `l2BasisVec_complex_eq_groupDelta`, `l2LeftRegular_complex_eq_leftRegularCLM`,
  `l2RightRegular_complex_eq_rightRegularCLM`, `continuous_unitaryRep_apply`.
- Group OVF generators: `groupOrbitFamily`, `IsGroupOVFGenerator`,
  `IsParsevalGroupOVFGenerator`.
- Intertwining, commutant, and spatial tensor membership: `unitaryRepVNA`,
  `mem_commutant_unitaryRepVNA_iff`, `coe_commutant_unitaryRepVNA_eq_centralizer`,
  `IsGroupOVFGenerator.ovfAnalysis_comp_unitary`,
  `IsGroupOVFGenerator.ovfAnalysis_comp_unitary_complex`,
  `IsGroupOVFGenerator.mem_centralizer_adjoint_ovfAnalysis_comp`,
  `IsGroupOVFGenerator.mem_commutant_unitaryRepVNA`,
  `IsGroupOVFGenerator.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra`,
  `IsGroupOVFGenerator.ovfIdempotent_mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra`.
- Translation-invariance characterizations and dual normalizations:
  `exists_unitaryRep_imp_comp_adjoint_eq`, `IsParsevalFactorableWeakOVF.exists_unitaryRep_iff`,
  `IsFactorableWeakOVF.exists_unitaryRep_left_iff`, `exists_unitaryRep_left_imp_of_isUnit`,
  `IsFactorableWeakOVF.exists_unitaryRep_right_iff`,
  `IsFactorableWeakOVF.exists_unitaryRep_right_literal_iff_of_isSelfAdjoint`,
  `exists_unitaryRep_right_imp_of_isUnit`, `cor44iiCounterexampleA`, `cor44iiCounterexamplePsi`,
  `cor44ii_literal_counterexample`, `evalAtOneCLM`, `isParsevalGroupOVFGenerator_evalAtOneCLM`,
  `nonAbelianWitness_perm_fin_three_groupOVFGenerator`.

## Source correspondence

From `FACTORABLE.tex` Section 4:

- Section 4 setup (left/right regular representations $\lambda, \rho$ on $\ell^2(G)$ and
  $\mathscr{L}(G)' = \mathscr{R}(G)$, $\mathscr{R}(G)' = \mathscr{L}(G)$):
  `l2LeftRegular`, `l2LeftRegularRep`, `l2RightRegular`, `l2RightRegularRep`,
  `l2LeftRegular_complex_eq_leftRegularCLM`, `l2RightRegular_complex_eq_rightRegularCLM`,
  `VonNeumannAlgebra.commutant_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.commutant_rightGroupVonNeumannAlgebra`.
- Definition 4.1 (factorable and Parseval operator frame generators for $\pi$):
  `groupOrbitFamily`, `IsGroupOVFGenerator`, `IsParsevalGroupOVFGenerator`.
- Proposition 4.2:
  `IsGroupOVFGenerator.ovfAnalysis_comp_unitary`,
  `IsGroupOVFGenerator.ovfAnalysis_comp_unitary_complex`,
  `IsGroupOVFGenerator.mem_centralizer_adjoint_ovfAnalysis_comp`,
  `IsGroupOVFGenerator.mem_commutant_unitaryRepVNA`,
  `IsGroupOVFGenerator.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra`,
  `IsGroupOVFGenerator.ovfIdempotent_mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra`.
- Theorem 4.3 and direct-implication remark:
  `IsParsevalFactorableWeakOVF.exists_unitaryRep_iff`, `exists_unitaryRep_imp_comp_adjoint_eq`.
- Corollary 4.4: `IsFactorableWeakOVF.exists_unitaryRep_left_iff`,
  `exists_unitaryRep_left_imp_of_isUnit`, `IsFactorableWeakOVF.exists_unitaryRep_right_iff`,
  `IsFactorableWeakOVF.exists_unitaryRep_right_literal_iff_of_isSelfAdjoint`,
  `exists_unitaryRep_right_imp_of_isUnit`, `cor44ii_literal_counterexample`.

## Formalization notes

- In Corollary 4.4(ii) (`FACTORABLE.tex`, lines 730–733 and 742–748), multiplying
  $\Psi_g (S_{A, \Psi}^{-1})^* = (\Psi_e (S_{A, \Psi}^{-1})^*) \pi_{g^{-1}}$ on the right by
  $((S_{A, \Psi}^{-1})^*)^{-1} = S_{A, \Psi}^*$ yields
  $\Psi_g = \Psi_e (S_{A, \Psi}^{-1})^* \pi_{g^{-1}} S_{A, \Psi}^*$ (with an adjoint $*$ on the
  rightmost $S_{A, \Psi}$). `IsFactorableWeakOVF.exists_unitaryRep_right_iff` formalizes the
  general equivalence with $S_{A, \Psi}^*$,
  `IsFactorableWeakOVF.exists_unitaryRep_right_literal_iff_of_isSelfAdjoint` recovers the literal
  un-starred identity when $S_{A, \Psi}^* = S_{A, \Psi}$, and `cor44ii_literal_counterexample`
  records the non-self-adjoint $\mathbb{Z}/2\mathbb{Z}$ witness. See `README.md` for details.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp Pointwise

/-! ### 1. Regular Representations on `ℓ²(G)` and Bridges to `L(G)` and `R(G)` -/

section RegularRepresentations

variable (𝕜 : Type*) [RCLike 𝕜]

private lemma memℓp_reindex {G : Type*} (e : G ≃ G) (ξ : lp (fun _ : G ↦ 𝕜) 2) :
    Memℓp (fun x ↦ ξ (e x)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact (e.summable_iff (f := fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

/-- Isometric reindexing equivalence on $\ell^2(G, \mathbb{K})$ induced by a bijection
`e : G ≃ G`. -/
noncomputable def l2ReindexEquiv {G : Type*} (e : G ≃ G) :
    lp (fun _ : G ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) 2 where
  toFun ξ := ⟨fun x ↦ ξ (e x), memℓp_reindex 𝕜 e ξ⟩
  invFun ξ := ⟨fun x ↦ ξ (e.symm x), memℓp_reindex 𝕜 e.symm ξ⟩
  left_inv ξ := by ext x; simp
  right_inv ξ := by ext x; simp
  map_add' ξ η := by ext x; rfl
  map_smul' c ξ := by ext x; rfl
  norm_map' ξ := by
    let η : lp (fun _ : G ↦ 𝕜) 2 := ⟨fun x ↦ ξ (e x), memℓp_reindex 𝕜 e ξ⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      exact Equiv.tsum_eq e (fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

/-- Coordinatewise evaluation of `l2ReindexEquiv 𝕜 e`. -/
@[simp, grind =] theorem l2ReindexEquiv_apply {G : Type*} (e : G ≃ G)
    (ξ : lp (fun _ : G ↦ 𝕜) 2) (x : G) :
    l2ReindexEquiv 𝕜 e ξ x = ξ (e x) := by rfl

private lemma adjoint_l2ReindexEquiv {G : Type*} (e : G ≃ G) :
    (l2ReindexEquiv 𝕜 e).toLinearIsometry.toContinuousLinearMap.adjoint =
      (l2ReindexEquiv 𝕜 e.symm).toLinearIsometry.toContinuousLinearMap := by
  ext1 ξ
  refine ext_inner_right 𝕜 fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := (l2ReindexEquiv 𝕜 e).inner_map_map (l2ReindexEquiv 𝕜 e.symm ξ) η
  have he : l2ReindexEquiv 𝕜 e (l2ReindexEquiv 𝕜 e.symm ξ) = ξ := by ext x; simp
  rw [he] at h
  exact h

private lemma l2ReindexEquiv_mem_unitary {G : Type*} (e : G ≃ G) :
    (l2ReindexEquiv 𝕜 e).toLinearIsometry.toContinuousLinearMap ∈
      unitary (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_l2ReindexEquiv]
  exact ⟨by ext ξ x; simp, by ext ξ x; simp⟩

/-- Left regular unitary operator $\lambda_g$ on $\ell^2(G, \mathbb{K})$, defined by
$(\lambda_g \xi)(r) = \xi(g^{-1} r)$. -/
noncomputable def l2LeftRegular {G : Type*} [Group G] (g : G) :
    lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2 :=
  (l2ReindexEquiv 𝕜 (Equiv.mulLeft g⁻¹)).toLinearIsometry.toContinuousLinearMap

/-- Definitional equation for `l2LeftRegular`. -/
theorem l2LeftRegular_def {G : Type*} [Group G] (g : G) :
    l2LeftRegular 𝕜 g =
      (l2ReindexEquiv 𝕜 (Equiv.mulLeft g⁻¹)).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation $(\lambda_g \xi)(r) = \xi(g^{-1} r)$ of `l2LeftRegular`. -/
@[simp, grind =] theorem l2LeftRegular_apply {G : Type*} [Group G] (g : G)
    (ξ : lp (fun _ : G ↦ 𝕜) 2) (r : G) :
    l2LeftRegular 𝕜 g ξ r = ξ (g⁻¹ * r) := by rfl

/-- `l2LeftRegular` at `1` is the identity operator. -/
@[simp, grind =] theorem l2LeftRegular_one {G : Type*} [Group G] :
    l2LeftRegular 𝕜 (1 : G) = ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) 2) := by
  ext ξ r
  simp

/-- Multiplicativity $\lambda_{g h} = \lambda_g \circ \lambda_h$ of `l2LeftRegular`. -/
theorem l2LeftRegular_mul {G : Type*} [Group G] (g h : G) :
    l2LeftRegular 𝕜 (g * h) = (l2LeftRegular 𝕜 g).comp (l2LeftRegular 𝕜 h) := by
  ext ξ r
  simp [mul_assoc]

/-- Adjoint $\lambda_g^* = \lambda_{g^{-1}}$ of `l2LeftRegular`. -/
@[simp, grind =] theorem adjoint_l2LeftRegular {G : Type*} [Group G] (g : G) :
    (l2LeftRegular 𝕜 g).adjoint = l2LeftRegular 𝕜 g⁻¹ := by
  rw [l2LeftRegular_def, adjoint_l2ReindexEquiv]
  ext ξ r
  simp

/-- Membership of `l2LeftRegular 𝕜 g` in `unitary (B(ℓ²(G)))`. -/
theorem l2LeftRegular_mem_unitary {G : Type*} [Group G] (g : G) :
    l2LeftRegular 𝕜 g ∈ unitary (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) :=
  l2ReindexEquiv_mem_unitary 𝕜 _

/-- Coordinatewise action $(\lambda_g \chi_q)(r) = \chi_q(g^{-1} r)$ on standard basis vectors. -/
theorem l2LeftRegular_l2BasisVec_apply {G : Type*} [Group G] (g q r : G) :
    l2LeftRegular 𝕜 g (l2BasisVec 𝕜 q) r = l2BasisVec 𝕜 q (g⁻¹ * r) := by rfl

/-- Basis shift identity $\lambda_g \chi_q = \chi_{g q}$. -/
@[simp, grind =] theorem l2LeftRegular_l2BasisVec {G : Type*} [Group G] (g q : G) :
    l2LeftRegular 𝕜 g (l2BasisVec 𝕜 q) = l2BasisVec 𝕜 (g * q) := by
  classical
  ext r
  rw [l2LeftRegular_apply, l2BasisVec_apply, l2BasisVec_apply]
  by_cases h : g⁻¹ * r = q
  · have hr : r = g * q := by rw [← h, mul_inv_cancel_left]
    simp [hr]
  · have hr : r ≠ g * q := fun heq ↦ h (by rw [heq, inv_mul_cancel_left])
    simp [h, hr]

/-- Tensor coordinate equivariance $(\lambda_g \mathbin{\widehat{\otimes}} I_{H_0}) L_q = L_{g q}$.
-/
@[grind =] theorem mapL_l2LeftRegular_comp_ovfEmbed {G H₀ : Type*} [Group G]
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] (g q : G) :
    (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).comp
        (ovfEmbed 𝕜 q) =
      ovfEmbed 𝕜 (g * q) := by
  ext y
  simp

/-- The left regular unitary representation $\lambda : G \to \mathcal{U}(\mathcal{B}(\ell^2(G)))$
bundled as a group homomorphism. -/
noncomputable def l2LeftRegularRep (G : Type*) [Group G] :
    G →* unitary (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) where
  toFun g := ⟨l2LeftRegular 𝕜 g, l2LeftRegular_mem_unitary 𝕜 g⟩
  map_one' := Subtype.ext (l2LeftRegular_one 𝕜)
  map_mul' g h := Subtype.ext (l2LeftRegular_mul 𝕜 g h)

/-- Coercion of `l2LeftRegularRep 𝕜 G g` to a bounded operator is `l2LeftRegular 𝕜 g`. -/
@[simp, grind =] theorem coe_l2LeftRegularRep {G : Type*} [Group G] (g : G) :
    (l2LeftRegularRep 𝕜 G g : lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) =
      l2LeftRegular 𝕜 g := by rfl

/-- Right regular unitary operator $\rho_g$ on $\ell^2(G, \mathbb{K})$, defined by
$(\rho_g \xi)(r) = \xi(r g)$. -/
noncomputable def l2RightRegular {G : Type*} [Group G] (g : G) :
    lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2 :=
  (l2ReindexEquiv 𝕜 (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap

/-- Definitional equation for `l2RightRegular`. -/
theorem l2RightRegular_def {G : Type*} [Group G] (g : G) :
    l2RightRegular 𝕜 g =
      (l2ReindexEquiv 𝕜 (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation $(\rho_g \xi)(r) = \xi(r g)$ of `l2RightRegular`. -/
@[simp, grind =] theorem l2RightRegular_apply {G : Type*} [Group G] (g : G)
    (ξ : lp (fun _ : G ↦ 𝕜) 2) (r : G) :
    l2RightRegular 𝕜 g ξ r = ξ (r * g) := by rfl

/-- `l2RightRegular` at `1` is the identity operator. -/
@[simp, grind =] theorem l2RightRegular_one {G : Type*} [Group G] :
    l2RightRegular 𝕜 (1 : G) = ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) 2) := by
  ext ξ r
  simp

/-- Multiplicativity $\rho_{g h} = \rho_g \circ \rho_h$ of `l2RightRegular`. -/
theorem l2RightRegular_mul {G : Type*} [Group G] (g h : G) :
    l2RightRegular 𝕜 (g * h) = (l2RightRegular 𝕜 g).comp (l2RightRegular 𝕜 h) := by
  ext ξ r
  simp [mul_assoc]

/-- Adjoint $\rho_g^* = \rho_{g^{-1}}$ of `l2RightRegular`. -/
@[simp, grind =] theorem adjoint_l2RightRegular {G : Type*} [Group G] (g : G) :
    (l2RightRegular 𝕜 g).adjoint = l2RightRegular 𝕜 g⁻¹ := by
  rw [l2RightRegular_def, adjoint_l2ReindexEquiv]
  ext ξ r
  simp

/-- Membership of `l2RightRegular 𝕜 g` in `unitary (B(ℓ²(G)))`. -/
theorem l2RightRegular_mem_unitary {G : Type*} [Group G] (g : G) :
    l2RightRegular 𝕜 g ∈ unitary (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) :=
  l2ReindexEquiv_mem_unitary 𝕜 _

/-- Coordinatewise action $(\rho_g \chi_q)(r) = \chi_q(r g)$ on standard basis vectors. -/
theorem l2RightRegular_l2BasisVec_apply {G : Type*} [Group G] (g q r : G) :
    l2RightRegular 𝕜 g (l2BasisVec 𝕜 q) r = l2BasisVec 𝕜 q (r * g) := by rfl

/-- Basis shift identity $\rho_g \chi_q = \chi_{q g^{-1}}$. -/
@[simp, grind =] theorem l2RightRegular_l2BasisVec {G : Type*} [Group G] (g q : G) :
    l2RightRegular 𝕜 g (l2BasisVec 𝕜 q) = l2BasisVec 𝕜 (q * g⁻¹) := by
  classical
  ext r
  rw [l2RightRegular_apply, l2BasisVec_apply, l2BasisVec_apply]
  by_cases h : r * g = q
  · have hr : r = q * g⁻¹ := by rw [← h, mul_inv_cancel_right]
    simp [hr]
  · have hr : r ≠ q * g⁻¹ := fun heq ↦ h (by rw [heq, inv_mul_cancel_right])
    simp [h, hr]

/-- Left and right regular operators commute on $\ell^2(G, \mathbb{K})$. -/
theorem commute_l2LeftRegular_l2RightRegular {G : Type*} [Group G] (g h : G) :
    Commute (l2LeftRegular 𝕜 g) (l2RightRegular 𝕜 h) := by
  rw [commute_iff_eq]
  ext ξ r
  simp [mul_assoc]

/-- The right regular unitary representation $\rho : G \to \mathcal{U}(\mathcal{B}(\ell^2(G)))$
bundled as a group homomorphism. -/
noncomputable def l2RightRegularRep (G : Type*) [Group G] :
    G →* unitary (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) where
  toFun g := ⟨l2RightRegular 𝕜 g, l2RightRegular_mem_unitary 𝕜 g⟩
  map_one' := Subtype.ext (l2RightRegular_one 𝕜)
  map_mul' g h := Subtype.ext (l2RightRegular_mul 𝕜 g h)

/-- Coercion of `l2RightRegularRep 𝕜 G g` to a bounded operator is `l2RightRegular 𝕜 g`. -/
@[simp, grind =] theorem coe_l2RightRegularRep {G : Type*} [Group G] (g : G) :
    (l2RightRegularRep 𝕜 G g : lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2) =
      l2RightRegular 𝕜 g := by rfl

end RegularRepresentations

section ComplexRegularBridges

/-- Over $\mathbb{C}$, `l2BasisVec ℂ g` coincides with `VonNeumannAlgebra.groupDelta g`. -/
theorem l2BasisVec_complex_eq_groupDelta {G : Type*} (g : G) :
    l2BasisVec ℂ g = VonNeumannAlgebra.groupDelta g := by
  classical
  rw [l2BasisVec_eq_single, VonNeumannAlgebra.groupDelta_eq_single]

/-- Over $\mathbb{C}$, `l2LeftRegular ℂ g` coincides with `VonNeumannAlgebra.leftRegularCLM G g`. -/
theorem l2LeftRegular_complex_eq_leftRegularCLM {G : Type*} [Group G] (g : G) :
    l2LeftRegular ℂ g = VonNeumannAlgebra.leftRegularCLM G g := by
  ext ξ r
  simp

/-- Over $\mathbb{C}$, `l2RightRegular ℂ g` coincides with `VonNeumannAlgebra.rightRegularCLM G g`.
-/
theorem l2RightRegular_complex_eq_rightRegularCLM {G : Type*} [Group G] (g : G) :
    l2RightRegular ℂ g = VonNeumannAlgebra.rightRegularCLM G g := by
  ext ξ r
  simp

/-- Automatic strong-operator continuity of any homomorphism `π : G →* unitary (H →L[𝕜] H)` when
`G` carries the discrete topology. -/
theorem continuous_unitaryRep_apply {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (π : G →* unitary (H →L[𝕜] H)) (h : H) :
    Continuous (fun g : G ↦ (π g : H →L[𝕜] H) h) :=
  continuous_of_discreteTopology

end ComplexRegularBridges

/-! ### 2. Operator Frame Generators for Unitary Representations -/

section Generators

variable {𝕜 G H H₀ : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]

private lemma unitaryRep_comp_inv [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H)) (g : G) :
    (π g : H →L[𝕜] H).comp (π g⁻¹ : H →L[𝕜] H) = ContinuousLinearMap.id 𝕜 H := by
  change (π g : H →L[𝕜] H) * (π g⁻¹ : H →L[𝕜] H) = 1
  rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, OneMemClass.coe_one]

private lemma unitaryRep_inv_comp [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H)) (g : G) :
    (π g⁻¹ : H →L[𝕜] H).comp (π g : H →L[𝕜] H) = ContinuousLinearMap.id 𝕜 H := by
  simpa using unitaryRep_comp_inv π g⁻¹

private lemma adjoint_unitaryRep [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H)) (g : G) :
    (π g : H →L[𝕜] H).adjoint = (π g⁻¹ : H →L[𝕜] H) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Orbit family $g \mapsto A \pi_{g^{-1}}$ generated by an operator $A \in \mathcal{B}(H, H_0)$
along a unitary representation $\pi : G \to \mathcal{U}(\mathcal{B}(H))$. -/
def groupOrbitFamily [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H)) (A : H →L[𝕜] H₀)
    (g : G) : H →L[𝕜] H₀ :=
  A.comp (π g⁻¹ : H →L[𝕜] H)

/-- Definitional equation for `groupOrbitFamily`. -/
theorem groupOrbitFamily_def [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H)) (A : H →L[𝕜] H₀)
    (g : G) :
    groupOrbitFamily π A g = A.comp (π g⁻¹ : H →L[𝕜] H) := by rfl

/-- Pointwise evaluation of `groupOrbitFamily`. -/
@[simp, grind =] theorem groupOrbitFamily_apply [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H))
    (A : H →L[𝕜] H₀) (g : G) (x : H) :
    groupOrbitFamily π A g x = A ((π g⁻¹ : H →L[𝕜] H) x) := by rfl

/-- Evaluation of `groupOrbitFamily` at the group identity `1` recovers `A`. -/
@[simp, grind =] theorem groupOrbitFamily_one [CompleteSpace H] (π : G →* unitary (H →L[𝕜] H))
    (A : H →L[𝕜] H₀) :
    groupOrbitFamily π A 1 = A := by
  ext x
  simp

variable [CompleteSpace H] [CompleteSpace H₀]

/-- A pair $(A, \Psi)$ in $\mathcal{B}(H, H_0)$ is a **factorable operator frame generator** for a
unitary representation $\pi$ of $G$ on $H$ if the orbit pair
$(\{A \pi_{g^{-1}}\}_{g \in G}, \{\Psi \pi_{g^{-1}}\}_{g \in G})$ is a factorable weak OVF. -/
def IsGroupOVFGenerator (π : G →* unitary (H →L[𝕜] H)) (A Ψ : H →L[𝕜] H₀) : Prop :=
  IsFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ)

/-- Definitional equation for `IsGroupOVFGenerator`. -/
theorem isGroupOVFGenerator_def (π : G →* unitary (H →L[𝕜] H)) (A Ψ : H →L[𝕜] H₀) :
    IsGroupOVFGenerator π A Ψ =
      IsFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ) := by rfl

/-- Characterization of `IsGroupOVFGenerator`. -/
@[simp, grind =] theorem isGroupOVFGenerator_iff {π : G →* unitary (H →L[𝕜] H)}
    {A Ψ : H →L[𝕜] H₀} :
    IsGroupOVFGenerator π A Ψ ↔
      IsFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ) := by rfl

/-- A pair $(A, \Psi)$ in $\mathcal{B}(H, H_0)$ is a **Parseval operator frame generator** for a
unitary representation $\pi$ of $G$ on $H$ if the orbit pair
$(\{A \pi_{g^{-1}}\}_{g \in G}, \{\Psi \pi_{g^{-1}}\}_{g \in G})$ is a Parseval factorable weak
OVF. -/
def IsParsevalGroupOVFGenerator (π : G →* unitary (H →L[𝕜] H)) (A Ψ : H →L[𝕜] H₀) : Prop :=
  IsParsevalFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ)

/-- Definitional equation for `IsParsevalGroupOVFGenerator`. -/
theorem isParsevalGroupOVFGenerator_def (π : G →* unitary (H →L[𝕜] H)) (A Ψ : H →L[𝕜] H₀) :
    IsParsevalGroupOVFGenerator π A Ψ =
      IsParsevalFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ) := by rfl

/-- Characterization of `IsParsevalGroupOVFGenerator`. -/
@[simp, grind =] theorem isParsevalGroupOVFGenerator_iff {π : G →* unitary (H →L[𝕜] H)}
    {A Ψ : H →L[𝕜] H₀} :
    IsParsevalGroupOVFGenerator π A Ψ ↔
      IsParsevalFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π Ψ) := by rfl

/-- Every Parseval operator frame generator for $\pi$ is a factorable operator frame generator for
$\pi$. -/
theorem IsParsevalGroupOVFGenerator.isGroupOVFGenerator {π : G →* unitary (H →L[𝕜] H)}
    {A Ψ : H →L[𝕜] H₀} (h : IsParsevalGroupOVFGenerator π A Ψ) :
    IsGroupOVFGenerator π A Ψ :=
  h.isFactorableWeakOVF

end Generators

/-! ### 3. Intertwining, Commutant Relations, and Spatial Tensor Membership -/

section RepresentationLemma

variable {𝕜 G H H₀ : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma ovfAnalysis_groupOrbitFamily_comp_unitary {π : G →* unitary (H →L[𝕜] H)}
    {A : H →L[𝕜] H₀} (hA : IsGBessel (groupOrbitFamily π A)) (g : G) :
    (ovfAnalysis (groupOrbitFamily π A)).comp (π g : H →L[𝕜] H) =
      (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).comp
        (ovfAnalysis (groupOrbitFamily π A)) := by
  ext x
  have hs1 : HasSum (fun p : G ↦ ovfEmbed 𝕜 p (groupOrbitFamily π A p ((π g : H →L[𝕜] H) x)))
      (ovfAnalysis (groupOrbitFamily π A) ((π g : H →L[𝕜] H) x)) :=
    hasSum_ovfAnalysis hA ((π g : H →L[𝕜] H) x)
  have hs1' : HasSum (fun q : G ↦
      ovfEmbed 𝕜 (g * q) (groupOrbitFamily π A (g * q) ((π g : H →L[𝕜] H) x)))
      (ovfAnalysis (groupOrbitFamily π A) ((π g : H →L[𝕜] H) x)) :=
    (Equiv.mulLeft g).hasSum_iff.mpr hs1
  have hterm : (fun q : G ↦
      ovfEmbed 𝕜 (g * q) (groupOrbitFamily π A (g * q) ((π g : H →L[𝕜] H) x))) =
      fun q : G ↦ HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)
        (ovfEmbed 𝕜 q (groupOrbitFamily π A q x)) := by
    funext q
    have hπ : (π (g * q)⁻¹ : H →L[𝕜] H) ((π g : H →L[𝕜] H) x) = (π q⁻¹ : H →L[𝕜] H) x := by
      have hm : (π (g * q)⁻¹ : H →L[𝕜] H).comp (π g : H →L[𝕜] H) = (π q⁻¹ : H →L[𝕜] H) := by
        change (π (g * q)⁻¹ : H →L[𝕜] H) * (π g : H →L[𝕜] H) = (π q⁻¹ : H →L[𝕜] H)
        rw [← Submonoid.coe_mul, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact DFunLike.congr_fun hm x
    rw [groupOrbitFamily_apply, hπ, ← groupOrbitFamily_apply,
      ← DFunLike.congr_fun (mapL_l2LeftRegular_comp_ovfEmbed 𝕜 g q)]
    rfl
  rw [hterm] at hs1'
  have hs2 := (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).hasSum
    (hasSum_ovfAnalysis hA x)
  exact hs1'.unique hs2

private lemma adjoint_ovfAnalysis_groupOrbitFamily_comp_mapL {π : G →* unitary (H →L[𝕜] H)}
    {A : H →L[𝕜] H₀} (hA : IsGBessel (groupOrbitFamily π A)) (g : G) :
    (ovfAnalysis (groupOrbitFamily π A)).adjoint.comp
        (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)) =
      (π g : H →L[𝕜] H).comp (ovfAnalysis (groupOrbitFamily π A)).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint
    (ovfAnalysis_groupOrbitFamily_comp_unitary hA g⁻¹)
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_unitaryRep, inv_inv,
    HilbertTensor.adjoint_mapL, adjoint_l2LeftRegular, ContinuousLinearMap.adjoint_id] using h.symm

/-- Intertwining identity for an operator frame generator $(A, \Psi)$ of $\pi$:
$\theta_A \pi_g = (\lambda_g \mathbin{\widehat{\otimes}} I_{H_0}) \theta_A$ and
$\theta_\Psi \pi_g = (\lambda_g \mathbin{\widehat{\otimes}} I_{H_0}) \theta_\Psi$ for all
$g \in G$. -/
theorem IsGroupOVFGenerator.ovfAnalysis_comp_unitary {π : G →* unitary (H →L[𝕜] H)}
    {A Ψ : H →L[𝕜] H₀} (hAΨ : IsGroupOVFGenerator π A Ψ) (g : G) :
    (ovfAnalysis (groupOrbitFamily π A)).comp (π g : H →L[𝕜] H) =
        (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).comp
          (ovfAnalysis (groupOrbitFamily π A)) ∧
      (ovfAnalysis (groupOrbitFamily π Ψ)).comp (π g : H →L[𝕜] H) =
        (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).comp
          (ovfAnalysis (groupOrbitFamily π Ψ)) := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp (isGroupOVFGenerator_iff.mp hAΨ)
  exact ⟨ovfAnalysis_groupOrbitFamily_comp_unitary hA g,
    ovfAnalysis_groupOrbitFamily_comp_unitary hΨ g⟩

private lemma mem_centralizer_adjoint_comp_ovfAnalysis {π : G →* unitary (H →L[𝕜] H)}
    {X Y : H →L[𝕜] H₀} (hX : IsGBessel (groupOrbitFamily π X))
    (hY : IsGBessel (groupOrbitFamily π Y)) :
    (ovfAnalysis (groupOrbitFamily π X)).adjoint.comp (ovfAnalysis (groupOrbitFamily π Y)) ∈
      (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer := by
  rintro _ ⟨g, rfl⟩
  ext1 x
  have h1 := DFunLike.congr_fun (ovfAnalysis_groupOrbitFamily_comp_unitary hY g) x
  have h2 := DFunLike.congr_fun (adjoint_ovfAnalysis_groupOrbitFamily_comp_mapL hX g)
    (ovfAnalysis (groupOrbitFamily π Y) x)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, h2]

private lemma ringInverse_mem_centralizer {R : Type*} [Ring R] {s : Set R} {u : R} (hu : IsUnit u)
    (hm : u ∈ s.centralizer) : Ring.inverse u ∈ s.centralizer := by
  intro x hx
  have hux : x * u = u * x := hm x hx
  calc x * Ring.inverse u
      = (Ring.inverse u * u) * (x * Ring.inverse u) := by rw [Ring.inverse_mul_cancel u hu, one_mul]
    _ = Ring.inverse u * (u * x) * Ring.inverse u := by simp only [mul_assoc]
    _ = Ring.inverse u * (x * u) * Ring.inverse u := by rw [hux]
    _ = Ring.inverse u * x * (u * Ring.inverse u) := by simp only [mul_assoc]
    _ = Ring.inverse u * x := by rw [Ring.mul_inverse_cancel u hu, mul_one]

/-- Over any `RCLike` scalar field `𝕜`, for operator frame generators $(A, \Psi)$ and $(B, \Phi)$
of $\pi$, the operators $\theta_A^* \theta_B$, $\theta_\Psi^* \theta_\Phi$,
$\theta_A^* \theta_\Phi$, $S_{A, \Psi}$, and $S_{A, \Psi}^{-1}$ all belong to the commutant
centralizer $\pi(G)'$. -/
theorem IsGroupOVFGenerator.mem_centralizer_adjoint_ovfAnalysis_comp
    {π : G →* unitary (H →L[𝕜] H)} {A Ψ B Φ : H →L[𝕜] H₀}
    (hAΨ : IsGroupOVFGenerator π A Ψ) (hBΦ : IsGroupOVFGenerator π B Φ) :
    (ovfAnalysis (groupOrbitFamily π A)).adjoint.comp (ovfAnalysis (groupOrbitFamily π B)) ∈
        (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer ∧
      (ovfAnalysis (groupOrbitFamily π Ψ)).adjoint.comp (ovfAnalysis (groupOrbitFamily π Φ)) ∈
        (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer ∧
      (ovfAnalysis (groupOrbitFamily π A)).adjoint.comp (ovfAnalysis (groupOrbitFamily π Φ)) ∈
        (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer ∧
      ovfFrameOp (groupOrbitFamily π A) (groupOrbitFamily π Ψ) ∈
        (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer ∧
      Ring.inverse (ovfFrameOp (groupOrbitFamily π A) (groupOrbitFamily π Ψ)) ∈
        (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer := by
  obtain ⟨hA, hΨ, huS⟩ := isFactorableWeakOVF_iff.mp (isGroupOVFGenerator_iff.mp hAΨ)
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp (isGroupOVFGenerator_iff.mp hBΦ)
  have hS : ovfFrameOp (groupOrbitFamily π A) (groupOrbitFamily π Ψ) ∈
      (Set.range (fun g : G ↦ (π g : H →L[𝕜] H))).centralizer := by
    rw [ovfFrameOp_def]
    exact mem_centralizer_adjoint_comp_ovfAnalysis hΨ hA
  exact ⟨mem_centralizer_adjoint_comp_ovfAnalysis hA hB,
    mem_centralizer_adjoint_comp_ovfAnalysis hΨ hΦ,
    mem_centralizer_adjoint_comp_ovfAnalysis hA hΦ,
    hS, ringInverse_mem_centralizer huS hS⟩

end RepresentationLemma

section ComplexRepresentationLemma

variable {G H H₀ : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- The concrete von Neumann algebra $\pi(G)'' \subseteq \mathcal{B}(H)$ generated by a unitary
representation $\pi : G \to \mathcal{U}(\mathcal{B}(H))$. -/
noncomputable def unitaryRepVNA (π : G →* unitary (H →L[ℂ] H)) : VonNeumannAlgebra H :=
  VonNeumannAlgebra.adjoin (Set.range (fun g : G ↦ (π g : H →L[ℂ] H)))

/-- Definitional equation for `unitaryRepVNA`. -/
theorem unitaryRepVNA_def (π : G →* unitary (H →L[ℂ] H)) :
    unitaryRepVNA π = VonNeumannAlgebra.adjoin (Set.range (fun g : G ↦ (π g : H →L[ℂ] H))) := by
  rfl

private lemma star_range_unitaryRep_subset (π : G →* unitary (H →L[ℂ] H)) :
    star (Set.range (fun g : G ↦ (π g : H →L[ℂ] H))) ⊆
      Set.range (fun g : G ↦ (π g : H →L[ℂ] H)) := by
  rintro T hT
  obtain ⟨g, hg⟩ := Set.mem_star.mp hT
  refine ⟨g⁻¹, ?_⟩
  have hst := congrArg star hg
  rw [star_star, ContinuousLinearMap.star_eq_adjoint, adjoint_unitaryRep] at hst
  exact hst

/-- Equality of the von Neumann commutant $(\pi(G)'')'$ with the pointwise centralizer $\pi(G)'$. -/
theorem coe_commutant_unitaryRepVNA_eq_centralizer (π : G →* unitary (H →L[ℂ] H)) :
    ((unitaryRepVNA π).commutant : Set (H →L[ℂ] H)) =
      (Set.range (fun g : G ↦ (π g : H →L[ℂ] H))).centralizer := by
  rw [unitaryRepVNA_def, VonNeumannAlgebra.coe_commutant_adjoin,
    Set.union_eq_left.mpr (star_range_unitaryRep_subset π)]

/-- Membership characterization of the commutant $(\pi(G)'')'$: $T \in (\pi(G)'')'$ if and only if
$T$ commutes with $\pi_g$ for every $g \in G$. -/
@[grind =] theorem mem_commutant_unitaryRepVNA_iff {π : G →* unitary (H →L[ℂ] H)}
    {T : H →L[ℂ] H} :
    T ∈ (unitaryRepVNA π).commutant ↔ ∀ g : G, Commute (π g : H →L[ℂ] H) T := by
  rw [← SetLike.mem_coe, coe_commutant_unitaryRepVNA_eq_centralizer, Set.mem_centralizer_iff]
  refine ⟨fun h g ↦ ?_, ?_⟩
  · rw [commute_iff_eq]
    exact h _ ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    exact (h g).eq

/-- Complex-scalar intertwining identity for $(A, \Psi)$ using `VonNeumannAlgebra.leftRegularCLM`.
-/
theorem IsGroupOVFGenerator.ovfAnalysis_comp_unitary_complex {π : G →* unitary (H →L[ℂ] H)}
    {A Ψ : H →L[ℂ] H₀} (hAΨ : IsGroupOVFGenerator π A Ψ) (g : G) :
    (ovfAnalysis (groupOrbitFamily π A)).comp (π g : H →L[ℂ] H) =
        (HilbertTensor.mapL (VonNeumannAlgebra.leftRegularCLM G g)
          (ContinuousLinearMap.id ℂ H₀)).comp (ovfAnalysis (groupOrbitFamily π A)) ∧
      (ovfAnalysis (groupOrbitFamily π Ψ)).comp (π g : H →L[ℂ] H) =
        (HilbertTensor.mapL (VonNeumannAlgebra.leftRegularCLM G g)
          (ContinuousLinearMap.id ℂ H₀)).comp (ovfAnalysis (groupOrbitFamily π Ψ)) := by
  simpa only [← l2LeftRegular_complex_eq_leftRegularCLM] using hAΨ.ovfAnalysis_comp_unitary g

/-- Membership of $\theta_A^* \theta_B$, $\theta_\Psi^* \theta_\Phi$, $\theta_A^* \theta_\Phi$,
$S_{A, \Psi}$, and $S_{A, \Psi}^{-1}$ in the von Neumann commutant $(\pi(G)'')'$. -/
theorem IsGroupOVFGenerator.mem_commutant_unitaryRepVNA {π : G →* unitary (H →L[ℂ] H)}
    {A Ψ B Φ : H →L[ℂ] H₀} (hAΨ : IsGroupOVFGenerator π A Ψ) (hBΦ : IsGroupOVFGenerator π B Φ) :
    (ovfAnalysis (groupOrbitFamily π A)).adjoint.comp (ovfAnalysis (groupOrbitFamily π B)) ∈
        (unitaryRepVNA π).commutant ∧
      (ovfAnalysis (groupOrbitFamily π Ψ)).adjoint.comp (ovfAnalysis (groupOrbitFamily π Φ)) ∈
        (unitaryRepVNA π).commutant ∧
      (ovfAnalysis (groupOrbitFamily π A)).adjoint.comp (ovfAnalysis (groupOrbitFamily π Φ)) ∈
        (unitaryRepVNA π).commutant ∧
      ovfFrameOp (groupOrbitFamily π A) (groupOrbitFamily π Ψ) ∈
        (unitaryRepVNA π).commutant ∧
      Ring.inverse (ovfFrameOp (groupOrbitFamily π A) (groupOrbitFamily π Ψ)) ∈
        (unitaryRepVNA π).commutant := by
  simp only [← SetLike.mem_coe, coe_commutant_unitaryRepVNA_eq_centralizer]
  exact hAΨ.mem_centralizer_adjoint_ovfAnalysis_comp hBΦ

private lemma ovfAnalysis_comp_commutant_comp_adjoint_mem_rightGroupTensor
    {π : G →* unitary (H →L[ℂ] H)} {X Y : H →L[ℂ] H₀}
    (hX : IsGBessel (groupOrbitFamily π X)) (hY : IsGBessel (groupOrbitFamily π Y))
    {T : H →L[ℂ] H} (hT : T ∈ (unitaryRepVNA π).commutant) :
    (ovfAnalysis (groupOrbitFamily π X)).comp
        (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint) ∈
      VonNeumannAlgebra.spatialTensorTopVNA
        (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) H₀ := by
  rw [VonNeumannAlgebra.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra_iff_commute_leftRegular]
  intro g
  rw [commute_iff_eq]
  change (HilbertTensor.mapL (VonNeumannAlgebra.leftRegularCLM G g)
      (ContinuousLinearMap.id ℂ H₀)).comp
      ((ovfAnalysis (groupOrbitFamily π X)).comp
        (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint)) =
    ((ovfAnalysis (groupOrbitFamily π X)).comp
      (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint)).comp
      (HilbertTensor.mapL (VonNeumannAlgebra.leftRegularCLM G g) (ContinuousLinearMap.id ℂ H₀))
  rw [← l2LeftRegular_complex_eq_leftRegularCLM]
  have hcommT : (π g : H →L[ℂ] H).comp T = T.comp (π g : H →L[ℂ] H) :=
    (mem_commutant_unitaryRepVNA_iff.mp hT g).eq
  calc (HilbertTensor.mapL (l2LeftRegular ℂ g) (ContinuousLinearMap.id ℂ H₀)).comp
        ((ovfAnalysis (groupOrbitFamily π X)).comp
          (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint))
      = ((HilbertTensor.mapL (l2LeftRegular ℂ g) (ContinuousLinearMap.id ℂ H₀)).comp
          (ovfAnalysis (groupOrbitFamily π X))).comp
          (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint) := by
            rw [ContinuousLinearMap.comp_assoc]
    _ = ((ovfAnalysis (groupOrbitFamily π X)).comp (π g : H →L[ℂ] H)).comp
          (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint) := by
            rw [ovfAnalysis_groupOrbitFamily_comp_unitary hX g]
    _ = (ovfAnalysis (groupOrbitFamily π X)).comp
          (((π g : H →L[ℂ] H).comp T).comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint) := by
            simp only [ContinuousLinearMap.comp_assoc]
    _ = (ovfAnalysis (groupOrbitFamily π X)).comp
          (T.comp ((π g : H →L[ℂ] H).comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint)) := by
            rw [hcommT, ContinuousLinearMap.comp_assoc]
    _ = ((ovfAnalysis (groupOrbitFamily π X)).comp
          (T.comp (ovfAnalysis (groupOrbitFamily π Y)).adjoint)).comp
          (HilbertTensor.mapL (l2LeftRegular ℂ g) (ContinuousLinearMap.id ℂ H₀)) := by
            rw [← adjoint_ovfAnalysis_groupOrbitFamily_comp_mapL hY g]
            simp only [ContinuousLinearMap.comp_assoc]

/-- For operator frame generators $(A, \Psi)$ and $(B, \Phi)$ of $\pi$ and every
$T \in (\pi(G)'')'$, the operators $\theta_A T \theta_\Psi^*$, $\theta_A T \theta_B^*$, and
$\theta_\Psi T \theta_\Phi^*$ belong to
$\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(H_0)$. -/
theorem IsGroupOVFGenerator.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra
    {π : G →* unitary (H →L[ℂ] H)} {A Ψ B Φ : H →L[ℂ] H₀}
    (hAΨ : IsGroupOVFGenerator π A Ψ) (hBΦ : IsGroupOVFGenerator π B Φ)
    {T : H →L[ℂ] H} (hT : T ∈ (unitaryRepVNA π).commutant) :
    (ovfAnalysis (groupOrbitFamily π A)).comp
        (T.comp (ovfAnalysis (groupOrbitFamily π Ψ)).adjoint) ∈
      VonNeumannAlgebra.spatialTensorTopVNA
        (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) H₀ ∧
    (ovfAnalysis (groupOrbitFamily π A)).comp
        (T.comp (ovfAnalysis (groupOrbitFamily π B)).adjoint) ∈
      VonNeumannAlgebra.spatialTensorTopVNA
        (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) H₀ ∧
    (ovfAnalysis (groupOrbitFamily π Ψ)).comp
        (T.comp (ovfAnalysis (groupOrbitFamily π Φ)).adjoint) ∈
      VonNeumannAlgebra.spatialTensorTopVNA
        (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) H₀ := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp (isGroupOVFGenerator_iff.mp hAΨ)
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp (isGroupOVFGenerator_iff.mp hBΦ)
  exact ⟨ovfAnalysis_comp_commutant_comp_adjoint_mem_rightGroupTensor hA hΨ hT,
    ovfAnalysis_comp_commutant_comp_adjoint_mem_rightGroupTensor hA hB hT,
    ovfAnalysis_comp_commutant_comp_adjoint_mem_rightGroupTensor hΨ hΦ hT⟩

/-- In particular, for any operator frame generator $(A, \Psi)$ of $\pi$, its canonical idempotent
$P_{A, \Psi} = \theta_A S_{A, \Psi}^{-1} \theta_\Psi^*$ belongs to
$\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(H_0)$. -/
theorem IsGroupOVFGenerator.ovfIdempotent_mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra
    {π : G →* unitary (H →L[ℂ] H)} {A Ψ : H →L[ℂ] H₀} (hAΨ : IsGroupOVFGenerator π A Ψ) :
    ovfIdempotent (groupOrbitFamily π A) (groupOrbitFamily π Ψ) ∈
      VonNeumannAlgebra.spatialTensorTopVNA
        (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) H₀ := by
  rw [ovfIdempotent_def]
  exact (hAΨ.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra hAΨ
    (hAΨ.mem_commutant_unitaryRepVNA hAΨ).2.2.2.2).1

end ComplexRepresentationLemma

/-! ### 4. Characterization of Group-Generated Parseval and Factorable Weak OVFs -/

section GroupGenerationCharacterization

variable {𝕜 G H H₀ : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma orbit_comp_adjoint_eq {X Y : G → H →L[𝕜] H₀} {π : G →* unitary (H →L[𝕜] H)}
    (hX : ∀ g : G, X g = (X 1).comp (π g⁻¹ : H →L[𝕜] H))
    (hY : ∀ g : G, Y g = (Y 1).comp (π g⁻¹ : H →L[𝕜] H)) (g p q : G) :
    (X (g * p)).comp (Y (g * q)).adjoint = (X p).comp (Y q).adjoint := by
  have hm : (π (g * p)⁻¹ : H →L[𝕜] H).comp (π (g * q) : H →L[𝕜] H) =
      (π p⁻¹ : H →L[𝕜] H).comp (π q : H →L[𝕜] H) := by
    change (π (g * p)⁻¹ : H →L[𝕜] H) * (π (g * q) : H →L[𝕜] H) =
      (π p⁻¹ : H →L[𝕜] H) * (π q : H →L[𝕜] H)
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul, mul_inv_rev,
      mul_assoc p⁻¹ g⁻¹ (g * q), inv_mul_cancel_left]
  rw [hX (g * p), hY (g * q), hX p, hY q, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_unitaryRep, adjoint_unitaryRep, inv_inv, inv_inv]
  calc ((X 1).comp (π (g * p)⁻¹ : H →L[𝕜] H)).comp ((π (g * q) : H →L[𝕜] H).comp (Y 1).adjoint)
      = (X 1).comp (((π (g * p)⁻¹ : H →L[𝕜] H).comp (π (g * q) : H →L[𝕜] H)).comp
          (Y 1).adjoint) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = (X 1).comp (((π p⁻¹ : H →L[𝕜] H).comp (π q : H →L[𝕜] H)).comp (Y 1).adjoint) := by
          rw [hm]
    _ = ((X 1).comp (π p⁻¹ : H →L[𝕜] H)).comp ((π q : H →L[𝕜] H).comp (Y 1).adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]

/-- Direct implication without Parseval or Bessel hypotheses: if $(A_g, \Psi_g)_{g \in G}$ is
generated from $(A_1, \Psi_1)$ by a unitary representation $\pi$ via $A_g = A_1 \pi_{g^{-1}}$ and
$\Psi_g = \Psi_1 \pi_{g^{-1}}$, then the three left-translation kernel identities hold for all
$g, p, q \in G$. -/
theorem exists_unitaryRep_imp_comp_adjoint_eq {A Ψ : G → H →L[𝕜] H₀}
    (hπ : ∃ π : G →* unitary (H →L[𝕜] H),
      ∀ g : G, A g = (A 1).comp (π g⁻¹ : H →L[𝕜] H) ∧ Ψ g = (Ψ 1).comp (π g⁻¹ : H →L[𝕜] H))
    (g p q : G) :
    (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
      (A (g * p)).comp (Ψ (g * q)).adjoint = (A p).comp (Ψ q).adjoint ∧
      (Ψ (g * p)).comp (Ψ (g * q)).adjoint = (Ψ p).comp (Ψ q).adjoint := by
  obtain ⟨π, h⟩ := hπ
  exact ⟨orbit_comp_adjoint_eq (fun k ↦ (h k).1) (fun k ↦ (h k).1) g p q,
    orbit_comp_adjoint_eq (fun k ↦ (h k).1) (fun k ↦ (h k).2) g p q,
    orbit_comp_adjoint_eq (fun k ↦ (h k).2) (fun k ↦ (h k).2) g p q⟩

omit [Group G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma ext_hilbertTensor_ovfEmbed
    {U V : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀ →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀}
    (h : ∀ r s : G, (ovfEmbed 𝕜 r).adjoint.comp (U.comp (ovfEmbed 𝕜 s)) =
      (ovfEmbed 𝕜 r).adjoint.comp (V.comp (ovfEmbed 𝕜 s))) :
    U = V := by
  refine HilbertTensor.hom_ext fun a y ↦ ?_
  have expand_right : ∀ W : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀ →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀,
      HasSum (fun s : G ↦ W (ovfEmbed 𝕜 s ((ovfEmbed 𝕜 s).adjoint (HilbertTensor.tmul 𝕜 a y))))
        (W (HilbertTensor.tmul 𝕜 a y)) :=
    fun W ↦ W.hasSum (hasSum_ovfEmbed_adjoint 𝕜 (HilbertTensor.tmul 𝕜 a y))
  have hUs : ∀ s : G, U (ovfEmbed 𝕜 s ((ovfEmbed 𝕜 s).adjoint (HilbertTensor.tmul 𝕜 a y))) =
      V (ovfEmbed 𝕜 s ((ovfEmbed 𝕜 s).adjoint (HilbertTensor.tmul 𝕜 a y))) := fun s ↦ by
    set ys := (ovfEmbed 𝕜 s).adjoint (HilbertTensor.tmul 𝕜 a y)
    have hU_exp := hasSum_ovfEmbed_adjoint 𝕜 (U (ovfEmbed 𝕜 s ys))
    have hV_exp := hasSum_ovfEmbed_adjoint 𝕜 (V (ovfEmbed 𝕜 s ys))
    have hterm : (fun r : G ↦ ovfEmbed 𝕜 r ((ovfEmbed 𝕜 r).adjoint (U (ovfEmbed 𝕜 s ys)))) =
        (fun r : G ↦ ovfEmbed 𝕜 r ((ovfEmbed 𝕜 r).adjoint (V (ovfEmbed 𝕜 s ys)))) := by
      funext r
      have hr := DFunLike.congr_fun (h r s) ys
      simp only [ContinuousLinearMap.comp_apply] at hr
      rw [hr]
    rw [hterm] at hU_exp
    exact hU_exp.unique hV_exp
  have h1 := expand_right U
  simp_rw [hUs] at h1
  exact h1.unique (expand_right V)

private lemma mapL_l2LeftRegular_comm_ovfAnalysis_comp_adjoint {X Y : G → H →L[𝕜] H₀}
    (hX : IsGBessel X) (hY : IsGBessel Y)
    (hinv : ∀ g p q : G, (X (g * p)).comp (Y (g * q)).adjoint = (X p).comp (Y q).adjoint)
    (g : G) :
    (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)).comp
        ((ovfAnalysis X).comp (ovfAnalysis Y).adjoint) =
      ((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp
        (HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)) := by
  let Lg := HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)
  let Lg_inv := HilbertTensor.mapL (l2LeftRegular 𝕜 g⁻¹) (ContinuousLinearMap.id 𝕜 H₀)
  have hL_mul : Lg_inv.comp Lg = ContinuousLinearMap.id 𝕜 _ := by
    rw [← HilbertTensor.mapL_comp, ← l2LeftRegular_mul, inv_mul_cancel, l2LeftRegular_one,
      ContinuousLinearMap.id_comp, HilbertTensor.mapL_id_id]
  have hconj : Lg.comp (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp Lg_inv) =
      (ovfAnalysis X).comp (ovfAnalysis Y).adjoint := by
    refine ext_hilbertTensor_ovfEmbed fun r s ↦ ?_
    have hl : (ovfEmbed 𝕜 r).adjoint.comp Lg = (ovfEmbed 𝕜 (g⁻¹ * r)).adjoint := by
      have hadj := congrArg ContinuousLinearMap.adjoint
        (mapL_l2LeftRegular_comp_ovfEmbed (H₀ := H₀) 𝕜 g⁻¹ r)
      simpa only [ContinuousLinearMap.adjoint_comp, HilbertTensor.adjoint_mapL,
        adjoint_l2LeftRegular, inv_inv, ContinuousLinearMap.adjoint_id] using hadj
    have hr : Lg_inv.comp (ovfEmbed 𝕜 s) = ovfEmbed 𝕜 (g⁻¹ * s) :=
      mapL_l2LeftRegular_comp_ovfEmbed 𝕜 g⁻¹ s
    have hblock : ∀ p q : G,
        (ovfEmbed 𝕜 p).adjoint.comp
            (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp (ovfEmbed 𝕜 q)) =
          (X p).comp (Y q).adjoint := fun p q ↦ by
      rw [ContinuousLinearMap.comp_assoc, adjoint_ovfAnalysis_comp_ovfEmbed hY q,
        ← ContinuousLinearMap.comp_assoc, adjoint_ovfEmbed_comp_ovfAnalysis hX p]
    calc (ovfEmbed 𝕜 r).adjoint.comp
          ((Lg.comp (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp Lg_inv)).comp
            (ovfEmbed 𝕜 s))
        = ((ovfEmbed 𝕜 r).adjoint.comp Lg).comp
            (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp (Lg_inv.comp (ovfEmbed 𝕜 s))) := by
              simp only [ContinuousLinearMap.comp_assoc]
      _ = (ovfEmbed 𝕜 (g⁻¹ * r)).adjoint.comp
            (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp (ovfEmbed 𝕜 (g⁻¹ * s))) := by
              rw [hl, hr]
      _ = (X (g⁻¹ * r)).comp (Y (g⁻¹ * s)).adjoint := hblock _ _
      _ = (X (g * (g⁻¹ * r))).comp (Y (g * (g⁻¹ * s))).adjoint := (hinv g (g⁻¹ * r) (g⁻¹ * s)).symm
      _ = (X r).comp (Y s).adjoint := by rw [mul_inv_cancel_left, mul_inv_cancel_left]
      _ = (ovfEmbed 𝕜 r).adjoint.comp
            (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp (ovfEmbed 𝕜 s)) :=
              (hblock r s).symm
  calc Lg.comp ((ovfAnalysis X).comp (ovfAnalysis Y).adjoint)
      = (Lg.comp (((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp Lg_inv)).comp Lg := by
          simp only [ContinuousLinearMap.comp_assoc, hL_mul, ContinuousLinearMap.comp_id]
    _ = ((ovfAnalysis X).comp (ovfAnalysis Y).adjoint).comp Lg := by rw [hconj]

variable (𝕜) in
omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [CompleteSpace H₀] in
private noncomputable def tensorLeftReg (g : G) :
    HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀ →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀ :=
  HilbertTensor.mapL (l2LeftRegular 𝕜 g) (ContinuousLinearMap.id 𝕜 H₀)

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [CompleteSpace H₀] in
private lemma tensorLeftReg_one :
    tensorLeftReg 𝕜 (H₀ := H₀) (1 : G) =
      ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀) := by
  simp [tensorLeftReg]

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [CompleteSpace H₀] in
private lemma tensorLeftReg_apply_mul (g k : G)
    (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀) :
    tensorLeftReg 𝕜 g (tensorLeftReg 𝕜 k z) = tensorLeftReg 𝕜 (g * k) z := by
  have h : (tensorLeftReg 𝕜 (H₀ := H₀) g).comp (tensorLeftReg 𝕜 k) = tensorLeftReg 𝕜 (g * k) := by
    simp only [tensorLeftReg, ← HilbertTensor.mapL_comp, l2LeftRegular_mul,
      ContinuousLinearMap.id_comp]
  exact DFunLike.congr_fun h z

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma adjoint_tensorLeftReg (g : G) :
    (tensorLeftReg 𝕜 (H₀ := H₀) g).adjoint = tensorLeftReg 𝕜 g⁻¹ := by
  simp [tensorLeftReg, ContinuousLinearMap.adjoint_id]

private noncomputable def reconstructedRepOp (A Ψ : G → H →L[𝕜] H₀) (g : G) : H →L[𝕜] H :=
  (ovfAnalysis Ψ).adjoint.comp ((tensorLeftReg 𝕜 g).comp (ovfAnalysis A))

private lemma reconstructedRepOp_apply (A Ψ : G → H →L[𝕜] H₀) (g : G) (x : H) :
    reconstructedRepOp A Ψ g x =
      (ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g (ovfAnalysis A x)) := by rfl

private lemma adjoint_reconstructedRepOp_apply (A Ψ : G → H →L[𝕜] H₀) (g : G) (x : H) :
    (reconstructedRepOp A Ψ g).adjoint x =
      (ovfAnalysis A).adjoint (tensorLeftReg 𝕜 g⁻¹ (ovfAnalysis Ψ x)) := by
  rw [reconstructedRepOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_tensorLeftReg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

private lemma reconstructedRepOp_one {A Ψ : G → H →L[𝕜] H₀}
    (hΨA : ∀ x : H, (ovfAnalysis Ψ).adjoint (ovfAnalysis A x) = x) :
    reconstructedRepOp A Ψ (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [reconstructedRepOp_apply, tensorLeftReg_one, ContinuousLinearMap.id_apply, hΨA,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

private lemma reconstructedRepOp_mul {A Ψ : G → H →L[𝕜] H₀}
    (hΨA : ∀ x : H, (ovfAnalysis Ψ).adjoint (ovfAnalysis A x) = x)
    (hcAΨ : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis A ((ovfAnalysis Ψ).adjoint z)) =
        ovfAnalysis A ((ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g z)))
    (g k : G) :
    reconstructedRepOp A Ψ (g * k) = reconstructedRepOp A Ψ g * reconstructedRepOp A Ψ k := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, reconstructedRepOp_apply,
    reconstructedRepOp_apply, reconstructedRepOp_apply, hcAΨ, hΨA, tensorLeftReg_apply_mul]

private lemma reconstructedRepOp_mem_unitary {A Ψ : G → H →L[𝕜] H₀}
    (hΨA : ∀ x : H, (ovfAnalysis Ψ).adjoint (ovfAnalysis A x) = x)
    (hAΨ : ∀ x : H, (ovfAnalysis A).adjoint (ovfAnalysis Ψ x) = x)
    (hcAA : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis A ((ovfAnalysis A).adjoint z)) =
        ovfAnalysis A ((ovfAnalysis A).adjoint (tensorLeftReg 𝕜 g z)))
    (hcΨΨ : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis Ψ ((ovfAnalysis Ψ).adjoint z)) =
        ovfAnalysis Ψ ((ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g z)))
    (g : G) :
    reconstructedRepOp A Ψ g ∈ unitary (H →L[𝕜] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, reconstructedRepOp_apply,
      adjoint_reconstructedRepOp_apply, hcΨΨ, tensorLeftReg_apply_mul, inv_mul_cancel,
      tensorLeftReg_one, ContinuousLinearMap.id_apply, hΨA, hAΨ, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  · apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      adjoint_reconstructedRepOp_apply, reconstructedRepOp_apply, hcAA, tensorLeftReg_apply_mul,
      mul_inv_cancel, tensorLeftReg_one, ContinuousLinearMap.id_apply, hAΨ, hΨA,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

private lemma orbit_eq_reconstructedRepOp {X A Ψ : G → H →L[𝕜] H₀}
    (hX : IsGBessel X)
    (hΨA : ∀ x : H, (ovfAnalysis Ψ).adjoint (ovfAnalysis A x) = x)
    (hcXΨ : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis X ((ovfAnalysis Ψ).adjoint z)) =
        ovfAnalysis X ((ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g z)))
    (g : G) :
    X g = (X 1).comp (reconstructedRepOp A Ψ g⁻¹) := by
  have hadj := congrArg ContinuousLinearMap.adjoint
    (mapL_l2LeftRegular_comp_ovfEmbed (G := G) (H₀ := H₀) 𝕜 g (1 : G))
  rw [mul_one, ContinuousLinearMap.adjoint_comp, HilbertTensor.adjoint_mapL,
    adjoint_l2LeftRegular, ContinuousLinearMap.adjoint_id] at hadj
  have hemb : ∀ z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀,
      (ovfEmbed 𝕜 (1 : G)).adjoint (tensorLeftReg 𝕜 g⁻¹ z) = (ovfEmbed 𝕜 g).adjoint z :=
    fun z ↦ DFunLike.congr_fun hadj z
  apply ContinuousLinearMap.ext
  intro x
  have hg := adjoint_ovfEmbed_ovfAnalysis_apply hX g x
  have h1 := adjoint_ovfEmbed_ovfAnalysis_apply hX (1 : G) (reconstructedRepOp A Ψ g⁻¹ x)
  rw [ContinuousLinearMap.comp_apply, ← hg, ← h1, reconstructedRepOp_apply, ← hcXΨ, hemb, hΨA]

/-- **Characterization of group-generated Parseval factorable weak OVFs**:
for a discrete group $G$ and a Parseval factorable weak OVF $(A_g, \Psi_g)_{g \in G}$ in
$\mathcal{B}(H, H_0)$, there exists a unitary representation $\pi$ of $G$ on $H$ satisfying
$A_g = A_1 \pi_{g^{-1}}$ and $\Psi_g = \Psi_1 \pi_{g^{-1}}$ for all $g \in G$ if and only if
$A_{g p} A_{g q}^* = A_p A_q^*$, $A_{g p} \Psi_{g q}^* = A_p \Psi_q^*$, and
$\Psi_{g p} \Psi_{g q}^* = \Psi_p \Psi_q^*$ for all $g, p, q \in G$. -/
theorem IsParsevalFactorableWeakOVF.exists_unitaryRep_iff {A Ψ : G → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) :
    (∃ π : G →* unitary (H →L[𝕜] H),
      ∀ g : G, A g = (A 1).comp (π g⁻¹ : H →L[𝕜] H) ∧ Ψ g = (Ψ 1).comp (π g⁻¹ : H →L[𝕜] H)) ↔
      ∀ g p q : G,
        (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
        (A (g * p)).comp (Ψ (g * q)).adjoint = (A p).comp (Ψ q).adjoint ∧
        (Ψ (g * p)).comp (Ψ (g * q)).adjoint = (Ψ p).comp (Ψ q).adjoint := by
  refine ⟨exists_unitaryRep_imp_comp_adjoint_eq, fun hinv ↦ ?_⟩
  obtain ⟨hA, hΨ, hFrame⟩ := isParsevalFactorableWeakOVF_iff.mp h
  have hΨA : ∀ x : H, (ovfAnalysis Ψ).adjoint (ovfAnalysis A x) = x := fun x ↦ by
    have h1 := DFunLike.congr_fun hFrame x
    simpa [ovfFrameOp_apply] using h1
  have hAΨ : ∀ x : H, (ovfAnalysis A).adjoint (ovfAnalysis Ψ x) = x := fun x ↦ by
    have hFrame' : ovfFrameOp Ψ A = ContinuousLinearMap.id 𝕜 H := by
      rw [← adjoint_ovfFrameOp, hFrame, ContinuousLinearMap.adjoint_id]
    have h1 := DFunLike.congr_fun hFrame' x
    simpa [ovfFrameOp_apply] using h1
  have hcAA : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis A ((ovfAnalysis A).adjoint z)) =
        ovfAnalysis A ((ovfAnalysis A).adjoint (tensorLeftReg 𝕜 g z)) := fun g z ↦ by
    have hc := mapL_l2LeftRegular_comm_ovfAnalysis_comp_adjoint hA hA
      (fun g p q ↦ (hinv g p q).1) g
    simpa only [tensorLeftReg, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hc z
  have hcAΨ : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis A ((ovfAnalysis Ψ).adjoint z)) =
        ovfAnalysis A ((ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g z)) := fun g z ↦ by
    have hc := mapL_l2LeftRegular_comm_ovfAnalysis_comp_adjoint hA hΨ
      (fun g p q ↦ (hinv g p q).2.1) g
    simpa only [tensorLeftReg, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hc z
  have hcΨΨ : ∀ (g : G) (z : HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) H₀),
      tensorLeftReg 𝕜 g (ovfAnalysis Ψ ((ovfAnalysis Ψ).adjoint z)) =
        ovfAnalysis Ψ ((ovfAnalysis Ψ).adjoint (tensorLeftReg 𝕜 g z)) := fun g z ↦ by
    have hc := mapL_l2LeftRegular_comm_ovfAnalysis_comp_adjoint hΨ hΨ
      (fun g p q ↦ (hinv g p q).2.2) g
    simpa only [tensorLeftReg, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hc z
  refine ⟨{ toFun := fun g ↦ ⟨reconstructedRepOp A Ψ g,
              reconstructedRepOp_mem_unitary hΨA hAΨ hcAA hcΨΨ g⟩
            map_one' := Subtype.ext (reconstructedRepOp_one hΨA)
            map_mul' := fun g k ↦ Subtype.ext (reconstructedRepOp_mul hΨA hcAΨ g k) },
    fun g ↦ ⟨orbit_eq_reconstructedRepOp hA hΨA hcAΨ g,
      orbit_eq_reconstructedRepOp hΨ hΨA hcΨΨ g⟩⟩

/-! ### 5. Dual Normalizations, Statement Discrepancy Counterexample, and Non-Vacuity -/

/-- Direct implication for left-normalized factorable weak OVFs assuming only invertibility of
$S_{A, \Psi}$ (without Bessel or Parseval hypotheses). -/
theorem exists_unitaryRep_left_imp_of_isUnit {A Ψ : G → H →L[𝕜] H₀}
    (hS : IsUnit (ovfFrameOp A Ψ))
    (hπ : ∃ π : G →* unitary (H →L[𝕜] H), ∀ g : G,
      A g = (A 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((π g⁻¹ : H →L[𝕜] H).comp (ovfFrameOp A Ψ))) ∧
      Ψ g = (Ψ 1).comp (π g⁻¹ : H →L[𝕜] H))
    (g p q : G) :
    (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A (g * q)).adjoint)) =
      (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A q).adjoint)) ∧
    (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
      (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
    (Ψ (g * p)).comp (Ψ (g * q)).adjoint = (Ψ p).comp (Ψ q).adjoint := by
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul : S.comp Sinv = ContinuousLinearMap.id 𝕜 H := Ring.mul_inverse_cancel S hS
  obtain ⟨π, h⟩ := hπ
  have hA' : ∀ k : G, (A k).comp Sinv = ((A 1).comp Sinv).comp (π k⁻¹ : H →L[𝕜] H) := fun k ↦ by
    rw [(h k).1]
    simp only [ContinuousLinearMap.comp_assoc, S, Sinv, hmul, ContinuousLinearMap.comp_id]
  have hd := exists_unitaryRep_imp_comp_adjoint_eq (A := fun k ↦ (A k).comp Sinv) (Ψ := Ψ)
    ⟨π, fun k ↦ ⟨hA' k, (h k).2⟩⟩ g p q
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, S, Sinv] using hd

/-- **Left-normalized characterization of group-generated factorable weak OVFs**:
for a factorable weak OVF $(A_g, \Psi_g)_{g \in G}$ with $S = S_{A, \Psi}$, there exists a unitary
representation $\pi$ of $G$ on $H$ such that $A_g = A_1 S^{-1} \pi_{g^{-1}} S$ and
$\Psi_g = \Psi_1 \pi_{g^{-1}}$ for all $g \in G$ if and only if
$A_{g p} S^{-1} (S^{-1})^* A_{g q}^* = A_p S^{-1} (S^{-1})^* A_q^*$,
$A_{g p} S^{-1} \Psi_{g q}^* = A_p S^{-1} \Psi_q^*$, and
$\Psi_{g p} \Psi_{g q}^* = \Psi_p \Psi_q^*$ for all $g, p, q \in G$. -/
theorem IsFactorableWeakOVF.exists_unitaryRep_left_iff {A Ψ : G → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    (∃ π : G →* unitary (H →L[𝕜] H), ∀ g : G,
      A g = (A 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((π g⁻¹ : H →L[𝕜] H).comp (ovfFrameOp A Ψ))) ∧
      Ψ g = (Ψ 1).comp (π g⁻¹ : H →L[𝕜] H)) ↔
    ∀ g p q : G,
      (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A (g * q)).adjoint)) =
        (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A q).adjoint)) ∧
      (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
        (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
      (Ψ (g * p)).comp (Ψ (g * q)).adjoint = (Ψ p).comp (Ψ q).adjoint := by
  obtain ⟨hAb, hΨb, hS⟩ := isFactorableWeakOVF_iff.mp h
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul : S.comp Sinv = ContinuousLinearMap.id 𝕜 H := Ring.mul_inverse_cancel S hS
  have himul : Sinv.comp S = ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel S hS
  have hA_comp := ovfAnalysis_comp hAb Sinv
  have hparseval : IsParsevalFactorableWeakOVF (fun g ↦ (A g).comp Sinv) Ψ := by
    rw [isParsevalFactorableWeakOVF_iff, ovfFrameOp_def, hA_comp.2,
      ← ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def]
    exact ⟨hA_comp.1, hΨb, hmul⟩
  have hequiv := hparseval.exists_unitaryRep_iff
  refine ⟨fun hπ g p q ↦ exists_unitaryRep_left_imp_of_isUnit hS hπ g p q, fun hinv ↦ ?_⟩
  have hinv' : ∀ g p q : G,
      ((A (g * p)).comp Sinv).comp ((A (g * q)).comp Sinv).adjoint =
        ((A p).comp Sinv).comp ((A q).comp Sinv).adjoint ∧
      ((A (g * p)).comp Sinv).comp (Ψ (g * q)).adjoint =
        ((A p).comp Sinv).comp (Ψ q).adjoint ∧
      (Ψ (g * p)).comp (Ψ (g * q)).adjoint = (Ψ p).comp (Ψ q).adjoint := fun g p q ↦ by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, S, Sinv] using
      hinv g p q
  obtain ⟨π, hπ⟩ := hequiv.mpr hinv'
  refine ⟨π, fun g ↦ ⟨?_, (hπ g).2⟩⟩
  have hg := congrArg (fun T : H →L[𝕜] H₀ ↦ T.comp S) (hπ g).1
  simpa only [ContinuousLinearMap.comp_assoc, himul, ContinuousLinearMap.comp_id,
    S, Sinv] using hg

/-- Direct implication for right-normalized factorable weak OVFs assuming only invertibility of
$S_{A, \Psi}$ (without Bessel or Parseval hypotheses). -/
theorem exists_unitaryRep_right_imp_of_isUnit {A Ψ : G → H →L[𝕜] H₀}
    (hS : IsUnit (ovfFrameOp A Ψ))
    (hπ : ∃ π : G →* unitary (H →L[𝕜] H), ∀ g : G,
      A g = (A 1).comp (π g⁻¹ : H →L[𝕜] H) ∧
      Ψ g = (Ψ 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((π g⁻¹ : H →L[𝕜] H).comp (ovfFrameOp A Ψ).adjoint)))
    (g p q : G) :
    (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
    (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
      (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
    (Ψ (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint)) =
      (Ψ p).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint)) := by
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul_adj : S.adjoint.comp Sinv.adjoint = ContinuousLinearMap.id 𝕜 H := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel S hS)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h1
  obtain ⟨π, h⟩ := hπ
  have hΨ' : ∀ k : G, (Ψ k).comp Sinv.adjoint =
      ((Ψ 1).comp Sinv.adjoint).comp (π k⁻¹ : H →L[𝕜] H) := fun k ↦ by
    rw [(h k).2]
    simp only [ContinuousLinearMap.comp_assoc, S, Sinv, hmul_adj, ContinuousLinearMap.comp_id]
  have hd := exists_unitaryRep_imp_comp_adjoint_eq (A := A)
    (Ψ := fun k ↦ (Ψ k).comp Sinv.adjoint) ⟨π, fun k ↦ ⟨(h k).1, hΨ' k⟩⟩ g p q
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc, S, Sinv] using hd

/-- **Right-normalized characterization of group-generated factorable weak OVFs** (repaired with
$S_{A, \Psi}^*$ on the right): for a factorable weak OVF $(A_g, \Psi_g)_{g \in G}$ with
$S = S_{A, \Psi}$, there exists a unitary representation $\pi$ of $G$ on $H$ such that
$A_g = A_1 \pi_{g^{-1}}$ and $\Psi_g = \Psi_1 (S^{-1})^* \pi_{g^{-1}} S^*$ for all $g \in G$ if
and only if $A_{g p} A_{g q}^* = A_p A_q^*$,
$A_{g p} S^{-1} \Psi_{g q}^* = A_p S^{-1} \Psi_q^*$, and
$\Psi_{g p} (S^{-1})^* S^{-1} \Psi_{g q}^* = \Psi_p (S^{-1})^* S^{-1} \Psi_q^*$ for all
$g, p, q \in G$. -/
theorem IsFactorableWeakOVF.exists_unitaryRep_right_iff {A Ψ : G → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    (∃ π : G →* unitary (H →L[𝕜] H), ∀ g : G,
      A g = (A 1).comp (π g⁻¹ : H →L[𝕜] H) ∧
      Ψ g = (Ψ 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((π g⁻¹ : H →L[𝕜] H).comp (ovfFrameOp A Ψ).adjoint))) ↔
    ∀ g p q : G,
      (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
      (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
        (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
      (Ψ (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint)) =
        (Ψ p).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint)) := by
  obtain ⟨hAb, hΨb, hS⟩ := isFactorableWeakOVF_iff.mp h
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have himul : Sinv.comp S = ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel S hS
  have himul_adj : Sinv.adjoint.comp S.adjoint = ContinuousLinearMap.id 𝕜 H := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.mul_inverse_cancel S hS)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h1
  have hΨ_comp := ovfAnalysis_comp hΨb Sinv.adjoint
  have hparseval : IsParsevalFactorableWeakOVF A (fun g ↦ (Ψ g).comp Sinv.adjoint) := by
    rw [isParsevalFactorableWeakOVF_iff, ovfFrameOp_def, hΨ_comp.2,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def]
    exact ⟨hAb, hΨ_comp.1, himul⟩
  have hequiv := hparseval.exists_unitaryRep_iff
  refine ⟨fun hπ g p q ↦ exists_unitaryRep_right_imp_of_isUnit hS hπ g p q, fun hinv ↦ ?_⟩
  have hinv' : ∀ g p q : G,
      (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
      (A (g * p)).comp ((Ψ (g * q)).comp Sinv.adjoint).adjoint =
        (A p).comp ((Ψ q).comp Sinv.adjoint).adjoint ∧
      ((Ψ (g * p)).comp Sinv.adjoint).comp ((Ψ (g * q)).comp Sinv.adjoint).adjoint =
        ((Ψ p).comp Sinv.adjoint).comp ((Ψ q).comp Sinv.adjoint).adjoint := fun g p q ↦ by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc, S, Sinv] using hinv g p q
  obtain ⟨π, hπ⟩ := hequiv.mpr hinv'
  refine ⟨π, fun g ↦ ⟨(hπ g).1, ?_⟩⟩
  have hg := congrArg (fun T : H →L[𝕜] H₀ ↦ T.comp S.adjoint) (hπ g).2
  simpa only [ContinuousLinearMap.comp_assoc, himul_adj, ContinuousLinearMap.comp_id,
    S, Sinv] using hg

/-- Literal un-starred right-normalized formula when the frame operator $S_{A, \Psi}$ is
self-adjoint ($S_{A, \Psi}^* = S_{A, \Psi}$). -/
theorem IsFactorableWeakOVF.exists_unitaryRep_right_literal_iff_of_isSelfAdjoint
    {A Ψ : G → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) (hsa : IsSelfAdjoint (ovfFrameOp A Ψ)) :
    (∃ π : G →* unitary (H →L[𝕜] H), ∀ g : G,
      A g = (A 1).comp (π g⁻¹ : H →L[𝕜] H) ∧
      Ψ g = (Ψ 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((π g⁻¹ : H →L[𝕜] H).comp (ovfFrameOp A Ψ)))) ↔
    ∀ g p q : G,
      (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
      (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
        (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
      (Ψ (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint)) =
        (Ψ p).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint)) := by
  have hadj : (ovfFrameOp A Ψ).adjoint = ovfFrameOp A Ψ := hsa.adjoint_eq
  simpa only [hadj] using h.exists_unitaryRep_right_iff

end GroupGenerationCharacterization

section CounterexampleAndWitnesses

/-- First family of the counterexample to the literal un-starred right-normalized formula on the
nontrivial group `Multiplicative (ZMod 2)`: constant operator `(i / 2) • id` on `ℂ`. -/
noncomputable def cor44iiCounterexampleA (_ : Multiplicative (ZMod 2)) : ℂ →L[ℂ] ℂ :=
  ((Complex.I / 2 : ℂ)) • ContinuousLinearMap.id ℂ ℂ

/-- Second family of the counterexample to the literal un-starred right-normalized formula on
`Multiplicative (ZMod 2)`: constant operator `id` on `ℂ`. -/
noncomputable def cor44iiCounterexamplePsi (_ : Multiplicative (ZMod 2)) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.id ℂ ℂ

/-- `(cor44iiCounterexampleA, cor44iiCounterexamplePsi)` is a factorable weak OVF on the nontrivial
discrete group `Multiplicative (ZMod 2)` with frame operator `Complex.I • id` and satisfies all
three translation-invariance equations on the right-hand side of the right-normalized
characterization, yet no unitary representation `π` satisfies the literal un-starred identity
`Ψ g = (Ψ 1) ∘ (S⁻¹)^* ∘ π_{g⁻¹} ∘ S`. -/
theorem cor44ii_literal_counterexample :
    let A := cor44iiCounterexampleA
    let Ψ := cor44iiCounterexamplePsi
    let S := ovfFrameOp A Ψ
    IsFactorableWeakOVF A Ψ ∧
      S = Complex.I • ContinuousLinearMap.id ℂ ℂ ∧
      (∀ g p q : Multiplicative (ZMod 2),
        (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
        (A (g * p)).comp ((Ring.inverse S).comp (Ψ (g * q)).adjoint) =
          (A p).comp ((Ring.inverse S).comp (Ψ q).adjoint) ∧
        (Ψ (g * p)).comp ((Ring.inverse S).adjoint.comp
            ((Ring.inverse S).comp (Ψ (g * q)).adjoint)) =
          (Ψ p).comp ((Ring.inverse S).adjoint.comp
            ((Ring.inverse S).comp (Ψ q).adjoint))) ∧
      ¬ (∃ π : Multiplicative (ZMod 2) →* unitary (ℂ →L[ℂ] ℂ),
        ∀ g : Multiplicative (ZMod 2),
          A g = (A 1).comp (π g⁻¹ : ℂ →L[ℂ] ℂ) ∧
          Ψ g = (Ψ 1).comp ((Ring.inverse S).adjoint.comp
            ((π g⁻¹ : ℂ →L[ℂ] ℂ).comp S))) := by
  let A := cor44iiCounterexampleA
  let Ψ := cor44iiCounterexamplePsi
  have hA_bess : IsGBessel A := by
    rw [isGBessel_iff]
    refine ⟨2 * ‖cor44iiCounterexampleA 1‖ ^ 2, isGBesselWithBound_iff.mpr
      ⟨by positivity, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩⟩
    rw [tsum_fintype]
    have hcard : (Finset.univ : Finset (Multiplicative (ZMod 2))).card = 2 := by decide
    have hconst : ∀ g : Multiplicative (ZMod 2),
        ‖A g x‖ ^ 2 ≤ ‖cor44iiCounterexampleA 1‖ ^ 2 * ‖x‖ ^ 2 := fun g ↦ by
      change ‖cor44iiCounterexampleA 1 x‖ ^ 2 ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) ((cor44iiCounterexampleA 1).le_opNorm x) 2).trans_eq
        (mul_pow _ _ 2)
    calc ∑ g : Multiplicative (ZMod 2), ‖A g x‖ ^ 2
        ≤ ∑ _g : Multiplicative (ZMod 2), (‖cor44iiCounterexampleA 1‖ ^ 2 * ‖x‖ ^ 2) :=
          Finset.sum_le_sum fun g _ ↦ hconst g
      _ = 2 * ‖cor44iiCounterexampleA 1‖ ^ 2 * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, hcard]; ring
  have hΨ_bess : IsGBessel Ψ := by
    rw [isGBessel_iff]
    refine ⟨2, isGBesselWithBound_iff.mpr ⟨by positivity, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩⟩
    rw [tsum_fintype]
    have hcard : (Finset.univ : Finset (Multiplicative (ZMod 2))).card = 2 := by decide
    have hconst : ∀ g : Multiplicative (ZMod 2), ‖Ψ g x‖ ^ 2 = ‖x‖ ^ 2 := fun _ ↦ by
      simp [Ψ, cor44iiCounterexamplePsi]
    simp_rw [hconst, Finset.sum_const, hcard]
    ring_nf
    exact le_rfl
  have hS_eq : ovfFrameOp A Ψ = Complex.I • ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro x
    have hs := hasSum_gMixedFrameCLM hΨ_bess hA_bess x
    rw [← ovfFrameOp_eq_gMixedFrameCLM] at hs
    rw [← hs.tsum_eq, tsum_fintype]
    have hcard : (Finset.univ : Finset (Multiplicative (ZMod 2))).card = 2 := by decide
    have hterm : ∀ g : Multiplicative (ZMod 2),
        (Ψ g).adjoint (A g x) = (Complex.I / 2) * x := fun _ ↦ by
      simp [A, Ψ, cor44iiCounterexampleA, cor44iiCounterexamplePsi,
        ContinuousLinearMap.adjoint_id]
    simp_rw [hterm, Finset.sum_const, hcard]
    simp only [smul_apply, ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  let uI : (ℂ →L[ℂ] ℂ)ˣ :=
    { val := Complex.I • ContinuousLinearMap.id ℂ ℂ
      inv := (-Complex.I) • ContinuousLinearMap.id ℂ ℂ
      val_inv := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_eq_mul, neg_mul, mul_neg]
        rw [← mul_assoc, Complex.I_mul_I]
        ring
      inv_val := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.one_def, smul_eq_mul, neg_mul]
        rw [← mul_assoc, Complex.I_mul_I]
        ring }
  have hS_unit : IsUnit (ovfFrameOp A Ψ) := hS_eq ▸ ⟨uI, rfl⟩
  have hfac : IsFactorableWeakOVF A Ψ := isFactorableWeakOVF_iff.mpr ⟨hA_bess, hΨ_bess, hS_unit⟩
  have hinv_eqs : ∀ g p q : Multiplicative (ZMod 2),
      (A (g * p)).comp (A (g * q)).adjoint = (A p).comp (A q).adjoint ∧
      (A (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint) =
        (A p).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint) ∧
      (Ψ (g * p)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ (g * q)).adjoint)) =
        (Ψ p).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ q).adjoint)) :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  have hnot_lit : ¬ (∃ π : Multiplicative (ZMod 2) →* unitary (ℂ →L[ℂ] ℂ),
      ∀ g : Multiplicative (ZMod 2),
        A g = (A 1).comp (π g⁻¹ : ℂ →L[ℂ] ℂ) ∧
        Ψ g = (Ψ 1).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((π g⁻¹ : ℂ →L[ℂ] ℂ).comp (ovfFrameOp A Ψ)))) := by
    rintro ⟨π, hπ⟩
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hπ 1).2
    have hπ1 : (π (1 : Multiplicative (ZMod 2))⁻¹ : ℂ →L[ℂ] ℂ) = 1 := by
      rw [inv_one, map_one, OneMemClass.coe_one]
    have hSinv : Ring.inverse (ovfFrameOp A Ψ) = (-Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
      rw [hS_eq]
      change Ring.inverse (uI : ℂ →L[ℂ] ℂ) = _
      rw [Ring.inverse_unit uI]
      rfl
    have hSinv_adj :
        (Ring.inverse (ovfFrameOp A Ψ)).adjoint = Complex.I • ContinuousLinearMap.id ℂ ℂ := by
      rw [hSinv, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
      simp
    rw [hπ1, hSinv_adj, hS_eq] at h1
    simp only [Ψ, cor44iiCounterexamplePsi, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, Complex.I_mul_I] at h1
    norm_num at h1
  exact ⟨hfac, hS_eq, hinv_eqs, hnot_lit⟩

/-- Evaluation functional $\mathrm{ev}_1(\xi) = \langle \chi_1, \xi \rangle = \xi(1)$ on
$\ell^2(G, \mathbb{K})$. -/
noncomputable def evalAtOneCLM (𝕜 G : Type*) [RCLike 𝕜] [One G] :
    lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] 𝕜 :=
  innerSL 𝕜 (l2BasisVec 𝕜 (1 : G))

/-- Pointwise evaluation `evalAtOneCLM 𝕜 G ξ = ξ 1`. -/
@[simp, grind =] theorem evalAtOneCLM_apply (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [One G]
    (ξ : lp (fun _ : G ↦ 𝕜) 2) :
    evalAtOneCLM 𝕜 G ξ = ξ 1 := by
  simp [evalAtOneCLM]

private noncomputable def evalAtOneOrbit (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    G → lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] 𝕜 :=
  groupOrbitFamily (l2LeftRegularRep 𝕜 G) (evalAtOneCLM 𝕜 G)

private lemma evalAtOneOrbit_apply (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] (g : G)
    (ξ : lp (fun _ : G ↦ 𝕜) 2) :
    evalAtOneOrbit 𝕜 G g ξ = ξ g := by
  rw [evalAtOneOrbit, groupOrbitFamily_apply, coe_l2LeftRegularRep, evalAtOneCLM_apply,
    l2LeftRegular_apply, inv_inv, mul_one]

private lemma adjoint_evalAtOneOrbit_apply (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] (g : G)
    (c : 𝕜) :
    (evalAtOneOrbit 𝕜 G g).adjoint c = c • l2BasisVec 𝕜 g := by
  refine ext_inner_right 𝕜 fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, evalAtOneOrbit_apply, inner_smul_left,
    inner_l2BasisVec_left, RCLike.inner_apply, mul_comm]

private lemma isGBessel_evalAtOneOrbit (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    IsGBessel (evalAtOneOrbit 𝕜 G) := by
  rw [isGBessel_iff]
  refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun ξ ↦ ?_⟩⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hs := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) ξ
  rw [h2] at hs
  have hs' : HasSum (fun g : G ↦ ‖evalAtOneOrbit 𝕜 G g ξ‖ ^ 2) (‖ξ‖ ^ 2) := by
    simpa [Real.rpow_two, evalAtOneOrbit_apply] using hs
  exact ⟨hs'.summable, by rw [hs'.tsum_eq, one_mul]⟩

private lemma ovfFrameOp_evalAtOneOrbit (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    ovfFrameOp (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) 2) := by
  have hBess := isGBessel_evalAtOneOrbit 𝕜 G
  apply ContinuousLinearMap.ext
  intro ξ
  have hs := hasSum_gMixedFrameCLM hBess hBess ξ
  rw [← ovfFrameOp_eq_gMixedFrameCLM] at hs
  have hterm : (fun g : G ↦ (evalAtOneOrbit 𝕜 G g).adjoint (evalAtOneOrbit 𝕜 G g ξ)) =
      fun g : G ↦ (ξ g) • l2BasisVec 𝕜 g := by
    funext g
    rw [evalAtOneOrbit_apply, adjoint_evalAtOneOrbit_apply]
  rw [hterm] at hs
  have hs_xi : HasSum (fun g : G ↦ (ξ g) • l2BasisVec 𝕜 g) ξ := by
    classical
    have hsingle := lp.hasSum_single (E := fun _ : G ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top ξ
    have heq : (fun g : G ↦ lp.single 2 g (ξ g)) = fun g : G ↦ (ξ g) • l2BasisVec 𝕜 g := by
      funext g
      rw [l2BasisVec_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
    rwa [← heq]
  exact hs.unique hs_xi

private lemma ovfIdempotent_evalAtOneOrbit (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    ovfIdempotent (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G) =
      ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) 𝕜) := by
  have hBess := isGBessel_evalAtOneOrbit 𝕜 G
  have hP : ovfIdempotent (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G) =
      (ovfAnalysis (evalAtOneOrbit 𝕜 G)).comp (ovfAnalysis (evalAtOneOrbit 𝕜 G)).adjoint := by
    have hinv_id : Ring.inverse (ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) 2)) =
        ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) 2) := by
      rw [← ContinuousLinearMap.one_def]
      exact Ring.inverse_one (lp (fun _ : G ↦ 𝕜) 2 →L[𝕜] lp (fun _ : G ↦ 𝕜) 2)
    rw [ovfIdempotent_def, ovfFrameOp_evalAtOneOrbit, hinv_id, ContinuousLinearMap.id_comp]
  refine ext_hilbertTensor_ovfEmbed fun r s ↦ ?_
  apply ContinuousLinearMap.ext
  intro c
  classical
  have hLHS : ((ovfEmbed 𝕜 r).adjoint.comp
      ((ovfIdempotent (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G)).comp (ovfEmbed 𝕜 s))) c =
      evalAtOneOrbit 𝕜 G r ((evalAtOneOrbit 𝕜 G s).adjoint c) := by
    have hstep0 : (ovfIdempotent (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G)) (ovfEmbed 𝕜 s c) =
        ovfAnalysis (evalAtOneOrbit 𝕜 G)
          ((ovfAnalysis (evalAtOneOrbit 𝕜 G)).adjoint (ovfEmbed 𝕜 s c)) :=
      DFunLike.congr_fun hP (ovfEmbed 𝕜 s c)
    have hstep1 := congrArg (ovfAnalysis (evalAtOneOrbit 𝕜 G))
      (adjoint_ovfAnalysis_ovfEmbed hBess s c)
    have hstep2 := adjoint_ovfEmbed_ovfAnalysis_apply hBess r ((evalAtOneOrbit 𝕜 G s).adjoint c)
    exact (congrArg (ovfEmbed 𝕜 r).adjoint (hstep0.trans hstep1)).trans hstep2
  have hRHS : ((ovfEmbed 𝕜 r).adjoint.comp
      ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : G ↦ 𝕜) 2) 𝕜)).comp
        (ovfEmbed 𝕜 s))) c =
      (if r = s then ContinuousLinearMap.id 𝕜 𝕜 else 0) c := by
    rw [ContinuousLinearMap.id_comp]
    exact DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed (H₀ := 𝕜) 𝕜 r s) c
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  rw [adjoint_evalAtOneOrbit_apply, evalAtOneOrbit_apply, lp.coeFn_smul, Pi.smul_apply,
    l2BasisVec_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- For every discrete group `G`, `(evalAtOneCLM 𝕜 G, evalAtOneCLM 𝕜 G)` is a Parseval operator
frame generator for `l2LeftRegularRep 𝕜 G`, and its orbit is an orthonormal factorable weak OVF. -/
theorem isParsevalGroupOVFGenerator_evalAtOneCLM (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    IsParsevalGroupOVFGenerator (l2LeftRegularRep 𝕜 G) (evalAtOneCLM 𝕜 G) (evalAtOneCLM 𝕜 G) ∧
      IsOrthonormalFactorableWeakOVF
        (groupOrbitFamily (l2LeftRegularRep 𝕜 G) (evalAtOneCLM 𝕜 G))
        (groupOrbitFamily (l2LeftRegularRep 𝕜 G) (evalAtOneCLM 𝕜 G)) := by
  have horb_eq : groupOrbitFamily (l2LeftRegularRep 𝕜 G) (evalAtOneCLM 𝕜 G) = evalAtOneOrbit 𝕜 G :=
    by rfl
  have hParseval : IsParsevalFactorableWeakOVF (evalAtOneOrbit 𝕜 G) (evalAtOneOrbit 𝕜 G) :=
    isParsevalFactorableWeakOVF_iff.mpr
      ⟨isGBessel_evalAtOneOrbit 𝕜 G, isGBessel_evalAtOneOrbit 𝕜 G, ovfFrameOp_evalAtOneOrbit 𝕜 G⟩
  rw [isParsevalGroupOVFGenerator_iff, horb_eq]
  exact ⟨hParseval, isOrthonormalFactorableWeakOVF_iff.mpr
    ⟨hParseval, isRieszFactorableWeakOVF_iff.mpr
      ⟨hParseval.isFactorableWeakOVF, ovfIdempotent_evalAtOneOrbit 𝕜 G⟩⟩⟩

/-- Concrete non-abelian intended-domain witness on $G = S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$:
`(evalAtOneCLM ℂ (Equiv.Perm (Fin 3)), evalAtOneCLM ℂ (Equiv.Perm (Fin 3)))` is a Parseval (and
orthonormal) operator frame generator for `l2LeftRegularRep ℂ (Equiv.Perm (Fin 3))` whose canonical
idempotent belongs to $\mathscr{R}(S_3) \mathbin{\overline{\otimes}} \mathcal{B}(\mathbb{C})$ while
$\mathscr{L}(S_3) \ne \mathscr{R}(S_3)$. -/
theorem nonAbelianWitness_perm_fin_three_groupOVFGenerator :
    let G := Equiv.Perm (Fin 3)
    let π := l2LeftRegularRep ℂ G
    let A := evalAtOneCLM ℂ G
    IsParsevalGroupOVFGenerator π A A ∧
      IsOrthonormalFactorableWeakOVF (groupOrbitFamily π A) (groupOrbitFamily π A) ∧
      ovfIdempotent (groupOrbitFamily π A) (groupOrbitFamily π A) ∈
        VonNeumannAlgebra.spatialTensorTopVNA
          (VonNeumannAlgebra.rightGroupVonNeumannAlgebra G) ℂ ∧
      VonNeumannAlgebra.groupVonNeumannAlgebra G ≠
        VonNeumannAlgebra.rightGroupVonNeumannAlgebra G := by
  obtain ⟨hp, ho⟩ := isParsevalGroupOVFGenerator_evalAtOneCLM ℂ (Equiv.Perm (Fin 3))
  exact ⟨hp, ho,
    hp.isGroupOVFGenerator.ovfIdempotent_mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra,
    VonNeumannAlgebra.groupVonNeumannAlgebra_ne_rightGroupVonNeumannAlgebra_perm_fin_three⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2011_05875
