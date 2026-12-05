module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11054.CenterDimOneInvariants
public import Papers.arxiv_2012_11054.CenterDimOneTable2

/-!
# Classification of $5$-Dimensional Metric Lie Algebras with Central Strict CKY Vector

Formalizes Theorem 3.2, its $2$-form codifferential-in-dual-center
formulation, its converse, the Table 1 corollary of Theorem 6.2,
the Table 1 / Table 2 (`[AFV]`) correspondence across all eight $5$-dimensional metric Lie algebra
families with $\dim \mathfrak{z} = 1$, and explicit non-uniqueness counterexamples for the raw
printed parameter ranges of Table 1 Rows 7 and 8 in `arXiv:2012.11054v1` (Sections 3 and 6).

## Main declarations

* `Papers.arxiv_2012_11054.centerDimOne_classification_5d`: classification of $5$-dimensional
  metric Lie algebras admitting a strict CKY tensor with central associated vector into
  sharp-parameter `Table1Row1` through `Table1Row8`, with center dimension $1$, mutual exclusivity
  across the other seven families, intra-row parameter uniqueness, and uniqueness of the strict CKY
  tensor and $2$-form up to nonzero scaling.
* `Papers.arxiv_2012_11054.centerDimOne_classification_5d_twoForm`: $2$-form formulation under
  the hypothesis that `d*ω ≠ 0` vanishes on `𝔷⊥`.
* `Papers.arxiv_2012_11054.centerDimOne_classification_5d_converse`: converse showing every
  member of `Table1Row1`–`Table1Row8` has `dim = 5`, `dim 𝔷 = 1`, and a strict CKY tensor with
  central associated vector.
* `Papers.arxiv_2012_11054.table1_ckySpace`: CKY, KY, and `*`-KY $2$-form spaces across all
  eight sharp-parameter Table 1 families.
* `Papers.arxiv_2012_11054.table1_table2_correspondence`: isometric Lie equivalences between
  the `[AFV]` models `g3Lie`–`h5Lie` (Table 2) and `Table1Row1`–`Table1Row8` (Table 1).
* `Papers.arxiv_2012_11054.counterexample_table1Row7_neg_c_nonunique`: explicit non-uniqueness
  witness at `δ = 1, t = 1, c = 1 ≠ -1` under the printed condition `c ≠ 0` in Table 1 Row 7.
* `Papers.arxiv_2012_11054.counterexample_table1Row8_swap_nonunique`: explicit non-uniqueness
  witness at `(a₁, a₂) = (2, 1) ≠ (1, 2)` under the printed condition `a₁, a₂ > 0` in Table 1
  Row 8.

## Source correspondence

In `main.tex` (`arXiv:2012.11054v1`):
* Section 3, Theorem 3.2, Table 1, and Table 2: `centerDimOne_classification_5d`,
  `centerDimOne_classification_5d_twoForm`, `centerDimOne_classification_5d_converse`,
  `table1_table2_correspondence`.
* Section 6, Theorem 6.2: `table1_ckySpace`.

## Formalization Notes

* Table 1, Row 7 (line 591) prints `c ≠ 0` while Row 7 with `-c` is
  isometrically Lie isomorphic to Row 7 with `c` (`table1Row7_isIsometricLieIsomorphic_neg_c`,
  `counterexample_table1Row7_neg_c_nonunique`), so parameter uniqueness holds on `c > 0`
  (`centerDimOne_classification_5d`).
* Table 1, Row 8 (line 604) prints `a₁, a₂ > 0` while swapping `(a₁, a₂)` gives
  an isometric Lie isomorphism (`table1Row8_isIsometricLieIsomorphic_swap`,
  `counterexample_table1Row8_swap_nonunique`), so parameter uniqueness holds on `a₁ ≥ a₂ > 0`
  (`centerDimOne_classification_5d`).
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Transport Bridges from `FourDimAdaptedBasis` to `Table1Row1`–`Table1Row8` -/

section ClassificationBridges

private lemma strictCKY_twoForm_to_end {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {ω : L [⋀^Fin 2]→L[ℝ] ℝ}
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0) :
    IsCKYWith (endOfTwoForm ω) (ckyVector (endOfTwoForm ω)) ∧
      ckyVector (endOfTwoForm ω) ≠ 0 ∧ ckyVector (endOfTwoForm ω) ∈ LieAlgebra.center ℝ L := by
  have hT := isSkewSymmetric_endOfTwoForm ω
  have hckyT : IsCKY (endOfTwoForm ω) := by
    rw [isCKY_iff_mem_ckyFormSubmodule (by omega) _ hT, twoFormOfEnd_endOfTwoForm]
    exact hcky
  refine ⟨(isCKYWith_iff_eq_ckyVector (by omega)).mpr ⟨hckyT, rfl⟩, ?_, ?_⟩
  · intro h0
    apply hne
    ext v
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv]
    change codiffSucc 1 ω ![v 0] = 0
    have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT (v 0)
    rw [twoFormOfEnd_endOfTwoForm] at heq
    rw [← heq]
    have h1 : ⟪ckyVector (endOfTwoForm ω), v 0⟫ = 0 := by
      rw [h0, inner_zero_left]
    rw [ckyVector_def, real_inner_smul_left] at h1
    have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
      have hcast : (Module.finrank ℝ L : ℝ) = 5 := by exact_mod_cast h5
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (inv_ne_zero hdim_ne))
  · rw [← LieSubmodule.mem_toSubmodule,
      ← Submodule.orthogonal_orthogonal (K := (LieAlgebra.center ℝ L).toSubmodule),
      Submodule.mem_orthogonal]
    intro x hx
    have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT x
    rw [twoFormOfEnd_endOfTwoForm, hdual x hx] at heq
    rw [ckyVector_def, real_inner_smul_right, real_inner_comm (codiffVector (endOfTwoForm ω)) x,
      heq, mul_zero]

private lemma adaptedBasis_equiv_metricFinLie4 {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (h4 : Module.finrank ℝ H = 4) {S : H →ₗ[ℝ] H} {t₁ t₂ a₁ a₂ : ℝ}
    (b : FourDimAdaptedBasis H S t₁ t₂ a₁ a₂)
    {d : FinLieData 4} {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (h01 : ⁅b.basis 0, b.basis 1⁆ =
      ∑ m : Fin 4, d.br (Pi.single 0 1) (Pi.single 1 1) m • b.basis m)
    (h02 : ⁅b.basis 0, b.basis 2⁆ =
      ∑ m : Fin 4, d.br (Pi.single 0 1) (Pi.single 2 1) m • b.basis m)
    (h03 : ⁅b.basis 0, b.basis 3⁆ =
      ∑ m : Fin 4, d.br (Pi.single 0 1) (Pi.single 3 1) m • b.basis m)
    (h12 : ⁅b.basis 1, b.basis 2⁆ =
      ∑ m : Fin 4, d.br (Pi.single 1 1) (Pi.single 2 1) m • b.basis m)
    (h13 : ⁅b.basis 1, b.basis 3⁆ =
      ∑ m : Fin 4, d.br (Pi.single 1 1) (Pi.single 3 1) m • b.basis m)
    (h23 : ⁅b.basis 2, b.basis 3⁆ =
      ∑ m : Fin 4, d.br (Pi.single 2 1) (Pi.single 3 1) m • b.basis m) :
    ∃ e : H ≃ₗᵢ[ℝ] MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG,
      IsIsometricLieEquiv e ∧ ∀ x : H, e (S x) = MetricFinLie.adaptedEnd a₁ a₂ (e x) := by
  let M := MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG
  let b₂ := MetricFinLie.basis (d := d) (G := Matrix.diagonal ![t₁, t₁, t₂, t₂]) (hG := hG)
  let f : M →ₗ[ℝ] H := b₂.constr ℝ b.basis
  have hinner_b : ∀ i j : Fin 4, ⟪b.basis i, b.basis j⟫ = Matrix.diagonal ![t₁, t₁, t₂, t₂] i j :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp
        · simp
        · simp
        · simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact b.pairwise_inner_zero i j hij
  have hf_inner : ∀ u v : M, ⟪f u, f v⟫ = ⟪u, v⟫ := fun u v ↦ by
    have hu := (b₂.sum_repr u).symm
    have hv := (b₂.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, f, Module.Basis.constr_basis, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hinner_b]
    conv_rhs => rw [hu, hv]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MetricFinLie.inner_basis (d := d) (G := Matrix.diagonal ![t₁, t₁, t₂, t₂]) (hG := hG)]
  have hf_norm : ∀ u : M, ‖f u‖ = ‖u‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hf_inner u u]
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun u hu ↦
    norm_eq_zero.mp (by rw [← hf_norm u, hu, norm_zero])
  have hf_surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    Submodule.eq_top_of_finrank_eq <| by
      rw [← (LinearEquiv.ofInjective f hf_inj).finrank_eq, GramLieAlgebra.finrank, h4]
  let eInv : M ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.mk (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    hf_norm
  have heInv_b : ∀ i : Fin 4, eInv (b₂ i) = b.basis i := fun i ↦ b₂.constr_basis ℝ b.basis i
  have hlt : ∀ i j : Fin 4, i < j → eInv ⁅b₂ i, b₂ j⁆ = ⁅eInv (b₂ i), eInv (b₂ j)⁆ :=
    fun i j hij ↦ by
      have hr : eInv ⁅b₂ i, b₂ j⁆ =
          ∑ m : Fin 4, d.br (Pi.single i 1) (Pi.single j 1) m • b.basis m := by
        conv_lhs => rw [← b₂.sum_repr ⁅b₂ i, b₂ j⁆]
        simp only [map_sum, map_smul, b₂, MetricFinLie.basis_repr_apply, MetricFinLie.bracket_toFun,
          MetricFinLie.toFun_basis, heInv_b]
      rw [hr, heInv_b, heInv_b]
      fin_cases i
      · fin_cases j
        · exact absurd hij (by decide)
        · exact h01.symm
        · exact h02.symm
        · exact h03.symm
      · fin_cases j
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact h12.symm
        · exact h13.symm
      · fin_cases j
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact h23.symm
      · fin_cases j
        all_goals
          exact absurd hij (by decide)
  have hall_lie : ∀ i j : Fin 4, eInv ⁅b₂ i, b₂ j⁆ = ⁅eInv (b₂ i), eInv (b₂ j)⁆ := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij
    · simp only [lie_self, map_zero]
    · rw [← lie_skew (b₂ i) (b₂ j), map_neg, hlt j i hji, lie_skew]
  have heInv_lie : IsIsometricLieEquiv eInv := fun u v ↦ by
    have hl₁ : ∀ (x : M) (g : Fin 4 → M), ⁅x, ∑ i, g i⁆ = ∑ i, ⁅x, g i⁆ := fun x g ↦
      map_sum (LieAlgebra.ad ℝ M x) g Finset.univ
    have hr₁ : ∀ (g : Fin 4 → M) (y : M), ⁅∑ i, g i, y⁆ = ∑ i, ⁅g i, y⁆ := fun g y ↦ by
      rw [← lie_skew, hl₁, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [lie_skew]
    have hl₂ : ∀ (x : H) (g : Fin 4 → H), ⁅x, ∑ i, g i⁆ = ∑ i, ⁅x, g i⁆ := fun x g ↦
      map_sum (LieAlgebra.ad ℝ H x) g Finset.univ
    have hr₂ : ∀ (g : Fin 4 → H) (y : H), ⁅∑ i, g i, y⁆ = ∑ i, ⁅g i, y⁆ := fun g y ↦ by
      rw [← lie_skew, hl₂, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [lie_skew]
    conv_lhs => rw [← b₂.sum_repr u, ← b₂.sum_repr v]
    conv_rhs => rw [← b₂.sum_repr u, ← b₂.sum_repr v]
    simp only [hr₁, hl₁, hr₂, hl₂, smul_lie, lie_smul, map_sum, map_smul, hall_lie]
  have hS_conj_inv : ∀ u : M, S (eInv u) = eInv (MetricFinLie.adaptedEnd a₁ a₂ u) := by
    have had : ∀ j : Fin 4, MetricFinLie.adaptedEnd (d := d)
        (G := Matrix.diagonal ![t₁, t₁, t₂, t₂]) (hG := hG) a₁ a₂ (b₂ j) =
        ![a₁ • b₂ 1, -a₁ • b₂ 0, a₂ • b₂ 3, -a₂ • b₂ 2] j := fun j ↦ by
      apply MetricFinLie.ext_coords
      intro k
      fin_cases j
      all_goals
        fin_cases k
        all_goals
          simp [b₂]
    have hbS : ∀ i : Fin 4, S (b.basis i) = eInv (MetricFinLie.adaptedEnd a₁ a₂ (b₂ i)) :=
      fun i ↦ by
        fin_cases i
        · change S (b.basis 0) = eInv (MetricFinLie.adaptedEnd a₁ a₂ (b₂ 0))
          rw [had 0]
          simp [b.map_zero, heInv_b]
        · change S (b.basis 1) = eInv (MetricFinLie.adaptedEnd a₁ a₂ (b₂ 1))
          rw [had 1]
          simp [b.map_one, heInv_b]
        · change S (b.basis 2) = eInv (MetricFinLie.adaptedEnd a₁ a₂ (b₂ 2))
          rw [had 2]
          simp [b.map_two, heInv_b]
        · change S (b.basis 3) = eInv (MetricFinLie.adaptedEnd a₁ a₂ (b₂ 3))
          rw [had 3]
          simp [b.map_three, heInv_b]
    intro u
    conv_lhs => rw [← b₂.sum_repr u]
    conv_rhs => rw [← b₂.sum_repr u]
    simp only [map_sum, map_smul, heInv_b, hbS]
  refine ⟨eInv.symm, heInv_lie.symm, fun x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := eInv.surjective x
  apply eInv.injective
  rw [eInv.apply_symm_apply, eInv.symm_apply_apply]
  exact hS_conj_inv u

private lemma strictCKY_pullback_from_centralExt_model {L H : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ} {hr : 0 < r}
    (h5 : Module.finrank ℝ L = 5)
    (φ : L ≃ₗᵢ[ℝ] CentralExtLieAlgebra H μ hμ r hr) (hφ : IsIsometricLieEquiv φ)
    {TM : CentralExtLieAlgebra H μ hμ r hr →ₗ[ℝ] CentralExtLieAlgebra H μ hμ r hr}
    (hTM : IsCKYWith TM CentralExtLieAlgebra.xi)
    {T' : L →ₗ[ℝ] L} {ξ' : L} (hξ' : ξ' ≠ 0) (hT' : IsCKYWith T' ξ') :
    ∃ k : ℝ, k ≠ 0 ∧ T' = k • φ.symm.toLinearEquiv.conj TM ∧
      twoFormOfEnd T' hT'.1 = k • pullbackFormEquiv φ 2 (twoFormOfEnd TM hTM.1) := by
  let T_mod : L →ₗ[ℝ] L := φ.symm.toLinearEquiv.conj TM
  let ξ_mod : L := φ.symm CentralExtLieAlgebra.xi
  have hT_mod : IsCKYWith T_mod ξ_mod := hφ.symm.isCKYWith_conj hTM
  have hξ_mod : ξ_mod ≠ 0 := fun h0 ↦ by
    have hxi0 : (CentralExtLieAlgebra.xi : CentralExtLieAlgebra H μ hμ r hr) = 0 :=
      φ.symm.injective (h0.trans (map_zero φ.symm).symm)
    exact CentralExtLieAlgebra.xi_ne_zero hxi0
  have hz_mod : ξ_mod ∈ LieAlgebra.center ℝ L := by
    apply (hφ.mem_center_iff ξ_mod).mp
    rw [φ.apply_symm_apply]
    exact CentralExtLieAlgebra.xi_mem_center
  obtain ⟨k, hkT, hkξ⟩ :=
    isCKYWith_eq_smul_of_mem_center_dim_five h5 hT_mod hξ_mod hz_mod hT'
  have hk0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hkξ
    exact hξ' hkξ
  refine ⟨k, hk0, hkT, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by
    ext m
    fin_cases m
    · rfl
    · rfl
  rw [hv, twoFormOfEnd_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    pullbackFormEquiv_apply, hkT, LinearMap.smul_apply, real_inner_smul_left,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hconj : ⟪T_mod (v 0), v 1⟫ = twoFormOfEnd TM hTM.1 (φ ∘ ![v 0, v 1]) := by
    change ⟪φ.symm (TM (φ (v 0))), v 1⟫ = _
    rw [← φ.inner_map_map, φ.apply_symm_apply, twoFormOfEnd_apply]
    rfl
  rw [hconj]

private lemma centralExt_norm_eq_one_equiv {H : Type*}
    [TauCeti.NormedLieRing H] [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (μ : H [⋀^Fin 2]→L[ℝ] ℝ) (hμ : IsClosedForm μ) (r : ℝ) (hr : 0 < r) (hr1 : r = 1) :
    ∃ ψ : CentralExtLieAlgebra H μ hμ r hr ≃ₗᵢ[ℝ] CentralExtLieAlgebra H μ hμ 1 zero_lt_one,
      IsIsometricLieEquiv ψ := by
  subst hr1
  exact ⟨LinearIsometryEquiv.refl ℝ _, IsIsometricLieEquiv.refl⟩

private lemma centralExt_iso_unit {L H₂ : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [TauCeti.NormedLieRing H₂] [LieAlgebra.InnerProductLieAlgebra ℝ H₂] [FiniteDimensional ℝ H₂]
    {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ_norm : ‖ξ‖ = 1)
    (hz : ξ ∈ LieAlgebra.center ℝ L)
    {S₂ : H₂ →ₗ[ℝ] H₂} (hS₂ : IsSkewSymmetric S₂) (hbij₂ : Function.Bijective S₂)
    (hμ₂ : IsClosedForm (centralExtTwoForm S₂ hS₂ hbij₂))
    (heq : AreEquivalentEnds (orthoEnd hT (fun h0 ↦ by simp [h0] at hξ_norm) hz) S₂ ∨
      AreEquivalentEnds (orthoEnd hT (fun h0 ↦ by simp [h0] at hξ_norm) hz) (-S₂)) :
    ∃ φ : L ≃ₗᵢ[ℝ] CentralExtLieAlgebra H₂ (centralExtTwoForm S₂ hS₂ hbij₂) hμ₂ 1 zero_lt_one,
      IsIsometricLieEquiv φ := by
  have hξ : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ_norm
  let φ₁ := centralExtEquivOfCenter hT hξ hz
  have hφ₁ := centralExtEquivOfCenter_isIsometricLieEquiv hT hξ hz
  let H₁ := OrthoLieAlgebra L ξ hξ hz
  let S₁ := orthoEnd hT hξ hz
  have hS₁ := orthoEnd_isSkewSymmetric hT hξ hz
  have hbij₁ := orthoEnd_bijective hT hξ hz
  have hμ₁ := orthoEnd_twoForm_isClosed hT hξ hz
  obtain ⟨φ₂, hφ₂⟩ :=
    (centralExt_isIsometricLieIsomorphic_iff_areEquivalentEnds hS₁ hbij₁ hμ₁ hS₂ hbij₂ hμ₂
      zero_lt_one).mpr heq
  obtain ⟨ψ, hψ⟩ :=
    centralExt_norm_eq_one_equiv (centralExtTwoForm S₁ hS₁ hbij₁) hμ₁ ‖ξ‖
      (norm_pos_iff.mpr hξ) hξ_norm
  exact ⟨(φ₁.trans ψ).trans φ₂, (hφ₁.trans hψ).trans hφ₂⟩

private lemma exists_table1Row_iso {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5)
    {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) :
    (∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (φ : L ≃ₗᵢ[ℝ] Table1Row1 t a₁ a₂ ht ha₁ ha₂), IsIsometricLieEquiv φ) ∨
    (∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (φ : L ≃ₗᵢ[ℝ] Table1Row2 t a₁ a₂ ht ha₁ ha₂), IsIsometricLieEquiv φ) ∨
    (∃ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (φ : L ≃ₗᵢ[ℝ] Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne'), IsIsometricLieEquiv φ) ∨
    (∃ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (htie : s = 1 → a₂ ≤ a₁) (φ : L ≃ₗᵢ[ℝ] Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie),
        IsIsometricLieEquiv φ) ∨
    (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row5 t c ht hc),
      IsIsometricLieEquiv φ) ∨
    (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row6 t c ht hc),
      IsIsometricLieEquiv φ) ∨
    (∃ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c)
      (φ : L ≃ₗᵢ[ℝ] Table1Row7 delta t c hdelta ht hc.ne'), IsIsometricLieEquiv φ) ∨
    (∃ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₂ ≤ a₁ ∧
      ∃ (φ : L ≃ₗᵢ[ℝ] Table1Row8 a₁ a₂ ha₁ ha₂), IsIsometricLieEquiv φ) := by
  have hn_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let T₀ : L →ₗ[ℝ] L := ‖ξ‖⁻¹ • T
  let ξ₀ : L := ‖ξ‖⁻¹ • ξ
  have hT₀ : IsCKYWith T₀ ξ₀ := hT.smul ‖ξ‖⁻¹
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn_ne]
  have hz₀ : ξ₀ ∈ LieAlgebra.center ℝ L := (LieAlgebra.center ℝ L).smul_mem ‖ξ‖⁻¹ hz
  have hξ₀ : ξ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hξ₀_norm
  let H := OrthoLieAlgebra L ξ₀ hξ₀ hz₀
  let S := orthoEnd hT₀ hξ₀ hz₀
  have h4 : Module.finrank ℝ H = 4 := by
    have hsucc := OrthoLieAlgebra.finrank_succ (hξ := hξ₀) (hz := hz₀)
    linarith
  have hS_par := IsKY.isParallelEnd_of_finrank_eq_four h4 (orthoEnd_isKY hT₀ hξ₀ hz₀)
  have hcl := exists_fourDimParallelBasis h4 (orthoEnd_isSkewSymmetric hT₀ hξ₀ hz₀)
    (orthoEnd_bijective hT₀ hξ₀ hz₀) hS_par
  rcases hcl with ⟨t, a₁, a₂, ht, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, a₁, a₂, ht, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, c, ht, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨t, c, ht, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨delta, t, c, hdelta, ht, hc, b, h01, h02, h03, h12, h13, h23⟩ |
    ⟨a₁, a₂, ha₂, hle, b, h01, h02, h03, h12, h13, h23⟩
  · -- Case 1: re2Lie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := re2Data) (hG := diag4_posDef ht ht ht ht)
      (by simp [re2Data_br, Fin.sum_univ_four, h01])
      (by simp [re2Data_br, Fin.sum_univ_four, h02])
      (by simp [re2Data_br, Fin.sum_univ_four, h03])
      (by simp [re2Data_br, Fin.sum_univ_four, h12])
      (by simp [re2Data_br, Fin.sum_univ_four, h13])
      (by simp [re2Data_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (re2End t ht a₁ a₂) := ⟨e, he, fun x ↦ by
      rw [re2End_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (re2End_props ht ha₁ ha₂).1 (re2End_props ht ha₁ ha₂).2.1
      (re2End_centralExtTwoForm_isClosed ht ha₁ ha₂) (Or.inl heqv)
    exact Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ⟩
  · -- Case 2: r2AffLie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := r2AffData) (hG := diag4_posDef ht ht ht ht)
      (by simp [r2AffData_br, Fin.sum_univ_four, h01])
      (by simp [r2AffData_br, Fin.sum_univ_four, h02])
      (by simp [r2AffData_br, Fin.sum_univ_four, h03])
      (by simp [r2AffData_br, Fin.sum_univ_four, h12])
      (by simp [r2AffData_br, Fin.sum_univ_four, h13])
      (by simp [r2AffData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (r2AffEnd t ht a₁ a₂) := ⟨e, he, fun x ↦ by
      rw [r2AffEnd_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (r2AffEnd_props ht ha₁ ha₂).1 (r2AffEnd_props ht ha₁ ha₂).2.1
      (r2AffEnd_centralExtTwoForm_isClosed ht ha₁ ha₂) (Or.inl heqv)
    exact Or.inr <| Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ⟩
  · -- Case 3: r4LamLie (split `a₂ < 0` vs `0 < a₂`)
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := r4LamData lam) (hG := diag4_posDef ht ht ht ht)
      (by simp [r4LamData_br, Fin.sum_univ_four, h01])
      (by simp [r4LamData_br, Fin.sum_univ_four, h02])
      (by simp [r4LamData_br, Fin.sum_univ_four, h03])
      (by simp [r4LamData_br, Fin.sum_univ_four, h12])
      (by simp [r4LamData_br, Fin.sum_univ_four, h13])
      (by simp [r4LamData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (r4LamEnd lam t ht a₁ a₂) := ⟨e, he, fun x ↦ by
      rw [r4LamEnd_apply]
      exact hconj x⟩
    rcases lt_or_gt_of_ne ha₂ with ha₂_neg | ha₂_pos
    · have ha₂'_pos : 0 < -a₂ := neg_pos.mpr ha₂_neg
      obtain ⟨φ₀, hφ₀⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
        (r4LamEnd_props hlam ht ha₁ ha₂).1 (r4LamEnd_props hlam ht ha₁ ha₂).2.1
        (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂) (Or.inl heqv)
      obtain ⟨ψ, hψ⟩ := table1Row3_isIsometricLieIsomorphic_neg_a2 hlam ht ha₁ ha₂
      exact Or.inr <| Or.inr <| Or.inl
        ⟨lam, t, a₁, -a₂, hlam, ht, ha₁, ha₂'_pos, φ₀.trans ψ, hφ₀.trans hψ⟩
    · obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
        (r4LamEnd_props hlam ht ha₁ ha₂_pos.ne').1
        (r4LamEnd_props hlam ht ha₁ ha₂_pos.ne').2.1
        (r4LamEnd_centralExtTwoForm_isClosed hlam ht ha₁ ha₂_pos.ne') (Or.inl heqv)
      exact Or.inr <| Or.inr <| Or.inl ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂_pos, φ, hφ⟩
  · -- Case 4: affAffLie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := affAffData) (hG := diag4_posDef ht ht (mul_pos ht hs) (mul_pos ht hs))
      (by simp [affAffData_br, Fin.sum_univ_four, h01])
      (by simp [affAffData_br, Fin.sum_univ_four, h02])
      (by simp [affAffData_br, Fin.sum_univ_four, h03])
      (by simp [affAffData_br, Fin.sum_univ_four, h12])
      (by simp [affAffData_br, Fin.sum_univ_four, h13])
      (by simp [affAffData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (affAffEnd t s ht hs a₁ a₂) := ⟨e, he, fun x ↦ by
      rw [affAffEnd_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1
      (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.1
      (affAffEnd_centralExtTwoForm_isClosed ht hs hs1 ha₁ ha₂ htie) (Or.inl heqv)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, φ, hφ⟩
  · -- Case 5: d4HalfLie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := d4HalfData) (hG := diag4_posDef ht ht ht ht)
      (by simp [d4HalfData_br, Fin.sum_univ_four, h01])
      (by simp [d4HalfData_br, Fin.sum_univ_four, h02])
      (by simp [d4HalfData_br, Fin.sum_univ_four, h03])
      (by simp [d4HalfData_br, Fin.sum_univ_four, h12])
      (by simp [d4HalfData_br, Fin.sum_univ_four, h13])
      (by simp [d4HalfData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (d4HalfEnd t ht c) := ⟨e, he, fun x ↦ by
      rw [d4HalfEnd_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (d4HalfEnd_props ht hc).1 (d4HalfEnd_props ht hc).2.1
      (d4HalfEnd_centralExtTwoForm_isClosed ht hc) (Or.inl heqv)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨t, c, ht, hc, φ, hφ⟩
  · -- Case 6: d4TwoLie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := d4TwoData) (hG := diag4_posDef ht ht ht ht)
      (by simp [d4TwoData_br, Fin.sum_univ_four, h01])
      (by simp [d4TwoData_br, Fin.sum_univ_four, h02])
      (by simp [d4TwoData_br, Fin.sum_univ_four, h03])
      (by simp [d4TwoData_br, Fin.sum_univ_four, h12])
      (by simp [d4TwoData_br, Fin.sum_univ_four, h13])
      (by simp [d4TwoData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (d4TwoEnd t ht c) := ⟨e, he, fun x ↦ by
      rw [d4TwoEnd_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (d4TwoEnd_props ht hc).1 (d4TwoEnd_props ht hc).2.1
      (d4TwoEnd_centralExtTwoForm_isClosed ht hc) (Or.inl heqv)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨t, c, ht, hc, φ, hφ⟩
  · -- Case 7: d4PrimeLie (split `c < 0` vs `0 < c`)
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := d4PrimeData delta) (hG := diag4_posDef ht ht ht ht)
      (by simp [d4PrimeData_br, Fin.sum_univ_four, h01])
      (by simp [d4PrimeData_br, Fin.sum_univ_four, sub_eq_add_neg, h02])
      (by simp [d4PrimeData_br, Fin.sum_univ_four, h03])
      (by simp [d4PrimeData_br, Fin.sum_univ_four, h12])
      (by simp [d4PrimeData_br, Fin.sum_univ_four, h13])
      (by simp [d4PrimeData_br, Fin.sum_univ_four, h23])
    have heqv : AreEquivalentEnds S (d4PrimeEnd delta t hdelta ht c) := ⟨e, he, fun x ↦ by
      rw [d4PrimeEnd_apply]
      exact hconj x⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hc'_pos : 0 < -c := neg_pos.mpr hc_neg
      obtain ⟨φ₀, hφ₀⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
        (d4PrimeEnd_props hdelta ht hc).1 (d4PrimeEnd_props hdelta ht hc).2.1
        (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc) (Or.inl heqv)
      obtain ⟨ψ, hψ⟩ := table1Row7_isIsometricLieIsomorphic_neg_c hdelta ht hc
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨delta, t, -c, hdelta, ht, hc'_pos, φ₀.trans ψ, hφ₀.trans hψ⟩
    · obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
        (d4PrimeEnd_props hdelta ht hc_pos.ne').1 (d4PrimeEnd_props hdelta ht hc_pos.ne').2.1
        (d4PrimeEnd_centralExtTwoForm_isClosed hdelta ht hc_pos.ne') (Or.inl heqv)
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨delta, t, c, hdelta, ht, hc_pos, φ, hφ⟩
  · -- Case 8: abelian4Lie
    obtain ⟨e, he, hconj⟩ := adaptedBasis_equiv_metricFinLie4 h4 b
      (d := abelian4Data) (hG := diag4_posDef zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
      (by simp [abelian4Data_br, Fin.sum_univ_four, h01])
      (by simp [abelian4Data_br, Fin.sum_univ_four, h02])
      (by simp [abelian4Data_br, Fin.sum_univ_four, h03])
      (by simp [abelian4Data_br, Fin.sum_univ_four, h12])
      (by simp [abelian4Data_br, Fin.sum_univ_four, h13])
      (by simp [abelian4Data_br, Fin.sum_univ_four, h23])
    have ha₁ : 0 < a₁ := lt_of_lt_of_le ha₂ hle
    have heqv : AreEquivalentEnds S (abelian4End a₁ a₂) := ⟨e, he, fun x ↦ by
      rw [abelian4End_apply]
      exact hconj x⟩
    obtain ⟨φ, hφ⟩ := centralExt_iso_unit hT₀ hξ₀_norm hz₀
      (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1
      (abelian4End_centralExtTwoForm_isClosed ha₁ ha₂) (Or.inl heqv)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨a₁, a₂, ha₁, ha₂, hle, φ, hφ⟩

end ClassificationBridges

/-! ### 2. Main Classification, Converse, Table 1 CKY Spaces, and Table 2 Correspondence -/

section MainTheorems

/-- Classification of `5`-dimensional real metric Lie algebras admitting a strict CKY tensor
`(T, ξ)` with central associated vector `ξ ∈ center ℝ L`: the center is `1`-dimensional, every CKY
tensor on `L` is a scalar multiple of `T`, and `L` is isometrically Lie isomorphic to a unique
member of exactly one of the eight sharp-parameter families `Table1Row1` through `Table1Row8`, with
every strict CKY tensor and `2`-form obtained by nonzero scalar pullback from the canonical Table 1
endomorphism. -/
theorem centerDimOne_classification_5d {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {T : L →ₗ[ℝ] L} {ξ : L}
    (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0) (hz : ξ ∈ LieAlgebra.center ℝ L) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
    (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, IsCKYWith T' ξ' → ∃ c : ℝ, T' = c • T ∧ ξ' = c • ξ) ∧
    ((∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row1 t a₁ a₂ ht ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        (∀ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂) →
            t' = t ∧ a'₁ = a₁ ∧ a'₂ = a₂) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row1End ht ha₁ ha₂) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row1End ht ha₁ ha₂)
                  (table1Row1End_isCKYWith ht ha₁ ha₂).1))) ∨
     (∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row2 t a₁ a₂ ht ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        (∀ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂) →
            t' = t ∧ a'₁ = a₁ ∧ a'₂ = a₂) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row2End ht ha₁ ha₂) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row2End ht ha₁ ha₂)
                  (table1Row2End_isCKYWith ht ha₁ ha₂).1))) ∨
     (∃ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne'),
        IsIsometricLieEquiv φ ∧
        (∀ lam' t' a'₁ a'₂ (hlam' : 0 < lam') (ht' : 0 < t') (ha'₁ : 0 < a'₁)
          (ha'₂ : 0 < a'₂),
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂.ne') →
            lam' = lam ∧ t' = t ∧ a'₁ = a₁ ∧ a'₂ = a₂) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row3End hlam ht ha₁ ha₂.ne') ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row3End hlam ht ha₁ ha₂.ne')
                  (table1Row3End_isCKYWith hlam ht ha₁ ha₂.ne').1))) ∨
     (∃ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (htie : s = 1 → a₂ ≤ a₁)
        (φ : L ≃ₗᵢ[ℝ] Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie),
        IsIsometricLieEquiv φ ∧
        (∀ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie') →
            t' = t ∧ s' = s ∧ a'₁ = a₁ ∧ a'₂ = a₂) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row4End ht hs hs1 ha₁ ha₂ htie) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row4End ht hs hs1 ha₁ ha₂ htie)
                  (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie).1))) ∨
     (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row5 t c ht hc),
        IsIsometricLieEquiv φ ∧
        (∀ t' c' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc') → t' = t ∧ c' = c) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row5End ht hc) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row5End ht hc) (table1Row5End_isCKYWith ht hc).1))) ∨
     (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row6 t c ht hc),
        IsIsometricLieEquiv φ ∧
        (∀ t' c' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc') → t' = t ∧ c' = c) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row6End ht hc) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row6End ht hc) (table1Row6End_isCKYWith ht hc).1))) ∨
     (∃ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c)
        (φ : L ≃ₗᵢ[ℝ] Table1Row7 delta t c hdelta ht hc.ne'),
        IsIsometricLieEquiv φ ∧
        (∀ delta' t' c' (hdelta' : 0 < delta') (ht' : 0 < t') (hc' : 0 < c'),
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc'.ne') →
            delta' = delta ∧ t' = t ∧ c' = c) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ a'₁ a'₂ ha'₁ ha'₂, IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂)) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row7End hdelta ht hc.ne') ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row7End hdelta ht hc.ne')
                  (table1Row7End_isCKYWith hdelta ht hc.ne').1))) ∨
     (∃ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₂ ≤ a₁ ∧
        ∃ (φ : L ≃ₗᵢ[ℝ] Table1Row8 a₁ a₂ ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        (∀ a'₁ a'₂ ha'₁ ha'₂, a'₂ ≤ a'₁ →
          IsIsometricLieIsomorphic L (Table1Row8 a'₁ a'₂ ha'₁ ha'₂) →
            a'₁ = a₁ ∧ a'₂ = a₂) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row1 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' a'₁ a'₂ ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row2 t' a'₁ a'₂ ht' ha'₁ ha'₂)) ∧
        (¬ ∃ lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂,
          IsIsometricLieIsomorphic L (Table1Row3 lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂)) ∧
        (¬ ∃ t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie',
          IsIsometricLieIsomorphic L
            (Table1Row4 t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row5 t' c' ht' hc')) ∧
        (¬ ∃ t' c' ht' hc', IsIsometricLieIsomorphic L (Table1Row6 t' c' ht' hc')) ∧
        (¬ ∃ delta' t' c' hdelta' ht' hc',
          IsIsometricLieIsomorphic L (Table1Row7 delta' t' c' hdelta' ht' hc')) ∧
        (∀ {T' : L →ₗ[ℝ] L} {ξ' : L}, ξ' ≠ 0 → (hT' : IsCKYWith T' ξ') →
          ∃ k : ℝ, k ≠ 0 ∧
            T' = k • φ.symm.toLinearEquiv.conj (table1Row8End ha₁ ha₂) ∧
            twoFormOfEnd T' hT'.1 =
              k • pullbackFormEquiv φ 2
                (twoFormOfEnd (table1Row8End ha₁ ha₂)
                  (table1Row8End_isCKYWith ha₁ ha₂).1)))) := by
  refine ⟨finrank_center_eq_one_of_isCKYWith hT hξ hz,
    fun hT' ↦ isCKYWith_eq_smul_of_mem_center_dim_five h5 hT hξ hz hT', ?_⟩
  rcases exists_table1Row_iso h5 hT hξ hz with
    ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ⟩ |
    ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ⟩ |
    ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, φ, hφ⟩ |
    ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, φ, hφ⟩ |
    ⟨t, c, ht, hc, φ, hφ⟩ |
    ⟨t, c, ht, hc, φ, hφ⟩ |
    ⟨delta, t, c, hdelta, ht, hc, φ, hφ⟩ |
    ⟨a₁, a₂, ha₁, ha₂, hle, φ, hφ⟩
  · -- Branch 1
    have hL : IsIsometricLieIsomorphic L (Table1Row1 t a₁ a₂ ht ha₁ ha₂) := ⟨φ, hφ⟩
    refine Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
        (table1Row1End_isCKYWith ht ha₁ ha₂) hξ' hT'⟩
    · intro t' a'₁ a'₂ ht' ha'₁ ha'₂ h'
      exact (table1Row1_isIsometricLieIsomorphic_iff ht' ha'₁ ha'₂ ht ha₁ ha₂).mp (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row2 ht ha₁ ha₂ ht' ha'₁ ha'₂ (hL.symm.trans h')
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row3 ht ha₁ ha₂ hlam' ht' ha'₁ ha'₂
        (hL.symm.trans h')
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row4 ht ha₁ ha₂ ht' hs' hs1' ha'₁ ha'₂ htie'
        (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row5 ht ha₁ ha₂ ht' hc' (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row6 ht ha₁ ha₂ ht' hc' (hL.symm.trans h')
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row7 ht ha₁ ha₂ hdelta' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row8 ht ha₁ ha₂ ha'₁ ha'₂ (hL.symm.trans h')
  · -- Branch 2
    have hL : IsIsometricLieIsomorphic L (Table1Row2 t a₁ a₂ ht ha₁ ha₂) := ⟨φ, hφ⟩
    refine Or.inr <| Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
        (table1Row2End_isCKYWith ht ha₁ ha₂) hξ' hT'⟩
    · intro t' a'₁ a'₂ ht' ha'₁ ha'₂ h'
      exact (table1Row2_isIsometricLieIsomorphic_iff ht' ha'₁ ha'₂ ht ha₁ ha₂).mp (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row2 ht' ha'₁ ha'₂ ht ha₁ ha₂ (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row3 ht ha₁ ha₂ hlam' ht' ha'₁ ha'₂
        (hL.symm.trans h')
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row4 ht ha₁ ha₂ ht' hs' hs1' ha'₁ ha'₂ htie'
        (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row5 ht ha₁ ha₂ ht' hc' (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row6 ht ha₁ ha₂ ht' hc' (hL.symm.trans h')
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row7 ht ha₁ ha₂ hdelta' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row8 ht ha₁ ha₂ ha'₁ ha'₂ (hL.symm.trans h')
  · -- Branch 3
    have hL : IsIsometricLieIsomorphic L (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne') := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inl
      ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row3End_isCKYWith hlam ht ha₁ ha₂.ne') hξ' hT'⟩
    · intro lam' t' a'₁ a'₂ hlam' ht' ha'₁ ha'₂ h'
      exact (table1Row3_isIsometricLieIsomorphic_iff hlam' ht' ha'₁ ha'₂ hlam ht ha₁ ha₂).mp
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row3 ht' ha'₁ ha'₂ hlam ht ha₁ ha₂.ne'
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row3 ht' ha'₁ ha'₂ hlam ht ha₁ ha₂.ne'
        (h'.symm.trans hL)
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row4 hlam ht ha₁ ha₂.ne' ht' hs' hs1' ha'₁ ha'₂
        htie' (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row5 hlam ht ha₁ ha₂.ne' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row6 hlam ht ha₁ ha₂.ne' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row7 hlam ht ha₁ ha₂.ne' hdelta' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row8 hlam ht ha₁ ha₂.ne' ha'₁ ha'₂
        (hL.symm.trans h')
  · -- Branch 4
    have hL : IsIsometricLieIsomorphic L (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie) := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie) hξ' hT'⟩
    · intro t' s' a'₁ a'₂ ht' hs' hs1' ha'₁ ha'₂ htie' h'
      exact (table1Row4_isIsometricLieIsomorphic_iff ht' hs' hs1' ha'₁ ha'₂ htie' ht hs hs1 ha₁ ha₂
        htie).mp (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row4 ht' ha'₁ ha'₂ ht hs hs1 ha₁ ha₂ htie
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row4 ht' ha'₁ ha'₂ ht hs hs1 ha₁ ha₂ htie
        (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row4 hlam' ht' ha'₁ ha'₂ ht hs hs1 ha₁ ha₂ htie
        (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row5 ht hs hs1 ha₁ ha₂ htie ht' hc'
        (hL.symm.trans h')
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row6 ht hs hs1 ha₁ ha₂ htie ht' hc'
        (hL.symm.trans h')
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row7 ht hs hs1 ha₁ ha₂ htie hdelta' ht' hc'
        (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row8 ht hs hs1 ha₁ ha₂ htie ha'₁ ha'₂
        (hL.symm.trans h')
  · -- Branch 5
    have hL : IsIsometricLieIsomorphic L (Table1Row5 t c ht hc) := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨t, c, ht, hc, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row5End_isCKYWith ht hc) hξ' hT'⟩
    · intro t' c' ht' hc' h'
      exact (table1Row5_isIsometricLieIsomorphic_iff ht' hc' ht hc).mp (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row5 ht' ha'₁ ha'₂ ht hc (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row5 ht' ha'₁ ha'₂ ht hc (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row5 hlam' ht' ha'₁ ha'₂ ht hc
        (h'.symm.trans hL)
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row5 ht' hs' hs1' ha'₁ ha'₂ htie' ht hc
        (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row6 ht hc ht' hc' (hL.symm.trans h')
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row7 ht hc hdelta' ht' hc' (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row8 ht hc ha'₁ ha'₂ (hL.symm.trans h')
  · -- Branch 6
    have hL : IsIsometricLieIsomorphic L (Table1Row6 t c ht hc) := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨t, c, ht, hc, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row6End_isCKYWith ht hc) hξ' hT'⟩
    · intro t' c' ht' hc' h'
      exact (table1Row6_isIsometricLieIsomorphic_iff ht' hc' ht hc).mp (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row6 ht' ha'₁ ha'₂ ht hc (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row6 ht' ha'₁ ha'₂ ht hc (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row6 hlam' ht' ha'₁ ha'₂ ht hc
        (h'.symm.trans hL)
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row6 ht' hs' hs1' ha'₁ ha'₂ htie' ht hc
        (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row6 ht' hc' ht hc (h'.symm.trans hL)
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row6_not_isIsometricLieIsomorphic_row7 ht hc hdelta' ht' hc' (hL.symm.trans h')
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row6_not_isIsometricLieIsomorphic_row8 ht hc ha'₁ ha'₂ (hL.symm.trans h')
  · -- Branch 7
    have hL : IsIsometricLieIsomorphic L (Table1Row7 delta t c hdelta ht hc.ne') := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨delta, t, c, hdelta, ht, hc, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row7End_isCKYWith hdelta ht hc.ne') hξ' hT'⟩
    · intro delta' t' c' hdelta' ht' hc' h'
      exact (table1Row7_isIsometricLieIsomorphic_iff hdelta' ht' hc' hdelta ht hc).mp
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row7 ht' ha'₁ ha'₂ hdelta ht hc.ne'
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row7 ht' ha'₁ ha'₂ hdelta ht hc.ne'
        (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row7 hlam' ht' ha'₁ ha'₂ hdelta ht hc.ne'
        (h'.symm.trans hL)
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row7 ht' hs' hs1' ha'₁ ha'₂ htie' hdelta ht
        hc.ne' (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row7 ht' hc' hdelta ht hc.ne' (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row6_not_isIsometricLieIsomorphic_row7 ht' hc' hdelta ht hc.ne' (h'.symm.trans hL)
    · rintro ⟨a'₁, a'₂, ha'₁, ha'₂, h'⟩
      exact table1Row7_not_isIsometricLieIsomorphic_row8 hdelta ht hc.ne' ha'₁ ha'₂
        (hL.symm.trans h')
  · -- Branch 8
    have hL : IsIsometricLieIsomorphic L (Table1Row8 a₁ a₂ ha₁ ha₂) := ⟨φ, hφ⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨a₁, a₂, ha₁, ha₂, hle, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun hξ' hT' ↦ strictCKY_pullback_from_centralExt_model h5 φ hφ
          (table1Row8End_isCKYWith ha₁ ha₂) hξ' hT'⟩
    · intro a'₁ a'₂ ha'₁ ha'₂ hle' h'
      exact (table1Row8_isIsometricLieIsomorphic_iff ha'₁ ha'₂ hle' ha₁ ha₂ hle).mp
        (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row1_not_isIsometricLieIsomorphic_row8 ht' ha'₁ ha'₂ ha₁ ha₂ (h'.symm.trans hL)
    · rintro ⟨t', a'₁, a'₂, ht', ha'₁, ha'₂, h'⟩
      exact table1Row2_not_isIsometricLieIsomorphic_row8 ht' ha'₁ ha'₂ ha₁ ha₂ (h'.symm.trans hL)
    · rintro ⟨lam', t', a'₁, a'₂, hlam', ht', ha'₁, ha'₂, h'⟩
      exact table1Row3_not_isIsometricLieIsomorphic_row8 hlam' ht' ha'₁ ha'₂ ha₁ ha₂
        (h'.symm.trans hL)
    · rintro ⟨t', s', a'₁, a'₂, ht', hs', hs1', ha'₁, ha'₂, htie', h'⟩
      exact table1Row4_not_isIsometricLieIsomorphic_row8 ht' hs' hs1' ha'₁ ha'₂ htie' ha₁ ha₂
        (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row5_not_isIsometricLieIsomorphic_row8 ht' hc' ha₁ ha₂ (h'.symm.trans hL)
    · rintro ⟨t', c', ht', hc', h'⟩
      exact table1Row6_not_isIsometricLieIsomorphic_row8 ht' hc' ha₁ ha₂ (h'.symm.trans hL)
    · rintro ⟨delta', t', c', hdelta', ht', hc', h'⟩
      exact table1Row7_not_isIsometricLieIsomorphic_row8 hdelta' ht' hc' ha₁ ha₂ (h'.symm.trans hL)

/-- Differential `2`-form formulation of `centerDimOne_classification_5d`: if a `5`-dimensional
real metric Lie algebra `L` admits a strict CKY `2`-form `ω` (`codiffSucc 1 ω ≠ 0`) whose
codifferential vanishes on `(center ℝ L)ᗮ`, then `center ℝ L` is `1`-dimensional and `L` belongs to
a unique member of exactly one of `Table1Row1` through `Table1Row8`. -/
theorem centerDimOne_classification_5d_twoForm {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {ω : L [⋀^Fin 2]→L[ℝ] ℝ}
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
    Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
    (∀ ω' ∈ ckyFormSubmodule L 1, ∃ c : ℝ, ω' = c • ω) ∧
    ((∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row1 t a₁ a₂ ht ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row1End ht ha₁ ha₂) (table1Row1End_isCKYWith ht ha₁ ha₂).1)) ∨
     (∃ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row2 t a₁ a₂ ht ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row2End ht ha₁ ha₂) (table1Row2End_isCKYWith ht ha₁ ha₂).1)) ∨
     (∃ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (φ : L ≃ₗᵢ[ℝ] Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne'),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row3End hlam ht ha₁ ha₂.ne')
              (table1Row3End_isCKYWith hlam ht ha₁ ha₂.ne').1)) ∨
     (∃ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
        (htie : s = 1 → a₂ ≤ a₁)
        (φ : L ≃ₗᵢ[ℝ] Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row4End ht hs hs1 ha₁ ha₂ htie)
              (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie).1)) ∨
     (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row5 t c ht hc),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row5End ht hc) (table1Row5End_isCKYWith ht hc).1)) ∨
     (∃ (t c : ℝ) (ht : 0 < t) (hc : 0 < c) (φ : L ≃ₗᵢ[ℝ] Table1Row6 t c ht hc),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row6End ht hc) (table1Row6End_isCKYWith ht hc).1)) ∨
     (∃ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c)
        (φ : L ≃ₗᵢ[ℝ] Table1Row7 delta t c hdelta ht hc.ne'),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row7End hdelta ht hc.ne')
              (table1Row7End_isCKYWith hdelta ht hc.ne').1)) ∨
     (∃ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₂ ≤ a₁ ∧
        ∃ (φ : L ≃ₗᵢ[ℝ] Table1Row8 a₁ a₂ ha₁ ha₂),
        IsIsometricLieEquiv φ ∧
        ∃ k : ℝ, k ≠ 0 ∧
          ω = k • pullbackFormEquiv φ 2
            (twoFormOfEnd (table1Row8End ha₁ ha₂) (table1Row8End_isCKYWith ha₁ ha₂).1))) := by
  obtain ⟨hT, hξ, hz⟩ := strictCKY_twoForm_to_end h5 hcky hne hdual
  obtain ⟨h1, huniq, hcl⟩ := centerDimOne_classification_5d h5 hT hξ hz
  have hω_eq : twoFormOfEnd (endOfTwoForm ω) hT.1 = ω := twoFormOfEnd_endOfTwoForm ω
  refine ⟨h1, (ckySpace_dim_five_of_strictCKY_center h5 ω hcky hne hdual).2.2.1,
    fun ω' hω' ↦ ?_, ?_⟩
  · have hsk' := isSkewSymmetric_endOfTwoForm ω'
    have hcky' : IsCKY (endOfTwoForm ω') := by
      rw [isCKY_iff_mem_ckyFormSubmodule (by omega) _ hsk', twoFormOfEnd_endOfTwoForm]
      exact hω'
    obtain ⟨ξ', hT'⟩ := hcky'
    obtain ⟨c, hcT, _⟩ := huniq hT'
    refine ⟨c, ?_⟩
    ext v
    have hv : v = ![v 0, v 1] := by
      ext m
      fin_cases m
      · rfl
      · rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← inner_endOfTwoForm ω' (v 0) (v 1), hcT, LinearMap.smul_apply, real_inner_smul_left,
      inner_endOfTwoForm]
  · rcases hcl with
      ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨t, c, ht, hc, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨t, c, ht, hc, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨delta, t, c, hdelta, ht, hc, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩ |
      ⟨a₁, a₂, ha₁, ha₂, hle, φ, hφ, _, _, _, _, _, _, _, _, hpull⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inl ⟨t, a₁, a₂, ht, ha₁, ha₂, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inl ⟨lam, t, a₁, a₂, hlam, ht, ha₁, ha₂, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨t, s, a₁, a₂, ht, hs, hs1, ha₁, ha₂, htie, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨t, c, ht, hc, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨t, c, ht, hc, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨delta, t, c, hdelta, ht, hc, φ, hφ, k, hk0, hωk⟩
    · obtain ⟨k, hk0, _, hωk⟩ := hpull hξ hT
      rw [hω_eq] at hωk
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨a₁, a₂, ha₁, ha₂, hle, φ, hφ, k, hk0, hωk⟩

/-- Converse of `centerDimOne_classification_5d`: every member of the eight sharp-parameter
families `Table1Row1` through `Table1Row8` has dimension `5`, `1`-dimensional center, and admits a
strict CKY tensor whose associated vector lies in the center. -/
theorem centerDimOne_classification_5d_converse :
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row1 t a₁ a₂ ht ha₁ ha₂
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row2 t a₁ a₂ ht ha₁ ha₂
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne'
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (htie : s = 1 → a₂ ≤ a₁),
      let L := Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row5 t c ht hc
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row6 t c ht hc
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row7 delta t c hdelta ht hc.ne'
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) ∧
    (∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row8 a₁ a₂ ha₁ ha₂
      Module.finrank ℝ L = 5 ∧ Module.finrank ℝ (LieAlgebra.center ℝ L) = 1 ∧
        ∃ (T : L →ₗ[ℝ] L) (ξ : L), ξ ≠ 0 ∧ ξ ∈ LieAlgebra.center ℝ L ∧ IsCKYWith T ξ) :=
  ⟨fun _ _ _ ht ha₁ ha₂ ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row1End_isCKYWith ht ha₁ ha₂)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row1End ht ha₁ ha₂, CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row1End_isCKYWith ht ha₁ ha₂⟩,
   fun _ _ _ ht ha₁ ha₂ ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row2End_isCKYWith ht ha₁ ha₂)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row2End ht ha₁ ha₂, CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row2End_isCKYWith ht ha₁ ha₂⟩,
   fun _ _ _ _ hlam ht ha₁ ha₂ ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row3End_isCKYWith hlam ht ha₁ ha₂.ne')
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row3End hlam ht ha₁ ha₂.ne', CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row3End_isCKYWith hlam ht ha₁ ha₂.ne'⟩,
   fun _ _ _ _ ht hs hs1 ha₁ ha₂ htie ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row4End ht hs hs1 ha₁ ha₂ htie, CentralExtLieAlgebra.xi,
      CentralExtLieAlgebra.xi_ne_zero, CentralExtLieAlgebra.xi_mem_center,
      table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie⟩,
   fun _ _ ht hc ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row5End_isCKYWith ht hc)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row5End ht hc, CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row5End_isCKYWith ht hc⟩,
   fun _ _ ht hc ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row6End_isCKYWith ht hc)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row6End ht hc, CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row6End_isCKYWith ht hc⟩,
   fun _ _ _ hdelta ht hc ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row7End_isCKYWith hdelta ht hc.ne')
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row7End hdelta ht hc.ne', CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row7End_isCKYWith hdelta ht hc.ne'⟩,
   fun _ _ ha₁ ha₂ ↦
    ⟨by simp [GramLieAlgebra.finrank],
      finrank_center_eq_one_of_isCKYWith (table1Row8End_isCKYWith ha₁ ha₂)
        CentralExtLieAlgebra.xi_ne_zero CentralExtLieAlgebra.xi_mem_center,
      table1Row8End ha₁ ha₂, CentralExtLieAlgebra.xi, CentralExtLieAlgebra.xi_ne_zero,
      CentralExtLieAlgebra.xi_mem_center, table1Row8End_isCKYWith ha₁ ha₂⟩⟩

/-- Combined CKY, KY, and `*`-KY `2`-form space description across all eight sharp-parameter
families `Table1Row1` through `Table1Row8`: in every family, `kyFormSubmodule L 1 = ⊥`,
`starKyFormSubmodule L 1 = ckyFormSubmodule L 1`, `dim 𝒞𝒦𝒴²(L) = 1`, and `L` admits no nonzero
parallel skew-symmetric endomorphisms. -/
theorem table1_ckySpace :
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row1 t a₁ a₂ ht ha₁ ha₂
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row2 t a₁ a₂ ht ha₁ ha₂
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne'
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (htie : s = 1 → a₂ ≤ a₁),
      let L := Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row5 t c ht hc
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row6 t c ht hc
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c),
      let L := Table1Row7 delta t c hdelta ht hc.ne'
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) ∧
    (∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      let L := Table1Row8 a₁ a₂ ha₁ ha₂
      kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
        Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
        (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0)) :=
  ⟨fun _ _ _ ht ha₁ ha₂ ↦ table1Row1_ckySpace ht ha₁ ha₂,
   fun _ _ _ ht ha₁ ha₂ ↦ table1Row2_ckySpace ht ha₁ ha₂,
   fun _ _ _ _ hlam ht ha₁ ha₂ ↦ table1Row3_ckySpace hlam ht ha₁ ha₂.ne',
   fun _ _ _ _ ht hs hs1 ha₁ ha₂ htie ↦ table1Row4_ckySpace ht hs hs1 ha₁ ha₂ htie,
   fun _ _ ht hc ↦ table1Row5_ckySpace ht hc,
   fun _ _ ht hc ↦ table1Row6_ckySpace ht hc,
   fun _ _ _ hdelta ht hc ↦ table1Row7_ckySpace hdelta ht hc.ne',
   fun _ _ ha₁ ha₂ ↦ table1Row8_ckySpace ha₁ ha₂⟩

/-- Isometric Lie isomorphisms connecting the eight Table 2 metric Lie algebras `g3Lie` through
`h5Lie` (in the `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}`) to the corresponding Table 1 central
extension models `Table1Row1` through `Table1Row8`. -/
theorem table1_table2_correspondence :
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      IsIsometricLieIsomorphic (g3Lie t a₁ a₂ ht ha₁ ha₂) (Table1Row1 t a₁ a₂ ht ha₁ ha₂)) ∧
    (∀ (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      IsIsometricLieIsomorphic (g2Lie t a₁ a₂ ht ha₁ ha₂) (Table1Row2 t a₁ a₂ ht ha₁ ha₂)) ∧
    (∀ (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      IsIsometricLieIsomorphic (g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂.ne')
        (Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂.ne')) ∧
    (∀ (t s a₁ a₂ : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (htie : s = 1 → a₂ ≤ a₁),
      IsIsometricLieIsomorphic (g4Lie s t a₁ a₂ hs ht ha₁ ha₂)
        (Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie)) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      IsIsometricLieIsomorphic (g5Lie t c ht hc) (Table1Row5 t c ht hc)) ∧
    (∀ (t c : ℝ) (ht : 0 < t) (hc : 0 < c),
      IsIsometricLieIsomorphic (g6Lie t c ht hc) (Table1Row6 t c ht hc)) ∧
    (∀ (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : 0 < c),
      IsIsometricLieIsomorphic (g7Lie delta t c hdelta ht hc.ne')
        (Table1Row7 delta t c hdelta ht hc.ne')) ∧
    (∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      IsIsometricLieIsomorphic (h5Lie a₁ a₂ ha₁ ha₂) (Table1Row8 a₁ a₂ ha₁ ha₂)) :=
  ⟨fun _ _ _ ht ha₁ ha₂ ↦
    ⟨g3ToTable1Row1Equiv ht ha₁ ha₂, g3ToTable1Row1Equiv_isIsometricLieEquiv ht ha₁ ha₂⟩,
   fun _ _ _ ht ha₁ ha₂ ↦
    ⟨g2ToTable1Row2Equiv ht ha₁ ha₂, g2ToTable1Row2Equiv_isIsometricLieEquiv ht ha₁ ha₂⟩,
   fun _ _ _ _ hlam ht ha₁ ha₂ ↦
    ⟨g8ToTable1Row3Equiv hlam ht ha₁ ha₂.ne',
      g8ToTable1Row3Equiv_isIsometricLieEquiv hlam ht ha₁ ha₂.ne'⟩,
   fun _ _ _ _ ht hs hs1 ha₁ ha₂ htie ↦
    ⟨g4ToTable1Row4Equiv hs ht ha₁ ha₂ hs1 htie,
      g4ToTable1Row4Equiv_isIsometricLieEquiv hs ht ha₁ ha₂ hs1 htie⟩,
   fun _ _ ht hc ↦
    ⟨g5ToTable1Row5Equiv ht hc, g5ToTable1Row5Equiv_isIsometricLieEquiv ht hc⟩,
   fun _ _ ht hc ↦
    ⟨g6ToTable1Row6Equiv ht hc, g6ToTable1Row6Equiv_isIsometricLieEquiv ht hc⟩,
   fun _ _ _ hdelta ht hc ↦
    ⟨g7ToTable1Row7Equiv hdelta ht hc.ne',
      g7ToTable1Row7Equiv_isIsometricLieEquiv hdelta ht hc.ne'⟩,
   fun _ _ ha₁ ha₂ ↦
    ⟨h5ToTable1Row8Equiv ha₁ ha₂, h5ToTable1Row8Equiv_isIsometricLieEquiv ha₁ ha₂⟩⟩

/-- Concrete non-uniqueness counterexample for the raw printed condition `c ≠ 0` in Table 1 Row 7:
at `δ = 1, t = 1`, the parameter values `c = 1` and `c = -1` are distinct (`1 ≠ -1`) yet yield
isometrically isomorphic `5`-dimensional metric Lie algebras `Table1Row7 1 1 1` and
`Table1Row7 1 1 (-1)`. -/
theorem counterexample_table1Row7_neg_c_nonunique :
    IsIsometricLieIsomorphic
      (Table1Row7 1 1 1 zero_lt_one zero_lt_one one_ne_zero)
      (Table1Row7 1 1 (-1) zero_lt_one zero_lt_one (neg_ne_zero.mpr one_ne_zero)) ∧
    (1 : ℝ) ≠ -1 :=
  ⟨table1Row7_isIsometricLieIsomorphic_neg_c zero_lt_one zero_lt_one one_ne_zero, by norm_num⟩

/-- Concrete non-uniqueness counterexample for the unordered printed condition `a₁, a₂ > 0` in
Table 1 Row 8: the parameter pairs `(2, 1)` and `(1, 2)` are distinct (`2 ≠ 1`) yet yield
isometrically isomorphic `5`-dimensional metric Lie algebras `Table1Row8 2 1` and
`Table1Row8 1 2`. -/
theorem counterexample_table1Row8_swap_nonunique :
    IsIsometricLieIsomorphic
      (Table1Row8 2 1 (by norm_num) zero_lt_one)
      (Table1Row8 1 2 zero_lt_one (by norm_num)) ∧
    (2 : ℝ) ≠ 1 :=
  ⟨table1Row8_isIsometricLieIsomorphic_swap (by norm_num) zero_lt_one, by norm_num⟩

end MainTheorems

end Papers.arxiv_2012_11054

end
