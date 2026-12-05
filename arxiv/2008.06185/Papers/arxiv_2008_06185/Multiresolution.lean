module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06185.MultiresolutionDefs

/-!
# Theorem 2.5 (Behera–Jahan): Frequency Characterization of MRA Scaling Functions

This module formalizes Theorem 2.5 (`main.tex:324-331`, Behera–Jahan) of Mahapatra, Swain, and
Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group* (`arXiv:2008.06185v1`).
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 3. Theorem 2.5 — Frequency Characterization of MRA Scaling Functions -/

theorem quasiMeasurePreserving_cosetEmbed {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    QuasiMeasurePreserving (cosetEmbed p α)
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) (lcVilenkinHaar p hp) :=
  ⟨(measurable_cosetEmbed p α).aemeasurable, by
    rw [map_cosetEmbed_haarMeasure hp α]
    exact Measure.restrict_le_self.absolutelyContinuous⟩

theorem ae_lcVilenkinHaar_iff_all_cosetEmbed {p : ℕ} (hp : 2 ≤ p)
    {P : LcVilenkinGroup p → Prop} :
    (∀ᵐ x ∂lcVilenkinHaar p hp, P x) ↔
      ∀ α : ℕ, ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        P (cosetEmbed p α g) := by
  let μU := Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)
  constructor
  · exact fun h α ↦ (quasiMeasurePreserving_cosetEmbed hp α).ae h
  · intro h; rw [ae_iff]
    have hcover : {x : LcVilenkinGroup p | ¬ P x} =
        ⋃ α : ℕ, cosetSet p α ∩ {x : LcVilenkinGroup p | ¬ P x} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hx ↦ ⟨natLambda p x, (mem_cosetSet_iff _ x).mpr rfl, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [hcover, measure_iUnion_null_iff]; intro α
    have hα0 : μU {g | ¬ P (cosetEmbed p α g)} = 0 := ae_iff.mp (h α)
    let M := toMeasurable μU {g | ¬ P (cosetEmbed p α g)}
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
    have hM_null : μU M = 0 := by dsimp [M]; rw [measure_toMeasurable, hα0]
    have hsub : cosetSet p α ∩ {x : LcVilenkinGroup p | ¬ P x} ⊆
        cosetSet p α ∩ (toVilenkinGroup p ⁻¹' M) := by
      rintro x ⟨hx_coset, hxP⟩
      refine ⟨hx_coset, subset_toMeasurable μU {g | ¬ P (cosetEmbed p α g)} ?_⟩
      change ¬ P (cosetEmbed p α (toVilenkinGroup p x))
      rwa [cosetEmbed_toVilenkinGroup_of_mem hp hx_coset]
    refine measure_mono_null hsub ?_
    have hpre_meas : MeasurableSet (toVilenkinGroup p ⁻¹' M) :=
      hM_meas.preimage (measurable_toVilenkinGroup p)
    rw [Set.inter_comm, ← Measure.restrict_apply hpre_meas, ← map_cosetEmbed_haarMeasure hp α,
      Measure.map_apply (measurable_cosetEmbed p α) hpre_meas]
    have hpre_eq : cosetEmbed p α ⁻¹' (toVilenkinGroup p ⁻¹' M) = M := by
      ext g; change toVilenkinGroup p (cosetEmbed p α g) ∈ M ↔ g ∈ M
      rw [toVilenkinGroup_cosetEmbed]
    rw [hpre_eq, hM_null]

theorem quasiMeasurePreserving_toVilenkinGroup {p : ℕ} (hp : 2 ≤ p) :
    QuasiMeasurePreserving (toVilenkinGroup p) (lcVilenkinHaar p hp)
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := by
  refine ⟨(measurable_toVilenkinGroup p).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_toVilenkinGroup p) hs, measure_eq_zero_iff_ae_notMem,
    ae_lcVilenkinHaar_iff_all_cosetEmbed hp]
  intro α; rw [ae_iff]
  have hpre : {g | ¬ cosetEmbed p α g ∉ toVilenkinGroup p ⁻¹' s} = s := by
    ext g; change ¬ (toVilenkinGroup p (cosetEmbed p α g) ∉ s) ↔ g ∈ s
    rw [toVilenkinGroup_cosetEmbed, not_not]
  rw [hpre, hs0]

theorem lintegral_lcVilenkinHaar_aemeasurable {p : ℕ} (hp : 2 ≤ p)
    {f : LcVilenkinGroup p → ℝ≥0∞} (hf : AEMeasurable f (lcVilenkinHaar p hp)) :
    ∫⁻ x, f x ∂lcVilenkinHaar p hp =
      ∫⁻ g : Vilenkin.Group (constBase p), (∑' α : ℕ, f (cosetEmbed p α g))
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) := by
  have hae := hf.ae_eq_mk
  rw [lintegral_congr_ae hae, lintegral_lcVilenkinHaar hp hf.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr ((ae_lcVilenkinHaar_iff_all_cosetEmbed hp).mp hae)] with g hg
  refine tsum_congr fun α ↦ ?_
  rw [show ofVilenkinGroup p g + hElem p α = cosetEmbed p α g by rw [cosetEmbed_apply, add_comm],
    ← hg α]

theorem hElem_add_hElem_eq {p : ℕ} (hp : 2 ≤ p) (α β : ℕ) :
    hElem p α + hElem p β = hElem p (hElemSubEquiv p hp (hElemNegEquiv p hp α) β) := by
  rw [hElem_hElemSubEquiv, hElem_hElemNegEquiv, sub_neg_eq_add, add_comm]

theorem orthonormal_translateL2_hElem_iff_ae_tsum {p : ℕ} (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ) ↔
      ∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' β : ℕ, ENNReal.ofReal
          (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ω + hElem p β)‖ ^ 2)) = 1 := by
  rw [orthonormal_translateL2_hElem_iff_tsum hp φ, ae_lcVilenkinHaar_iff_all_cosetEmbed hp]
  have hshift : ∀ (α : ℕ) (g : Vilenkin.Group (constBase p)),
      (∑' β : ℕ, ENNReal.ofReal
        (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
          (cosetEmbed p α g + hElem p β)‖ ^ 2)) =
      ∑' β : ℕ, ENNReal.ofReal
        (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ ^ 2) :=
    fun α g ↦ by
      let e := hElemSubEquiv p hp (hElemNegEquiv p hp α)
      conv_rhs => rw [← e.tsum_eq]
      refine tsum_congr fun β ↦ ?_
      rw [show cosetEmbed p α g + hElem p β = cosetEmbed p (e β) g by
        rw [cosetEmbed_apply, cosetEmbed_apply, add_right_comm, hElem_add_hElem_eq hp α β]]
  simp_rw [hshift, forall_const]

theorem ae_norm_plancherelEquiv_le_one_of_orthonormal {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ)) :
    ∀ᵐ ω ∂lcVilenkinHaar p hp, ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ ≤ 1 := by
  filter_upwards [(orthonormal_translateL2_hElem_iff_ae_tsum hp φ).mp horth] with ω hω
  have hle : ENNReal.ofReal
      (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ω + hElem p 0)‖ ^ 2) ≤ 1 := by
    rw [← hω]
    exact le_tsum (fun β ↦ ENNReal.ofReal
      (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ω + hElem p β)‖ ^ 2)) 0
  rw [hElem_zero, add_zero, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
  nlinarith [norm_nonneg ((plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω)]

private theorem eLpNorm_fourierMul_eq {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    {m₀ : Vilenkin.Group (constBase p) → ℂ}
    (hm₀ : AEStronglyMeasurable m₀ (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) :
    eLpNorm (fun ω ↦ m₀ (toVilenkinGroup p ω) *
      (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) 2 (lcVilenkinHaar p hp) =
    eLpNorm m₀ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) := by
  set Fhat := (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
  have hmeas_prod : AEStronglyMeasurable
      (fun ω ↦ m₀ (toVilenkinGroup p ω) * Fhat ω) (lcVilenkinHaar p hp) :=
    (hm₀.comp_quasiMeasurePreserving (quasiMeasurePreserving_toVilenkinGroup hp)).mul
      (Lp.aestronglyMeasurable (plancherelEquiv p hp φ))
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas_prod,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm₀,
    eLpNorm', eLpNorm', ENNReal.toReal_ofNat, one_div,
    lintegral_lcVilenkinHaar_aemeasurable hp (hmeas_prod.eNorm.pow_const (2 : ℝ))]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [(orthonormal_translateL2_hElem_iff_tsum hp φ).mp horth] with g hg
  have hterm : ∀ α : ℕ,
      ‖m₀ (toVilenkinGroup p (cosetEmbed p α g)) * Fhat (cosetEmbed p α g)‖ₑ ^ (2 : ℝ) =
      (‖m₀ g‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (‖Fhat (cosetEmbed p α g)‖ ^ 2) := fun α ↦ by
    rw [toVilenkinGroup_cosetEmbed, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]; rw [ENNReal.tsum_mul_left, hg, mul_one]

private theorem memLp_fourierMul {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    {m₀ : Vilenkin.Group (constBase p) → ℂ}
    (hm₀ : MemLp m₀ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) :
    MemLp (fun ω ↦ m₀ (toVilenkinGroup p ω) *
      (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) 2 (lcVilenkinHaar p hp) := by
  rw [memLp_iff, eLpNorm_fourierMul_eq hp horth hm₀.aestronglyMeasurable]
  exact hm₀.eLpNorm_lt_top

/-- The linear isometry $m_0 \mapsto m_0(\cdot)\widehat{\phi}$ from $L^2(U^*)$ into
$L^2(G^*)$ associated with an $H$-orthonormal function $\phi \in L^2(G)$. -/
noncomputable def fourierMulIsometry (p : ℕ) (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp))
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ)) :
    Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) →ₗᵢ[ℂ]
      Lp ℂ 2 (lcVilenkinHaar p hp) where
  toFun m₀ := (memLp_fourierMul hp horth (Lp.memLp m₀)).toLp
    (fun ω ↦ m₀ (toVilenkinGroup p ω) * (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω)
  map_add' m₁ m₂ := by
    ext1
    have hqmp_to := quasiMeasurePreserving_toVilenkinGroup hp
    filter_upwards [(memLp_fourierMul hp horth (Lp.memLp (m₁ + m₂))).coeFn_toLp,
      (memLp_fourierMul hp horth (Lp.memLp m₁)).coeFn_toLp,
      (memLp_fourierMul hp horth (Lp.memLp m₂)).coeFn_toLp,
      hqmp_to.ae_eq_comp (Lp.coeFn_add m₁ m₂),
      Lp.coeFn_add ((memLp_fourierMul hp horth (Lp.memLp m₁)).toLp _)
        ((memLp_fourierMul hp horth (Lp.memLp m₂)).toLp _)] with ω h1 h2 h3 h4 h5
    change (m₁ + m₂ : Lp ℂ 2 _) (toVilenkinGroup p ω) =
      m₁ (toVilenkinGroup p ω) + m₂ (toVilenkinGroup p ω) at h4
    rw [h1, h4, h5, Pi.add_apply, h2, h3, add_mul]
  map_smul' c m₀ := by
    ext1
    have hqmp_to := quasiMeasurePreserving_toVilenkinGroup hp
    filter_upwards [(memLp_fourierMul hp horth (Lp.memLp (c • m₀))).coeFn_toLp,
      (memLp_fourierMul hp horth (Lp.memLp m₀)).coeFn_toLp,
      hqmp_to.ae_eq_comp (Lp.coeFn_smul c m₀),
      Lp.coeFn_smul c ((memLp_fourierMul hp horth (Lp.memLp m₀)).toLp _)] with ω h1 h2 h3 h4
    change (c • m₀ : Lp ℂ 2 _) (toVilenkinGroup p ω) = c * m₀ (toVilenkinGroup p ω) at h3
    rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, h2, smul_eq_mul, mul_assoc]
  norm_map' m₀ := by
    change ‖(memLp_fourierMul hp horth (Lp.memLp m₀)).toLp _‖ = ‖m₀‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_fourierMul_eq hp horth (Lp.aestronglyMeasurable m₀)]

theorem coeFn_fourierMulIsometry {p : ℕ} (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp))
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (m₀ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) :
    (fourierMulIsometry p hp φ horth m₀ : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      fun ω ↦ m₀ (toVilenkinGroup p ω) *
        (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω :=
  (memLp_fourierMul hp horth (Lp.memLp m₀)).coeFn_toLp

theorem fourierMulIsometry_vilenkinL2 {p : ℕ} (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp))
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ)) (α : ℕ) :
    fourierMulIsometry p hp φ horth
      (Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) (hElemNegEquiv p hp α)) =
    plancherelEquiv p hp (translateL2 p hp (hElem p α) φ) := by
  have : NeZero p := ⟨by omega⟩
  rw [plancherelEquiv_translateL2]; ext1
  filter_upwards [coeFn_fourierMulIsometry hp φ horth
      (Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) (hElemNegEquiv p hp α)),
    (quasiMeasurePreserving_toVilenkinGroup hp).ae_eq_comp
      (Vilenkin.coeFn_vilenkinL2 (constBase p) (fun _ ↦ hp) (hElemNegEquiv p hp α)),
    coeFn_modulateL2 hp (hElem p α) (plancherelEquiv p hp φ)] with ω h1 h2 h3
  dsimp at h2; rw [h1, h2, h3]; congr 1
  have hω : ω = cosetEmbed p (natLambda p ω) (toVilenkinGroup p ω) :=
    (cosetEmbed_toVilenkinGroup_of_mem hp ((mem_cosetSet_iff _ ω).mpr rfl)).symm
  conv_rhs =>
    rw [star_vilenkinPairing, ← hElem_hElemNegEquiv hp α, ← walshDual_def, hω,
      walshDual_cosetEmbed hp]

theorem mem_mraSubspace_zero_iff_exists_fourierMulIsometry {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    f ∈ mraSubspace p hp φ 0 ↔
      ∃ m₀ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)),
        plancherelEquiv p hp f = fourierMulIsometry p hp φ horth m₀ := by
  let I := fourierMulIsometry p hp φ horth
  let F := plancherelEquiv p hp
  constructor
  · intro hf
    let W : Submodule ℂ (Lp ℂ 2 (lcVilenkinHaar p hp)) :=
      (LinearMap.range I.toLinearMap).comap F.toLinearIsometry.toLinearMap
    have hW_closed : IsClosed (W : Set (Lp ℂ 2 (lcVilenkinHaar p hp))) :=
      I.isometry.isUniformInducing.isComplete_range.isClosed.preimage F.continuous
    have hle : mraSubspace p hp φ 0 ≤ W := by
      rw [mraSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ hW_closed
      rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
      refine ⟨dilateScale p 0 •
        Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) (hElemNegEquiv p hp α), ?_⟩
      change I (dilateScale p 0 • _) = F (scalingAtom p hp φ 0 α)
      rw [scalingAtom_def, dilateL2_zero, map_smul, map_smul,
        fourierMulIsometry_vilenkinL2 hp φ horth α]
    rcases hle hf with ⟨m₀, hm₀⟩; exact ⟨m₀, hm₀.symm⟩
  · rintro ⟨m₀, hm₀⟩
    rw [show f = F.symm (I m₀) by rw [← hm₀, LinearIsometryEquiv.symm_apply_apply]]
    let b := Vilenkin.vilenkinHilbertBasis (constBase p) (fun _ ↦ hp)
    let L := F.symm.toLinearIsometry.toContinuousLinearMap.comp I.toContinuousLinearMap
    refine (isClosed_mraSubspace p hp φ 0).mem_of_tendsto
      ((b.hasSum_repr m₀).mapL L).tendsto_sum_nat
      (Filter.Eventually.of_forall fun s ↦ sum_mem fun k _ ↦ ?_)
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    set α := (hElemNegEquiv p hp).symm k
    have hk : k = hElemNegEquiv p hp α := ((hElemNegEquiv p hp).apply_symm_apply k).symm
    change F.symm (I (b k)) ∈ mraSubspace p hp φ 0
    rw [Vilenkin.coe_vilenkinHilbertBasis, hk, fourierMulIsometry_vilenkinL2 hp φ horth α,
      LinearIsometryEquiv.symm_apply_apply]
    have hsc : translateL2 p hp (hElem p α) φ = dilateScale p 0 • scalingAtom p hp φ 0 α := by
      rw [scalingAtom_def, dilateL2_zero, smul_smul,
        show dilateScale p 0 * dilateScale p 0 = 1 by simpa using dilateScale_mul_neg hp 0,
        one_smul]
    rw [hsc, mraSubspace_def]
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α,
      rfl⟩))

theorem mraSubspace_mono_iff_exists_mask {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ)) :
    (∀ j : ℤ, mraSubspace p hp φ j ≤ mraSubspace p hp φ (j + 1)) ↔
      ∃ m : LcVilenkinGroup p → ℂ,
        Measurable m ∧
        (∀ α : ℕ, ∀ ω : LcVilenkinGroup p, m (ω + hElem p α) = m ω) ∧
        MemLp (fun g : Vilenkin.Group (constBase p) ↦ m (ofVilenkinGroup p g)) 2
          (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) ∧
        ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω) =
            m ω * (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω := by
  let μU := Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)
  have hmono_iff_mem : (∀ j : ℤ, mraSubspace p hp φ j ≤ mraSubspace p hp φ (j + 1)) ↔
      dilateL2 p hp (-1) φ ∈ mraSubspace p hp φ 0 := by
    constructor
    · intro hmono
      have hφ0 : φ ∈ mraSubspace p hp φ 0 := by
        have hsc : φ = dilateScale p 0 • scalingAtom p hp φ 0 0 := by
          rw [scalingAtom_def, hElem_zero, translateL2_zero, dilateL2_zero, smul_smul,
            show dilateScale p 0 * dilateScale p 0 = 1 by simpa using dilateScale_mul_neg hp 0,
            one_smul]
        rw [mraSubspace_def]
        have hsmul :
            dilateScale p 0 • scalingAtom p hp φ 0 0 ∈
              (Submodule.span ℂ (Set.range (scalingAtom p hp φ 0))).topologicalClosure :=
          Submodule.smul_mem _ (dilateScale p 0)
            (Submodule.le_topologicalClosure _
              (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)))
        rwa [← hsc] at hsmul
      have h := dilateL2_mem_mraSubspace hp φ (-1) 1 (hmono 0 hφ0)
      rwa [neg_add_cancel] at h
    · intro hmem
      refine mraSubspace_mono_of_mem_one hp ?_
      rwa [mem_mraSubspace_iff_dilateL2 hp φ (-1) 1, neg_add_cancel]
  rw [hmono_iff_mem, mem_mraSubspace_zero_iff_exists_fourierMulIsometry hp horth]
  have hqmp_to := quasiMeasurePreserving_toVilenkinGroup hp
  constructor
  · rintro ⟨m₀, hm₀⟩
    let m : LcVilenkinGroup p → ℂ := fun ω ↦
      dilateScale p (-1) * (Lp.aestronglyMeasurable m₀).mk m₀ (toVilenkinGroup p ω)
    refine ⟨m, measurable_const.mul
      ((Lp.aestronglyMeasurable m₀).measurable_mk.comp (measurable_toVilenkinGroup p)),
      fun α ω ↦ ?_, ?_, ?_⟩
    · dsimp [m]
      rw [map_add, ← projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α),
        toVilenkinGroup_projH, add_zero]
    · rw [show (fun g ↦ m (ofVilenkinGroup p g)) =
          fun g ↦ dilateScale p (-1) * (Lp.aestronglyMeasurable m₀).mk m₀ g by
        ext g; dsimp [m]; rw [toVilenkinGroup_ofVilenkinGroup]]
      exact ((Lp.memLp m₀).ae_eq (Lp.aestronglyMeasurable m₀).ae_eq_mk).const_mul _
    · rw [plancherelEquiv_dilateL2, neg_neg] at hm₀
      have hae_eq : (dilateL2 p hp 1 (plancherelEquiv p hp φ) : LcVilenkinGroup p → ℂ)
          =ᵐ[lcVilenkinHaar p hp] (fourierMulIsometry p hp φ horth m₀ : LcVilenkinGroup p → ℂ) := by
        rw [hm₀]
      filter_upwards [hae_eq, coeFn_dilateL2 hp 1 (plancherelEquiv p hp φ),
        coeFn_fourierMulIsometry hp φ horth m₀,
        hqmp_to.ae_eq_comp (Lp.aestronglyMeasurable m₀).ae_eq_mk] with ω h1 h2 h3 h4
      dsimp at h4
      have h5 : dilateScale p 1 *
          (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω) =
          (Lp.aestronglyMeasurable m₀).mk m₀ (toVilenkinGroup p ω) *
            (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω := by
        rw [← h2, h1, h3, h4]
      dsimp [m]
      calc (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω)
          = dilateScale p (-1) * (dilateScale p 1 *
              (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω)) := by
            rw [← mul_assoc, mul_comm (dilateScale p (-1)), dilateScale_mul_neg hp 1, one_mul]
        _ = (dilateScale p (-1) * (Lp.aestronglyMeasurable m₀).mk m₀ (toVilenkinGroup p ω)) *
              (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω := by
            rw [h5, mul_assoc]
  · rintro ⟨m, _, hm_per, hm_Lp, hm_ae⟩
    have hm₀_Lp : MemLp (fun g ↦ dilateScale p 1 * m (ofVilenkinGroup p g)) 2 μU :=
      hm_Lp.const_mul _
    refine ⟨hm₀_Lp.toLp (fun g ↦ dilateScale p 1 * m (ofVilenkinGroup p g)), ?_⟩
    rw [plancherelEquiv_dilateL2, neg_neg]; ext1
    filter_upwards [coeFn_dilateL2 hp 1 (plancherelEquiv p hp φ),
      coeFn_fourierMulIsometry hp φ horth (hm₀_Lp.toLp _),
      hqmp_to.ae_eq_comp hm₀_Lp.coeFn_toLp, hm_ae] with ω h1 h2 h3 h4
    dsimp at h3
    have hm_to : m (ofVilenkinGroup p (toVilenkinGroup p ω)) = m ω := by
      have hω : ω = ofVilenkinGroup p (toVilenkinGroup p ω) + hElem p (natLambda p ω) := by
        rw [add_comm, ← cosetEmbed_apply,
          cosetEmbed_toVilenkinGroup_of_mem hp ((mem_cosetSet_iff _ ω).mpr rfl)]
      conv_rhs => rw [hω, hm_per]
    rw [h1, h2, h3, hm_to, h4, mul_assoc]

private theorem enorm_dilateScale_sq {p : ℕ} (hp : 2 ≤ p) (n : ℤ) :
    ‖dilateScale p n‖ₑ ^ 2 = (p : ℝ≥0∞) ^ n := by
  have h1 : ‖dilateScale p n‖ ^ 2 = (p : ℝ) ^ n := by
    have hnorm : ((‖dilateScale p n‖ ^ 2 : ℝ) : ℂ) = dilateScale p n * dilateScale p n := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_dilateScale]
    exact Complex.ofReal_inj.mp (hnorm.trans (dilateScale_mul_self p n))
  have h2 : (p : ℝ) ^ n = ((p : ℝ≥0∞) ^ n).toReal := by
    rw [toReal_ennreal_zpow, ENNReal.toReal_natCast]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h1, h2,
    ENNReal.ofReal_toReal (ENNReal.zpow_ne_top
      (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p) n)]

private theorem setLIntegral_fourierMul_nhdSubgroup_neg_nat_le {p : ℕ} (hp : 2 ≤ p)
    {m₀ : Vilenkin.Group (constBase p) → ℂ}
    (hm₀ : AEStronglyMeasurable m₀ (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) (K : ℕ) :
    ∫⁻ ω in (nhdSubgroup p (-(K : ℤ)) : Set (LcVilenkinGroup p)),
      ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2 ∂lcVilenkinHaar p hp ≤
    ((p : ℝ≥0∞) ^ K) *
      ∫⁻ g, ‖m₀ g‖ₑ ^ 2 ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) := by
  have hae_m : AEMeasurable
      (fun ω ↦ (nhdSubgroup p (-(K : ℤ)) : Set (LcVilenkinGroup p)).indicator
        (fun ω ↦ ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2) ω) (lcVilenkinHaar p hp) :=
    ((hm₀.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_toVilenkinGroup hp)).eNorm.pow_const 2).indicator
      (measurableSet_nhdSubgroup p (-(K : ℤ)))
  rw [← lintegral_indicator (measurableSet_nhdSubgroup p (-(K : ℤ))),
    lintegral_lcVilenkinHaar_aemeasurable hp hae_m]
  have hterm : ∀ g : Vilenkin.Group (constBase p),
      (∑' α : ℕ, (nhdSubgroup p (-(K : ℤ)) : Set (LcVilenkinGroup p)).indicator
        (fun ω ↦ ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2) (cosetEmbed p α g)) =
      ((p : ℝ≥0∞) ^ K) * (‖m₀ g‖ₑ ^ 2) := fun g ↦ by
    rw [tsum_eq_sum (s := Finset.range (p ^ K)) fun α hα ↦ Set.indicator_of_notMem (by
      rw [SetLike.mem_coe, mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp K, natLambda_cosetEmbed hp]
      exact Finset.mem_range.not.mp hα) _]
    have hmem : ∀ α ∈ Finset.range (p ^ K),
        (nhdSubgroup p (-(K : ℤ)) : Set (LcVilenkinGroup p)).indicator
          (fun ω ↦ ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2) (cosetEmbed p α g) =
        ‖m₀ g‖ₑ ^ 2 := fun α hα ↦ by
      rw [Set.indicator_of_mem, toVilenkinGroup_cosetEmbed]
      rw [SetLike.mem_coe, mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp K, natLambda_cosetEmbed hp]
      exact Finset.mem_range.mp hα
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  simp_rw [hterm]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))]

private theorem lintegral_enorm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) :
    ∫⁻ x, ‖(u : α → ℂ) x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hlt := (Lp.memLp u).eLpNorm_lt_top
  rw [Lp.norm_def]
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u), eLpNorm', ENNReal.toReal_ofNat, one_div] at hlt ⊢
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem iInf_mraSubspace_eq_bot {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ)) :
    (⨅ j : ℤ, mraSubspace p hp φ j) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  set Fhat := plancherelEquiv p hp f
  let A (k : ℕ) : Set (LcVilenkinGroup p) :=
    (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)) \
      (nhdSubgroup p (k : ℤ) : Set (LcVilenkinGroup p))
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_nhdSubgroup p (-(k : ℤ))).diff (measurableSet_nhdSubgroup p (k : ℤ))
  have hA_zero : ∀ k : ℕ, ∫⁻ ξ in A k, ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ
      ∂lcVilenkinHaar p hp = 0 := fun k ↦ by
    set I_k := ∫⁻ ξ in A k, ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ ∂lcVilenkinHaar p hp
    have hbound : ∀ N : ℕ,
        I_k ^ 2 ≤ ((p : ℝ≥0∞) ^ k) * ENNReal.ofReal (‖f‖ ^ 2) *
          (∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
            ∂lcVilenkinHaar p hp) := fun N ↦ by
      set m := N + k
      have hdm : dilateL2 p hp (m : ℤ) f ∈ mraSubspace p hp φ 0 := by
        have h := dilateL2_mem_mraSubspace hp φ (m : ℤ) (-(m : ℤ))
          ((Submodule.mem_iInf _).mp hf (-(m : ℤ)))
        rwa [add_neg_cancel] at h
      rcases (mem_mraSubspace_zero_iff_exists_fourierMulIsometry hp horth _).mp hdm with ⟨m₀, hm₀⟩
      let E : Set (LcVilenkinGroup p) := dilate p (-(m : ℤ)) ⁻¹' A k
      have hE_meas : MeasurableSet E := (hA_meas k).preimage (measurable_dilate p (-(m : ℤ)))
      have hE_sub1 : E ⊆ (nhdSubgroup p (-((N + 2 * k : ℕ) : ℤ)) : Set (LcVilenkinGroup p)) := by
        intro ω hω
        have h1 : dilate p (-(m : ℤ)) ω ∈ nhdSubgroup p (-(k : ℤ)) := hω.1
        rw [mem_nhdSubgroup_dilate_iff] at h1
        rwa [SetLike.mem_coe, ← show -(k : ℤ) + -(m : ℤ) = -((N + 2 * k : ℕ) : ℤ) by
          dsimp [m]; omega]
      have hE_sub2 : E ⊆ (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ := by
        intro ω hω hmem; apply hω.2
        rw [SetLike.mem_coe, mem_nhdSubgroup_dilate_iff,
          show (k : ℤ) + -(m : ℤ) = -(N : ℤ) by dsimp [m]; omega]
        exact hmem
      have hpm_ne0 : (p : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
      have hpm_top : (p : ℝ≥0∞) ^ m ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      have hI_chg : I_k = ((p : ℝ≥0∞) ^ (-(m : ℤ))) *
          ∫⁻ ω in E, ‖(Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω)‖ₑ
            ∂lcVilenkinHaar p hp := by
        dsimp [I_k]; rw [← lintegral_indicator (hA_meas k)]
        have hmeas_ind : AEMeasurable
            ((A k).indicator (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ))
            (Measure.map (dilate p (-(m : ℤ))) (lcVilenkinHaar p hp)) := by
          rw [lcVilenkinHaar_map_dilate hp (-(m : ℤ))]
          exact ((Lp.aestronglyMeasurable Fhat).eNorm.indicator (hA_meas k)).smul_measure _
        have hmap := lintegral_map' hmeas_ind (measurable_dilate p (-(m : ℤ))).aemeasurable
        rw [lcVilenkinHaar_map_dilate hp (-(m : ℤ)), neg_neg, lintegral_smul_measure,
          smul_eq_mul] at hmap
        rw [← lintegral_indicator hE_meas]
        calc ∫⁻ ξ, (A k).indicator (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ) ξ
              ∂lcVilenkinHaar p hp
            = ((p : ℝ≥0∞) ^ (-(m : ℤ))) * (((p : ℝ≥0∞) ^ (m : ℤ)) *
                ∫⁻ ξ, (A k).indicator (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ) ξ
                  ∂lcVilenkinHaar p hp) := by
              rw [← mul_assoc, ENNReal.zpow_neg, zpow_natCast,
                ENNReal.inv_mul_cancel hpm_ne0 hpm_top, one_mul]
          _ = ((p : ℝ≥0∞) ^ (-(m : ℤ))) *
                ∫⁻ ω, E.indicator
                  (fun ω ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω)‖ₑ) ω
                  ∂lcVilenkinHaar p hp := by rw [hmap]; rfl
      have hae_prod : ∀ᵐ ω ∂lcVilenkinHaar p hp,
          ‖(Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω)‖ₑ =
          ‖dilateScale p (m : ℤ)‖ₑ * (‖m₀ (toVilenkinGroup p ω)‖ₑ *
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ) := by
        have h1 : (dilateL2 p hp (-(m : ℤ)) Fhat : LcVilenkinGroup p → ℂ)
            =ᵐ[lcVilenkinHaar p hp]
            (fourierMulIsometry p hp φ horth m₀ : LcVilenkinGroup p → ℂ) := by
          rw [← plancherelEquiv_dilateL2, hm₀]
        filter_upwards [h1, coeFn_dilateL2 hp (-(m : ℤ)) Fhat,
          coeFn_fourierMulIsometry hp φ horth m₀] with ω hω₁ hω₂ hω₃
        have hEq : (Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω) =
            dilateScale p (m : ℤ) * (m₀ (toVilenkinGroup p ω) *
              (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) := by
          calc (Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω)
              = dilateScale p (m : ℤ) * (dilateScale p (-(m : ℤ)) *
                  (Fhat : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ω)) := by
                rw [← mul_assoc, dilateScale_mul_neg hp (m : ℤ), one_mul]
            _ = dilateScale p (m : ℤ) * (m₀ (toVilenkinGroup p ω) *
                  (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) := by
                rw [← hω₂, hω₁, hω₃]
        rw [hEq, eNorm_mul, eNorm_mul]
      have hI_eq2 : I_k = ((p : ℝ≥0∞) ^ (-(m : ℤ))) * ‖dilateScale p (m : ℤ)‖ₑ *
          ∫⁻ ω in E, ‖m₀ (toVilenkinGroup p ω)‖ₑ *
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ∂lcVilenkinHaar p hp := by
        have hm_prod : AEMeasurable
            (fun ω ↦ ‖m₀ (toVilenkinGroup p ω)‖ₑ *
              ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ)
            ((lcVilenkinHaar p hp).restrict E) :=
          (((Lp.aestronglyMeasurable m₀).comp_quasiMeasurePreserving
            (quasiMeasurePreserving_toVilenkinGroup hp)).eNorm.restrict).mul
            (Lp.aestronglyMeasurable (plancherelEquiv p hp φ)).eNorm.restrict
        rw [hI_chg, mul_assoc, lintegral_congr_ae (ae_restrict_of_ae hae_prod),
          lintegral_const_mul'' _ hm_prod]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
        ((lcVilenkinHaar p hp).restrict E) Real.HolderConjugate.two_two
        (((Lp.aestronglyMeasurable m₀).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_toVilenkinGroup hp)).eNorm).restrict
        (Lp.aestronglyMeasurable (plancherelEquiv p hp φ)).eNorm.restrict
      have hsq : (∫⁻ ω in E, ‖m₀ (toVilenkinGroup p ω)‖ₑ *
          ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ
          ∂lcVilenkinHaar p hp) ^ 2 ≤
          (∫⁻ ω in E, ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2 ∂lcVilenkinHaar p hp) *
          (∫⁻ ω in E, ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
            ∂lcVilenkinHaar p hp) := by
        have h2 := pow_le_pow_left' hholder 2
        rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
          ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
        norm_num at h2; simpa [ENNReal.rpow_two] using h2
      have hm₀_norm : ∫⁻ g, ‖(m₀ : Vilenkin.Group (constBase p) → ℂ) g‖ₑ ^ 2
          ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) = ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [lintegral_enorm_sq_Lp m₀,
          ← (fourierMulIsometry p hp φ horth).norm_map m₀, ← hm₀,
          LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      have hE1 : ∫⁻ ω in E, ‖m₀ (toVilenkinGroup p ω)‖ₑ ^ 2 ∂lcVilenkinHaar p hp ≤
          ((p : ℝ≥0∞) ^ (N + 2 * k)) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [← hm₀_norm]
        exact (lintegral_mono' (Measure.restrict_mono hE_sub1 le_rfl) le_rfl).trans
          (setLIntegral_fourierMul_nhdSubgroup_neg_nat_le hp (Lp.aestronglyMeasurable m₀)
            (N + 2 * k))
      have hE2 : ∫⁻ ω in E, ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
            ∂lcVilenkinHaar p hp ≤
          ∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
            ∂lcVilenkinHaar p hp :=
        lintegral_mono' (Measure.restrict_mono hE_sub2 le_rfl) le_rfl
      rw [hI_eq2, mul_pow, mul_pow, enorm_dilateScale_sq hp]
      calc (((p : ℝ≥0∞) ^ (-(m : ℤ))) ^ 2 * ((p : ℝ≥0∞) ^ (m : ℤ))) *
            (∫⁻ ω in E, ‖m₀ (toVilenkinGroup p ω)‖ₑ *
              ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ∂lcVilenkinHaar p hp) ^ 2
          ≤ (((p : ℝ≥0∞) ^ (-(m : ℤ))) ^ 2 * ((p : ℝ≥0∞) ^ (m : ℤ))) *
            (((p : ℝ≥0∞) ^ (N + 2 * k)) * ENNReal.ofReal (‖f‖ ^ 2) *
              (∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
                ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
                ∂lcVilenkinHaar p hp)) :=
            mul_le_mul' le_rfl (hsq.trans (mul_le_mul' hE1 hE2))
        _ = ((p : ℝ≥0∞) ^ k) * ENNReal.ofReal (‖f‖ ^ 2) *
              (∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
                ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
                ∂lcVilenkinHaar p hp) := by
            have hexp : ((p : ℝ≥0∞) ^ (-(m : ℤ))) ^ 2 * ((p : ℝ≥0∞) ^ (m : ℤ)) *
                ((p : ℝ≥0∞) ^ (N + 2 * k)) = (p : ℝ≥0∞) ^ k := by
              rw [ENNReal.zpow_neg, zpow_natCast, sq, mul_assoc (((p : ℝ≥0∞) ^ m)⁻¹),
                ENNReal.inv_mul_cancel hpm_ne0 hpm_top, mul_one,
                show N + 2 * k = (N + k) + k by omega, pow_add ((p : ℝ≥0∞)) (N + k) k,
                ENNReal.inv_mul_cancel_left hpm_ne0 hpm_top]
            rw [← mul_assoc, ← mul_assoc, hexp]
    have htend : Filter.Tendsto
        (fun N : ℕ ↦ ∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
          ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2 ∂lcVilenkinHaar p hp)
        Filter.atTop (𝓝 0) := by
      let Φm := (Lp.aestronglyMeasurable (plancherelEquiv p hp φ)).eNorm.mk
        (fun ω ↦ ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ)
      have hΦm_meas : Measurable (fun ω ↦ Φm ω ^ 2) :=
        ((Lp.aestronglyMeasurable (plancherelEquiv p hp φ)).eNorm.measurable_mk).pow_const 2
      have hΦm_ae : (fun ω ↦ ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2)
          =ᵐ[lcVilenkinHaar p hp] fun ω ↦ Φm ω ^ 2 := by
        filter_upwards [(Lp.aestronglyMeasurable (plancherelEquiv p hp φ)).eNorm.ae_eq_mk]
          with ω hω; dsimp [Φm]; rw [hω]
      have hcongr : ∀ N : ℕ,
          (∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2 ∂lcVilenkinHaar p hp) =
          ∫⁻ ω, ((nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ).indicator
            (fun ω ↦ Φm ω ^ 2) ω ∂lcVilenkinHaar p hp := fun N ↦ by
        rw [lintegral_indicator (measurableSet_nhdSubgroup p (-(N : ℤ))).compl]
        exact lintegral_congr_ae (ae_restrict_of_ae hΦm_ae)
      simp_rw [hcongr]
      have hdom : ∫⁻ ω, Φm ω ^ 2 ∂lcVilenkinHaar p hp ≠ ∞ := by
        rw [← lintegral_congr_ae hΦm_ae, lintegral_enorm_sq_Lp]; exact ENNReal.ofReal_ne_top
      rw [← lintegral_zero (μ := lcVilenkinHaar p hp)]
      refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ Φm ω ^ 2)
        (fun N ↦ hΦm_meas.indicator (measurableSet_nhdSubgroup p (-(N : ℤ))).compl)
        (fun N ↦ ae_of_all _ fun ω ↦ Set.indicator_le_self _ _ ω)
        hdom (ae_of_all _ fun ω ↦ ?_)
      rcases ω.exists_lower_bound with ⟨l₀, hl₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := (-l₀ + 1).toNat) fun N hN ↦
        Set.indicator_of_notMem (not_not.mpr ?_) _
      rw [SetLike.mem_coe, mem_nhdSubgroup_iff]; exact fun j hj ↦ hl₀ j (by omega)
    have hconst_ne_top : ((p : ℝ≥0∞) ^ k) * ENNReal.ofReal (‖f‖ ^ 2) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) ENNReal.ofReal_ne_top
    have htend_rhs : Filter.Tendsto
        (fun N : ℕ ↦ ((p : ℝ≥0∞) ^ k) * ENNReal.ofReal (‖f‖ ^ 2) *
          (∫⁻ ω in (nhdSubgroup p (-(N : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
            ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2 ∂lcVilenkinHaar p hp))
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr hconst_ne_top)
    have hsq0 : I_k * I_k = 0 := by
      rw [← sq]; exact nonpos_iff_eq_zero.mp
        (ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbound))
    exact mul_self_eq_zero.mp hsq0
  have hunion : (⋃ k : ℕ, A k) = Set.univ \ {(0 : LcVilenkinGroup p)} := by
    ext z
    simp only [A, Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨k, _, hnot⟩ rfl; exact hnot (nhdSubgroup p (k : ℤ)).zero_mem
    · intro hne
      rcases z.exists_lower_bound with ⟨l₁, hl₁⟩
      have hex : ∃ l₂ : ℤ, z l₂ ≠ 0 := by
        by_contra hAll; push Not at hAll; apply hne; ext j; exact hAll j
      rcases hex with ⟨l₂, hl₂⟩
      refine ⟨max (-l₁ + 1).toNat l₂.toNat, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_nhdSubgroup_iff]; exact fun j hj ↦ hl₁ j (by omega)
      · rw [SetLike.mem_coe, mem_nhdSubgroup_iff]; push Not; exact ⟨l₂, by omega, hl₂⟩
  have hae_A : ∀ k : ℕ, ∀ᵐ ξ ∂lcVilenkinHaar p hp,
      ξ ∈ A k → (Fhat : LcVilenkinGroup p → ℂ) ξ = 0 := fun k ↦ by
    have h0 : ∫⁻ ξ, (A k).indicator (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ) ξ
        ∂lcVilenkinHaar p hp = 0 := by
      rw [lintegral_indicator (hA_meas k)]; exact hA_zero k
    filter_upwards [(lintegral_eq_zero_iff'
      ((Lp.aestronglyMeasurable Fhat).eNorm.indicator (hA_meas k))).mp h0] with ξ hξ hmem
    rwa [Pi.zero_apply, Set.indicator_of_mem hmem, eNorm_eq_zero] at hξ
  have hae_zero : (Fhat : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] 0 := by
    filter_upwards [ae_all_iff.mpr hae_A,
      measure_eq_zero_iff_ae_notMem.mp (lcVilenkinHaar_singleton_zero hp)] with ξ hξ hne0
    have hmem : ξ ∈ ⋃ k : ℕ, A k := by rw [hunion]; exact ⟨trivial, hne0⟩
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩; exact hξ k hk
  have hFhat0 : Fhat = 0 := Lp.ext (hae_zero.trans (Lp.coeFn_zero ℂ 2 _).symm)
  exact (plancherelEquiv p hp).injective (hFhat0.trans (map_zero _).symm)

private theorem complex_norm_sub_mul_sq_add (u₀ z Φ₀ : ℂ) :
    ‖u₀ - z * Φ₀‖ ^ 2 + ‖z‖ ^ 2 * (1 - ‖Φ₀‖ ^ 2) =
      ‖u₀‖ ^ 2 * (1 - ‖Φ₀‖ ^ 2) + ‖u₀ * star Φ₀ - z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem lintegral_fourierMulIsometry_sub_of_support_cosetSet_zero {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (u : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hu : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∉ cosetSet p 0 → (u : LcVilenkinGroup p → ℂ) ω = 0)
    (m₁ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) :
    ENNReal.ofReal (‖u - fourierMulIsometry p hp φ horth m₁‖ ^ 2) =
      ∫⁻ g, (ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2 *
          (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2)) +
        ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g) *
          star ((plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)) -
          (m₁ : Vilenkin.Group (constBase p) → ℂ) g‖ ^ 2))
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) := by
  classical
  set Φ := plancherelEquiv p hp φ
  set w := fourierMulIsometry p hp φ horth m₁
  have hce0 : ∀ g, cosetEmbed p 0 g = ofVilenkinGroup p g := fun g ↦ by
    rw [cosetEmbed_apply, hElem_zero, zero_add]
  rw [← lintegral_enorm_sq_Lp (u - w),
    lintegral_lcVilenkinHaar_aemeasurable hp ((Lp.aestronglyMeasurable (u - w)).eNorm.pow_const 2)]
  have hae_sub : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      ∀ α : ℕ, ((u - w : Lp ℂ 2 _) : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) =
        (u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) -
          (m₁ : Vilenkin.Group (constBase p) → ℂ) g *
            (Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) := by
    have h1 : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        ((u - w : Lp ℂ 2 _) : LcVilenkinGroup p → ℂ) ω =
          (u : LcVilenkinGroup p → ℂ) ω -
            (m₁ : Vilenkin.Group (constBase p) → ℂ) (toVilenkinGroup p ω) *
              (Φ : LcVilenkinGroup p → ℂ) ω := by
      filter_upwards [Lp.coeFn_sub u w, coeFn_fourierMulIsometry hp φ horth m₁] with ω hω₁ hω₂
      rw [hω₁, Pi.sub_apply, hω₂]
    filter_upwards [ae_all_iff.mpr ((ae_lcVilenkinHaar_iff_all_cosetEmbed hp).mp h1)] with g hg α
    rw [hg α, toVilenkinGroup_cosetEmbed]
  have hae_u0 : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      ∀ α : ℕ, α ≠ 0 → (u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) = 0 := by
    filter_upwards [ae_all_iff.mpr ((ae_lcVilenkinHaar_iff_all_cosetEmbed hp).mp hu)]
      with g hg α hα
    refine hg α ?_
    rw [mem_cosetSet_iff, natLambda_cosetEmbed hp]; exact hα
  refine lintegral_congr_ae ?_
  filter_upwards [hae_sub, hae_u0, (orthonormal_translateL2_hElem_iff_tsum hp φ).mp horth]
    with g hg_sub hg_u0 hg_sum
  have hΦ0_le : ‖(Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2 ≤ 1 := by
    have hle : ENNReal.ofReal
        (‖(Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p 0 g)‖ ^ 2) ≤ 1 := by
      rw [← hg_sum]
      exact le_tsum (fun β ↦ ENNReal.ofReal
        (‖(Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ ^ 2)) 0
    rwa [hce0, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
  have hsplit_Φ := tsum_eq_add_tsum_ite
    (f := fun α : ℕ ↦ ENNReal.ofReal (‖(Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p α g)‖ ^ 2)) 0
  rw [hg_sum, hce0] at hsplit_Φ
  have h1 : (1 : ℝ≥0∞) =
      ENNReal.ofReal (‖(Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2) +
        ENNReal.ofReal (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sub_nonneg.mpr hΦ0_le), add_sub_cancel,
      ENNReal.ofReal_one]
  rw [h1] at hsplit_Φ
  have htail_Φ := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsplit_Φ.symm
  have hterm : ∀ α : ℕ,
      ‖((u - w : Lp ℂ 2 _) : LcVilenkinGroup p → ℂ) (cosetEmbed p α g)‖ₑ ^ 2 =
      ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) -
        (m₁ : Vilenkin.Group (constBase p) → ℂ) g *
          (Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p α g)‖ ^ 2) := fun α ↦ by
    rw [hg_sub α, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hterm]
  rw [tsum_eq_add_tsum_ite (f := fun α : ℕ ↦ ENNReal.ofReal
    (‖(u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) -
      (m₁ : Vilenkin.Group (constBase p) → ℂ) g *
        (Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p α g)‖ ^ 2)) 0, hce0]
  have htail_u :
      (∑' x : ℕ, @ite ℝ≥0∞ (x = 0) (Classical.propDecidable (x = 0)) 0
        (ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) (cosetEmbed p x g) -
          (m₁ : Vilenkin.Group (constBase p) → ℂ) g *
            (Φ : LcVilenkinGroup p → ℂ) (cosetEmbed p x g)‖ ^ 2))) =
      ENNReal.ofReal (‖(m₁ : Vilenkin.Group (constBase p) → ℂ) g‖ ^ 2) *
        ENNReal.ofReal (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2) := by
    rw [← htail_Φ, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun α ↦ ?_
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte, mul_zero]
    · simp only [hα, ↓reduceIte, hg_u0 α hα, zero_sub, norm_neg, norm_mul, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _)]
  rw [htail_u, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hΦ0_le)),
    complex_norm_sub_mul_sq_add,
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hΦ0_le)) (sq_nonneg _)]

private theorem lintegral_ofVilenkinGroup_sub_sq_eq_of_support_cosetSet_zero {p : ℕ} (hp : 2 ≤ p)
    (φ u : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hu : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∉ cosetSet p 0 → (u : LcVilenkinGroup p → ℂ) ω = 0) :
    ∫⁻ g, ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2 *
        (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ ^ 2))
      ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) =
    ∫⁻ ω, ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
        (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2))
      ∂lcVilenkinHaar p hp := by
  set Φ := plancherelEquiv p hp φ
  have hae_m : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
        (1 - ‖(Φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2))) (lcVilenkinHaar p hp) :=
    (((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const 2).mul
      (aemeasurable_const.sub
        ((Lp.aestronglyMeasurable Φ).norm.aemeasurable.pow_const 2))).ennreal_ofReal
  rw [lintegral_lcVilenkinHaar_aemeasurable hp hae_m]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr ((ae_lcVilenkinHaar_iff_all_cosetEmbed hp).mp hu)] with g hg
  rw [tsum_eq_single 0]
  · rw [cosetEmbed_apply, hElem_zero, zero_add]
  · intro α hα
    have hu0 : (u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g) = 0 := by
      refine hg α ?_; rw [mem_cosetSet_iff, natLambda_cosetEmbed hp]; exact hα
    rw [hu0, norm_zero, sq, zero_mul, zero_mul, ENNReal.ofReal_zero]

private theorem le_ofReal_norm_sub_fourierMulIsometry_sq {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (u : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hu : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∉ cosetSet p 0 → (u : LcVilenkinGroup p → ℂ) ω = 0)
    (m₁ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))) :
    ∫⁻ ω, ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
        (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2))
      ∂lcVilenkinHaar p hp ≤
    ENNReal.ofReal (‖u - fourierMulIsometry p hp φ horth m₁‖ ^ 2) := by
  rw [← lintegral_ofVilenkinGroup_sub_sq_eq_of_support_cosetSet_zero hp φ u hu,
    lintegral_fourierMulIsometry_sub_of_support_cosetSet_zero hp horth u hu m₁]
  exact lintegral_mono fun g ↦ le_self_add

private theorem exists_fourierMulIsometry_norm_sub_sq_eq {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (u : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hu : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∉ cosetSet p 0 → (u : LcVilenkinGroup p → ℂ) ω = 0) :
    ∃ m₀ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)),
      ENNReal.ofReal (‖u - fourierMulIsometry p hp φ horth m₀‖ ^ 2) =
        ∫⁻ ω, ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
            (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2))
          ∂lcVilenkinHaar p hp := by
  let μU := Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)
  set Φ := plancherelEquiv p hp φ
  have hce0 : cosetEmbed p 0 = ofVilenkinGroup p := by
    ext g : 1; rw [cosetEmbed_apply, hElem_zero, zero_add]
  have hqmp0 : QuasiMeasurePreserving (ofVilenkinGroup p) μU (lcVilenkinHaar p hp) := by
    rw [← hce0]; exact quasiMeasurePreserving_cosetEmbed hp 0
  let m₀_fn : Vilenkin.Group (constBase p) → ℂ := fun g ↦
    (u : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g) *
      star ((Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g))
  have hm₀_meas : AEStronglyMeasurable m₀_fn μU :=
    ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hqmp0).mul
      ((Lp.aestronglyMeasurable Φ).comp_quasiMeasurePreserving hqmp0).star
  have hm₀_Lp : MemLp m₀_fn 2 μU := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm₀_meas,
      eLpNorm', ENNReal.toReal_ofNat, one_div]
    have hle : ∫⁻ g, ‖m₀_fn g‖ₑ ^ (2 : ℝ) ∂μU ≤
        ∫⁻ ω, ‖(u : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2 ∂lcVilenkinHaar p hp := by
      rw [lintegral_lcVilenkinHaar_aemeasurable hp
        ((Lp.aestronglyMeasurable u).eNorm.pow_const 2)]
      refine lintegral_mono_ae ?_
      filter_upwards [hqmp0.ae (ae_norm_plancherelEquiv_le_one_of_orthonormal hp horth)]
        with g hg
      have h1 : ‖m₀_fn g‖ₑ ^ (2 : ℝ) ≤
          ‖(u : LcVilenkinGroup p → ℂ) (cosetEmbed p 0 g)‖ₑ ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, hce0]
        refine pow_le_pow_left' ?_ 2
        dsimp [m₀_fn]
        rw [eNorm_mul, RCLike.eNorm_conj]
        have hg' : ‖(Φ : LcVilenkinGroup p → ℂ) (ofVilenkinGroup p g)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hg
        exact mul_le_of_le_one_right' hg'
      exact h1.trans (le_tsum (fun α ↦
        ‖(u : LcVilenkinGroup p → ℂ) (cosetEmbed p α g)‖ₑ ^ 2) 0)
    rw [lintegral_enorm_sq_Lp u] at hle
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  refine ⟨hm₀_Lp.toLp m₀_fn, ?_⟩
  rw [lintegral_fourierMulIsometry_sub_of_support_cosetSet_zero hp horth u hu (hm₀_Lp.toLp m₀_fn),
    ← lintegral_ofVilenkinGroup_sub_sq_eq_of_support_cosetSet_zero hp φ u hu]
  refine lintegral_congr_ae ?_
  filter_upwards [hm₀_Lp.coeFn_toLp] with g hg
  rw [hg]; dsimp [m₀_fn, Φ]; simp

private theorem mraSubspace_approx_of_support_nhdSubgroup {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) {k j : ℕ} (hkj : k ≤ j)
    (hf_supp : ∀ᵐ ξ ∂lcVilenkinHaar p hp,
      ξ ∉ (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)) →
        (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ = 0) :
    (∃ h ∈ mraSubspace p hp φ (j : ℤ),
      ENNReal.ofReal (‖f - h‖ ^ 2) =
        ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
            (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
              (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
          ∂lcVilenkinHaar p hp) ∧
    (∀ v ∈ mraSubspace p hp φ (j : ℤ),
      ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
          (1 - ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
            (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
        ∂lcVilenkinHaar p hp ≤
      ENNReal.ofReal (‖f - v‖ ^ 2)) := by
  set Fhat := plancherelEquiv p hp f
  set Φ := plancherelEquiv p hp φ
  set u := dilateL2 p hp (j : ℤ) Fhat
  have hu_supp : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∉ cosetSet p 0 → (u : LcVilenkinGroup p → ℂ) ω = 0 := by
    filter_upwards [coeFn_dilateL2 hp (j : ℤ) Fhat,
      (quasiMeasurePreserving_dilate hp (j : ℤ)).ae hf_supp] with ω hω₁ hω₂ hnot
    have hnot_nhd : dilate p (j : ℤ) ω ∉
        (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)) := by
      intro hmem
      have hmem_j : dilate p (j : ℤ) ω ∈ nhdSubgroup p (-(j : ℤ)) :=
        nhdSubgroup_antitone p (by omega : -(j : ℤ) ≤ -(k : ℤ)) hmem
      rw [mem_nhdSubgroup_dilate_iff, neg_add_cancel, ← unitSubgroup_def,
        ← SetLike.mem_coe, ← cosetSet_zero hp] at hmem_j
      exact hnot hmem_j
    rw [hω₁, hω₂ hnot_nhd, mul_zero]
  have hchg : ∫⁻ ω, ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
        (1 - ‖(Φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2)) ∂lcVilenkinHaar p hp =
      ∫⁻ ξ, ENNReal.ofReal (‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
        (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
        ∂lcVilenkinHaar p hp := by
    let G : LcVilenkinGroup p → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
        (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
    have hG_meas : AEMeasurable G
        (Measure.map (dilate p (j : ℤ)) (lcVilenkinHaar p hp)) := by
      rw [lcVilenkinHaar_map_dilate hp (j : ℤ)]
      exact ((((Lp.aestronglyMeasurable Fhat).norm.aemeasurable.pow_const 2).mul
        (aemeasurable_const.sub (((Lp.aestronglyMeasurable Φ).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_dilate hp (-(j : ℤ)))).norm.aemeasurable.pow_const
          2))).ennreal_ofReal).smul_measure _
    have hmap := lintegral_map' hG_meas (measurable_dilate p (j : ℤ)).aemeasurable
    rw [lcVilenkinHaar_map_dilate hp (j : ℤ), lintegral_smul_measure, smul_eq_mul,
      ENNReal.zpow_neg, zpow_natCast] at hmap
    have hpj_ne0 : (p : ℝ≥0∞) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega))
    have hpj_top : (p : ℝ≥0∞) ^ j ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
    have hae_u : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        ENNReal.ofReal (‖(u : LcVilenkinGroup p → ℂ) ω‖ ^ 2 *
          (1 - ‖(Φ : LcVilenkinGroup p → ℂ) ω‖ ^ 2)) =
        ((p : ℝ≥0∞) ^ j) * G (dilate p (j : ℤ) ω) := by
      filter_upwards [coeFn_dilateL2 hp (j : ℤ) Fhat] with ω hω
      dsimp [G]
      rw [hω, norm_mul, mul_pow, mul_assoc,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, enorm_dilateScale_sq hp (j : ℤ), zpow_natCast,
        ← dilate_add, neg_add_cancel, dilate_zero]
    rw [lintegral_congr_ae hae_u, lintegral_const_mul' _ _ hpj_top, ← hmap,
      ENNReal.mul_inv_cancel_left hpj_ne0 hpj_top]
  have hnorm_eq : ∀ m₀ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)),
      ‖f - dilateL2 p hp (j : ℤ)
        ((plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀))‖ =
      ‖u - fourierMulIsometry p hp φ horth m₀‖ := fun m₀ ↦ by
    have h1 : dilateL2 p hp (-(j : ℤ))
        (f - dilateL2 p hp (j : ℤ)
          ((plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀))) =
        dilateL2 p hp (-(j : ℤ)) f -
          (plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀) := by
      rw [map_sub, ← dilateL2_symm, LinearIsometryEquiv.symm_apply_apply]
    have h2 : plancherelEquiv p hp
        (dilateL2 p hp (-(j : ℤ)) f -
          (plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀)) =
        u - fourierMulIsometry p hp φ horth m₀ := by
      rw [map_sub, plancherelEquiv_dilateL2, neg_neg,
        LinearIsometryEquiv.apply_symm_apply]
    rw [← (dilateL2 p hp (-(j : ℤ))).norm_map, h1, ← (plancherelEquiv p hp).norm_map, h2]
  constructor
  · rcases exists_fourierMulIsometry_norm_sub_sq_eq hp horth u hu_supp with ⟨m₀, hm₀⟩
    refine ⟨dilateL2 p hp (j : ℤ)
      ((plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀)), ?_, ?_⟩
    · have h0 : (plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₀) ∈
          mraSubspace p hp φ 0 :=
        (mem_mraSubspace_zero_iff_exists_fourierMulIsometry hp horth _).mpr
          ⟨m₀, LinearIsometryEquiv.apply_symm_apply _ _⟩
      simpa using dilateL2_mem_mraSubspace hp φ (j : ℤ) 0 h0
    · rw [hnorm_eq m₀, hm₀, hchg]
  · intro v hv
    have hv0 : dilateL2 p hp (-(j : ℤ)) v ∈ mraSubspace p hp φ 0 := by
      have h := dilateL2_mem_mraSubspace hp φ (-(j : ℤ)) (j : ℤ) hv
      rwa [neg_add_cancel] at h
    rcases (mem_mraSubspace_zero_iff_exists_fourierMulIsometry hp horth _).mp hv0 with ⟨m₁, hm₁⟩
    have hv_eq : v = dilateL2 p hp (j : ℤ)
        ((plancherelEquiv p hp).symm (fourierMulIsometry p hp φ horth m₁)) := by
      rw [← hm₁, LinearIsometryEquiv.symm_apply_apply,
        ← dilateL2_symm, LinearIsometryEquiv.apply_symm_apply]
    rw [hv_eq, hnorm_eq m₁, ← hchg]
    exact le_ofReal_norm_sub_fourierMulIsometry_sq hp horth u hu_supp m₁

theorem topologicalClosure_iSup_mraSubspace_eq_top_iff {p : ℕ} (hp : 2 ≤ p)
    {φ : Lp ℂ 2 (lcVilenkinHaar p hp)}
    (horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) φ))
    (hmono : ∀ j : ℤ, mraSubspace p hp φ j ≤ mraSubspace p hp φ (j + 1)) :
    (⨆ j : ℤ, mraSubspace p hp φ j).topologicalClosure = ⊤ ↔
      ∀ᵐ ω ∂lcVilenkinHaar p hp,
        Filter.Tendsto
          (fun j : ℕ ↦ ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
            (dilate p (-(j : ℤ)) ω)‖) Filter.atTop (𝓝 1) := by
  set Φ := plancherelEquiv p hp φ
  have hmono_le : ∀ {j₁ j₂ : ℤ}, j₁ ≤ j₂ →
      mraSubspace p hp φ j₁ ≤ mraSubspace p hp φ j₂ := fun hle ↦
    monotone_int_of_le_succ hmono hle
  have hle1_all : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ∀ j : ℕ, ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω)‖ ≤ 1 :=
    ae_all_iff.mpr fun j ↦
      (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae
        (ae_norm_plancherelEquiv_le_one_of_orthonormal hp horth)
  have hnhd_fin : ∀ k : ℕ,
      lcVilenkinHaar p hp (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)) < ∞ := fun k ↦ by
    have hnhd_eq : (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)) =
        ⋃ α ∈ Finset.range (p ^ k), cosetSet p α := by
      ext ξ; simp only [Set.mem_iUnion, Finset.mem_range, SetLike.mem_coe,
        mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp k, mem_cosetSet_iff]
      exact ⟨fun h ↦ ⟨natLambda p ξ, h, rfl⟩, fun ⟨α, hα, hEq⟩ ↦ hEq ▸ hα⟩
    rw [hnhd_eq]
    exact (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun α _ ↦ by
        rw [lcVilenkinHaar_cosetSet hp]; exact ENNReal.one_lt_top)
  let Φm := (Lp.aestronglyMeasurable Φ).norm.mk (fun ω ↦ ‖(Φ : LcVilenkinGroup p → ℂ) ω‖)
  have hΦm_meas : Measurable Φm := (Lp.aestronglyMeasurable Φ).norm.measurable_mk
  have hΦm_ae : (fun ω ↦ ‖(Φ : LcVilenkinGroup p → ℂ) ω‖) =ᵐ[lcVilenkinHaar p hp] Φm :=
    (Lp.aestronglyMeasurable Φ).norm.ae_eq_mk
  have hnorm_mono_U : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      ω ∈ unitSubgroup p →
        ‖(Φ : LcVilenkinGroup p → ℂ) ω‖ ≤ ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-1) ω)‖ := by
    let B' : Set (LcVilenkinGroup p) :=
      {ω | 0 ≤ Φm (dilate p (-1) ω) ∧ Φm (dilate p (-1) ω) < Φm ω ∧ Φm ω ≤ 1}
    have hB'_meas : MeasurableSet B' :=
      (measurableSet_le measurable_const (hΦm_meas.comp (measurable_dilate p (-1)))).inter
        ((measurableSet_lt (hΦm_meas.comp (measurable_dilate p (-1))) hΦm_meas).inter
          (measurableSet_le hΦm_meas measurable_const))
    let S₀ : Set (LcVilenkinGroup p) := B' ∩ (nhdSubgroup p 0 : Set (LcVilenkinGroup p))
    have hS₀_meas : MeasurableSet S₀ := hB'_meas.inter (measurableSet_nhdSubgroup p 0)
    have hmemLp : MemLp (S₀.indicator (fun _ : LcVilenkinGroup p ↦ (1 : ℂ))) 2
        (lcVilenkinHaar p hp) := by
      have : IsFiniteMeasure ((lcVilenkinHaar p hp).restrict S₀) := ⟨by
        rw [Measure.restrict_apply_univ]
        refine lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_
        have h0 := hnhd_fin 0; simpa only [Nat.cast_zero, neg_zero] using h0⟩
      rw [memLp_indicator_iff_restrict hS₀_meas.nullMeasurableSet]
      exact MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by simp)
    set f := (plancherelEquiv p hp).symm (hmemLp.toLp (S₀.indicator (fun _ ↦ (1 : ℂ))))
    have hf_hat : (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ)
        =ᵐ[lcVilenkinHaar p hp] S₀.indicator (fun _ ↦ (1 : ℂ)) := by
      dsimp [f]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hmemLp.coeFn_toLp
    have hf_supp : ∀ᵐ ξ ∂lcVilenkinHaar p hp,
        ξ ∉ (nhdSubgroup p (-(0 : ℕ) : ℤ) : Set (LcVilenkinGroup p)) →
          (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ = 0 := by
      filter_upwards [hf_hat] with ξ hξ hnot
      rw [hξ, Set.indicator_of_notMem fun hS ↦ hnot (by simpa using hS.2)]
    obtain ⟨⟨h, hh_mem, hh_eq⟩, _⟩ :=
      mraSubspace_approx_of_support_nhdSubgroup hp horth f (le_refl 0) hf_supp
    obtain ⟨_, hle_next⟩ :=
      mraSubspace_approx_of_support_nhdSubgroup hp horth f (Nat.le_succ 0) hf_supp
    have hhh := (hle_next h (hmono 0 hh_mem)).trans hh_eq.le
    have hcongr : ∀ m : ℕ,
        ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
            (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(m : ℤ)) ξ)‖ ^ 2))
          ∂lcVilenkinHaar p hp =
        ∫⁻ ξ in S₀, ENNReal.ofReal (1 - Φm (dilate p (-(m : ℤ)) ξ) ^ 2)
          ∂lcVilenkinHaar p hp := fun m ↦ by
      rw [← lintegral_indicator hS₀_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [hf_hat, (quasiMeasurePreserving_dilate hp (-(m : ℤ))).ae hΦm_ae]
        with ξ hξ hΦξ
      by_cases hξS : ξ ∈ S₀
      · rw [hξ, Set.indicator_of_mem hξS, Set.indicator_of_mem hξS, norm_one, one_pow, one_mul]
        exact congrArg (fun t ↦ ENNReal.ofReal (1 - t ^ 2)) hΦξ
      · rw [hξ, Set.indicator_of_notMem hξS, Set.indicator_of_notMem hξS, norm_zero, sq,
          zero_mul, zero_mul, ENNReal.ofReal_zero]
    rw [hcongr 1, hcongr 0] at hhh
    simp only [Nat.cast_zero, neg_zero, dilate_zero, Nat.cast_one] at hhh
    have hsum_eq :
        ∫⁻ ξ in S₀, ENNReal.ofReal (1 - Φm ξ ^ 2) ∂lcVilenkinHaar p hp +
        ∫⁻ ξ in S₀, ENNReal.ofReal (Φm ξ ^ 2 - Φm (dilate p (-1) ξ) ^ 2) ∂lcVilenkinHaar p hp =
        ∫⁻ ξ in S₀, ENNReal.ofReal (1 - Φm (dilate p (-1) ξ) ^ 2) ∂lcVilenkinHaar p hp := by
      have hm1 : Measurable (fun ξ ↦ ENNReal.ofReal (1 - Φm ξ ^ 2)) :=
        (measurable_const.sub (hΦm_meas.pow_const 2)).ennreal_ofReal
      rw [← lintegral_add_left hm1]
      refine setLIntegral_congr_fun hS₀_meas fun ξ hξ ↦ ?_
      rcases hξ.1 with ⟨h0le, hlt, hle1⟩
      rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
      congr 1; ring
    have hfin0 : ∫⁻ ξ in S₀, ENNReal.ofReal (1 - Φm ξ ^ 2) ∂lcVilenkinHaar p hp ≠ ∞ := by
      have hle : ∫⁻ ξ in S₀, ENNReal.ofReal (1 - Φm ξ ^ 2) ∂lcVilenkinHaar p hp ≤
          ∫⁻ _ in S₀, (1 : ℝ≥0∞) ∂lcVilenkinHaar p hp :=
        lintegral_mono fun ξ ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (Φm ξ)])
      rw [setLIntegral_const, one_mul] at hle
      have h0 : lcVilenkinHaar p hp (nhdSubgroup p 0 : Set (LcVilenkinGroup p)) < ∞ := by
        have := hnhd_fin 0; simpa only [Nat.cast_zero, neg_zero] using this
      exact ne_top_of_le_ne_top (lt_of_le_of_lt (measure_mono Set.inter_subset_right) h0).ne hle
    have hdiff0 : ∫⁻ ξ in S₀, ENNReal.ofReal (Φm ξ ^ 2 - Φm (dilate p (-1) ξ) ^ 2)
        ∂lcVilenkinHaar p hp = 0 := by
      rw [← hsum_eq] at hhh
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfin0).mp (by simpa using hhh))
    have hS₀_null : lcVilenkinHaar p hp S₀ = 0 := by
      have hm_diff : Measurable (fun ξ ↦ ENNReal.ofReal (Φm ξ ^ 2 - Φm (dilate p (-1) ξ) ^ 2)) :=
        ((hΦm_meas.pow_const 2).sub
          ((hΦm_meas.comp (measurable_dilate p (-1))).pow_const 2)).ennreal_ofReal
      have hae0 := (setLIntegral_eq_zero_iff hS₀_meas hm_diff).mp hdiff0
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae0] with ξ hξ hmem
      have h0 := hξ hmem
      rw [ENNReal.ofReal_eq_zero] at h0
      rcases hmem.1 with ⟨h0le, hlt, _⟩
      nlinarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS₀_null, hΦm_ae,
      (quasiMeasurePreserving_dilate hp (-1)).ae hΦm_ae,
      ae_norm_plancherelEquiv_le_one_of_orthonormal hp horth] with ω hnot h1 h2 hle1 hωU
    by_contra hlt; push Not at hlt
    apply hnot
    refine ⟨⟨?_, ?_, ?_⟩, by rwa [SetLike.mem_coe, ← unitSubgroup_def]⟩
    · rw [← h2]; exact norm_nonneg _
    · rwa [← h1, ← h2]
    · rwa [← h1]
  have hmono_tail : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ j : ℕ,
      dilate p (-(j : ℤ)) ω ∈ unitSubgroup p →
        ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω)‖ ≤
          ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + 1 : ℕ) : ℤ)) ω)‖ := by
    filter_upwards [ae_all_iff.mpr fun j : ℕ ↦
      (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae hnorm_mono_U] with ω hω j hjU
    have hdil : dilate p (-((j + 1 : ℕ) : ℤ)) ω = dilate p (-1) (dilate p (-(j : ℤ)) ω) := by
      rw [← dilate_add]; congr 2; omega
    rw [hdil]; exact hω j hjU
  constructor
  · intro hdense
    have hlim_zero : ∀ k : ℕ,
        Filter.Tendsto
          (fun j : ℕ ↦ ∫⁻ ω in (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p)),
            ENNReal.ofReal (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω)‖ ^ 2)
            ∂lcVilenkinHaar p hp) Filter.atTop (𝓝 0) := fun k ↦ by
      set S : Set (LcVilenkinGroup p) := (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))
      have hS_meas : MeasurableSet S := measurableSet_nhdSubgroup p (-(k : ℤ))
      have hmemLp : MemLp (S.indicator (fun _ : LcVilenkinGroup p ↦ (1 : ℂ))) 2
          (lcVilenkinHaar p hp) := by
        have : IsFiniteMeasure ((lcVilenkinHaar p hp).restrict S) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hnhd_fin k⟩
        rw [memLp_indicator_iff_restrict hS_meas.nullMeasurableSet]
        exact MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by simp)
      set f := (plancherelEquiv p hp).symm (hmemLp.toLp (S.indicator (fun _ ↦ (1 : ℂ))))
      have hf_hat : (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ)
          =ᵐ[lcVilenkinHaar p hp] S.indicator (fun _ ↦ (1 : ℂ)) := by
        dsimp [f]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hmemLp.coeFn_toLp
      have hf_supp : ∀ᵐ ξ ∂lcVilenkinHaar p hp,
          ξ ∉ S → (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ = 0 := by
        filter_upwards [hf_hat] with ξ hξ hnot; rw [hξ, Set.indicator_of_notMem hnot]
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      let δ : ℝ := (min ε 1).toReal
      have hδ_pos : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
        (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
      have hδ_le : ENNReal.ofReal δ ≤ ε := by
        dsimp [δ]
        rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne]
        exact min_le_left _ _
      have hf_mem : f ∈ closure ((⨆ j : ℤ, mraSubspace p hp φ j : Submodule ℂ _) :
          Set (Lp ℂ 2 (lcVilenkinHaar p hp))) := by
        change f ∈ (⨆ j : ℤ, mraSubspace p hp φ j).topologicalClosure
        rw [hdense]; trivial
      rw [Metric.mem_closure_iff] at hf_mem
      rcases hf_mem (Real.sqrt δ) (Real.sqrt_pos.mpr hδ_pos) with ⟨v, hv_sup, hv_dist⟩
      have hdir : Directed (· ≤ ·) (mraSubspace p hp φ) := fun i j ↦
        ⟨max i j, hmono_le (le_max_left i j), hmono_le (le_max_right i j)⟩
      rcases (Submodule.mem_iSup_of_directed (mraSubspace p hp φ) hdir).mp hv_sup with
        ⟨j₀, hv_j₀⟩
      rw [Filter.eventually_atTop]
      refine ⟨max k j₀.toNat, fun j hj ↦ ?_⟩
      have hv_j : v ∈ mraSubspace p hp φ (j : ℤ) :=
        hmono_le (by omega : j₀ ≤ (j : ℤ)) hv_j₀
      obtain ⟨_, hle_v⟩ := mraSubspace_approx_of_support_nhdSubgroup hp horth f
        (le_trans (le_max_left _ _) hj) hf_supp
      have hcongr : ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
            (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
          ∂lcVilenkinHaar p hp =
        ∫⁻ ω in S, ENNReal.ofReal (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω)‖ ^ 2)
          ∂lcVilenkinHaar p hp := by
        rw [← lintegral_indicator hS_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [hf_hat] with ξ hξ
        by_cases hξS : ξ ∈ S
        · rw [hξ, Set.indicator_of_mem hξS, Set.indicator_of_mem hξS, norm_one, one_pow, one_mul]
        · rw [hξ, Set.indicator_of_notMem hξS, Set.indicator_of_notMem hξS, norm_zero, sq,
            zero_mul, zero_mul, ENNReal.ofReal_zero]
      rw [← hcongr]
      refine (hle_v v hv_j).trans ?_
      rw [dist_eq_norm] at hv_dist
      have hsq_le : ‖f - v‖ ^ 2 ≤ δ := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hv_dist.le 2
        rwa [Real.sq_sqrt hδ_pos.le] at h1
      exact (ENNReal.ofReal_le_ofReal hsq_le).trans hδ_le
    have hae_on_nhd : ∀ k : ℕ, ∀ᵐ ω ∂lcVilenkinHaar p hp,
        ω ∈ nhdSubgroup p (-(k : ℤ)) →
          Filter.Tendsto (fun j : ℕ ↦ ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω)‖)
            Filter.atTop (𝓝 1) := fun k ↦ by
      set S : Set (LcVilenkinGroup p) := (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))
      have hS_meas : MeasurableSet S := measurableSet_nhdSubgroup p (-(k : ℤ))
      let g_seq (j : ℕ) (ω : LcVilenkinGroup p) : ℝ≥0∞ :=
        S.indicator (fun ω ↦ ENNReal.ofReal (1 - Φm (dilate p (-((j + k : ℕ) : ℤ)) ω) ^ 2)) ω
      have hg_meas : ∀ j, Measurable (g_seq j) := fun j ↦
        (measurable_const.sub ((hΦm_meas.comp
          (measurable_dilate p (-((j + k : ℕ) : ℤ)))).pow_const 2)).ennreal_ofReal.indicator
          hS_meas
      have hg_int : ∀ j, ∫⁻ ω, g_seq j ω ∂lcVilenkinHaar p hp =
          ∫⁻ ω in S, ENNReal.ofReal (1 - ‖(Φ : LcVilenkinGroup p → ℂ)
            (dilate p (-((j + k : ℕ) : ℤ)) ω)‖ ^ 2) ∂lcVilenkinHaar p hp := fun j ↦ by
        rw [lintegral_indicator hS_meas]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [(quasiMeasurePreserving_dilate hp (-((j + k : ℕ) : ℤ))).ae hΦm_ae]
          with ω hω
        exact congrArg (fun t ↦ ENNReal.ofReal (1 - t ^ 2)) hω.symm
      have hlim_g : Filter.Tendsto (fun j : ℕ ↦ ∫⁻ ω, g_seq j ω ∂lcVilenkinHaar p hp)
          Filter.atTop (𝓝 0) := by
        simp_rw [hg_int]
        exact (hlim_zero k).comp (Filter.tendsto_add_atTop_nat k)
      have hinf_int : ∫⁻ ω, (⨅ j : ℕ, g_seq j ω) ∂lcVilenkinHaar p hp = 0 := by
        refine nonpos_iff_eq_zero.mp ?_
        exact ge_of_tendsto hlim_g (Filter.Eventually.of_forall fun j ↦
          lintegral_mono fun ω ↦ iInf_le (fun i ↦ g_seq i ω) j)
      have hinf_ae : ∀ᵐ ω ∂lcVilenkinHaar p hp, (⨅ j : ℕ, g_seq j ω) = 0 := by
        have h := (lintegral_eq_zero_iff (Measurable.iInf hg_meas)).mp hinf_int
        filter_upwards [h] with ω hω; exact hω
      filter_upwards [hinf_ae, hle1_all, hmono_tail,
        ae_all_iff.mpr fun j : ℕ ↦ (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae hΦm_ae]
        with ω hω_inf hω_le1 hω_mono hω_eq hωS
      have hmono_k : Monotone (fun j : ℕ ↦
          ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖) := by
        refine monotone_nat_of_le_succ fun j ↦ ?_
        have hmem_U : dilate p (-((j + k : ℕ) : ℤ)) ω ∈ unitSubgroup p := by
          rw [unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add]
          exact nhdSubgroup_antitone p (by omega : -((j + k : ℕ) : ℤ) ≤ -(k : ℤ)) hωS
        have hEq : -(((j + 1) + k : ℕ) : ℤ) = -(((j + k) + 1 : ℕ) : ℤ) := by omega
        rw [hEq]; exact hω_mono (j + k) hmem_U
      have hbdd : BddAbove (Set.range (fun j : ℕ ↦
          ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖)) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; exact hω_le1 (j + k)⟩
      set L := ⨆ j : ℕ, ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖
      have hL_le1 : L ≤ 1 := ciSup_le fun j ↦ hω_le1 (j + k)
      have hL_nonneg : 0 ≤ L := le_trans (norm_nonneg _) (le_ciSup hbdd 0)
      have htend_L : Filter.Tendsto (fun j : ℕ ↦
          ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖)
          Filter.atTop (𝓝 L) := tendsto_atTop_ciSup hmono_k hbdd
      have hL_eq1 : L = 1 := by
        by_contra hne
        have hL_lt1 : L < 1 := lt_of_le_of_ne hL_le1 hne
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - L ^ 2) :=
          ENNReal.ofReal_pos.mpr (by nlinarith)
        have hle_inf : ENNReal.ofReal (1 - L ^ 2) ≤ ⨅ j : ℕ, g_seq j ω := by
          refine le_iInf fun j ↦ ?_
          change ENNReal.ofReal (1 - L ^ 2) ≤
            S.indicator (fun ω ↦ ENNReal.ofReal (1 - Φm (dilate p (-((j + k : ℕ) : ℤ)) ω) ^ 2)) ω
          rw [Set.indicator_of_mem hωS]
          have hj_eq : ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖ =
              Φm (dilate p (-((j + k : ℕ) : ℤ)) ω) := hω_eq (j + k)
          rw [← hj_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          have hj_leL : ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω)‖ ≤ L :=
            le_ciSup hbdd j
          nlinarith [norm_nonneg ((Φ : LcVilenkinGroup p → ℂ) (dilate p (-((j + k : ℕ) : ℤ)) ω))]
        rw [hω_inf] at hle_inf
        exact not_lt_of_ge hle_inf hpos
      rw [hL_eq1] at htend_L
      exact (Filter.tendsto_add_atTop_iff_nat k).mp htend_L
    filter_upwards [ae_all_iff.mpr hae_on_nhd] with ω hω
    rcases ω.exists_lower_bound with ⟨l₀, hl₀⟩
    refine hω (-l₀ + 1).toNat ?_
    rw [mem_nhdSubgroup_iff]; exact fun j hj ↦ hl₀ j (by omega)
  · intro htend
    rw [eq_top_iff]; intro f _
    change f ∈ closure ((⨆ j : ℤ, mraSubspace p hp φ j : Submodule ℂ _) :
      Set (Lp ℂ 2 (lcVilenkinHaar p hp)))
    rw [Metric.mem_closure_iff]
    intro ε hε
    set Fhat := plancherelEquiv p hp f
    have htail_zero : Filter.Tendsto
        (fun k : ℕ ↦ ∫⁻ ξ in (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
          ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ ^ 2 ∂lcVilenkinHaar p hp)
        Filter.atTop (𝓝 0) := by
      let Fm := (Lp.aestronglyMeasurable Fhat).eNorm.mk
        (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ)
      have hFm_meas : Measurable (fun ξ ↦ Fm ξ ^ 2) :=
        ((Lp.aestronglyMeasurable Fhat).eNorm.measurable_mk).pow_const 2
      have hFm_ae : (fun ξ ↦ ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ ^ 2)
          =ᵐ[lcVilenkinHaar p hp] fun ξ ↦ Fm ξ ^ 2 := by
        filter_upwards [(Lp.aestronglyMeasurable Fhat).eNorm.ae_eq_mk] with ξ hξ
        dsimp [Fm]; rw [hξ]
      have hcongr : ∀ k : ℕ,
          (∫⁻ ξ in (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))ᶜ,
            ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ ^ 2 ∂lcVilenkinHaar p hp) =
          ∫⁻ ξ, ((nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))ᶜ).indicator
            (fun ξ ↦ Fm ξ ^ 2) ξ ∂lcVilenkinHaar p hp := fun k ↦ by
        rw [lintegral_indicator (measurableSet_nhdSubgroup p (-(k : ℤ))).compl]
        exact lintegral_congr_ae (ae_restrict_of_ae hFm_ae)
      simp_rw [hcongr]
      have hdom : ∫⁻ ξ, Fm ξ ^ 2 ∂lcVilenkinHaar p hp ≠ ∞ := by
        rw [← lintegral_congr_ae hFm_ae, lintegral_enorm_sq_Lp]; exact ENNReal.ofReal_ne_top
      rw [← lintegral_zero (μ := lcVilenkinHaar p hp)]
      refine tendsto_lintegral_of_dominated_convergence (fun ξ ↦ Fm ξ ^ 2)
        (fun k ↦ hFm_meas.indicator (measurableSet_nhdSubgroup p (-(k : ℤ))).compl)
        (fun k ↦ ae_of_all _ fun ξ ↦ Set.indicator_le_self _ _ ξ) hdom (ae_of_all _ fun ξ ↦ ?_)
      rcases ξ.exists_lower_bound with ⟨l₀, hl₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := (-l₀ + 1).toNat) fun k hk ↦
        Set.indicator_of_notMem (not_not.mpr ?_) _
      rw [SetLike.mem_coe, mem_nhdSubgroup_iff]; exact fun j hj ↦ hl₀ j (by omega)
    have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos (half_pos hε))
    rcases (Filter.eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp htail_zero)
      (ENNReal.ofReal ((ε / 2) ^ 2)) hε2_pos)) with ⟨k, hk⟩
    have htail_k := hk k (le_refl k)
    set S : Set (LcVilenkinGroup p) := (nhdSubgroup p (-(k : ℤ)) : Set (LcVilenkinGroup p))
    have hS_meas : MeasurableSet S := measurableSet_nhdSubgroup p (-(k : ℤ))
    have hF_ind_Lp : MemLp (S.indicator (Fhat : LcVilenkinGroup p → ℂ)) 2 (lcVilenkinHaar p hp) :=
      (Lp.memLp Fhat).indicator hS_meas.nullMeasurableSet
    set fk := (plancherelEquiv p hp).symm (hF_ind_Lp.toLp (S.indicator (Fhat : LcVilenkinGroup p →
      ℂ)))
    have hfk_hat : (plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ)
        =ᵐ[lcVilenkinHaar p hp] S.indicator (Fhat : LcVilenkinGroup p → ℂ) := by
      dsimp [fk]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hF_ind_Lp.coeFn_toLp
    have hfk_supp : ∀ᵐ ξ ∂lcVilenkinHaar p hp,
        ξ ∉ S → (plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ) ξ = 0 := by
      filter_upwards [hfk_hat] with ξ hξ hnot; rw [hξ, Set.indicator_of_notMem hnot]
    have hdist_fk : ‖f - fk‖ ≤ ε / 2 := by
      have hsq_eq : ENNReal.ofReal (‖f - fk‖ ^ 2) =
          ∫⁻ ξ in Sᶜ, ‖(Fhat : LcVilenkinGroup p → ℂ) ξ‖ₑ ^ 2 ∂lcVilenkinHaar p hp := by
        rw [← (plancherelEquiv p hp).norm_map (f - fk), map_sub, ← lintegral_enorm_sq_Lp,
          ← lintegral_indicator hS_meas.compl]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Fhat (plancherelEquiv p hp fk), hfk_hat] with ξ h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hξS : ξ ∈ S
        · rw [Set.indicator_of_mem hξS, sub_self, eNorm_zero, sq, zero_mul,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξS)]
        · rw [Set.indicator_of_notMem hξS, sub_zero,
            Set.indicator_of_mem (Set.mem_compl hξS)]
      have hsq_le : ‖f - fk‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have := hsq_eq ▸ htail_k
        exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp this
      nlinarith [norm_nonneg (f - fk), half_pos hε]
    have htend_fk : Filter.Tendsto
        (fun j : ℕ ↦ ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp fk : LcVilenkinGroup p →
          ℂ) ξ‖ ^ 2 *
            (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
          ∂lcVilenkinHaar p hp) Filter.atTop (𝓝 0) := by
      let Gm := (Lp.aestronglyMeasurable (plancherelEquiv p hp fk)).norm.mk
        (fun ξ ↦ ‖(plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ) ξ‖)
      have hGm_meas : Measurable Gm :=
        (Lp.aestronglyMeasurable (plancherelEquiv p hp fk)).norm.measurable_mk
      have hGm_ae : (fun ξ ↦ ‖(plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ) ξ‖)
          =ᵐ[lcVilenkinHaar p hp] Gm :=
        (Lp.aestronglyMeasurable (plancherelEquiv p hp fk)).norm.ae_eq_mk
      have hcongr : ∀ j : ℕ,
          ∫⁻ ξ, ENNReal.ofReal (‖(plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ) ξ‖ ^ 2 *
              (1 - ‖(Φ : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ξ)‖ ^ 2))
            ∂lcVilenkinHaar p hp =
          ∫⁻ ξ, ENNReal.ofReal (Gm ξ ^ 2 * (1 - Φm (dilate p (-(j : ℤ)) ξ) ^ 2))
            ∂lcVilenkinHaar p hp := fun j ↦ by
        refine lintegral_congr_ae ?_
        filter_upwards [hGm_ae, (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae hΦm_ae]
          with ξ h1 h2
        exact congrArg₂ (fun a b ↦ ENNReal.ofReal (a ^ 2 * (1 - b ^ 2))) h1 h2
      simp_rw [hcongr]
      have hdom : ∫⁻ ξ, ENNReal.ofReal (Gm ξ ^ 2) ∂lcVilenkinHaar p hp ≠ ∞ := by
        have hEq : ∫⁻ ξ, ENNReal.ofReal (Gm ξ ^ 2) ∂lcVilenkinHaar p hp =
            ∫⁻ ξ, ‖(plancherelEquiv p hp fk : LcVilenkinGroup p → ℂ) ξ‖ₑ ^ 2
              ∂lcVilenkinHaar p hp := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGm_ae] with ξ hξ
          rw [← hξ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hEq, lintegral_enorm_sq_Lp]; exact ENNReal.ofReal_ne_top
      rw [← lintegral_zero (μ := lcVilenkinHaar p hp)]
      refine tendsto_lintegral_of_dominated_convergence (fun ξ ↦ ENNReal.ofReal (Gm ξ ^ 2))
        (fun j ↦ ((hGm_meas.pow_const 2).mul (measurable_const.sub
          ((hΦm_meas.comp (measurable_dilate p (-(j : ℤ)))).pow_const 2))).ennreal_ofReal)
        (fun j ↦ ae_of_all _ fun ξ ↦ ENNReal.ofReal_le_ofReal (by
          nlinarith [sq_nonneg (Gm ξ), sq_nonneg (Φm (dilate p (-(j : ℤ)) ξ))]))
        hdom ?_
      filter_upwards [htend, ae_all_iff.mpr fun j : ℕ ↦
        (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae hΦm_ae] with ξ hξ_t hξ_eq
      have ht_m : Filter.Tendsto (fun j : ℕ ↦ Φm (dilate p (-(j : ℤ)) ξ)) Filter.atTop (𝓝 1) :=
        hξ_t.congr fun j ↦ hξ_eq j
      have ht_real : Filter.Tendsto (fun j : ℕ ↦ Gm ξ ^ 2 * (1 - Φm (dilate p (-(j : ℤ)) ξ) ^ 2))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun j : ℕ ↦ 1 - Φm (dilate p (-(j : ℤ)) ξ) ^ 2)
            Filter.atTop (𝓝 (1 - (1 : ℝ) ^ 2)) := tendsto_const_nhds.sub (ht_m.pow 2)
        simpa using tendsto_const_nhds.mul h1
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
      rw [ENNReal.ofReal_zero] at hcomp; exact hcomp
    have hε4_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 4) ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))
    rcases Filter.eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp htend_fk)
      (ENNReal.ofReal ((ε / 4) ^ 2)) hε4_pos) with ⟨j₁, hj₁⟩
    set j := max k j₁
    obtain ⟨⟨h, hh_mem, hh_eq⟩, _⟩ :=
      mraSubspace_approx_of_support_nhdSubgroup hp horth fk (le_max_left k j₁) hfk_supp
    have hfk_h : ‖fk - h‖ ≤ ε / 4 := by
      have hle := hh_eq.le.trans (hj₁ j (le_max_right k j₁))
      have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle
      nlinarith [norm_nonneg (fk - h)]
    refine ⟨h, Submodule.mem_iSup_of_mem (j : ℤ) hh_mem, ?_⟩
    rw [dist_eq_norm]
    calc ‖f - h‖ = ‖(f - fk) + (fk - h)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f - fk‖ + ‖fk - h‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 4 := add_le_add hdist_fk hfk_h
      _ < ε := by linarith

/-- Theorem 2.5 (`main.tex:324-331`, Behera-Jahan): A function $\phi \in L^2(G)$ generates an
MRA of $L^2(G)$ if and only if:
(1) $\sum_{h \in H^\perp} |\widehat{\phi}(\omega \oplus h)|^2 = 1$ for a.e. $\omega \in G^*$,
(2) $\lim_{j \to \infty} |\widehat{\phi}(B^{-j}\omega)| = 1$ for a.e. $\omega \in G^*$, and
(3) $\widehat{\phi}(B\omega) = m(\omega) \widehat{\phi}(\omega)$ a.e. for some $H^\perp$-periodic
measurable function $m$ with $m|_{U^*} \in L^2(U^*)$. -/
theorem generatesVilenkinMRA_iff_fourier {p : ℕ} (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    GeneratesVilenkinMRA p hp φ ↔
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' β : ℕ, ENNReal.ofReal
          (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ω + hElem p β)‖ ^ 2)) = 1) ∧
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        Filter.Tendsto
          (fun j : ℕ ↦ ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
            (dilate p (-(j : ℤ)) ω)‖) Filter.atTop (𝓝 1)) ∧
      (∃ m : LcVilenkinGroup p → ℂ,
        Measurable m ∧
        (∀ α : ℕ, ∀ ω : LcVilenkinGroup p, m (ω + hElem p α) = m ω) ∧
        MemLp (fun g : Vilenkin.Group (constBase p) ↦ m (ofVilenkinGroup p g)) 2
          (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) ∧
        ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω) =
            m ω * (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) := by
  rw [generatesVilenkinMRA_iff, isVilenkinMRA_iff]
  constructor
  · rintro ⟨_, hmono, hsup, _, _, _, horth, _⟩
    exact ⟨(orthonormal_translateL2_hElem_iff_ae_tsum hp φ).mp horth,
      (topologicalClosure_iSup_mraSubspace_eq_top_iff hp horth hmono).mp hsup,
      (mraSubspace_mono_iff_exists_mask hp horth).mp hmono⟩
  · rintro ⟨h1, h2, h3⟩
    have horth := (orthonormal_translateL2_hElem_iff_ae_tsum hp φ).mpr h1
    have hmono := (mraSubspace_mono_iff_exists_mask hp horth).mpr h3
    exact ⟨isClosed_mraSubspace p hp φ, hmono,
      (topologicalClosure_iSup_mraSubspace_eq_top_iff hp horth hmono).mpr h2,
      iInf_mraSubspace_eq_bot hp horth, mem_mraSubspace_iff_dilateL2_one hp φ,
      fun α f hf ↦ translateL2_hElem_mem_mraSubspace_zero hp φ α hf, horth, rfl⟩

/-- Existence form of Theorem 2.5 (`main.tex:324-331`): $\phi \in L^2(G)$ is a scaling function for
some MRA $(V_j)_{j \in \mathbb{Z}}$ of $L^2(G)$ if and only if the three frequency-domain
conditions hold. -/
theorem exists_isVilenkinMRA_iff_fourier {p : ℕ} (hp : 2 ≤ p)
    (φ : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    (∃ V, IsVilenkinMRA p hp V φ) ↔
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' β : ℕ, ENNReal.ofReal
          (‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (ω + hElem p β)‖ ^ 2)) = 1) ∧
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        Filter.Tendsto
          (fun j : ℕ ↦ ‖(plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ)
            (dilate p (-(j : ℤ)) ω)‖) Filter.atTop (𝓝 1)) ∧
      (∃ m : LcVilenkinGroup p → ℂ,
        Measurable m ∧
        (∀ α : ℕ, ∀ ω : LcVilenkinGroup p, m (ω + hElem p α) = m ω) ∧
        MemLp (fun g : Vilenkin.Group (constBase p) ↦ m (ofVilenkinGroup p g)) 2
          (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) ∧
        ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) (dilate p 1 ω) =
            m ω * (plancherelEquiv p hp φ : LcVilenkinGroup p → ℂ) ω) :=
  (exists_isVilenkinMRA_iff_generatesVilenkinMRA hp φ).trans (generatesVilenkinMRA_iff_fourier hp φ)


end Papers.arxiv_2008_06185
