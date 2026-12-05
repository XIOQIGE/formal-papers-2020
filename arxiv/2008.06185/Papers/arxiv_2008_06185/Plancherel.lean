module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2008_06185.HaarWalsh

/-!
# Fourier Transform, Plancherel Unitary Isomorphism, and $H^\perp$-Periodization on $L^2(G)$

This module formalizes the integral Fourier transform $\widehat{f}(\omega) = \int_G f(x)
\overline{\chi(x, \omega)}\, d\mu(x)$, its unitary Plancherel extension
$\mathcal{F} : L^2(G) \simeq_{l i} L^2(G^*)$, the translation-modulation and dilation intertwining
relations, and the $H^\perp$-periodization characterization of orthonormal $H$-translates from
Sections 2.1, 2.2, and 3 (`main.tex:169-181`, `312-331`, `391-473`) of Mahapatra, Swain, and Singh,
*Wavelet Sets and Generalized Scaling Sets on Vilenkin Group* (`arXiv:2008.06185v1`).

## Main declarations

- `Papers.arxiv_2008_06185.cosetSet`, `Papers.arxiv_2008_06185.cosetEmbed`,
  `Papers.arxiv_2008_06185.map_cosetEmbed_haarMeasure`: the coset decomposition
  $G = \bigsqcup_{\alpha \in \mathbb{N}} (U \oplus h_{[\alpha]})$ and its measure-preserving
  identifications with $U \simeq \mathrm{Vilenkin.Group}$.
- `Papers.arxiv_2008_06185.cosetWalshBasis`, `Papers.arxiv_2008_06185.dualCosetWalshBasis`:
  the orthonormal Hilbert bases of $L^2(G)$ and $L^2(G^*)$ formed by the coset-localized
  generalized Walsh functions.
- `Papers.arxiv_2008_06185.vilenkinFourier`, `Papers.arxiv_2008_06185.plancherelEquiv`,
  `Papers.arxiv_2008_06185.plancherelEquiv_ae_eq_vilenkinFourier`: the integral Fourier
  transform on $L^1(G)$ and its unitary Plancherel isomorphism on $L^2(G) \simeq_{l i} L^2(G^*)$
  agreeing almost everywhere with the integral transform on $L^1(G) \cap L^2(G)$.
- `Papers.arxiv_2008_06185.translateL2`, `Papers.arxiv_2008_06185.modulateL2`,
  `Papers.arxiv_2008_06185.dilateL2`, `Papers.arxiv_2008_06185.plancherelEquiv_translateL2`,
  `Papers.arxiv_2008_06185.plancherelEquiv_dilateL2`: unitary translation, character modulation,
  and dilation operators on $L^2(G)$ and their Fourier intertwining laws.
- `Papers.arxiv_2008_06185.inner_translateL2_hElem_eq_integral_periodized`,
  `Papers.arxiv_2008_06185.orthonormal_translateL2_hElem_iff`: the $H^\perp$-periodization
  Parseval theorem characterizing when $\{f(\cdot - h)\}_{h \in H}$ is orthonormal in $L^2(G)$.
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 1. Coset Decomposition $G = \bigsqcup_{\alpha \in \mathbb{N}} (U \oplus h_{[\alpha]})$ -/

/-- The $\alpha$-th $U$-coset $U \oplus h_{[\alpha]} = \{x \in G \mid \lambda(l(x)) = \alpha\}$. -/
def cosetSet (p : ℕ) (α : ℕ) : Set (LcVilenkinGroup p) :=
  {x : LcVilenkinGroup p | natLambda p x = α}

@[simp, grind =]
theorem mem_cosetSet_iff {p : ℕ} (α : ℕ) (x : LcVilenkinGroup p) :
    x ∈ cosetSet p α ↔ natLambda p x = α := by rfl

theorem mem_cosetSet_iff_projH_eq {p : ℕ} (hp : 2 ≤ p) (α : ℕ) (x : LcVilenkinGroup p) :
    x ∈ cosetSet p α ↔ projH p x = hElem p α := by
  rw [mem_cosetSet_iff]
  constructor
  · rintro rfl
    exact (hElem_natLambda hp x).symm
  · intro h
    rw [← natLambda_projH, h, natLambda_hElem hp]

theorem mem_cosetSet_iff_sub_mem_unitSubgroup {p : ℕ} (hp : 2 ≤ p) (α : ℕ)
    (x : LcVilenkinGroup p) :
    x ∈ cosetSet p α ↔ x - hElem p α ∈ unitSubgroup p := by
  rw [mem_cosetSet_iff_projH_eq hp, ← sub_eq_zero]
  conv_lhs => rw [← projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α), ← (projH p).map_sub]
  constructor
  · intro h
    rw [← projU_add_projH (x - hElem p α), h, add_zero]
    exact projU_mem_unitSubgroup _
  · exact projH_eq_zero_of_mem

@[simp]
theorem cosetSet_zero {p : ℕ} (hp : 2 ≤ p) :
    cosetSet p 0 = (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  ext x
  rw [mem_cosetSet_iff_sub_mem_unitSubgroup hp, hElem_zero, sub_zero, SetLike.mem_coe]

theorem measurableSet_cosetSet {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    MeasurableSet (cosetSet p α) :=
  measurable_natLambda hp (measurableSet_singleton α)

theorem disjoint_cosetSet {p : ℕ} {α β : ℕ} (hne : α ≠ β) :
    Disjoint (cosetSet p α) (cosetSet p β) := by
  rw [Set.disjoint_left]
  intro x hxα hxβ
  exact hne (hxα.symm.trans hxβ)

theorem iUnion_cosetSet (p : ℕ) :
    (⋃ α : ℕ, cosetSet p α) = Set.univ := by
  ext x
  simp [cosetSet]

/-- Embedding of $U \simeq \mathrm{Vilenkin.Group}$ onto the $\alpha$-th coset
$U \oplus h_{[\alpha]}$. -/
def cosetEmbed (p : ℕ) (α : ℕ) (g : Vilenkin.Group (constBase p)) : LcVilenkinGroup p :=
  hElem p α + ofVilenkinGroup p g

@[simp]
theorem cosetEmbed_apply (p : ℕ) (α : ℕ) (g : Vilenkin.Group (constBase p)) :
    cosetEmbed p α g = hElem p α + ofVilenkinGroup p g := by rfl

theorem measurable_cosetEmbed (p : ℕ) (α : ℕ) :
    Measurable (cosetEmbed p α) :=
  measurable_const.add (measurable_ofVilenkinGroup p)

theorem natLambda_cosetEmbed {p : ℕ} (hp : 2 ≤ p) (α : ℕ)
    (g : Vilenkin.Group (constBase p)) :
    natLambda p (cosetEmbed p α g) = α := by
  rw [← natLambda_projH, cosetEmbed_apply, (projH p).map_add,
    projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α),
    projH_eq_zero_of_mem (ofVilenkinGroup_mem_unitSubgroup g),
    add_zero, natLambda_hElem hp]

theorem toVilenkinGroup_cosetEmbed (p : ℕ) (α : ℕ)
    (g : Vilenkin.Group (constBase p)) :
    toVilenkinGroup p (cosetEmbed p α g) = g := by
  rw [cosetEmbed_apply, (toVilenkinGroup p).map_add, toVilenkinGroup_ofVilenkinGroup]
  have h0 : toVilenkinGroup p (hElem p α) = 0 := by
    rw [← projH_eq_self_of_mem (hElem_mem_discreteSubgroup p α), toVilenkinGroup_projH]
  rw [h0, zero_add]

theorem cosetEmbed_mem_cosetSet_iff {p : ℕ} (hp : 2 ≤ p) (α β : ℕ)
    (g : Vilenkin.Group (constBase p)) :
    cosetEmbed p α g ∈ cosetSet p β ↔ α = β := by
  rw [mem_cosetSet_iff, natLambda_cosetEmbed hp]

theorem cosetEmbed_toVilenkinGroup_of_mem {p : ℕ} (hp : 2 ≤ p) {α : ℕ}
    {x : LcVilenkinGroup p} (hx : x ∈ cosetSet p α) :
    cosetEmbed p α (toVilenkinGroup p x) = x := by
  rw [cosetEmbed_apply, ofVilenkinGroup_toVilenkinGroup,
    ← (mem_cosetSet_iff_projH_eq hp α x).mp hx, projH_add_projU]

/-- Pushing `Vilenkin.haarMeasure` forward along `cosetEmbed p α` gives the restriction of
`lcVilenkinHaar p hp` to `cosetSet p α`. -/
theorem map_cosetEmbed_haarMeasure {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    Measure.map (cosetEmbed p α) (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) =
      (lcVilenkinHaar p hp).restrict (cosetSet p α) := by
  ext s hs
  rw [Measure.map_apply (measurable_cosetEmbed p α) hs,
    Measure.restrict_apply hs,
    lcVilenkinHaar_apply hp (hs.inter (measurableSet_cosetSet hp α)),
    tsum_eq_single α]
  · congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_inter_iff]
    change cosetEmbed p α g ∈ s ↔ cosetEmbed p α g ∈ s ∧ cosetEmbed p α g ∈ cosetSet p α
    rw [cosetEmbed_mem_cosetSet_iff hp]
    simp
  · intro β hβ
    have hempty : {g : Vilenkin.Group (constBase p) |
        hElem p β + ofVilenkinGroup p g ∈ s ∩ cosetSet p α} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro g ⟨_, hmem⟩
      exact hβ ((cosetEmbed_mem_cosetSet_iff hp β α g).mp hmem)
    rw [hempty, measure_empty]

@[simp]
theorem lcVilenkinHaar_cosetSet {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    lcVilenkinHaar p hp (cosetSet p α) = 1 := by
  have : IsProbabilityMeasure (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
    Vilenkin.isProbabilityMeasure_haarMeasure (constBase p) (fun _ ↦ hp)
  have h := congr_arg (fun μ ↦ μ Set.univ) (map_cosetEmbed_haarMeasure hp α)
  rw [Measure.map_apply (measurable_cosetEmbed p α) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, Measure.restrict_apply_univ] at h
  exact h.symm

theorem measurePreserving_cosetEmbed {p : ℕ} (hp : 2 ≤ p) (α : ℕ) :
    MeasurePreserving (cosetEmbed p α)
      (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp))
      ((lcVilenkinHaar p hp).restrict (cosetSet p α)) :=
  ⟨measurable_cosetEmbed p α, map_cosetEmbed_haarMeasure hp α⟩

theorem ae_lcVilenkinHaar_iff {p : ℕ} (hp : 2 ≤ p) {P : LcVilenkinGroup p → Prop}
    (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂lcVilenkinHaar p hp, P x) ↔
      ∀ α : ℕ, ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        P (cosetEmbed p α g) := by
  simp only [ae_iff]
  have hcompl : MeasurableSet {x : LcVilenkinGroup p | ¬ P x} := hP.compl
  rw [lcVilenkinHaar_apply hp hcompl, tsum_eq_zero_iff]
  rfl

/-! ### 2. Coset-Walsh Orthonormal Basis of $L^2(G)$ and Dual Basis of $L^2(G^*)$ -/

/-- The $(\alpha, \beta)$-th coset-localized Walsh basis function
$\phi_{\alpha, \beta}(x) = \mathbf{1}_{U \oplus h_{[\alpha]}}(x) W_\beta(x)$ on $G$. -/
noncomputable def cosetWalshFun (p : ℕ) (i : ℕ × ℕ) (x : LcVilenkinGroup p) : ℂ :=
  (cosetSet p i.1).indicator (walshG p i.2) x

/-- The $(\alpha, \beta)$-th dual coset-localized Walsh basis function
$\psi_{\alpha, \beta}(\omega) = \mathbf{1}_{U^* \oplus \omega_{[\beta]}}(\omega)
\overline{W_\alpha^*(\omega)}$ on $G^*$. -/
noncomputable def dualCosetWalshFun (p : ℕ) (i : ℕ × ℕ) (ω : LcVilenkinGroup p) : ℂ :=
  (cosetSet p i.2).indicator (fun ω ↦ star (walshDual p i.1 ω)) ω

theorem measurable_cosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    Measurable (cosetWalshFun p i) :=
  (measurable_walshG hp i.2).indicator (measurableSet_cosetSet hp i.1)

theorem measurable_dualCosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    Measurable (dualCosetWalshFun p i) :=
  (continuous_star.measurable.comp (measurable_walshDual hp i.1)).indicator
    (measurableSet_cosetSet hp i.2)

theorem norm_cosetWalshFun_eq_indicator (p : ℕ) (i : ℕ × ℕ) (x : LcVilenkinGroup p) :
    ‖cosetWalshFun p i x‖ = (cosetSet p i.1).indicator 1 x := by
  dsimp [cosetWalshFun]
  by_cases hx : x ∈ cosetSet p i.1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, walshG_def,
      norm_vilenkinPairing]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]

theorem norm_dualCosetWalshFun_eq_indicator (p : ℕ) (i : ℕ × ℕ) (ω : LcVilenkinGroup p) :
    ‖dualCosetWalshFun p i ω‖ = (cosetSet p i.2).indicator 1 ω := by
  dsimp [dualCosetWalshFun]
  by_cases hω : ω ∈ cosetSet p i.2
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply,
      ← Complex.star_def, norm_star, walshDual_def, norm_vilenkinPairing]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero]

theorem integrable_cosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    Integrable (cosetWalshFun p i) (lcVilenkinHaar p hp) := by
  change Integrable ((cosetSet p i.1).indicator (walshG p i.2)) (lcVilenkinHaar p hp)
  rw [integrable_indicator_iff (measurableSet_cosetSet hp i.1)]
  refine IntegrableOn.of_bound (by rw [lcVilenkinHaar_cosetSet hp]; exact ENNReal.one_lt_top)
    (measurable_walshG hp i.2).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x ↦ by rw [walshG_def, norm_vilenkinPairing]

theorem memLp_cosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    MemLp (cosetWalshFun p i) 2 (lcVilenkinHaar p hp) := by
  have : IsFiniteMeasure ((lcVilenkinHaar p hp).restrict (cosetSet p i.1)) :=
    ⟨by rw [Measure.restrict_apply_univ, lcVilenkinHaar_cosetSet hp]; exact ENNReal.one_lt_top⟩
  change MemLp ((cosetSet p i.1).indicator (walshG p i.2)) 2 (lcVilenkinHaar p hp)
  rw [memLp_indicator_iff_restrict (measurableSet_cosetSet hp i.1).nullMeasurableSet]
  refine MemLp.of_bound (measurable_walshG hp i.2).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x ↦ by rw [walshG_def, norm_vilenkinPairing]

theorem memLp_dualCosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    MemLp (dualCosetWalshFun p i) 2 (lcVilenkinHaar p hp) := by
  have : IsFiniteMeasure ((lcVilenkinHaar p hp).restrict (cosetSet p i.2)) :=
    ⟨by rw [Measure.restrict_apply_univ, lcVilenkinHaar_cosetSet hp]; exact ENNReal.one_lt_top⟩
  change MemLp ((cosetSet p i.2).indicator (fun ω ↦ star (walshDual p i.1 ω))) 2
    (lcVilenkinHaar p hp)
  rw [memLp_indicator_iff_restrict (measurableSet_cosetSet hp i.2).nullMeasurableSet]
  refine MemLp.of_bound
    (continuous_star.measurable.comp (measurable_walshDual hp i.1)).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun ω ↦ by rw [norm_star, walshDual_def, norm_vilenkinPairing]

/-- The $(\alpha, \beta)$-th coset-Walsh function in $L^2(G)$. -/
noncomputable def cosetWalshL2 (p : ℕ) (hp : 2 ≤ p) (i : ℕ × ℕ) :
    Lp ℂ 2 (lcVilenkinHaar p hp) :=
  (memLp_cosetWalshFun hp i).toLp (cosetWalshFun p i)

/-- The $(\alpha, \beta)$-th dual coset-Walsh function in $L^2(G^*)$. -/
noncomputable def dualCosetWalshL2 (p : ℕ) (hp : 2 ≤ p) (i : ℕ × ℕ) :
    Lp ℂ 2 (lcVilenkinHaar p hp) :=
  (memLp_dualCosetWalshFun hp i).toLp (dualCosetWalshFun p i)

theorem coeFn_cosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    (cosetWalshL2 p hp i : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] cosetWalshFun p i :=
  (memLp_cosetWalshFun hp i).coeFn_toLp

theorem coeFn_dualCosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    (dualCosetWalshL2 p hp i : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      dualCosetWalshFun p i :=
  (memLp_dualCosetWalshFun hp i).coeFn_toLp

theorem walshG_cosetEmbed {p : ℕ} (hp : 2 ≤ p) (α β : ℕ)
    (g : Vilenkin.Group (constBase p)) :
    walshG p β (cosetEmbed p α g) = Vilenkin.vilenkinFun (constBase p) β g := by
  rw [walshG_eq_vilenkinFun hp, toVilenkinGroup_cosetEmbed]

theorem walshDual_cosetEmbed {p : ℕ} (hp : 2 ≤ p) (α β : ℕ)
    (g : Vilenkin.Group (constBase p)) :
    walshDual p α (cosetEmbed p β g) = Vilenkin.vilenkinFun (constBase p) α g := by
  rw [walshDual_eq_vilenkinFun hp, toVilenkinGroup_cosetEmbed]

theorem integral_cosetWalshFun_mul_conj {p : ℕ} (hp : 2 ≤ p) (i j : ℕ × ℕ) :
    ∫ x, cosetWalshFun p i x * star (cosetWalshFun p j x) ∂lcVilenkinHaar p hp =
      if i = j then 1 else 0 := by
  by_cases h1 : i.1 = j.1
  · have hprod : (fun x ↦ cosetWalshFun p i x * star (cosetWalshFun p j x)) =
        (cosetSet p i.1).indicator (fun x ↦ walshG p i.2 x * star (walshG p j.2 x)) := by
      ext x
      dsimp [cosetWalshFun]
      rw [← h1]
      by_cases hx : x ∈ cosetSet p i.1 <;> simp [hx]
    have hmeas : Measurable (fun x ↦ walshG p i.2 x * star (walshG p j.2 x)) :=
      (measurable_walshG hp i.2).mul (continuous_star.measurable.comp (measurable_walshG hp j.2))
    rw [hprod, integral_indicator (measurableSet_cosetSet hp i.1),
      ← map_cosetEmbed_haarMeasure hp i.1,
      integral_map (measurable_cosetEmbed p i.1).aemeasurable hmeas.aestronglyMeasurable]
    simp_rw [walshG_cosetEmbed hp]
    rw [Vilenkin.integral_vilenkinFun_mul_conj (fun _ ↦ hp) i.2 j.2]
    rcases i with ⟨α₁, β₁⟩
    rcases j with ⟨α₂, β₂⟩
    dsimp at h1 ⊢
    subst h1
    simp
  · have hprod : (fun x ↦ cosetWalshFun p i x * star (cosetWalshFun p j x)) = 0 := by
      ext x
      dsimp [cosetWalshFun]
      by_cases hx : x ∈ cosetSet p i.1
      · have hx' : x ∉ cosetSet p j.1 :=
          Set.disjoint_left.mp (disjoint_cosetSet h1) hx
        simp [hx, hx']
      · simp [hx]
    have hne : i ≠ j := fun hEq ↦ h1 (congr_arg Prod.fst hEq)
    rw [hprod, ite_eq_right hne, Pi.zero_def, integral_zero]

theorem inner_cosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i j : ℕ × ℕ) :
    ⟪cosetWalshL2 p hp i, cosetWalshL2 p hp j⟫_ℂ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪(cosetWalshL2 p hp i x : ℂ), (cosetWalshL2 p hp j x : ℂ)⟫_ℂ)
        =ᵐ[lcVilenkinHaar p hp]
        fun x ↦ cosetWalshFun p j x * star (cosetWalshFun p i x) := by
    filter_upwards [coeFn_cosetWalshL2 hp i, coeFn_cosetWalshL2 hp j] with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [integral_congr_ae hae, integral_cosetWalshFun_mul_conj hp j i]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem orthonormal_cosetWalshL2 {p : ℕ} (hp : 2 ≤ p) :
    Orthonormal ℂ (cosetWalshL2 p hp) :=
  (orthonormal_iff_ite (𝕜 := ℂ)).2 (inner_cosetWalshL2 hp)

theorem inner_cosetWalshL2_eq_integral {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    ⟪cosetWalshL2 p hp i, f⟫_ℂ =
      ∫ g, f (cosetEmbed p i.1 g) * star (Vilenkin.vilenkinFun (constBase p) i.2 g)
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) := by
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪(cosetWalshL2 p hp i x : ℂ), (f x : ℂ)⟫_ℂ) =ᵐ[lcVilenkinHaar p hp]
        (cosetSet p i.1).indicator (fun x ↦ (f x : ℂ) * star (walshG p i.2 x)) := by
    filter_upwards [coeFn_cosetWalshL2 hp i] with x hx
    rw [hx, RCLike.inner_apply, Complex.star_def]
    dsimp [cosetWalshFun]
    by_cases hmem : x ∈ cosetSet p i.1
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_comm]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, map_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_cosetSet hp i.1),
    ← map_cosetEmbed_haarMeasure hp i.1]
  have hmeas_f : AEStronglyMeasurable
      (fun x : LcVilenkinGroup p ↦ (f x : ℂ) * star (walshG p i.2 x))
      ((lcVilenkinHaar p hp).restrict (cosetSet p i.1)) :=
    (Lp.aestronglyMeasurable f).restrict.mul
      (continuous_star.measurable.comp (measurable_walshG hp i.2)).aestronglyMeasurable
  rw [← map_cosetEmbed_haarMeasure hp i.1] at hmeas_f
  rw [integral_map (measurable_cosetEmbed p i.1).aemeasurable hmeas_f]
  congr 1
  ext g
  rw [walshG_cosetEmbed hp]

theorem orthogonal_span_range_cosetWalshL2_eq_bot {p : ℕ} (hp : 2 ≤ p) :
    (Submodule.span ℂ (Set.range (cosetWalshL2 p hp)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ i : ℕ × ℕ, ⟪cosetWalshL2 p hp i, f⟫_ℂ = 0 := fun i ↦
    (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨i, rfl⟩)
  have hae_coset : ∀ α : ℕ,
      ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        (f (cosetEmbed p α g) : ℂ) = 0 := by
    intro α
    have hmem_α : MemLp (fun g ↦ (f (cosetEmbed p α g) : ℂ)) 2
        (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      ((Lp.memLp f).restrict (cosetSet p α)).comp_measurePreserving
        (measurePreserving_cosetEmbed hp α)
    let fα : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      hmem_α.toLp (fun g ↦ (f (cosetEmbed p α g) : ℂ))
    have hfα_orth : fα ∈ (Submodule.span ℂ
        (Set.range (Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨β, rfl⟩
      rw [L2.inner_def]
      have hae :
          (fun g ↦ ⟪(Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) β g : ℂ), (fα g : ℂ)⟫_ℂ)
            =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)]
          (fun g ↦ (f (cosetEmbed p α g) : ℂ) *
            star (Vilenkin.vilenkinFun (constBase p) β g)) := by
        filter_upwards [Vilenkin.coeFn_vilenkinL2 (constBase p) (fun _ ↦ hp) β,
          hmem_α.coeFn_toLp] with g hg₁ hg₂
        rw [hg₁, hg₂, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [integral_congr_ae hae, ← inner_cosetWalshL2_eq_integral hp (α, β) f]
      exact horth (α, β)
    rw [Vilenkin.orthogonal_span_range_vilenkinL2_eq_bot] at hfα_orth
    have hfα_zero : fα = 0 := hfα_orth
    have hcoe0 : (fα : Vilenkin.Group (constBase p) → ℂ)
        =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] 0 := by
      rw [hfα_zero]
      exact Lp.coeFn_zero ℂ 2 _
    filter_upwards [hmem_α.coeFn_toLp, hcoe0] with g hg₁ hg₂
    exact hg₁.symm.trans hg₂
  have hae_zero : (f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] 0 := by
    have hmeas_f := (Lp.aestronglyMeasurable f).aemeasurable
    rcases hmeas_f with ⟨f₀, hf₀_meas, hf₀_ae⟩
    have hf₀_coset : ∀ α : ℕ,
        ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
          f₀ (cosetEmbed p α g) = 0 := by
      intro α
      have hae_eq :
          (fun g ↦ (f (cosetEmbed p α g) : ℂ))
            =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)]
          (fun g ↦ f₀ (cosetEmbed p α g)) :=
        (measurePreserving_cosetEmbed hp α).quasiMeasurePreserving.ae_eq_comp
          (ae_restrict_of_ae hf₀_ae)
      filter_upwards [hae_eq, hae_coset α] with g hg₁ hg₂
      exact hg₁.symm.trans hg₂
    have hf₀_zero : ∀ᵐ x ∂lcVilenkinHaar p hp, f₀ x = 0 :=
      (ae_lcVilenkinHaar_iff hp (hf₀_meas (measurableSet_singleton 0))).mpr hf₀_coset
    exact hf₀_ae.trans hf₀_zero
  exact Lp.ext (hae_zero.trans (Lp.coeFn_zero ℂ 2 _).symm)

/-- The orthonormal Hilbert basis of $L^2(G)$ formed by the coset-Walsh system
$\{\mathbf{1}_{U \oplus h_{[\alpha]}} W_\beta\}_{(\alpha, \beta) \in \mathbb{N}^2}$. -/
noncomputable def cosetWalshBasis (p : ℕ) (hp : 2 ≤ p) :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (lcVilenkinHaar p hp)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cosetWalshL2 hp)
    (orthogonal_span_range_cosetWalshL2_eq_bot hp)

@[simp]
theorem coe_cosetWalshBasis (p : ℕ) (hp : 2 ≤ p) :
    ⇑(cosetWalshBasis p hp) = cosetWalshL2 p hp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem integral_dualCosetWalshFun_mul_conj {p : ℕ} (hp : 2 ≤ p) (i j : ℕ × ℕ) :
    ∫ ω, dualCosetWalshFun p i ω * star (dualCosetWalshFun p j ω) ∂lcVilenkinHaar p hp =
      if i = j then 1 else 0 := by
  have hpoint : ∀ ω : LcVilenkinGroup p,
      dualCosetWalshFun p i ω * star (dualCosetWalshFun p j ω) =
        cosetWalshFun p j.swap ω * star (cosetWalshFun p i.swap ω) := by
    intro ω
    dsimp [dualCosetWalshFun, cosetWalshFun]
    by_cases h1 : ω ∈ cosetSet p i.2 <;> by_cases h2 : ω ∈ cosetSet p j.2
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, walshDual_eq_walshG,
        ← Complex.star_def, star_star]
      ring
    · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp_rw [hpoint, integral_cosetWalshFun_mul_conj hp j.swap i.swap]
  have hiff : j.swap = i.swap ↔ i = j := by
    rw [Prod.swap_inj, eq_comm]
  simp [hiff]

theorem inner_dualCosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i j : ℕ × ℕ) :
    ⟪dualCosetWalshL2 p hp i, dualCosetWalshL2 p hp j⟫_ℂ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hae :
      (fun ω ↦ ⟪(dualCosetWalshL2 p hp i ω : ℂ), (dualCosetWalshL2 p hp j ω : ℂ)⟫_ℂ)
        =ᵐ[lcVilenkinHaar p hp]
      fun ω ↦ dualCosetWalshFun p j ω * star (dualCosetWalshFun p i ω) := by
    filter_upwards [coeFn_dualCosetWalshL2 hp i, coeFn_dualCosetWalshL2 hp j] with ω hωi hωj
    rw [hωi, hωj, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [integral_congr_ae hae, integral_dualCosetWalshFun_mul_conj hp j i]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem orthonormal_dualCosetWalshL2 {p : ℕ} (hp : 2 ≤ p) :
    Orthonormal ℂ (dualCosetWalshL2 p hp) :=
  (orthonormal_iff_ite (𝕜 := ℂ)).2 (inner_dualCosetWalshL2 hp)

theorem inner_dualCosetWalshL2_eq_integral {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    ⟪dualCosetWalshL2 p hp i, f⟫_ℂ =
      ∫ g, f (cosetEmbed p i.2 g) * Vilenkin.vilenkinFun (constBase p) i.1 g
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) := by
  rw [L2.inner_def]
  have hae :
      (fun ω ↦ ⟪(dualCosetWalshL2 p hp i ω : ℂ), (f ω : ℂ)⟫_ℂ) =ᵐ[lcVilenkinHaar p hp]
        (cosetSet p i.2).indicator (fun ω ↦ (f ω : ℂ) * walshDual p i.1 ω) := by
    filter_upwards [coeFn_dualCosetWalshL2 hp i] with ω hω
    rw [hω, RCLike.inner_apply]
    dsimp [dualCosetWalshFun]
    by_cases hmem : ω ∈ cosetSet p i.2
    · simp only [Set.indicator_of_mem hmem, ← Complex.star_def, star_star]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_cosetSet hp i.2),
    ← map_cosetEmbed_haarMeasure hp i.2]
  have hmeas_f : AEStronglyMeasurable
      (fun ω : LcVilenkinGroup p ↦ (f ω : ℂ) * walshDual p i.1 ω)
      ((lcVilenkinHaar p hp).restrict (cosetSet p i.2)) :=
    (Lp.aestronglyMeasurable f).restrict.mul (measurable_walshDual hp i.1).aestronglyMeasurable
  rw [← map_cosetEmbed_haarMeasure hp i.2] at hmeas_f
  rw [integral_map (measurable_cosetEmbed p i.2).aemeasurable hmeas_f]
  congr 1
  ext g
  rw [walshDual_cosetEmbed hp]

theorem orthogonal_span_range_dualCosetWalshL2_eq_bot {p : ℕ} (hp : 2 ≤ p) :
    (Submodule.span ℂ (Set.range (dualCosetWalshL2 p hp)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ i : ℕ × ℕ, ⟪dualCosetWalshL2 p hp i, f⟫_ℂ = 0 := fun i ↦
    (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨i, rfl⟩)
  have hae_coset : ∀ β : ℕ,
      ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
        (f (cosetEmbed p β g) : ℂ) = 0 := by
    intro β
    have hmem_β : MemLp (fun g ↦ star (f (cosetEmbed p β g) : ℂ)) 2
        (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      (((Lp.memLp f).restrict (cosetSet p β)).comp_measurePreserving
        (measurePreserving_cosetEmbed hp β)).star
    let fβ : Lp ℂ 2 (Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)) :=
      hmem_β.toLp (fun g ↦ star (f (cosetEmbed p β g) : ℂ))
    have hfβ_orth : fβ ∈ (Submodule.span ℂ
        (Set.range (Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨α, rfl⟩
      rw [L2.inner_def]
      have hae :
          (fun g ↦ ⟪(Vilenkin.vilenkinL2 (constBase p) (fun _ ↦ hp) α g : ℂ), (fβ g : ℂ)⟫_ℂ)
            =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)]
          (fun g ↦ star ((f (cosetEmbed p β g) : ℂ) *
            Vilenkin.vilenkinFun (constBase p) α g)) := by
        filter_upwards [Vilenkin.coeFn_vilenkinL2 (constBase p) (fun _ ↦ hp) α,
          hmem_β.coeFn_toLp] with g hg₁ hg₂
        rw [hg₁, hg₂, RCLike.inner_apply, ← Complex.star_def, star_mul', mul_comm]
      rw [integral_congr_ae hae]
      change ∫ g, (starRingEnd ℂ) ((f (cosetEmbed p β g) : ℂ) *
        Vilenkin.vilenkinFun (constBase p) α g) ∂_ = 0
      rw [integral_conj, ← inner_dualCosetWalshL2_eq_integral hp (α, β) f, horth (α, β), map_zero]
    rw [Vilenkin.orthogonal_span_range_vilenkinL2_eq_bot] at hfβ_orth
    have hfβ_zero : fβ = 0 := hfβ_orth
    have hcoe0 : (fβ : Vilenkin.Group (constBase p) → ℂ)
        =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)] 0 := by
      rw [hfβ_zero]
      exact Lp.coeFn_zero ℂ 2 _
    filter_upwards [hmem_β.coeFn_toLp, hcoe0] with g hg₁ hg₂
    exact star_eq_zero.mp (hg₁.symm.trans hg₂)
  have hae_zero : (f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] 0 := by
    have hmeas_f := (Lp.aestronglyMeasurable f).aemeasurable
    rcases hmeas_f with ⟨f₀, hf₀_meas, hf₀_ae⟩
    have hf₀_coset : ∀ β : ℕ,
        ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
          f₀ (cosetEmbed p β g) = 0 := by
      intro β
      have hae_eq :
          (fun g ↦ (f (cosetEmbed p β g) : ℂ))
            =ᵐ[Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp)]
          (fun g ↦ f₀ (cosetEmbed p β g)) :=
        (measurePreserving_cosetEmbed hp β).quasiMeasurePreserving.ae_eq_comp
          (ae_restrict_of_ae hf₀_ae)
      filter_upwards [hae_eq, hae_coset β] with g hg₁ hg₂
      exact hg₁.symm.trans hg₂
    have hf₀_zero : ∀ᵐ x ∂lcVilenkinHaar p hp, f₀ x = 0 :=
      (ae_lcVilenkinHaar_iff hp (hf₀_meas (measurableSet_singleton 0))).mpr hf₀_coset
    exact hf₀_ae.trans hf₀_zero
  exact Lp.ext (hae_zero.trans (Lp.coeFn_zero ℂ 2 _).symm)

/-- The dual orthonormal Hilbert basis of $L^2(G^*)$ formed by
$\{\mathbf{1}_{U^* \oplus \omega_{[\beta]}} \overline{W_\alpha^*}\}_{(\alpha, \beta)}$. -/
noncomputable def dualCosetWalshBasis (p : ℕ) (hp : 2 ≤ p) :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (lcVilenkinHaar p hp)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_dualCosetWalshL2 hp)
    (orthogonal_span_range_dualCosetWalshL2_eq_bot hp)

@[simp]
theorem coe_dualCosetWalshBasis (p : ℕ) (hp : 2 ≤ p) :
    ⇑(dualCosetWalshBasis p hp) = dualCosetWalshL2 p hp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### 3. Integral Fourier Transform and Plancherel Unitary Isomorphism -/

theorem measurable_vilenkinPairing_right {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p) :
    Measurable (fun ω : LcVilenkinGroup p ↦ vilenkinPairing p y ω) := by
  have : NeZero p := ⟨by omega⟩
  have h : (fun ω : LcVilenkinGroup p ↦ vilenkinPairing p y ω) =
      fun ω ↦ vilenkinPairing p (projU p y) (projH p ω) *
        vilenkinPairing p (projH p y) (projU p ω) := by
    ext ω
    conv_lhs => rw [← projU_add_projH y, ← projU_add_projH ω]
    rw [vilenkinPairing_add_left, vilenkinPairing_add_right, vilenkinPairing_add_right,
      vilenkinPairing_eq_one_of_mem_unitSubgroup (projU_mem_unitSubgroup y)
        (projU_mem_unitSubgroup ω),
      vilenkinPairing_eq_one_of_mem_discreteSubgroup (projH_mem_discreteSubgroup y)
        (projH_mem_discreteSubgroup ω),
      one_mul, mul_one]
  rw [h]
  refine Measurable.mul ?_ ?_
  · have h1 : (fun ω : LcVilenkinGroup p ↦ vilenkinPairing p (projU p y) (projH p ω)) =
        (fun α : ℕ ↦ vilenkinPairing p (projU p y) (hElem p α)) ∘ natLambda p := by
      ext ω
      dsimp
      rw [hElem_natLambda hp]
    rw [h1]
    exact Measurable.of_discrete.comp (measurable_natLambda hp)
  · have h2 : (fun ω : LcVilenkinGroup p ↦ vilenkinPairing p (projH p y) (projU p ω)) =
        walshDual p (natLambda p y) := by
      ext ω
      rw [← hElem_natLambda hp y, ← walshDual_def, walshDual_projU]
    rw [h2]
    exact measurable_walshDual hp (natLambda p y)

theorem measurable_vilenkinPairing_left {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    Measurable (fun x : LcVilenkinGroup p ↦ vilenkinPairing p x ω) := by
  have h : (fun x : LcVilenkinGroup p ↦ vilenkinPairing p x ω) =
      fun x ↦ vilenkinPairing p ω x := by
    ext x; exact vilenkinPairing_comm p x ω
  rw [h]
  exact measurable_vilenkinPairing_right hp ω

/-- The integral Fourier transform
$\widehat{f}(\omega) = \int_G f(x) \overline{\chi(x, \omega)}\, d\mu(x)$ (`main.tex:178`). -/
noncomputable def vilenkinFourier (p : ℕ) (hp : 2 ≤ p) (f : LcVilenkinGroup p → ℂ)
    (ω : LcVilenkinGroup p) : ℂ :=
  ∫ x, f x * star (vilenkinPairing p x ω) ∂lcVilenkinHaar p hp

theorem vilenkinFourier_def (p : ℕ) (hp : 2 ≤ p) (f : LcVilenkinGroup p → ℂ)
    (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp f ω =
      ∫ x, f x * star (vilenkinPairing p x ω) ∂lcVilenkinHaar p hp := by rfl

theorem vilenkinPairing_cosetEmbed_left {p : ℕ} (hp : 2 ≤ p) (α : ℕ)
    (g : Vilenkin.Group (constBase p)) (ω : LcVilenkinGroup p) :
    vilenkinPairing p (cosetEmbed p α g) ω =
      walshDual p α ω * Vilenkin.vilenkinFun (constBase p) (natLambda p ω) g := by
  have : NeZero p := ⟨by omega⟩
  conv_lhs => rw [cosetEmbed_apply, ← projU_add_projH ω]
  rw [vilenkinPairing_add_left, vilenkinPairing_add_right, vilenkinPairing_add_right,
    vilenkinPairing_eq_one_of_mem_discreteSubgroup (hElem_mem_discreteSubgroup p α)
      (projH_mem_discreteSubgroup ω),
    vilenkinPairing_eq_one_of_mem_unitSubgroup (ofVilenkinGroup_mem_unitSubgroup g)
      (projU_mem_unitSubgroup ω),
    mul_one, one_mul, ← hElem_natLambda hp ω, ← walshDual_def, walshDual_projU,
    ← walshG_def, walshG_ofVilenkinGroup hp]

/-- Exact calculation of the integral Fourier transform of every coset-Walsh basis element:
$\widehat{\phi_{\alpha, \beta}}(\omega) = \psi_{\alpha, \beta}(\omega)$. -/
theorem vilenkinFourier_cosetWalshFun {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ)
    (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp (cosetWalshFun p i) ω = dualCosetWalshFun p i ω := by
  rw [vilenkinFourier_def]
  have hind : (fun x ↦ cosetWalshFun p i x * star (vilenkinPairing p x ω)) =
      (cosetSet p i.1).indicator (fun x ↦ walshG p i.2 x * star (vilenkinPairing p x ω)) := by
    ext x
    dsimp [cosetWalshFun]
    by_cases hx : x ∈ cosetSet p i.1 <;> simp [hx]
  have hmeas_x : Measurable (fun x : LcVilenkinGroup p ↦
      walshG p i.2 x * star (vilenkinPairing p x ω)) :=
    (measurable_walshG hp i.2).mul
      (continuous_star.measurable.comp (measurable_vilenkinPairing_left hp ω))
  rw [hind, integral_indicator (measurableSet_cosetSet hp i.1),
    ← map_cosetEmbed_haarMeasure hp i.1,
    integral_map (measurable_cosetEmbed p i.1).aemeasurable hmeas_x.aestronglyMeasurable]
  have hpull :
      ∀ g : Vilenkin.Group (constBase p),
        walshG p i.2 (cosetEmbed p i.1 g) * star (vilenkinPairing p (cosetEmbed p i.1 g) ω) =
          star (walshDual p i.1 ω) *
            (Vilenkin.vilenkinFun (constBase p) i.2 g *
              star (Vilenkin.vilenkinFun (constBase p) (natLambda p ω) g)) := by
    intro g
    rw [walshG_cosetEmbed hp, vilenkinPairing_cosetEmbed_left hp, star_mul']
    ring
  simp_rw [hpull]
  rw [integral_const_mul, Vilenkin.integral_vilenkinFun_mul_conj (fun _ ↦ hp)]
  dsimp [dualCosetWalshFun]
  by_cases hω : ω ∈ cosetSet p i.2
  · have hnat : i.2 = natLambda p ω := ((mem_cosetSet_iff i.2 ω).mp hω).symm
    rw [Set.indicator_of_mem hω, ite_eq_left hnat, mul_one]
  · have hnat : i.2 ≠ natLambda p ω := fun h ↦ hω ((mem_cosetSet_iff i.2 ω).mpr h.symm)
    rw [Set.indicator_of_notMem hω, ite_eq_right hnat, mul_zero]

/-- The Plancherel unitary operator $\mathcal{F} : L^2(G) \simeq_{l i} L^2(G^*)$ (`main.tex:181`),
mapping the coset-Walsh Hilbert basis `cosetWalshBasis` to `dualCosetWalshBasis`. -/
noncomputable def plancherelEquiv (p : ℕ) (hp : 2 ≤ p) :
    Lp ℂ 2 (lcVilenkinHaar p hp) ≃ₗᵢ[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
  (cosetWalshBasis p hp).repr.trans (dualCosetWalshBasis p hp).repr.symm

@[simp]
theorem plancherelEquiv_cosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    plancherelEquiv p hp (cosetWalshL2 p hp i) = dualCosetWalshL2 p hp i := by
  dsimp [plancherelEquiv]
  rw [← coe_cosetWalshBasis, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single, coe_dualCosetWalshBasis]

@[simp]
theorem plancherelEquiv_symm_dualCosetWalshL2 {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ) :
    (plancherelEquiv p hp).symm (dualCosetWalshL2 p hp i) = cosetWalshL2 p hp i := by
  rw [← plancherelEquiv_cosetWalshL2 hp i, LinearIsometryEquiv.symm_apply_apply]

theorem inner_dualCosetWalshL2_plancherelEquiv {p : ℕ} (hp : 2 ≤ p) (i : ℕ × ℕ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    ⟪dualCosetWalshL2 p hp i, plancherelEquiv p hp f⟫_ℂ = ⟪cosetWalshL2 p hp i, f⟫_ℂ := by
  rw [← plancherelEquiv_cosetWalshL2 hp i, LinearIsometryEquiv.inner_map_map]

/-- Two continuous linear maps out of a Hilbert space that agree on a `HilbertBasis` are equal. -/
theorem eq_of_hilbertBasis_eq {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [T2Space F]
    (b : HilbertBasis ι ℂ E) (T₁ T₂ : E →L[ℂ] F)
    (h : ∀ i, T₁ (b i) = T₂ (b i)) (x : E) :
    T₁ x = T₂ x := by
  have h1 := (b.hasSum_repr x).mapL T₁
  have h2 := (b.hasSum_repr x).mapL T₂
  simp_rw [map_smul, h] at h1
  simp_rw [map_smul] at h2
  exact h1.unique h2

/-! ### 4. Unitary Translation, Modulation, Dilation, and $H^\perp$-Periodization -/

/-- Unitary translation operator $(T_y f)(x) = f(x - y)$ on $L^2(G)$ (`main.tex:305`, `314`). -/
noncomputable def translateL2 (p : ℕ) (hp : 2 ≤ p) (y : LcVilenkinGroup p) :
    Lp ℂ 2 (lcVilenkinHaar p hp) ≃ₗᵢ[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
  { Lp.compMeasurePreservingₗᵢ ℂ (fun x : LcVilenkinGroup p ↦ x + -y)
      (measurePreserving_add_right (lcVilenkinHaar p hp) (-y)) with
    invFun := Lp.compMeasurePreservingₗᵢ ℂ (fun x : LcVilenkinGroup p ↦ x + y)
      (measurePreserving_add_right (lcVilenkinHaar p hp) y)
    left_inv := fun f ↦ by
      ext1
      have h1 := Lp.coeFn_compMeasurePreserving
        ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : LcVilenkinGroup p ↦ x + -y)
          (measurePreserving_add_right (lcVilenkinHaar p hp) (-y))) f)
        (measurePreserving_add_right (lcVilenkinHaar p hp) y)
      have h2 :=
        (measurePreserving_add_right (lcVilenkinHaar p hp) y).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f
            (measurePreserving_add_right (lcVilenkinHaar p hp) (-y)))
      filter_upwards [h1, h2] with x hx₁ hx₂
      exact (hx₁.trans hx₂).trans (by dsimp; rw [add_neg_cancel_right])
    right_inv := fun f ↦ by
      ext1
      have h1 := Lp.coeFn_compMeasurePreserving
        ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : LcVilenkinGroup p ↦ x + y)
          (measurePreserving_add_right (lcVilenkinHaar p hp) y)) f)
        (measurePreserving_add_right (lcVilenkinHaar p hp) (-y))
      have h2 :=
        (measurePreserving_add_right (lcVilenkinHaar p hp) (-y)).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f
            (measurePreserving_add_right (lcVilenkinHaar p hp) y))
      filter_upwards [h1, h2] with x hx₁ hx₂
      exact (hx₁.trans hx₂).trans (by dsimp; rw [neg_add_cancel_right]) }

theorem coeFn_translateL2 {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    (translateL2 p hp y f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      fun x ↦ f (x - y) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right (lcVilenkinHaar p hp) (-y))] with x hx
  exact hx.trans (by dsimp; rw [← sub_eq_add_neg])

theorem memLp_mul_vilenkinPairing_star {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    MemLp (fun ω ↦ star (vilenkinPairing p y ω) * f ω) 2 (lcVilenkinHaar p hp) := by
  refine (Lp.memLp f).mono
    ((continuous_star.measurable.comp
      (measurable_vilenkinPairing_right hp y)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) ?_
  exact ae_of_all _ fun ω ↦ by rw [norm_mul, norm_star, norm_vilenkinPairing, one_mul]

theorem memLp_mul_vilenkinPairing {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    MemLp (fun ω ↦ vilenkinPairing p y ω * f ω) 2 (lcVilenkinHaar p hp) := by
  refine (Lp.memLp f).mono
    ((measurable_vilenkinPairing_right hp y).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) ?_
  exact ae_of_all _ fun ω ↦ by rw [norm_mul, norm_vilenkinPairing, one_mul]

/-- Unitary character-modulation operator $(M_y g)(\omega) = \overline{\chi(y, \omega)} g(\omega)$
on $L^2(G^*)$. -/
noncomputable def modulateL2 (p : ℕ) (hp : 2 ≤ p) (y : LcVilenkinGroup p) :
    Lp ℂ 2 (lcVilenkinHaar p hp) ≃ₗᵢ[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) where
  toFun f :=
    (memLp_mul_vilenkinPairing_star hp y f).toLp (fun ω ↦ star (vilenkinPairing p y ω) * f ω)
  map_add' f g := by
    ext1
    filter_upwards [(memLp_mul_vilenkinPairing_star hp y (f + g)).coeFn_toLp,
      (memLp_mul_vilenkinPairing_star hp y f).coeFn_toLp,
      (memLp_mul_vilenkinPairing_star hp y g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul_vilenkinPairing_star hp y f).toLp _)
        ((memLp_mul_vilenkinPairing_star hp y g).toLp _)] with ω h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
  map_smul' c f := by
    ext1
    filter_upwards [(memLp_mul_vilenkinPairing_star hp y (c • f)).coeFn_toLp,
      (memLp_mul_vilenkinPairing_star hp y f).coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mul_vilenkinPairing_star hp y f).toLp _)] with ω h1 h2 h3 h4
    rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  invFun f :=
    (memLp_mul_vilenkinPairing hp y f).toLp (fun ω ↦ vilenkinPairing p y ω * f ω)
  left_inv f := by
    ext1
    filter_upwards [(memLp_mul_vilenkinPairing hp y _).coeFn_toLp,
      (memLp_mul_vilenkinPairing_star hp y f).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, Complex.star_def, Complex.mul_conj', norm_vilenkinPairing,
      Complex.ofReal_one, one_pow, one_mul]
  right_inv f := by
    ext1
    filter_upwards [(memLp_mul_vilenkinPairing_star hp y _).coeFn_toLp,
      (memLp_mul_vilenkinPairing hp y f).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, mul_comm (star _), Complex.star_def, Complex.mul_conj',
      norm_vilenkinPairing, Complex.ofReal_one, one_pow, one_mul]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)]
    filter_upwards [(memLp_mul_vilenkinPairing_star hp y f).coeFn_toLp] with ω h1
    exact (congr_arg norm h1).trans (by rw [norm_mul, norm_star, norm_vilenkinPairing, one_mul])

theorem coeFn_modulateL2 {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    (modulateL2 p hp y f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      fun ω ↦ star (vilenkinPairing p y ω) * f ω :=
  (memLp_mul_vilenkinPairing_star hp y f).coeFn_toLp

/-- On $\mathrm{cosetSet}\, p\, \gamma \times \mathrm{cosetSet}\, p\, \beta$, the conjugate Fourier
kernel factors into the product of `star (cosetWalshFun p (γ, β) x)` and
`dualCosetWalshFun p (γ, β) ω`. -/
theorem star_vilenkinPairing_eq_mul_of_mem_cosetSet {p : ℕ} (hp : 2 ≤ p) {γ β : ℕ}
    {x ω : LcVilenkinGroup p} (hx : x ∈ cosetSet p γ) (hω : ω ∈ cosetSet p β) :
    star (vilenkinPairing p x ω) =
      star (cosetWalshFun p (γ, β) x) * dualCosetWalshFun p (γ, β) ω := by
  have : NeZero p := ⟨by omega⟩
  dsimp [cosetWalshFun, dualCosetWalshFun]
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hω]
  have hxH : projH p x = hElem p γ := by
    rw [← hElem_natLambda hp x, (mem_cosetSet_iff γ x).mp hx]
  have hωH : projH p ω = hElem p β := by
    rw [← hElem_natLambda hp ω, (mem_cosetSet_iff β ω).mp hω]
  conv_lhs => rw [← projU_add_projH x, ← projU_add_projH ω, hxH, hωH]
  rw [vilenkinPairing_add_left, vilenkinPairing_add_right, vilenkinPairing_add_right,
    vilenkinPairing_eq_one_of_mem_unitSubgroup (projU_mem_unitSubgroup x)
      (projU_mem_unitSubgroup ω),
    vilenkinPairing_eq_one_of_mem_discreteSubgroup (hElem_mem_discreteSubgroup p γ)
      (hElem_mem_discreteSubgroup p β),
    one_mul, mul_one, map_mul, ← walshG_def, walshG_projU, ← walshDual_def, walshDual_projU]

/-- If $f \in L^2(G)$ vanishes a.e. outside a single coset `cosetSet p γ`, then $f$ is integrable
and its integral Fourier transform on `cosetSet p β` equals
`⟪cosetWalshL2 p hp (γ, β), f⟫_ℂ * dualCosetWalshFun p (γ, β) ω`. -/
theorem vilenkinFourier_eq_inner_mul_of_support_cosetSet {p : ℕ} (hp : 2 ≤ p) (γ : ℕ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hsupp : ∀ᵐ x ∂lcVilenkinHaar p hp, x ∉ cosetSet p γ → (f : LcVilenkinGroup p → ℂ) x = 0)
    (β : ℕ) {ω : LcVilenkinGroup p} (hω : ω ∈ cosetSet p β) :
    vilenkinFourier p hp f ω =
      ⟪cosetWalshL2 p hp (γ, β), f⟫_ℂ * dualCosetWalshFun p (γ, β) ω := by
  rw [vilenkinFourier_def, L2.inner_def]
  have hae :
      (fun x ↦ (f x : ℂ) * star (vilenkinPairing p x ω)) =ᵐ[lcVilenkinHaar p hp]
        fun x ↦ ⟪(cosetWalshL2 p hp (γ, β) x : ℂ), (f x : ℂ)⟫_ℂ *
          dualCosetWalshFun p (γ, β) ω := by
    filter_upwards [hsupp, coeFn_cosetWalshL2 hp (γ, β)] with x hx hφ
    rw [hφ, RCLike.inner_apply, ← Complex.star_def]
    by_cases hmem : x ∈ cosetSet p γ
    · rw [star_vilenkinPairing_eq_mul_of_mem_cosetSet hp hmem hω]
      ring
    · rw [hx hmem, zero_mul, zero_mul, zero_mul]
  rw [integral_congr_ae hae, integral_mul_const]

/-- If $f \in L^2(G)$ vanishes a.e. outside `cosetSet p γ` and $g \in L^2(G^*)$ agrees a.e. with
`vilenkinFourier p hp f`, then `plancherelEquiv p hp f = g`. -/
theorem plancherelEquiv_eq_of_support_cosetSet {p : ℕ} (hp : 2 ≤ p) (γ : ℕ)
    (f g : Lp ℂ 2 (lcVilenkinHaar p hp))
    (hsupp : ∀ᵐ x ∂lcVilenkinHaar p hp, x ∉ cosetSet p γ → (f : LcVilenkinGroup p → ℂ) x = 0)
    (hg : (g : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp] vilenkinFourier p hp f) :
    plancherelEquiv p hp f = g := by
  refine (dualCosetWalshBasis p hp).repr.injective ?_
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    coe_dualCosetWalshBasis, inner_dualCosetWalshL2_plancherelEquiv]
  have hinner_g :
      ⟪dualCosetWalshL2 p hp i, g⟫_ℂ =
        ⟪cosetWalshL2 p hp (γ, i.2), f⟫_ℂ *
          ⟪dualCosetWalshL2 p hp i, dualCosetWalshL2 p hp (γ, i.2)⟫_ℂ := by
    rw [L2.inner_def (dualCosetWalshL2 p hp i) g,
      L2.inner_def (dualCosetWalshL2 p hp i) (dualCosetWalshL2 p hp (γ, i.2)),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg, coeFn_dualCosetWalshL2 hp i,
      coeFn_dualCosetWalshL2 hp (γ, i.2)] with ω hω hψ₁ hψ₂
    rw [hψ₁, hψ₂, hω, RCLike.inner_apply, RCLike.inner_apply]
    by_cases hmem : ω ∈ cosetSet p i.2
    · rw [vilenkinFourier_eq_inner_mul_of_support_cosetSet hp γ f hsupp i.2 hmem]
      ring
    · dsimp [dualCosetWalshFun]
      rw [Set.indicator_of_notMem hmem, map_zero, mul_zero, mul_zero, mul_zero]
  rw [hinner_g, inner_dualCosetWalshL2]
  by_cases hα : i.1 = γ
  · have hi : i = (γ, i.2) := Prod.ext hα rfl
    rw [ite_eq_left hi, mul_one, ← hi]
  · have hi : i ≠ (γ, i.2) := fun h ↦ hα (congr_arg Prod.fst h)
    rw [ite_eq_right hi, mul_zero]
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hsupp, coeFn_cosetWalshL2 hp i] with x hx hφ
    rw [hφ, RCLike.inner_apply]
    by_cases hmem : x ∈ cosetSet p γ
    · have hnot : x ∉ cosetSet p i.1 := by
        rw [mem_cosetSet_iff] at hmem ⊢
        omega
      dsimp [cosetWalshFun]
      rw [Set.indicator_of_notMem hnot, map_zero, mul_zero]
    · rw [hx hmem, zero_mul]
      rfl

/-- The integral Fourier transform of a translate $x \mapsto F(x - y)$ equals
$\overline{\chi(y, \omega)} \widehat{F}(\omega)$. -/
theorem vilenkinFourier_translate {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (F : LcVilenkinGroup p → ℂ) (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp (fun x ↦ F (x - y)) ω =
      star (vilenkinPairing p y ω) * vilenkinFourier p hp F ω := by
  have : NeZero p := ⟨by omega⟩
  rw [vilenkinFourier_def, vilenkinFourier_def, ← integral_const_mul]
  have hcomp :
      (fun x ↦ F (x - y) * star (vilenkinPairing p x ω)) =
        fun x ↦ (fun z ↦ F z * star (vilenkinPairing p (z + y) ω)) (x + -y) := by
    ext x
    dsimp
    rw [← sub_eq_add_neg, sub_add_cancel]
  rw [hcomp,
    integral_add_right_eq_self (fun z ↦ F z * star (vilenkinPairing p (z + y) ω)) (-y)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp
  rw [vilenkinPairing_add_left, map_mul]
  ring

/-- The Plancherel transform intertwines translation `translateL2` with modulation `modulateL2`:
$\mathcal{F}(T_y f) = M_y(\mathcal{F} f)$ (`main.tex:325`). -/
theorem plancherelEquiv_translateL2 {p : ℕ} (hp : 2 ≤ p) (y : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    plancherelEquiv p hp (translateL2 p hp y f) =
      modulateL2 p hp y (plancherelEquiv p hp f) := by
  let T₁ : Lp ℂ 2 (lcVilenkinHaar p hp) →L[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
    (plancherelEquiv p hp).toLinearIsometry.toContinuousLinearMap.comp
      (translateL2 p hp y).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (lcVilenkinHaar p hp) →L[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
    (modulateL2 p hp y).toLinearIsometry.toContinuousLinearMap.comp
      (plancherelEquiv p hp).toLinearIsometry.toContinuousLinearMap
  change T₁ f = T₂ f
  refine eq_of_hilbertBasis_eq (cosetWalshBasis p hp) T₁ T₂ (fun i ↦ ?_) f
  dsimp [T₁, T₂]
  rw [coe_cosetWalshBasis, plancherelEquiv_cosetWalshL2]
  set γ := natLambda p (hElem p i.1 + projH p y)
  have hprojH_sub : ∀ x : LcVilenkinGroup p, projH p (x - y) = projH p x - projH p y := by
    intro x
    ext k
    rw [projH_apply, LcVilenkinGroup.sub_apply, LcVilenkinGroup.sub_apply,
      projH_apply, projH_apply]
    split_ifs <;> simp
  have hsupp : ∀ᵐ x ∂lcVilenkinHaar p hp,
      x ∉ cosetSet p γ →
        (translateL2 p hp y (cosetWalshL2 p hp i) : LcVilenkinGroup p → ℂ) x = 0 := by
    filter_upwards [coeFn_translateL2 hp y (cosetWalshL2 p hp i),
      (measurePreserving_add_right (lcVilenkinHaar p hp) (-y)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_cosetWalshL2 hp i)] with x hx₁ hx₂ hnot
    have hx₂' : (cosetWalshL2 p hp i : LcVilenkinGroup p → ℂ) (x - y) =
        cosetWalshFun p i (x - y) := by
      simpa [sub_eq_add_neg] using hx₂
    rw [hx₁, hx₂']
    dsimp [cosetWalshFun]
    refine Set.indicator_of_notMem (fun hmem ↦ hnot ?_) _
    rw [mem_cosetSet_iff] at hmem ⊢
    have h1 : projH p (x - y) = hElem p i.1 := by
      rw [← hElem_natLambda hp (x - y), hmem]
    have h2 : projH p x = hElem p i.1 + projH p y := by
      rw [← sub_eq_iff_eq_add, ← hprojH_sub, h1]
    have h3 : projH p (hElem p i.1 + projH p y) = projH p x := by
      rw [← h2, projH_idem]
    rw [← natLambda_hElem hp (natLambda p x), ← natLambda_hElem hp γ,
      hElem_natLambda hp, hElem_natLambda hp, h3]
  refine plancherelEquiv_eq_of_support_cosetSet hp γ _ _ hsupp ?_
  have hae_four : ∀ ω : LcVilenkinGroup p,
      vilenkinFourier p hp (translateL2 p hp y (cosetWalshL2 p hp i)) ω =
        star (vilenkinPairing p y ω) * dualCosetWalshFun p i ω := by
    intro ω
    have hae_tr :
        (translateL2 p hp y (cosetWalshL2 p hp i) :
          LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
          fun x ↦ cosetWalshFun p i (x - y) := by
      filter_upwards [coeFn_translateL2 hp y (cosetWalshL2 p hp i),
        (measurePreserving_add_right (lcVilenkinHaar p hp) (-y)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_cosetWalshL2 hp i)] with x hx₁ hx₂
      exact hx₁.trans (by simpa [sub_eq_add_neg] using hx₂)
    have hcongr :
        vilenkinFourier p hp (translateL2 p hp y (cosetWalshL2 p hp i)) ω =
          vilenkinFourier p hp (fun x ↦ cosetWalshFun p i (x - y)) ω := by
      rw [vilenkinFourier_def, vilenkinFourier_def]
      exact integral_congr_ae (hae_tr.mono fun x hx ↦ by dsimp; rw [hx])
    rw [hcongr, vilenkinFourier_translate hp, vilenkinFourier_cosetWalshFun hp]
  filter_upwards [coeFn_modulateL2 hp y (dualCosetWalshL2 p hp i),
    coeFn_dualCosetWalshL2 hp i] with ω h1 h2
  rw [h1, h2, hae_four ω]

/-- Normalization factor $p^{n/2} = \sqrt{p^n}$ for the unitary dilation operator $D_n$
on $L^2(G)$. -/
noncomputable def dilateScale (p : ℕ) (n : ℤ) : ℂ :=
  ((Real.sqrt ((p : ℝ) ^ n) : ℝ) : ℂ)

@[simp]
theorem star_dilateScale (p : ℕ) (n : ℤ) :
    star (dilateScale p n) = dilateScale p n :=
  Complex.conj_ofReal _

theorem dilateScale_mul_self (p : ℕ) (n : ℤ) :
    dilateScale p n * dilateScale p n = (((p : ℝ) ^ n : ℝ) : ℂ) := by
  dsimp [dilateScale]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (zpow_nonneg (Nat.cast_nonneg p) n)]

theorem dilateScale_mul_neg {p : ℕ} (hp : 2 ≤ p) (n : ℤ) :
    dilateScale p n * dilateScale p (-n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [dilateScale]
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (zpow_nonneg (Nat.cast_nonneg p) n),
    ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, Real.sqrt_one, Complex.ofReal_one]

theorem toReal_ennreal_zpow (a : ℝ≥0∞) (n : ℤ) :
    (a ^ n).toReal = a.toReal ^ n := by
  cases n with
  | ofNat k =>
    change (a ^ (k : ℤ)).toReal = a.toReal ^ (k : ℤ)
    rw [zpow_natCast, zpow_natCast, ENNReal.toReal_pow]
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

theorem quasiMeasurePreserving_dilate {p : ℕ} (hp : 2 ≤ p) (n : ℤ) :
    QuasiMeasurePreserving (dilate p n) (lcVilenkinHaar p hp) (lcVilenkinHaar p hp) :=
  ⟨(measurable_dilate p n).aemeasurable, by
    rw [lcVilenkinHaar_map_dilate hp n]
    exact Measure.smul_absolutelyContinuous⟩

theorem memLp_dilate {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    MemLp (fun x ↦ dilateScale p n * f (dilate p n x)) 2 (lcVilenkinHaar p hp) := by
  have hptop : (p : ℝ≥0∞) ^ (-n) ≠ ∞ :=
    ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p) (-n)
  have hmp : MeasurePreserving (dilate p n) (lcVilenkinHaar p hp)
      (((p : ℝ≥0∞) ^ (-n)) • lcVilenkinHaar p hp) :=
    ⟨measurable_dilate p n, lcVilenkinHaar_map_dilate hp n⟩
  exact (((Lp.memLp f).smul_measure hptop).comp_measurePreserving hmp).const_mul (dilateScale p n)

/-- Unitary dilation operator $(D_n f)(x) = p^{n/2} f(A^n x)$ on $L^2(G)$
(`main.tex:305`, `314`). -/
noncomputable def dilateL2 (p : ℕ) (hp : 2 ≤ p) (n : ℤ) :
    Lp ℂ 2 (lcVilenkinHaar p hp) ≃ₗᵢ[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) where
  toFun f := (memLp_dilate hp n f).toLp (fun x ↦ dilateScale p n * f (dilate p n x))
  map_add' f g := by
    ext1
    have hmp := quasiMeasurePreserving_dilate hp n
    filter_upwards [(memLp_dilate hp n (f + g)).coeFn_toLp,
      (memLp_dilate hp n f).coeFn_toLp,
      (memLp_dilate hp n g).coeFn_toLp,
      hmp.ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add ((memLp_dilate hp n f).toLp _)
        ((memLp_dilate hp n g).toLp _)] with x h1 h2 h3 h4 h5
    change (f + g : Lp ℂ 2 _) (dilate p n x) = f (dilate p n x) + g (dilate p n x) at h4
    rw [h1, h4, h5, Pi.add_apply, h2, h3, mul_add]
  map_smul' c f := by
    ext1
    have hmp := quasiMeasurePreserving_dilate hp n
    filter_upwards [(memLp_dilate hp n (c • f)).coeFn_toLp,
      (memLp_dilate hp n f).coeFn_toLp,
      hmp.ae_eq_comp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((memLp_dilate hp n f).toLp _)] with x h1 h2 h3 h4
    change (c • f : Lp ℂ 2 _) (dilate p n x) = c * f (dilate p n x) at h3
    rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, h2, smul_eq_mul, mul_left_comm]
  invFun f := (memLp_dilate hp (-n) f).toLp (fun x ↦ dilateScale p (-n) * f (dilate p (-n) x))
  left_inv f := by
    ext1
    have hmp := quasiMeasurePreserving_dilate hp (-n)
    filter_upwards [(memLp_dilate hp (-n) _).coeFn_toLp,
      hmp.ae_eq_comp (memLp_dilate hp n f).coeFn_toLp] with x h1 h2
    dsimp at h2
    rw [h1, h2, ← mul_assoc, mul_comm (dilateScale p (-n)), dilateScale_mul_neg hp n,
      one_mul, dilate_apply_dilate_neg]
  right_inv f := by
    ext1
    have hmp := quasiMeasurePreserving_dilate hp n
    filter_upwards [(memLp_dilate hp n _).coeFn_toLp,
      hmp.ae_eq_comp (memLp_dilate hp (-n) f).coeFn_toLp] with x h1 h2
    dsimp at h2
    rw [h1, h2, ← mul_assoc, dilateScale_mul_neg hp n, one_mul, dilate_neg_apply_dilate]
  norm_map' f := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    congr 2
    rw [L2.inner_def, L2.inner_def]
    have hae :
        (fun x ↦ ⟪(((memLp_dilate hp n f).toLp
            (fun x ↦ dilateScale p n * f (dilate p n x)) : Lp ℂ 2 _) x : ℂ),
          (((memLp_dilate hp n f).toLp
            (fun x ↦ dilateScale p n * f (dilate p n x)) : Lp ℂ 2 _) x : ℂ)⟫_ℂ)
          =ᵐ[lcVilenkinHaar p hp]
        fun x ↦ (((p : ℝ) ^ n : ℝ) : ℂ) * ⟪(f (dilate p n x) : ℂ), (f (dilate p n x) : ℂ)⟫_ℂ := by
      filter_upwards [(memLp_dilate hp n f).coeFn_toLp] with x hx
      have hx' : (((memLp_dilate hp n f).toLp
          (fun x ↦ dilateScale p n * f (dilate p n x)) : Lp ℂ 2 _) x : ℂ) =
            dilateScale p n * f (dilate p n x) := hx
      rw [hx', RCLike.inner_apply, RCLike.inner_apply, map_mul,
        ← Complex.star_def, star_dilateScale, ← dilateScale_mul_self]
      ring
    refine (integral_congr_ae hae).trans ?_
    rw [integral_const_mul]
    have hmeas_inner : AEStronglyMeasurable
        (fun y : LcVilenkinGroup p ↦ ⟪(f y : ℂ), (f y : ℂ)⟫_ℂ)
        (Measure.map (dilate p n) (lcVilenkinHaar p hp)) := by
      rw [lcVilenkinHaar_map_dilate hp n]
      exact (continuous_inner.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable f))).smul_measure _
    rw [← integral_map (measurable_dilate p n).aemeasurable hmeas_inner,
      lcVilenkinHaar_map_dilate hp n, integral_smul_measure,
      toReal_ennreal_zpow, ENNReal.toReal_natCast, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hp0, add_neg_cancel,
      zpow_zero, Complex.ofReal_one, one_mul]

theorem coeFn_dilateL2 {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    (dilateL2 p hp n f : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      fun x ↦ dilateScale p n * f (dilate p n x) :=
  (memLp_dilate hp n f).coeFn_toLp

@[simp]
theorem dilateL2_symm (p : ℕ) (hp : 2 ≤ p) (n : ℤ) :
    (dilateL2 p hp n).symm = dilateL2 p hp (-n) := by
  ext1 f
  rfl

/-- Change-of-variables formula for the integral Fourier transform under dilation:
$\mathcal{F}(x \mapsto p^{n/2} F(A^n x))(\omega) = p^{-n/2} \widehat{F}(B^{-n} \omega)$
(`main.tex:188`, `325`). -/
theorem vilenkinFourier_dilate {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    {F : LcVilenkinGroup p → ℂ} (hF : AEStronglyMeasurable F (lcVilenkinHaar p hp))
    (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp (fun x ↦ dilateScale p n * F (dilate p n x)) ω =
      dilateScale p (-n) * vilenkinFourier p hp F (dilate p (-n) ω) := by
  have : NeZero p := ⟨by omega⟩
  rw [vilenkinFourier_def, vilenkinFourier_def]
  have hpair : ∀ x : LcVilenkinGroup p,
      vilenkinPairing p x ω = vilenkinPairing p (dilate p n x) (dilate p (-n) ω) := by
    intro x
    conv_lhs => rw [← dilate_neg_apply_dilate p n x]
    exact vilenkinPairing_dilate p (-n) (dilate p n x) ω
  simp_rw [hpair, mul_assoc, integral_const_mul]
  have hmeas_g : AEStronglyMeasurable
      (fun y : LcVilenkinGroup p ↦ F y * star (vilenkinPairing p y (dilate p (-n) ω)))
      (Measure.map (dilate p n) (lcVilenkinHaar p hp)) := by
    rw [lcVilenkinHaar_map_dilate hp n]
    exact (hF.mul (continuous_star.measurable.comp
      (measurable_vilenkinPairing_left hp (dilate p (-n) ω))).aestronglyMeasurable).smul_measure _
  rw [← integral_map (measurable_dilate p n).aemeasurable hmeas_g,
    lcVilenkinHaar_map_dilate hp n, integral_smul_measure,
    toReal_ennreal_zpow, ENNReal.toReal_natCast, Complex.real_smul, ← mul_assoc,
    ← dilateScale_mul_self p (-n), ← mul_assoc, dilateScale_mul_neg hp n, one_mul]

private theorem plancherelEquiv_dilateL2_of_nonneg {p : ℕ} (hp : 2 ≤ p) {n : ℤ} (hn : 0 ≤ n)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    plancherelEquiv p hp (dilateL2 p hp n f) =
      dilateL2 p hp (-n) (plancherelEquiv p hp f) := by
  let T₁ : Lp ℂ 2 (lcVilenkinHaar p hp) →L[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
    (plancherelEquiv p hp).toLinearIsometry.toContinuousLinearMap.comp
      (dilateL2 p hp n).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (lcVilenkinHaar p hp) →L[ℂ] Lp ℂ 2 (lcVilenkinHaar p hp) :=
    (dilateL2 p hp (-n)).toLinearIsometry.toContinuousLinearMap.comp
      (plancherelEquiv p hp).toLinearIsometry.toContinuousLinearMap
  change T₁ f = T₂ f
  refine eq_of_hilbertBasis_eq (cosetWalshBasis p hp) T₁ T₂ (fun i ↦ ?_) f
  dsimp [T₁, T₂]
  rw [coe_cosetWalshBasis, plancherelEquiv_cosetWalshL2]
  set γ := natLambda p (dilate p (-n) (hElem p i.1))
  have hmp := quasiMeasurePreserving_dilate hp n
  have hsupp : ∀ᵐ x ∂lcVilenkinHaar p hp,
      x ∉ cosetSet p γ →
        (dilateL2 p hp n (cosetWalshL2 p hp i) : LcVilenkinGroup p → ℂ) x = 0 := by
    filter_upwards [coeFn_dilateL2 hp n (cosetWalshL2 p hp i),
      hmp.ae_eq_comp (coeFn_cosetWalshL2 hp i)] with x hx₁ hx₂ hnot
    dsimp at hx₂
    rw [hx₁, hx₂]
    dsimp [cosetWalshFun]
    suffices h : dilate p n x ∉ cosetSet p i.1 by
      rw [Set.indicator_of_notMem h, mul_zero]
    intro hmem
    apply hnot
    rw [mem_cosetSet_iff] at hmem ⊢
    have h1 : projH p (dilate p n x) = hElem p i.1 := by
      rw [← hElem_natLambda hp (dilate p n x), hmem]
    have h2 : projH p x = projH p (dilate p (-n) (hElem p i.1)) := by
      ext j
      rw [projH_apply, projH_apply]
      split_ifs with hj
      · have hjn : j - n ≤ 0 := by omega
        have hEq := congr_arg (fun z : LcVilenkinGroup p ↦ z (j - n)) h1
        rw [projH_apply, ite_eq_left hjn, dilate_apply, sub_add_cancel] at hEq
        rw [hEq, dilate_apply, ← sub_eq_add_neg]
      · rfl
    rw [← natLambda_hElem hp (natLambda p x), ← natLambda_hElem hp γ,
      hElem_natLambda hp, hElem_natLambda hp, h2]
  refine plancherelEquiv_eq_of_support_cosetSet hp γ _ _ hsupp ?_
  have hae_four : ∀ ω : LcVilenkinGroup p,
      vilenkinFourier p hp (dilateL2 p hp n (cosetWalshL2 p hp i)) ω =
        dilateScale p (-n) * dualCosetWalshFun p i (dilate p (-n) ω) := by
    intro ω
    have hae_dil :
        (dilateL2 p hp n (cosetWalshL2 p hp i) :
          LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
          fun x ↦ dilateScale p n * cosetWalshFun p i (dilate p n x) := by
      filter_upwards [coeFn_dilateL2 hp n (cosetWalshL2 p hp i),
        hmp.ae_eq_comp (coeFn_cosetWalshL2 hp i)] with x hx₁ hx₂
      dsimp at hx₂
      rw [hx₁, hx₂]
    have hcongr :
        vilenkinFourier p hp (dilateL2 p hp n (cosetWalshL2 p hp i)) ω =
          vilenkinFourier p hp
            (fun x ↦ dilateScale p n * cosetWalshFun p i (dilate p n x)) ω := by
      rw [vilenkinFourier_def, vilenkinFourier_def]
      exact integral_congr_ae (hae_dil.mono fun x hx ↦ by dsimp; rw [hx])
    rw [hcongr, vilenkinFourier_dilate hp n (measurable_cosetWalshFun hp i).aestronglyMeasurable,
      vilenkinFourier_cosetWalshFun hp]
  have hmp_neg := quasiMeasurePreserving_dilate hp (-n)
  filter_upwards [coeFn_dilateL2 hp (-n) (dualCosetWalshL2 p hp i),
    hmp_neg.ae_eq_comp (coeFn_dualCosetWalshL2 hp i)] with ω h1 h2
  dsimp at h2
  rw [h1, h2, hae_four ω]

/-- The Plancherel transform intertwines dilation `dilateL2 p hp n` with `dilateL2 p hp (-n)`:
$\mathcal{F}(D_n f) = D_{-n}(\mathcal{F} f)$ (`main.tex:188`, `325`, `400`). -/
theorem plancherelEquiv_dilateL2 {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    plancherelEquiv p hp (dilateL2 p hp n f) =
      dilateL2 p hp (-n) (plancherelEquiv p hp f) := by
  rcases le_or_gt 0 n with hn | hn
  · exact plancherelEquiv_dilateL2_of_nonneg hp hn f
  · have hpos : 0 ≤ -n := by omega
    have h := plancherelEquiv_dilateL2_of_nonneg hp hpos (dilateL2 p hp n f)
    rw [neg_neg, ← dilateL2_symm p hp n, LinearIsometryEquiv.symm_apply_apply] at h
    have h' := congr_arg (dilateL2 p hp (-n)) h
    rw [← dilateL2_symm p hp n, LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'.symm

/-- Spectral representation of inner products of translates in $L^2(G)$ (`main.tex:408`):
$\langle T_{y_1} f, T_{y_2} f \rangle = \int_{G^*} \|\mathcal{F} f(\omega)\|^2
\overline{\chi(y_2 - y_1, \omega)}\, d\mu(\omega)$. -/
theorem inner_translateL2_eq_integral {p : ℕ} (hp : 2 ≤ p) (y₁ y₂ : LcVilenkinGroup p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    ⟪translateL2 p hp y₁ f, translateL2 p hp y₂ f⟫_ℂ =
      ∫ ω, ((‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω‖ ^ 2 : ℝ) : ℂ) *
        star (vilenkinPairing p (y₂ - y₁) ω) ∂lcVilenkinHaar p hp := by
  have : NeZero p := ⟨by omega⟩
  rw [← (plancherelEquiv p hp).inner_map_map, plancherelEquiv_translateL2,
    plancherelEquiv_translateL2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modulateL2 hp y₁ (plancherelEquiv p hp f),
    coeFn_modulateL2 hp y₂ (plancherelEquiv p hp f)] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, map_mul, ← Complex.star_def, star_star]
  have hsub : star (vilenkinPairing p (y₂ - y₁) ω) =
      vilenkinPairing p y₁ ω * star (vilenkinPairing p y₂ ω) := by
    rw [sub_eq_add_neg, vilenkinPairing_add_left, ← star_vilenkinPairing,
      star_mul', star_star, mul_comm]
  have hnorm :
      ((plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω) *
          star ((plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω) =
        ((‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  calc
    (star (vilenkinPairing p y₂ ω) *
        (plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω) *
      (vilenkinPairing p y₁ ω *
        star ((plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω))
      = (((plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω) *
          star ((plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω)) *
        (vilenkinPairing p y₁ ω * star (vilenkinPairing p y₂ ω)) := by ring
    _ = ((‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω‖ ^ 2 : ℝ) : ℂ) *
        star (vilenkinPairing p (y₂ - y₁) ω) := by rw [hnorm, hsub]

/-- Frequency-domain integral criterion for orthonormality of $H$-translates
$\{T_{h_{[\alpha]}} f\}_{\alpha \in \mathbb{N}}$ (`main.tex:410`):
orthonormality holds iff $\int_{G^*} \|\mathcal{F} f(\omega)\|^2 \overline{W_\gamma^*(\omega)}\,
d\mu(\omega) = \delta_{\gamma, 0}$ for all $\gamma \in \mathbb{N}$. -/
theorem orthonormal_translateL2_hElem_iff_integral {p : ℕ} (hp : 2 ≤ p)
    (f : Lp ℂ 2 (lcVilenkinHaar p hp)) :
    Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) f) ↔
      ∀ γ : ℕ,
        ∫ ω, ((‖(plancherelEquiv p hp f : LcVilenkinGroup p → ℂ) ω‖ ^ 2 : ℝ) : ℂ) *
          star (walshDual p γ ω) ∂lcVilenkinHaar p hp =
        if γ = 0 then 1 else 0 := by
  rw [orthonormal_iff_ite (𝕜 := ℂ)]
  constructor
  · intro horth γ
    have h := horth 0 γ
    rw [inner_translateL2_eq_integral hp, hElem_zero, sub_zero] at h
    simpa [eq_comm, walshDual_def] using h
  · intro hint α β
    rw [inner_translateL2_eq_integral hp]
    have hmem : hElem p β - hElem p α ∈ discreteSubgroup p :=
      (discreteSubgroup p).sub_mem (hElem_mem_discreteSubgroup p β)
        (hElem_mem_discreteSubgroup p α)
    set γ := natLambda p (hElem p β - hElem p α)
    have hγ : hElem p γ = hElem p β - hElem p α :=
      hElem_natLambda_of_mem hp hmem
    have hiff : (α = β) ↔ (γ = 0) := by
      constructor
      · rintro rfl
        dsimp [γ]
        rw [sub_self, ← hElem_zero p, natLambda_hElem hp]
      · intro hγ0
        have hsub0 : hElem p β - hElem p α = 0 := by
          rw [← hγ, hγ0, hElem_zero]
        have hEq : hElem p α = hElem p β := (sub_eq_zero.mp hsub0).symm
        rw [← natLambda_hElem hp α, ← natLambda_hElem hp β, hEq]
    have hwalsh : ∀ ω : LcVilenkinGroup p,
        star (vilenkinPairing p (hElem p β - hElem p α) ω) = star (walshDual p γ ω) := by
      intro ω
      rw [← hγ, walshDual_def]
    simp_rw [hwalsh, hint γ]
    by_cases h : α = β
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Exact $H$-translation congruence of measurable sets (`main.tex:398`, `557`):
a measurable subset $E$ is $H$-translation congruent to $F$ if there exists a countable
measurable partition $\{A_\alpha\}_{\alpha \in \mathbb{N}}$ of $E$ such that
$\{A_\alpha + h_{[\alpha]}\}_{\alpha \in \mathbb{N}}$ is a pairwise-disjoint partition of $F$. -/
def IsTranslationCongruent (p : ℕ) (E F : Set (LcVilenkinGroup p)) : Prop :=
  MeasurableSet E ∧ MeasurableSet F ∧
    ∃ A : ℕ → Set (LcVilenkinGroup p),
      (∀ α, MeasurableSet (A α)) ∧
      (Pairwise fun α₁ α₂ ↦ Disjoint (A α₁) (A α₂)) ∧
      (⋃ α, A α) = E ∧
      (Pairwise fun α₁ α₂ ↦
        Disjoint ((fun x ↦ x + hElem p α₁) '' A α₁) ((fun x ↦ x + hElem p α₂) '' A α₂)) ∧
      (⋃ α, (fun x ↦ x + hElem p α) '' A α) = F

/-- Characterization of $H^\perp$-translation congruence to $U^*$ via the projection
$\rho = \mathrm{projU}\, p : G^* \to U^*$ (`main.tex:557`): a measurable set $M \subseteq G^*$ is
$H^\perp$-translation congruent to $U^*$ if and only if $\rho|_M$ is a bijection between $M$
and $U^*$. -/
theorem isTranslationCongruent_unitSubgroup_iff_bijOn_projU {p : ℕ} (hp : 2 ≤ p)
    (M : Set (LcVilenkinGroup p)) :
    IsTranslationCongruent p M (unitSubgroup p : Set (LcVilenkinGroup p)) ↔
      MeasurableSet M ∧
        Set.BijOn (projU p) M (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  constructor
  · rintro ⟨hM, _, A, _, hA_disj, hA_union, hB_disj, hB_union⟩
    refine ⟨hM, fun ω _ ↦ projU_mem_unitSubgroup ω, ?_, ?_⟩
    · have hprojU_on : ∀ α : ℕ, ∀ ω ∈ A α, projU p ω = ω + hElem p α := by
        intro α ω hω
        have hmemU : ω + hElem p α ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
          rw [← hB_union]
          exact Set.mem_iUnion.mpr ⟨α, ω, hω, rfl⟩
        have hU : projU p (ω + hElem p α) = ω + hElem p α :=
          projU_eq_self_of_mem hmemU
        have hEq : projU p (ω + hElem p α) = projU p ω := by
          rw [projU_eq_iff_sub_mem_discreteSubgroup, add_sub_cancel_left]
          exact hElem_mem_discreteSubgroup p α
        exact hEq.symm.trans hU
      intro ω₁ hω₁ ω₂ hω₂ hEq
      rw [← hA_union, Set.mem_iUnion] at hω₁ hω₂
      rcases hω₁ with ⟨α₁, hω₁⟩
      rcases hω₂ with ⟨α₂, hω₂⟩
      have h1 := hprojU_on α₁ ω₁ hω₁
      have h2 := hprojU_on α₂ ω₂ hω₂
      have hsame : ω₁ + hElem p α₁ = ω₂ + hElem p α₂ := by rw [← h1, ← h2, hEq]
      have hα : α₁ = α₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hB_disj hne) ⟨ω₁, hω₁, rfl⟩ ⟨ω₂, hω₂, hsame.symm⟩
      subst hα
      exact add_right_cancel hsame
    · intro u hu
      have hprojU_on : ∀ α : ℕ, ∀ ω ∈ A α, projU p ω = ω + hElem p α := by
        intro α ω hω
        have hmemU : ω + hElem p α ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
          rw [← hB_union]
          exact Set.mem_iUnion.mpr ⟨α, ω, hω, rfl⟩
        have hU : projU p (ω + hElem p α) = ω + hElem p α :=
          projU_eq_self_of_mem hmemU
        have hEq : projU p (ω + hElem p α) = projU p ω := by
          rw [projU_eq_iff_sub_mem_discreteSubgroup, add_sub_cancel_left]
          exact hElem_mem_discreteSubgroup p α
        exact hEq.symm.trans hU
      rw [← hB_union, Set.mem_iUnion] at hu
      rcases hu with ⟨α, ω, hω, rfl⟩
      refine ⟨ω, ?_, hprojU_on α ω hω⟩
      rw [← hA_union]
      exact Set.mem_iUnion.mpr ⟨α, hω⟩
  · rintro ⟨hM, hbij⟩
    refine ⟨hM, measurableSet_unitSubgroup p, ?_⟩
    let β : ℕ → ℕ := fun α ↦ natLambda p (-hElem p α)
    have hβ_hElem : ∀ α : ℕ, hElem p (β α) = -hElem p α := fun α ↦
      hElem_natLambda_of_mem hp ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p α))
    have hβ_inv : ∀ α : ℕ, β (β α) = α := fun α ↦ by
      dsimp [β]
      rw [hβ_hElem, neg_neg, natLambda_hElem hp]
    let A : ℕ → Set (LcVilenkinGroup p) := fun α ↦ M ∩ cosetSet p (β α)
    have hprojU_on : ∀ α : ℕ, ∀ ω ∈ A α, ω + hElem p α = projU p ω := by
      intro α ω hω
      have hcoset : natLambda p ω = β α := (mem_cosetSet_iff (β α) ω).mp hω.2
      have hH : projH p ω = -hElem p α := by
        rw [← hElem_natLambda hp ω, hcoset, hβ_hElem]
      conv_lhs => rw [← projU_add_projH ω, hH, neg_add_cancel_right]
    refine ⟨A, fun α ↦ hM.inter (measurableSet_cosetSet hp (β α)), ?_, ?_, ?_, ?_⟩
    · intro α₁ α₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      have hEq : β α₁ = β α₂ := by
        rw [← (mem_cosetSet_iff (β α₁) ω).mp h1.2, ← (mem_cosetSet_iff (β α₂) ω).mp h2.2]
      rw [← hβ_inv α₁, ← hβ_inv α₂, hEq]
    · ext ω
      simp only [Set.mem_iUnion, A, Set.mem_inter_iff, mem_cosetSet_iff]
      exact ⟨fun ⟨_, hω, _⟩ ↦ hω,
        fun hω ↦ ⟨β (natLambda p ω), hω, (hβ_inv (natLambda p ω)).symm⟩⟩
    · intro α₁ α₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨ω₁, hω₁, rfl⟩ ⟨ω₂, hω₂, hEq⟩
      dsimp at hEq
      rw [hprojU_on α₁ ω₁ hω₁, hprojU_on α₂ ω₂ hω₂] at hEq
      have hsame : ω₁ = ω₂ := hbij.injOn hω₁.1 hω₂.1 hEq.symm
      subst hsame
      apply hne
      have hβEq : β α₁ = β α₂ := by
        rw [← (mem_cosetSet_iff (β α₁) ω₁).mp hω₁.2, ← (mem_cosetSet_iff (β α₂) ω₁).mp hω₂.2]
      rw [← hβ_inv α₁, ← hβ_inv α₂, hβEq]
    · ext u
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨α, ω, hω, rfl⟩
        rw [hprojU_on α ω hω]
        exact hbij.mapsTo hω.1
      · intro hu
        rcases hbij.surjOn hu with ⟨ω, hωM, rfl⟩
        refine ⟨β (natLambda p ω), ω, ⟨hωM, ?_⟩, ?_⟩
        · rw [mem_cosetSet_iff, hβ_inv]
        · exact hprojU_on (β (natLambda p ω)) ω
            ⟨hωM, (mem_cosetSet_iff _ ω).mpr (hβ_inv (natLambda p ω)).symm⟩

end Papers.arxiv_2008_06185
