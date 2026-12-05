module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06185.Multiresolution

/-!
# Theorem 2.6 (Farkov): MRA Characterization for Compactly Supported Refinable Functions

This module formalizes Theorem 2.6 (`main.tex:350-359`, Farkov) and the concrete Haar scaling
function witness $\mathbf{1}_U$ in Mahapatra, Swain, and Singh, *Wavelet Sets and Generalized
Scaling Sets on Vilenkin Group* (`arXiv:2008.06185v1`).
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 4. Theorem 2.6 (Farkov): MRA Characterization for Compactly Supported Refinable Functions -/

/-- For a compactly supported refinable function $\phi \in L^2_c(G)$, its Plancherel Fourier
transform agrees almost everywhere with the pointwise integral Fourier transform
`vilenkinFourier p hp φ`. -/
theorem coeFn_plancherelEquiv_of_isCompactlySupportedRefinable {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ} (hφ : IsCompactlySupportedRefinable p hp n a φ) :
    (plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
      vilenkinFourier p hp φ := by
  classical
  have hcoset : ∀ α : ℕ,
      (plancherelEquiv p hp ((hφ.memLp.indicator
        (measurableSet_cosetSet hp α).nullMeasurableSet).toLp
        ((cosetSet p α).indicator φ)) : LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
        vilenkinFourier p hp ((cosetSet p α).indicator φ) := fun α ↦ by
    have hmem_ind := hφ.memLp.indicator (measurableSet_cosetSet hp α).nullMeasurableSet
    set fα : Lp ℂ 2 (lcVilenkinHaar p hp) := hmem_ind.toLp ((cosetSet p α).indicator φ)
    have hsupp : ∀ᵐ x ∂lcVilenkinHaar p hp,
        x ∉ cosetSet p α → (fα : LcVilenkinGroup p → ℂ) x = 0 := by
      filter_upwards [hmem_ind.coeFn_toLp] with x hx hnot
      rw [hx, Set.indicator_of_notMem hnot]
    have hEq_f : vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) =
        vilenkinFourier p hp ((cosetSet p α).indicator φ) := by
      ext ω; rw [vilenkinFourier_def, vilenkinFourier_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_ind.coeFn_toLp] with x hx; rw [hx]
    have hmeas_F : Measurable (vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ)) := by
      have hpw_fun : vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) =
          fun ω ↦ ∑' β : ℕ, (cosetSet p β).indicator
            (fun ω ↦ ⟪cosetWalshL2 p hp (α, β), fα⟫_ℂ * dualCosetWalshFun p (α, β) ω) ω := by
        ext ω; rw [tsum_eq_single (natLambda p ω)]
        · rw [Set.indicator_of_mem ((mem_cosetSet_iff (natLambda p ω) ω).mpr rfl)]
          exact vilenkinFourier_eq_inner_mul_of_support_cosetSet hp α fα hsupp _
            ((mem_cosetSet_iff (natLambda p ω) ω).mpr rfl)
        · intro β hne
          exact Set.indicator_of_notMem (fun hm ↦ hne ((mem_cosetSet_iff β ω).mp hm).symm) _
      rw [hpw_fun]
      refine Measurable.tsum fun β ↦ Measurable.indicator ?_ (measurableSet_cosetSet hp β)
      exact measurable_const.mul (measurable_dualCosetWalshFun hp (α, β))
    have hnorm_F : ∫⁻ ω, ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) ω‖ₑ ^ 2
        ∂lcVilenkinHaar p hp ≠ ∞ := by
      rw [lintegral_lcVilenkinHaar_aemeasurable hp ((hmeas_F.eNorm).pow_const 2).aemeasurable]
      have hterm : ∀ β : ℕ,
          ∫⁻ g, ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ₑ ^ 2
            ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) =
          ‖⟪cosetWalshL2 p hp (α, β), fα⟫_ℂ‖ₑ ^ 2 := fun β ↦ by
        have hpt : ∀ g, ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ)
            (cosetEmbed p β g)‖ₑ ^ 2 = ‖⟪cosetWalshL2 p hp (α, β), fα⟫_ℂ‖ₑ ^ 2 := fun g ↦ by
          have hm : cosetEmbed p β g ∈ cosetSet p β :=
            (mem_cosetSet_iff β _).mpr (natLambda_cosetEmbed hp β g)
          rw [vilenkinFourier_eq_inner_mul_of_support_cosetSet hp α fα hsupp β hm, eNorm_mul]
          have h1 : ‖dualCosetWalshFun p (α, β) (cosetEmbed p β g)‖ₑ = 1 := by
            rw [← ofReal_norm, norm_dualCosetWalshFun_eq_indicator, Set.indicator_of_mem hm,
              Pi.one_apply, ENNReal.ofReal_one]
          rw [h1, mul_one]
        simp_rw [hpt]; rw [lintegral_const, measure_univ, mul_one]
      rw [lintegral_tsum (f := fun (β : ℕ) (g : Vilenkin.Group (constBase p)) ↦
        ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) (cosetEmbed p β g)‖ₑ ^ 2)
        fun β ↦ ((hmeas_F.eNorm.pow_const 2).comp (measurable_cosetEmbed p β)).aemeasurable]
      simp_rw [hterm]
      have hmem2 : Memℓp (⇑((cosetWalshBasis p hp).repr fα)) 2 :=
        ((cosetWalshBasis p hp).repr fα).2
      have hsum_all : Summable (fun i : ℕ × ℕ ↦ ‖(cosetWalshBasis p hp).repr fα i‖ ^ 2) := by
        simpa using hmem2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hsum : Summable (fun β : ℕ ↦ ‖(cosetWalshBasis p hp).repr fα (α, β)‖ ^ 2) :=
        hsum_all.comp_injective (fun β₁ β₂ h ↦ by simpa using h)
      have hconv : (∑' β : ℕ, ‖⟪cosetWalshL2 p hp (α, β), fα⟫_ℂ‖ₑ ^ 2) =
          ENNReal.ofReal (∑' β : ℕ, ‖(cosetWalshBasis p hp).repr fα (α, β)‖ ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
        refine tsum_congr fun β ↦ ?_
        rw [HilbertBasis.repr_apply_apply, coe_cosetWalshBasis,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hconv]; exact ENNReal.ofReal_ne_top
    have hlt_F : eLpNorm (vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ)) 2
        (lcVilenkinHaar p hp) < ∞ := by
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas_F.aestronglyMeasurable,
        eLpNorm', ENNReal.toReal_ofNat, one_div]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have h2 : (fun ω ↦ ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) ω‖ₑ ^ (2 : ℝ)) =
          fun ω ↦ ‖vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ) ω‖ₑ ^ (2 : ℕ) :=
        funext fun _ ↦ ENNReal.rpow_natCast _ 2
      rw [h2]; exact hnorm_F
    have hmem_F : MemLp (vilenkinFourier p hp (fα : LcVilenkinGroup p → ℂ)) 2
        (lcVilenkinHaar p hp) := by
      rw [MemLp]; exact hlt_F
    rw [plancherelEquiv_eq_of_support_cosetSet hp α fα (hmem_F.toLp _) hsupp hmem_F.coeFn_toLp,
      ← hEq_f]
    exact hmem_F.coeFn_toLp
  have hcoeFn_sum : ∀ (S : Finset ℕ) (u : ℕ → Lp ℂ 2 (lcVilenkinHaar p hp)),
      ((∑ α ∈ S, u α : Lp ℂ 2 (lcVilenkinHaar p hp)) : LcVilenkinGroup p →
        ℂ) =ᵐ[lcVilenkinHaar p hp]
        fun x ↦ ∑ α ∈ S, (u α : LcVilenkinGroup p → ℂ) x := fun S u ↦ by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (lcVilenkinHaar p hp)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (u a) (∑ α ∈ s, u α), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
  have hsum_Lp : hφ.memLp.toLp φ = ∑ α ∈ Finset.range (p ^ n),
      (hφ.memLp.indicator (measurableSet_cosetSet hp α).nullMeasurableSet).toLp
        ((cosetSet p α).indicator φ) := by
    refine Lp.ext ?_
    have hcoe_sum : ((∑ α ∈ Finset.range (p ^ n),
        (hφ.memLp.indicator (measurableSet_cosetSet hp α).nullMeasurableSet).toLp
          ((cosetSet p α).indicator φ) : Lp ℂ 2 (lcVilenkinHaar p hp)) :
          LcVilenkinGroup p → ℂ) =ᵐ[lcVilenkinHaar p hp]
        fun x ↦ ∑ α ∈ Finset.range (p ^ n), (cosetSet p α).indicator φ x := by
      have hall : ∀ᵐ x ∂lcVilenkinHaar p hp, ∀ α ∈ Finset.range (p ^ n),
          (((hφ.memLp.indicator (measurableSet_cosetSet hp α).nullMeasurableSet).toLp
            ((cosetSet p α).indicator φ) : Lp ℂ 2 (lcVilenkinHaar p hp)) :
            LcVilenkinGroup p → ℂ) x = (cosetSet p α).indicator φ x :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun α _ ↦
          (hφ.memLp.indicator (measurableSet_cosetSet hp α).nullMeasurableSet).coeFn_toLp
      filter_upwards [hcoeFn_sum _ _, hall] with x hx1 hx2
      rw [hx1]; exact Finset.sum_congr rfl hx2
    filter_upwards [hφ.memLp.coeFn_toLp, hcoe_sum] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hlt : natLambda p x < p ^ n
    · rw [Finset.sum_eq_single (natLambda p x)]
      · rw [Set.indicator_of_mem ((mem_cosetSet_iff _ _).mpr rfl)]
      · intro α _ hne
        exact Set.indicator_of_notMem (fun hm ↦ hne ((mem_cosetSet_iff α x).mp hm).symm) _
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hlt) hnot
    · rw [refinable_eq_zero_of_le_natLambda hp hφ (not_lt.mp hlt), eq_comm]
      refine Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem (fun hm ↦ hlt ?_) _
      rw [mem_cosetSet_iff] at hm; rw [hm]; exact Finset.mem_range.mp hα
  have hF_sum : ∀ ω, vilenkinFourier p hp φ ω =
      ∑ α ∈ Finset.range (p ^ n), vilenkinFourier p hp ((cosetSet p α).indicator φ) ω := fun ω ↦ by
    rw [vilenkinFourier_def]
    simp_rw [vilenkinFourier_def]
    have hint : ∀ α ∈ Finset.range (p ^ n), Integrable
        (fun x ↦ (cosetSet p α).indicator φ x * star (vilenkinPairing p x ω))
        (lcVilenkinHaar p hp) := fun α _ ↦ by
      have h1 : Integrable (fun x ↦ φ x * star (vilenkinPairing p x ω)) (lcVilenkinHaar p hp) :=
        (integrable_of_isCompactlySupportedRefinable hp hφ).mono
          ((integrable_of_isCompactlySupportedRefinable hp hφ).aestronglyMeasurable.mul
            (continuous_star.measurable.comp
              (measurable_vilenkinPairing_left hp ω)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by rw [norm_mul, norm_star, norm_vilenkinPairing, mul_one])
      refine (h1.indicator (measurableSet_cosetSet hp α)).congr (ae_of_all _ fun x ↦ ?_)
      by_cases hm : x ∈ cosetSet p α <;> simp [hm]
    rw [← integral_finsetSum _ hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← Finset.sum_mul]; congr 1
    by_cases hlt : natLambda p x < p ^ n
    · rw [Finset.sum_eq_single (natLambda p x)]
      · rw [Set.indicator_of_mem ((mem_cosetSet_iff _ _).mpr rfl)]
      · intro α _ hne
        exact Set.indicator_of_notMem (fun hm ↦ hne ((mem_cosetSet_iff α x).mp hm).symm) _
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hlt) hnot
    · rw [refinable_eq_zero_of_le_natLambda hp hφ (not_lt.mp hlt), eq_comm]
      refine Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem (fun hm ↦ hlt ?_) _
      rw [mem_cosetSet_iff] at hm; rw [hm]; exact Finset.mem_range.mp hα
  rw [hsum_Lp, map_sum]
  have hall : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ α ∈ Finset.range (p ^ n),
      (plancherelEquiv p hp ((hφ.memLp.indicator
        (measurableSet_cosetSet hp α).nullMeasurableSet).toLp
        ((cosetSet p α).indicator φ)) : LcVilenkinGroup p → ℂ) ω =
      vilenkinFourier p hp ((cosetSet p α).indicator φ) ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun α _ ↦ hcoset α
  filter_upwards [hcoeFn_sum _ _, hall] with ω hω1 hω2
  rw [hω1, hF_sum ω]
  exact Finset.sum_congr rfl hω2

/-- Finite CQF tree sum identity: if $\sum_{l=0}^{p-1} |m(\omega + \delta_l)|^2 = 1$ for all
$\omega \in G^*$, then for every depth $K \in \mathbb{N}$ and every $\omega \in G^*$,
$$\sum_{\alpha = 0}^{p^K - 1} \prod_{j=0}^{K-1} |m(B^{-(j+1)}(\omega + h_{[\alpha]}))|^2 = 1.$$ -/
private theorem sum_prod_norm_refinementMask_sq {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {a : ℕ → ℂ}
    (hcqf : ∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p n a (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1) :
    ∀ (K : ℕ) (ω : LcVilenkinGroup p),
      (∑ α ∈ Finset.range (p ^ K),
        ∏ j ∈ Finset.range K,
          ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (ω + hElem p α))‖ ^ 2) = 1 := by
  have : NeZero p := ⟨by omega⟩
  intro K
  induction K with
  | zero => intro ω; simp
  | succ K ih =>
    intro ω
    have hbij : (∑ α ∈ Finset.range (p ^ (K + 1)),
        ∏ j ∈ Finset.range (K + 1),
          ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (ω + hElem p α))‖ ^ 2) =
      ∑ l ∈ Finset.range p, ∑ q ∈ Finset.range (p ^ K),
        ∏ j ∈ Finset.range (K + 1),
          ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (ω + hElem p (l + p * q)))‖ ^ 2 := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun (lq : ℕ × ℕ) _ ↦ lq.1 + p * lq.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro ⟨l, q⟩ hlq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hlq
        rw [Finset.mem_range, pow_succ']
        calc l + p * q < p + p * q := Nat.add_lt_add_right hlq.1 _
          _ = p * (q + 1) := by ring
          _ ≤ p * p ^ K := Nat.mul_le_mul_left p hlq.2
      · intro ⟨l₁, q₁⟩ hlq₁ ⟨l₂, q₂⟩ hlq₂ hEq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hlq₁ hlq₂
        have hmod : l₁ = l₂ := by
          have := congr_arg (· % p) hEq
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hlq₁.1, Nat.mod_eq_of_lt hlq₂.1] at this
        have hdiv : q₁ = q₂ := by
          have := congr_arg (· / p) hEq
          rwa [Nat.add_mul_div_left _ _ (by omega : 0 < p),
            Nat.add_mul_div_left _ _ (by omega : 0 < p),
            Nat.div_eq_of_lt hlq₁.1, Nat.div_eq_of_lt hlq₂.1, zero_add, zero_add] at this
        exact Prod.ext hmod hdiv
      · intro α hα
        rw [Finset.mem_range, pow_succ'] at hα
        refine ⟨(α % p, α / p),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hα)⟩, ?_⟩
        exact Nat.mod_add_div α p
    rw [hbij]
    have hstep : ∀ l ∈ Finset.range p,
        (∑ q ∈ Finset.range (p ^ K),
          ∏ j ∈ Finset.range (K + 1),
            ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (ω + hElem p (l + p * q)))‖ ^ 2) =
        ‖refinementMask p n a (dilate p (-1) ω + deltaElem p (l : ZMod p))‖ ^ 2 := fun l hl ↦ by
      have hl' : l < p := Finset.mem_range.mp hl
      have harg0 : ∀ q : ℕ,
          dilate p (-1) (ω + hElem p (l + p * q)) =
            (dilate p (-1) ω + deltaElem p (l : ZMod p)) + hElem p q := fun q ↦ by
        rw [map_add, dilate_neg_one_hElem hp (l + p * q)]
        have hcast : ((l + p * q : ℕ) : ZMod p) = (l : ZMod p) := by simp
        have hdiv : (l + p * q) / p = q := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hl', zero_add]
        rw [hcast, hdiv]; abel
      have hterm : ∀ q : ℕ,
          (∏ j ∈ Finset.range (K + 1),
            ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (ω + hElem p (l + p * q)))‖ ^ 2) =
          ‖refinementMask p n a (dilate p (-1) ω + deltaElem p (l : ZMod p))‖ ^ 2 *
          ∏ j ∈ Finset.range K,
            ‖refinementMask p n a (dilate p (-((j : ℤ) + 1))
              ((dilate p (-1) ω + deltaElem p (l : ZMod p)) + hElem p q))‖ ^ 2 := fun q ↦ by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, zero_add, harg0 q,
          refinementMask_add_of_mem_discreteSubgroup n a _ (hElem_mem_discreteSubgroup p q)]
        rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hdil : dilate p (-(((j + 1 : ℕ) : ℤ) + 1)) (ω + hElem p (l + p * q)) =
            dilate p (-((j : ℤ) + 1)) ((dilate p (-1) ω + deltaElem p (l : ZMod p)) +
              hElem p q) := by
          rw [← harg0 q, ← dilate_add]; congr 2
        rw [hdil]
      simp_rw [hterm, ← Finset.mul_sum]; rw [ih, mul_one]
    rw [Finset.sum_congr rfl hstep, hcqf]

/-- For a compactly supported refinable function satisfying the CQF identity and having no blocked
sets, the periodized squared Fourier modulus $\sum_{\beta \in \mathbb{N}} |\widehat{\phi}(\omega +
h_{[\beta]})|^2$
equals $1$ everywhere on $G^*$. -/
private theorem periodizedFourierSq_eq_one_of_not_exists_isBlockedSet {p : ℕ} (hp : 2 ≤ p)
    {n : ℕ} {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ) (hφ0 : vilenkinFourier p hp φ 0 = 1)
    (hcqf : ∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p n a (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1)
    (hno : ¬ ∃ M : Set (LcVilenkinGroup p), IsBlockedSet p n a M)
    (ω : LcVilenkinGroup p) :
    periodizedFourierSq p hp φ ω = 1 := by
  classical
  have : NeZero p := ⟨by omega⟩
  have hm0 : refinementMask p n a 0 = 1 := refinable_refinementMask_zero hp hφ hφ0
  suffices hU : ∀ u : LcVilenkinGroup p, u ∈ unitSubgroup p → periodizedFourierSq p hp φ u = 1 by
    have hper : periodizedFourierSq p hp φ ω = periodizedFourierSq p hp φ (projU p ω) := by
      rw [periodizedFourierSq_def, periodizedFourierSq_def]
      let eH : ℕ ≃ ℕ :=
        { toFun := fun β ↦ natLambda p (hElem p (natLambda p ω) + hElem p β)
          invFun := fun β ↦ natLambda p (-hElem p (natLambda p ω) + hElem p β)
          left_inv := fun β ↦ by
            dsimp; rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
              (hElem_mem_discreteSubgroup p _) (hElem_mem_discreteSubgroup p _)),
              neg_add_cancel_left, natLambda_hElem hp]
          right_inv := fun β ↦ by
            dsimp; rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
              ((discreteSubgroup p).neg_mem (hElem_mem_discreteSubgroup p _))
              (hElem_mem_discreteSubgroup p _)), add_neg_cancel_left, natLambda_hElem hp] }
      have hterm : ∀ β : ℕ, ω + hElem p β = projU p ω + hElem p (eH β) := fun β ↦ by
        conv_lhs => rw [← projU_add_projH ω, ← hElem_natLambda hp ω]
        dsimp [eH]
        rw [hElem_natLambda_of_mem hp ((discreteSubgroup p).add_mem
          (hElem_mem_discreteSubgroup p _) (hElem_mem_discreteSubgroup p _))]; abel
      simp_rw [hterm]
      exact Equiv.tsum_eq eH (fun β ↦ ‖vilenkinFourier p hp φ (projU p ω + hElem p β)‖ ^ 2)
    rw [hper]; exact hU (projU p ω) (projU_mem_unitSubgroup ω)
  obtain ⟨E, hE_comp, _, hE_cong, c, hc_pos, hc_le⟩ :=
    (satisfiesModifiedCohen_iff p n a).mp
      ((satisfiesModifiedCohen_iff_not_exists_isBlockedSet hp hm0).mpr hno)
  have hcover : E ⊆ ⋃ R : ℕ, (nhdSubgroup p (-(R : ℤ)) : Set (LcVilenkinGroup p)) := fun x _ ↦ by
    rcases x.exists_lower_bound with ⟨kx, hkx⟩
    refine Set.mem_iUnion.mpr ⟨(1 - kx).toNat, mem_nhdSubgroup_iff.mpr fun j hj ↦ hkx j (by omega)⟩
  rcases hE_comp.elim_finite_subcover
      (fun R : ℕ ↦ (nhdSubgroup p (-(R : ℤ)) : Set (LcVilenkinGroup p)))
      (fun R ↦ isOpen_nhdSubgroup p (-(R : ℤ))) hcover with ⟨S, hSE⟩
  set R : ℕ := S.sup id
  have hE_sub : E ⊆ (nhdSubgroup p (-(R : ℤ)) : Set (LcVilenkinGroup p)) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hSE hx) with ⟨r, hrS, hxr⟩
    have hrR : r ≤ R := Finset.le_sup (f := id) hrS
    exact nhdSubgroup_antitone p (by omega : -(R : ℤ) ≤ -(r : ℤ)) hxr
  set N : ℕ := n - 1
  set L : ℕ := R + N + 1
  let P : ℕ → LcVilenkinGroup p → ℕ → ℝ := fun K v α ↦
    ∏ j ∈ Finset.range K,
      ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) (v + hElem p α))‖ ^ 2
  have hP_nonneg : ∀ K v α, 0 ≤ P K v α := fun K v α ↦
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hP_sum : ∀ K v, ∑ α ∈ Finset.range (p ^ K), P K v α = 1 :=
    sum_prod_norm_refinementMask_sq hp hcqf
  set δ : ℝ := (c ^ 2) ^ L
  have hδ_pos : 0 < δ := pow_pos (sq_pos_of_pos hc_pos) L
  have hgood_L : ∀ v ∈ unitSubgroup p,
      δ ≤ ∑ α ∈ Finset.range (p ^ (L - N)), P L v α := fun v hv ↦ by
    obtain ⟨ω₀, hω₀E, hproj⟩ :=
      ((isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp E).mp hE_cong).2.2.2 hv
    set β₀ := natLambda p ω₀
    have hω₀_eq : ω₀ = v + hElem p β₀ := by
      conv_lhs => rw [← projU_add_projH ω₀, hproj, ← hElem_natLambda hp ω₀]
    have hβ₀_lt : β₀ < p ^ (L - N) := by
      have h1 : β₀ < p ^ R := (mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp R ω₀).mp (hE_sub hω₀E)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hP_ge : δ ≤ P L v β₀ := by
      have hprod_const : (∏ _j ∈ Finset.range L, c ^ 2) = δ := by
        rw [Finset.prod_const, Finset.card_range]
      rw [← hprod_const]
      have hprod_le : ∀ s : Finset ℕ,
          (∏ _j ∈ s, c ^ 2) ≤
            ∏ j ∈ s, ‖refinementMask p n a (dilate p (-((j : ℤ) + 1)) ω₀)‖ ^ 2 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (pow_le_pow_left₀ hc_pos.le (hc_le j ω₀ hω₀E) 2) ih
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      dsimp only [P]
      rw [← hω₀_eq]
      exact hprod_le (Finset.range L)
    exact hP_ge.trans (Finset.single_le_sum (f := P L v) (fun α _ ↦ hP_nonneg L v α)
      (Finset.mem_range.mpr hβ₀_lt))
  have htail_L : ∀ v ∈ unitSubgroup p,
      (∑ α ∈ Finset.Ico (p ^ (L - N)) (p ^ L), P L v α) ≤ 1 - δ := fun v hv ↦ by
    have hle : p ^ (L - N) ≤ p ^ L := Nat.pow_le_pow_right (by omega) (Nat.sub_le L N)
    have hsplit : (∑ α ∈ Finset.range (p ^ (L - N)), P L v α) +
        (∑ α ∈ Finset.Ico (p ^ (L - N)) (p ^ L), P L v α) = 1 := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      have hunion : Finset.range (p ^ (L - N)) ∪ Finset.Ico (p ^ (L - N)) (p ^ L) =
          Finset.range (p ^ L) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hunion, hP_sum L v]
    linarith [hgood_L v hv]
  have h1mδ_nonneg : 0 ≤ 1 - δ := by
    have := htail_L 0 (unitSubgroup p).zero_mem
    have hnn : 0 ≤ ∑ α ∈ Finset.Ico (p ^ (L - N)) (p ^ L), P L 0 α :=
      Finset.sum_nonneg fun _ _ ↦ hP_nonneg L 0 _
    linarith
  have hP_split : ∀ (K₁ K₂ : ℕ) (v : LcVilenkinGroup p) (α₁ α₂ : ℕ), α₁ < p ^ K₁ →
      P (K₁ + K₂) v (α₁ + p ^ K₁ * α₂) =
        P K₁ v α₁ * P K₂ (dilate p (-(K₁ : ℤ)) (v + hElem p α₁)) α₂ := by
    intro K₁ K₂ v α₁ α₂ hα₁
    have hshift : dilate p (-(K₁ : ℤ)) (v + hElem p (α₁ + p ^ K₁ * α₂)) =
        dilate p (-(K₁ : ℤ)) (v + hElem p α₁) + hElem p α₂ := by
      have hadd : hElem p (α₁ + p ^ K₁ * α₂) = hElem p α₁ + dilate p (K₁ : ℤ) (hElem p α₂) := by
        rw [dilate_nat_hElem hp K₁ α₂]
        have h2 : ∀ j : ℤ, (hElem p α₁ + hElem p (p ^ K₁ * α₂)) j =
            hElem p (α₁ + p ^ K₁ * α₂) j := fun j ↦ by
          by_cases hj : j ≤ 0
          · rw [LcVilenkinGroup.add_apply, hElem_apply_of_nonpos hp _ hj,
              hElem_apply_of_nonpos hp _ hj, hElem_apply_of_nonpos hp _ hj]
            set k := (-j).toNat
            rw [Vilenkin.digit_def, Vilenkin.digit_def, Vilenkin.digit_def, radix_constBase]
            by_cases hk : k < K₁
            · have hq1 : (p ^ K₁ * α₂) / p ^ k = p ^ (K₁ - k) * α₂ := by
                rw [show p ^ K₁ = p ^ k * p ^ (K₁ - k) by rw [← pow_add, Nat.add_sub_cancel' hk.le],
                  mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega) k)]
              have hq2 : (α₁ + p ^ K₁ * α₂) / p ^ k = α₁ / p ^ k + p ^ (K₁ - k) * α₂ := by
                rw [show p ^ K₁ * α₂ = p ^ k * (p ^ (K₁ - k) * α₂) by
                    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le],
                  Nat.add_mul_div_left _ _ (pow_pos (by omega) k)]
              have hdvd : p ∣ p ^ (K₁ - k) * α₂ :=
                dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
              rw [hq1, hq2, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod]
              simp
            · have hge : K₁ ≤ k := not_lt.mp hk
              have hdiv1 : α₁ / p ^ k = 0 :=
                Nat.div_eq_of_lt (lt_of_lt_of_le hα₁ (Nat.pow_le_pow_right (by omega) hge))
              have hdiv2 : (α₁ + p ^ K₁ * α₂) / p ^ k = (p ^ K₁ * α₂) / p ^ k := by
                rw [show p ^ k = p ^ K₁ * p ^ (k - K₁) by rw [← pow_add, Nat.add_sub_cancel' hge],
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                  Nat.add_mul_div_left _ _ (pow_pos (by omega) K₁),
                  Nat.div_eq_of_lt hα₁, zero_add,
                  Nat.mul_div_cancel_left _ (pow_pos (by omega) K₁)]
              rw [hdiv1, hdiv2]; simp
          · rw [LcVilenkinGroup.add_apply, hElem_apply_of_pos p _ (not_le.mp hj),
              hElem_apply_of_pos p _ (not_le.mp hj), hElem_apply_of_pos p _ (not_le.mp hj),
                add_zero]
        ext j; exact (h2 j).symm
      rw [hadd, ← add_assoc, map_add, dilate_neg_apply_dilate]
    dsimp [P]
    rw [Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' : j < K₁ := Finset.mem_range.mp hj
      have harg : dilate p (-((j : ℤ) + 1)) (v + hElem p (α₁ + p ^ K₁ * α₂)) =
          dilate p (-((j : ℤ) + 1)) (v + hElem p α₁) +
            hElem p (p ^ (K₁ - (j + 1)) * α₂) := by
        have h1 : dilate p (-((j : ℤ) + 1)) (v + hElem p (α₁ + p ^ K₁ * α₂)) =
            dilate p ((K₁ - (j + 1) : ℕ) : ℤ)
              (dilate p (-(K₁ : ℤ)) (v + hElem p (α₁ + p ^ K₁ * α₂))) := by
          rw [← dilate_add]; congr 2; omega
        rw [h1, hshift, map_add, ← dilate_add, dilate_nat_hElem hp]
        congr 1; congr 2; omega
      rw [harg, refinementMask_add_of_mem_discreteSubgroup n a _ (hElem_mem_discreteSubgroup p _)]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have harg : dilate p (-(((K₁ + j : ℕ) : ℤ) + 1)) (v + hElem p (α₁ + p ^ K₁ * α₂)) =
          dilate p (-((j : ℤ) + 1)) (dilate p (-(K₁ : ℤ)) (v + hElem p α₁) + hElem p α₂) := by
        rw [← hshift, ← dilate_add]; congr 2; push_cast; ring
      rw [harg]
  have hP_absorb_zero : ∀ (K : ℕ) (z : LcVilenkinGroup p), z ∈ nhdSubgroup p (N : ℤ) →
      P K z 0 = 1 := fun K z hz ↦ by
    dsimp [P]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hmem : dilate p (-((j : ℤ) + 1)) (z + hElem p 0) ∈ nhdSubgroup p (n : ℤ) := by
      rw [hElem_zero, add_zero, mem_nhdSubgroup_dilate_iff]
      exact nhdSubgroup_antitone p (by omega : (n : ℤ) + -((j : ℤ) + 1) ≤ (N : ℤ)) hz
    rw [refinementMask_eq_zero_eval_of_mem_nhdSubgroup hp n a hmem, hm0, norm_one, one_pow]
  have hP_absorb_pos : ∀ (K : ℕ) (z : LcVilenkinGroup p), z ∈ nhdSubgroup p (N : ℤ) →
      ∀ α ∈ Finset.range (p ^ K), 0 < α → P K z α = 0 := fun K z hz α hα hαpos ↦ by
    have hsum1 := hP_sum K z
    have h0mem : (0 : ℕ) ∈ Finset.range (p ^ K) := Finset.mem_range.mpr (pow_pos (by omega) K)
    rw [← Finset.add_sum_erase _ _ h0mem, hP_absorb_zero K z hz] at hsum1
    have hrest : ∑ β ∈ (Finset.range (p ^ K)).erase 0, P K z β = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun β _ ↦ hP_nonneg K z β)).mp hrest α
      (Finset.mem_erase.mpr ⟨by omega, hα⟩)
  have hnatLambda_add : ∀ (u : LcVilenkinGroup p) (α : ℕ), u ∈ unitSubgroup p →
      natLambda p (u + hElem p α) = α := fun u α hu ↦ by
    have hEq : u + hElem p α = cosetEmbed p α (toVilenkinGroup p u) := by
      rw [cosetEmbed_apply, ofVilenkinGroup_toVilenkinGroup_of_mem hu, add_comm]
    rw [hEq, natLambda_cosetEmbed hp]
  have hdil_mem_N : ∀ (K : ℕ) (u : LcVilenkinGroup p) (α : ℕ),
      u ∈ unitSubgroup p → N ≤ K → α < p ^ (K - N) →
      dilate p (-(K : ℤ)) (u + hElem p α) ∈ nhdSubgroup p (N : ℤ) := fun K u α hu hNK hα ↦ by
    rw [mem_nhdSubgroup_dilate_iff]
    have hmem : u + hElem p α ∈ nhdSubgroup p (-((K - N : ℕ) : ℤ)) := by
      rw [mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp (K - N), hnatLambda_add u α hu]; exact hα
    exact nhdSubgroup_antitone p (by omega : (N : ℤ) + -(K : ℤ) ≤ -((K - N : ℕ) : ℤ)) hmem
  have hdil_mem_U : ∀ (K : ℕ) (u : LcVilenkinGroup p) (α : ℕ),
      u ∈ unitSubgroup p → α < p ^ K →
      dilate p (-(K : ℤ)) (u + hElem p α) ∈ unitSubgroup p := fun K u α hu hα ↦ by
    rw [unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add,
      mem_nhdSubgroup_neg_nat_iff_natLambda_lt hp K, hnatLambda_add u α hu]
    exact hα
  have htail_m : ∀ (m : ℕ) (u : LcVilenkinGroup p), u ∈ unitSubgroup p →
      (∑ α ∈ Finset.Ico (p ^ (m * L - N)) (p ^ (m * L)), P (m * L) u α) ≤ (1 - δ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro u _
      simp only [zero_mul, Nat.zero_sub, pow_zero, Finset.Ico_self, Finset.sum_empty]
      exact zero_le_one
    | succ m ih =>
      intro u hu
      by_cases hm0' : m = 0
      · subst hm0'; simp only [zero_add, one_mul, pow_one]; exact htail_L u hu
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0'
      have hNmL : N ≤ m * L := le_trans (by omega : N ≤ L) (Nat.le_mul_of_pos_left L hm_pos)
      set K₁ := m * L
      have hbij : (∑ α ∈ Finset.Ico (p ^ ((m + 1) * L - N)) (p ^ ((m + 1) * L)),
            P ((m + 1) * L) u α) =
          ∑ α₁ ∈ Finset.range (p ^ K₁),
            P K₁ u α₁ *
            ∑ α₂ ∈ Finset.Ico (p ^ (L - N)) (p ^ L),
              P L (dilate p (-(K₁ : ℤ)) (u + hElem p α₁)) α₂ := by
        have hEq1 : (m + 1) * L = K₁ + L := by ring
        have hEq2 : K₁ + L - N = K₁ + (L - N) := by omega
        rw [hEq1, hEq2]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine (Finset.sum_bij (fun (q : ℕ × ℕ) _ ↦ q.1 + p ^ K₁ * q.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨α₁, α₂⟩ hq
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hq
          rw [Finset.mem_Ico, pow_add, pow_add]
          refine ⟨le_trans (Nat.mul_le_mul_left _ hq.2.1) (Nat.le_add_left _ _), ?_⟩
          calc α₁ + p ^ K₁ * α₂ < p ^ K₁ + p ^ K₁ * α₂ := Nat.add_lt_add_right hq.1 _
            _ = p ^ K₁ * (α₂ + 1) := by ring
            _ ≤ p ^ K₁ * p ^ L := Nat.mul_le_mul_left _ hq.2.2
        · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hEq
          rw [Finset.mem_product, Finset.mem_range] at ha hb
          have hm1 : a₁ = b₁ := by
            have := congr_arg (· % p ^ K₁) hEq
            rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
          have hm2 : a₂ = b₂ := by
            have hpos : 0 < p ^ K₁ := pow_pos (by omega) K₁
            have := congr_arg (· / p ^ K₁) hEq
            rwa [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
              Nat.div_eq_of_lt ha.1, Nat.div_eq_of_lt hb.1, zero_add, zero_add] at this
          exact Prod.ext hm1 hm2
        · intro α hα
          rw [Finset.mem_Ico, pow_add, pow_add] at hα
          have hpos : 0 < p ^ K₁ := pow_pos (by omega) K₁
          refine ⟨(α % p ^ K₁, α / p ^ K₁), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (Nat.mod_lt _ hpos), Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hpos).mpr
              (by simpa [mul_comm] using hα.1), Nat.div_lt_of_lt_mul hα.2⟩⟩, Nat.mod_add_div _ _⟩
        · intro ⟨α₁, α₂⟩ hq
          rw [Finset.mem_product, Finset.mem_range] at hq
          exact (hP_split K₁ L u α₁ α₂ hq.1).symm
      rw [hbij]
      have hunion : Finset.range (p ^ K₁) =
          Finset.range (p ^ (K₁ - N)) ∪ Finset.Ico (p ^ (K₁ - N)) (p ^ K₁) := by
        have hle : p ^ (K₁ - N) ≤ p ^ K₁ := Nat.pow_le_pow_right (by omega) (Nat.sub_le K₁ N)
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
      have hfirst : ∑ α₁ ∈ Finset.range (p ^ (K₁ - N)),
          P K₁ u α₁ * ∑ α₂ ∈ Finset.Ico (p ^ (L - N)) (p ^ L),
            P L (dilate p (-(K₁ : ℤ)) (u + hElem p α₁)) α₂ = 0 := by
        refine Finset.sum_eq_zero fun α₁ hα₁ ↦ ?_
        have hinner : ∑ α₂ ∈ Finset.Ico (p ^ (L - N)) (p ^ L),
            P L (dilate p (-(K₁ : ℤ)) (u + hElem p α₁)) α₂ = 0 := by
          refine Finset.sum_eq_zero fun α₂ hα₂ ↦ ?_
          have hmemN := hdil_mem_N K₁ u α₁ hu hNmL (Finset.mem_range.mp hα₁)
          have hα₂_pos : 0 < α₂ := lt_of_lt_of_le (pow_pos (by omega) (L - N))
            (Finset.mem_Ico.mp hα₂).1
          exact hP_absorb_pos L _ hmemN α₂ (Finset.mem_range.mpr (Finset.mem_Ico.mp hα₂).2) hα₂_pos
        rw [hinner, mul_zero]
      rw [hfirst, zero_add]
      calc (∑ α₁ ∈ Finset.Ico (p ^ (K₁ - N)) (p ^ K₁),
              P K₁ u α₁ * ∑ α₂ ∈ Finset.Ico (p ^ (L - N)) (p ^ L),
                P L (dilate p (-(K₁ : ℤ)) (u + hElem p α₁)) α₂)
          ≤ ∑ α₁ ∈ Finset.Ico (p ^ (K₁ - N)) (p ^ K₁), P K₁ u α₁ * (1 - δ) := by
            refine Finset.sum_le_sum fun α₁ hα₁ ↦ mul_le_mul_of_nonneg_left ?_ (hP_nonneg K₁ u α₁)
            exact htail_L _ (hdil_mem_U K₁ u α₁ hu (Finset.mem_Ico.mp hα₁).2)
        _ = (∑ α₁ ∈ Finset.Ico (p ^ (K₁ - N)) (p ^ K₁), P K₁ u α₁) * (1 - δ) := by
            rw [← Finset.sum_mul]
        _ ≤ (1 - δ) ^ m * (1 - δ) := mul_le_mul_of_nonneg_right (ih u hu) h1mδ_nonneg
        _ = (1 - δ) ^ (m + 1) := by rw [pow_succ]
  intro u hu
  rw [periodizedFourierSq_def]
  have hsumm := summable_norm_vilenkinFourier_add_hElem_sq hp hφ u
  have hterm_eq : ∀ (m : ℕ), 1 ≤ m → ∀ α ∈ Finset.range (p ^ (m * L - N)),
      ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2 = P (m * L) u α := fun m hm α hα ↦ by
    have hNmL : N ≤ m * L := le_trans (by omega : N ≤ L) (Nat.le_mul_of_pos_left L hm)
    have hmemN := hdil_mem_N (m * L) u α hu hNmL (Finset.mem_range.mp hα)
    have hmem_n1 : dilate p (-((m * L : ℕ) : ℤ)) (u + hElem p α) ∈ nhdSubgroup p ((n : ℤ) - 1) :=
      nhdSubgroup_antitone p (by omega : (n : ℤ) - 1 ≤ (N : ℤ)) hmemN
    rw [refinable_fourier_eq_prod_mul hp hφ (m * L) (u + hElem p α),
      refinable_vilenkinFourier_eq_one_of_mem_nhdSubgroup hp hφ hφ0 hmem_n1, mul_one,
      norm_prod, ← Finset.prod_pow]
  have hbounds : ∀ m : ℕ, 1 ≤ m →
      1 - (1 - δ) ^ m ≤
        ∑ α ∈ Finset.range (p ^ (m * L - N)), ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2 ∧
      (∑ α ∈ Finset.range (p ^ (m * L - N)), ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2) ≤ 1 := by
    intro m hm
    have hsum_eq : ∑ α ∈ Finset.range (p ^ (m * L - N)),
        ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2 =
        ∑ α ∈ Finset.range (p ^ (m * L - N)), P (m * L) u α :=
      Finset.sum_congr rfl (hterm_eq m hm)
    rw [hsum_eq]
    have hle : p ^ (m * L - N) ≤ p ^ (m * L) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le (m * L) N)
    have hsplit : (∑ α ∈ Finset.range (p ^ (m * L - N)), P (m * L) u α) +
        (∑ α ∈ Finset.Ico (p ^ (m * L - N)) (p ^ (m * L)), P (m * L) u α) = 1 := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
      have hun : Finset.range (p ^ (m * L - N)) ∪ Finset.Ico (p ^ (m * L - N)) (p ^ (m * L)) =
          Finset.range (p ^ (m * L)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hun, hP_sum (m * L) u]
    have htail_nn : 0 ≤ ∑ α ∈ Finset.Ico (p ^ (m * L - N)) (p ^ (m * L)), P (m * L) u α :=
      Finset.sum_nonneg fun _ _ ↦ hP_nonneg (m * L) u _
    exact ⟨by linarith [htail_m m u hu], by linarith⟩
  have htsum_ge : 1 ≤ ∑' α : ℕ, ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2 := by
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ 1 - (1 - δ) ^ m) Filter.atTop (𝓝 1) := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - δ) ^ m) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h1mδ_nonneg (by linarith)
      simpa using tendsto_const_nhds.sub hpow
    refine le_of_tendsto ht1 (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    exact (hbounds m hm).1.trans (hsumm.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _))
  have htsum_le : (∑' α : ℕ, ‖vilenkinFourier p hp φ (u + hElem p α)‖ ^ 2) ≤ 1 := by
    refine hsumm.tsum_le_of_sum_range_le fun M ↦ ?_
    obtain ⟨m, hm1, hMm⟩ : ∃ m : ℕ, 1 ≤ m ∧ M ≤ p ^ (m * L - N) := by
      refine ⟨M + 1, by omega, ?_⟩
      have hL_ge : N + 1 ≤ L := by omega
      have hmul : (M + 1) * (N + 1) ≤ (M + 1) * L := Nat.mul_le_mul_left _ hL_ge
      have h1 : M ≤ (M + 1) * L - N := by
        have : M + N ≤ (M + 1) * (N + 1) := by nlinarith
        omega
      exact le_trans h1 (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < p)))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMm)
      (fun _ _ _ ↦ sq_nonneg _)).trans (hbounds m hm1).2
  exact le_antisymm htsum_le htsum_ge

/-- Theorem 2.6 (`main.tex:350-359`, Farkov), equivalence `(a) ↔ (c)`: for a compactly supported
refinable function $\phi \in L^2_c(G)$ with $\widehat{\phi}(\theta) = 1$, $m(\theta) = 1$, and
$\sum_{l=0}^{p-1} |m(\omega \oplus \delta_l)|^2 = 1$, $\phi$ generates an MRA in $L^2(G)$ if and
only if its refinement mask $m$ has no blocked sets. -/
theorem generatesVilenkinMRA_iff_not_exists_isBlockedSet {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (hφ0 : vilenkinFourier p hp φ 0 = 1)
    (_hm0 : refinementMask p n a 0 = 1)
    (hcqf : ∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p n a (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1) :
    GeneratesVilenkinMRA p hp (hφ.memLp.toLp φ) ↔
      ¬ ∃ M : Set (LcVilenkinGroup p), IsBlockedSet p n a M := by
  have : NeZero p := ⟨by omega⟩
  have hPl := coeFn_plancherelEquiv_of_isCompactlySupportedRefinable hp hφ
  constructor
  · intro hMRA ⟨M, hM⟩
    have horth : Orthonormal ℂ (fun α : ℕ ↦ translateL2 p hp (hElem p α) (hφ.memLp.toLp φ)) :=
      ((isVilenkinMRA_iff p hp _ _).mp ((generatesVilenkinMRA_iff p hp _).mp hMRA)).2.2.2.2.2.2.1
    have hae1 : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' β : ℕ, ENNReal.ofReal
          (‖(plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ)
            (ω + hElem p β)‖ ^ 2)) = 1 :=
      (orthonormal_translateL2_hElem_iff_ae_tsum hp (hφ.memLp.toLp φ)).mp horth
    have hae_v : ∀ᵐ ω ∂lcVilenkinHaar p hp,
        (∑' β : ℕ, ENNReal.ofReal (‖vilenkinFourier p hp φ (ω + hElem p β)‖ ^ 2)) = 1 := by
      have htr : ∀ β : ℕ, ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ) (ω + hElem p β) =
            vilenkinFourier p hp φ (ω + hElem p β) := fun β ↦
        (measurePreserving_add_right (lcVilenkinHaar p hp)
          (hElem p β)).quasiMeasurePreserving.ae_eq_comp hPl
      filter_upwards [hae1, ae_all_iff.mpr htr] with ω hω hEq
      simpa [hEq] using hω
    rcases ((isBlockedSet_iff p n a M).mp hM).1 with ⟨S, _, hSne, _, hMeq⟩
    rcases hSne with ⟨s₀, hs₀⟩
    have hsub_M : cylinderCoset p (n - 1) s₀ ⊆ M := by
      rw [hMeq]; exact Set.subset_biUnion_of_mem hs₀
    have hpos : 0 < lcVilenkinHaar p hp (cylinderCoset p (n - 1) s₀) := by
      rw [lcVilenkinHaar_cylinderCoset hp]
      exact ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p) _
    have hne : (cylinderCoset p (n - 1) s₀ ∩
        {ω | (∑' β : ℕ, ENNReal.ofReal (‖vilenkinFourier p hp φ (ω + hElem p β)‖ ^ 2)) =
          1}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : cylinderCoset p (n - 1) s₀ ⊆
          {ω | (∑' β : ℕ, ENNReal.ofReal (‖vilenkinFourier p hp φ (ω + hElem p β)‖ ^ 2)) = 1}ᶜ :=
        fun ω hω hmem ↦ Set.eq_empty_iff_forall_notMem.mp hempty ω ⟨hω, hmem⟩
      have hzero : lcVilenkinHaar p hp (cylinderCoset p (n - 1) s₀) = 0 :=
        measure_mono_null hsub_compl (ae_iff.mp hae_v)
      exact hpos.ne' hzero
    rcases hne with ⟨u, hu_cyl, hu_one⟩
    have hzero_all : ∀ β : ℕ, vilenkinFourier p hp φ (u + hElem p β) = 0 := fun β ↦ by
      obtain ⟨j, hj⟩ := exists_refinementMask_dilate_eq_zero_of_isBlockedSet hp hM (hsub_M hu_cyl) β
      rw [refinable_fourier_eq_prod_mul hp hφ (j + 1) (u + hElem p β)]
      have hprod0 : (∏ i ∈ Finset.range (j + 1),
          refinementMask p n a (dilate p (-((i : ℤ) + 1)) (u + hElem p β))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj
      rw [hprod0, zero_mul]
    have hu_eq : (∑' β : ℕ, ENNReal.ofReal (‖vilenkinFourier p hp φ (u + hElem p β)‖ ^ 2)) = 1 :=
      hu_one
    simp only [hzero_all, norm_zero, sq, mul_zero, ENNReal.ofReal_zero,
      tsum_zero, zero_ne_one] at hu_eq
  · intro hno
    rw [generatesVilenkinMRA_iff_fourier hp]
    refine ⟨?_, ?_, ?_⟩
    · have htr : ∀ β : ℕ, ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ) (ω + hElem p β) =
            vilenkinFourier p hp φ (ω + hElem p β) := fun β ↦
        (measurePreserving_add_right (lcVilenkinHaar p hp)
          (hElem p β)).quasiMeasurePreserving.ae_eq_comp hPl
      filter_upwards [ae_all_iff.mpr htr] with ω hEq
      simp_rw [hEq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (summable_norm_vilenkinFourier_add_hElem_sq hp hφ ω)]
      have h1 := periodizedFourierSq_eq_one_of_not_exists_isBlockedSet hp hφ hφ0 hcqf hno ω
      rw [periodizedFourierSq_def] at h1
      rw [h1, ENNReal.ofReal_one]
    · have hdil_ae : ∀ j : ℕ, ∀ᵐ ω ∂lcVilenkinHaar p hp,
          (plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ) (dilate p (-(j : ℤ)) ω) =
            vilenkinFourier p hp φ (dilate p (-(j : ℤ)) ω) := fun j ↦
        (quasiMeasurePreserving_dilate hp (-(j : ℤ))).ae_eq_comp hPl
      filter_upwards [ae_all_iff.mpr hdil_ae] with ω hEq
      simp_rw [hEq]
      rcases ω.exists_lower_bound with ⟨kω, hkω⟩
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
        ⟨((n : ℤ) - kω).toNat, fun j hj ↦ ?_⟩)
      have hmem : dilate p (-(j : ℤ)) ω ∈ nhdSubgroup p ((n : ℤ) - 1) :=
        mem_nhdSubgroup_iff.mpr fun r hr ↦ by rw [dilate_apply]; exact hkω (r + -(j : ℤ)) (by omega)
      change 1 = ‖vilenkinFourier p hp φ (dilate p (-(j : ℤ)) ω)‖
      rw [refinable_vilenkinFourier_eq_one_of_mem_nhdSubgroup hp hφ hφ0 hmem, norm_one]
    · refine ⟨refinementMask p n a, measurable_refinementMask hp n a,
        fun α ω ↦ refinementMask_add_of_mem_discreteSubgroup n a ω (hElem_mem_discreteSubgroup p α),
        ?_, ?_⟩
      · refine MemLp.of_bound
          ((measurable_refinementMask hp n a).comp
            (measurable_ofVilenkinGroup p)).aestronglyMeasurable
          (∑ α ∈ Finset.range (p ^ n), ‖a α‖) (ae_of_all _ fun g ↦ ?_)
        rw [refinementMask_def]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [norm_mul, norm_star, walshDual_def, norm_vilenkinPairing, mul_one]
      · filter_upwards [(quasiMeasurePreserving_dilate hp 1).ae_eq_comp hPl, hPl] with ω h1 h2
        change (plancherelEquiv p hp (hφ.memLp.toLp φ) : LcVilenkinGroup p → ℂ) (dilate p 1 ω) =
          vilenkinFourier p hp φ (dilate p 1 ω) at h1
        rw [h1, h2, vilenkinFourier_dilate_one_eq_refinementMask_mul hp hφ ω]

/-- Theorem 2.6 (`main.tex:350-359`, Farkov), equivalence `(a) ↔ (b)`: for a compactly supported
refinable function $\phi \in L^2_c(G)$ with $\widehat{\phi}(\theta) = 1$, $m(\theta) = 1$, and
$\sum_{l=0}^{p-1} |m(\omega \oplus \delta_l)|^2 = 1$, $\phi$ generates an MRA in $L^2(G)$ if and
only if its refinement mask $m$ satisfies the modified Cohen's condition. -/
theorem generatesVilenkinMRA_iff_satisfiesModifiedCohen {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {a : ℕ → ℂ} {φ : LcVilenkinGroup p → ℂ}
    (hφ : IsCompactlySupportedRefinable p hp n a φ)
    (hφ0 : vilenkinFourier p hp φ 0 = 1)
    (hm0 : refinementMask p n a 0 = 1)
    (hcqf : ∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p n a (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1) :
    GeneratesVilenkinMRA p hp (hφ.memLp.toLp φ) ↔ SatisfiesModifiedCohen p n a :=
  (generatesVilenkinMRA_iff_not_exists_isBlockedSet hp hφ hφ0 hm0 hcqf).trans
    (satisfiesModifiedCohen_iff_not_exists_isBlockedSet hp hm0).symm

/-! ### 5. Concrete Non-Vacuity Witness: Haar Scaling Function $\mathbf{1}_U$ -/

/-- Explicit Fourier transform of the Haar scaling function $\mathbf{1}_U$:
$\widehat{\mathbf{1}_U}(\omega) = \mathbf{1}_{U^*}(\omega)$. -/
theorem vilenkinFourier_unitIndicatorFun {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    vilenkinFourier p hp (unitIndicatorFun p) ω =
      (unitSubgroup p : Set (LcVilenkinGroup p)).indicator (fun _ ↦ (1 : ℂ)) ω := by
  have : NeZero p := ⟨by omega⟩
  rw [vilenkinFourier_def]
  simp_rw [unitIndicatorFun_def]
  have hEq : (fun x ↦ (unitSubgroup p : Set (LcVilenkinGroup p)).indicator (fun _ ↦ (1 : ℂ)) x *
      star (vilenkinPairing p x ω)) =
      (cosetSet p 0).indicator (fun x ↦ star (vilenkinPairing p x ω)) := by
    ext x; rw [cosetSet_zero hp]; by_cases hx : x ∈ (unitSubgroup p : Set (LcVilenkinGroup p))
    · simp [hx]
    · simp [hx]
  have hmeas_star : Measurable (fun x : LcVilenkinGroup p ↦ star (vilenkinPairing p x ω)) :=
    continuous_star.measurable.comp (measurable_vilenkinPairing_left hp ω)
  rw [hEq, integral_indicator (measurableSet_cosetSet hp 0),
    ← map_cosetEmbed_haarMeasure hp 0,
    integral_map (measurable_cosetEmbed p 0).aemeasurable hmeas_star.aestronglyMeasurable]
  have hpt : (fun g ↦ star (vilenkinPairing p (cosetEmbed p 0 g) ω)) =
      fun g ↦ star (Vilenkin.vilenkinFun (constBase p) (natLambda p ω) g) := by
    ext g
    have hsplit : ω = projU p ω + hElem p (natLambda p ω) := by
      rw [hElem_natLambda hp ω, projU_add_projH]
    rw [cosetEmbed_apply, hElem_zero, zero_add]
    conv_lhs => rw [hsplit]
    rw [vilenkinPairing_add_right,
      vilenkinPairing_eq_one_of_mem_unitSubgroup (ofVilenkinGroup_mem_unitSubgroup g)
        (projU_mem_unitSubgroup ω), one_mul, ← walshG_def, walshG_ofVilenkinGroup hp]
  rw [hpt]
  by_cases hω : ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p))
  · rw [Set.indicator_of_mem hω]
    have h0 : natLambda p ω = 0 := by
      have hm : ω ∈ cosetSet p 0 := by rwa [cosetSet_zero hp]
      exact (mem_cosetSet_iff 0 ω).mp hm
    simp [h0, Vilenkin.vilenkinFun_zero]
  · rw [Set.indicator_of_notMem hω]
    have hne : natLambda p ω ≠ 0 := fun h0 ↦ hω (by
      rw [← cosetSet_zero hp]; exact (mem_cosetSet_iff 0 ω).mpr h0)
    have horth := Vilenkin.integral_vilenkinFun_mul_conj (fun _ ↦ hp) 0 (natLambda p ω)
    simpa [Vilenkin.vilenkinFun_zero, Complex.star_def, hne.symm] using horth

/-- Explicit evaluation of the Haar refinement mask (`n = 1`, $a_\alpha = p^{-1}$):
$m(\omega) = 1$ on $U_1^*$ and $m(\omega) =
  0$ on $U^* \setminus U_1^*$ (extended $H^\perp$-periodically). -/
theorem refinementMask_unitIndicatorFun {p : ℕ} (hp : 2 ≤ p) (ω : LcVilenkinGroup p) :
    refinementMask p 1 (fun _ ↦ (p : ℂ)⁻¹) ω =
      (nhdSubgroup p 1 : Set (LcVilenkinGroup p)).indicator (fun _ ↦ (1 : ℂ)) (projU p ω) := by
  have : NeZero p := ⟨by omega⟩
  rw [← refinementMask_projU 1 _ ω]
  set u := projU p ω
  have hu : u ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) := projU_mem_unitSubgroup ω
  have h1 := vilenkinFourier_dilate_one_eq_refinementMask_mul hp
    (isCompactlySupportedRefinable_unitIndicatorFun hp) u
  rw [vilenkinFourier_unitIndicatorFun hp, vilenkinFourier_unitIndicatorFun hp,
    Set.indicator_of_mem hu, mul_one] at h1
  rw [← h1]
  by_cases hmem : u ∈ (nhdSubgroup p 1 : Set (LcVilenkinGroup p))
  · have hdil : dilate p 1 u ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) := by
      rwa [SetLike.mem_coe, unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add]
    rw [Set.indicator_of_mem hdil, Set.indicator_of_mem hmem]
  · have hdil : dilate p 1 u ∉ (unitSubgroup p : Set (LcVilenkinGroup p)) := fun hd ↦ hmem (by
      rwa [SetLike.mem_coe, unitSubgroup_def, mem_nhdSubgroup_dilate_iff, zero_add] at hd)
    rw [Set.indicator_of_notMem hdil, Set.indicator_of_notMem hmem]

/-- Concrete non-vacuity witness instantiating Theorems 2.5 and 2.6: the Haar scaling function
$\mathbf{1}_U = \mathrm{unitIndicatorFun}\, p$ satisfies the CQF condition, the modified Cohen's
condition (with $E = U^*$), has no blocked sets, and generates a Vilenkin MRA in $L^2(G)$. -/
theorem haar_mra_witness {p : ℕ} (hp : 2 ≤ p) :
    let hφ := isCompactlySupportedRefinable_unitIndicatorFun hp
    (∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p 1 (fun _ ↦ (p : ℂ)⁻¹) (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1) ∧
    SatisfiesModifiedCohen p 1 (fun _ ↦ (p : ℂ)⁻¹) ∧
    (¬ ∃ M : Set (LcVilenkinGroup p), IsBlockedSet p 1 (fun _ ↦ (p : ℂ)⁻¹) M) ∧
    GeneratesVilenkinMRA p hp (hφ.memLp.toLp (unitIndicatorFun p)) := by
  have : NeZero p := ⟨by omega⟩
  set hφ := isCompactlySupportedRefinable_unitIndicatorFun hp
  have hφ0 : vilenkinFourier p hp (unitIndicatorFun p) 0 = 1 :=
    vilenkinFourier_unitIndicatorFun_zero hp
  have hm0 : refinementMask p 1 (fun _ ↦ (p : ℂ)⁻¹) 0 = 1 :=
    refinable_refinementMask_zero hp hφ hφ0
  have hcqf : ∀ ω : LcVilenkinGroup p,
      (∑ l ∈ Finset.range p,
        ‖refinementMask p 1 (fun _ ↦ (p : ℂ)⁻¹) (ω + deltaElem p (l : ZMod p))‖ ^ 2) = 1 := by
    intro ω
    set u := projU p ω
    have hu : u ∈ unitSubgroup p := projU_mem_unitSubgroup ω
    have hproj_add : ∀ l : ℕ, projU p (ω + deltaElem p (l : ZMod p)) =
        u + deltaElem p (l : ZMod p) := fun l ↦ by
      conv_lhs => rw [← projU_add_projH ω, add_right_comm]
      rw [projU_add_of_mem_discreteSubgroup _ (projH_mem_discreteSubgroup ω)]
      exact projU_eq_self_of_mem ((unitSubgroup p).add_mem hu (deltaElem_mem_unitSubgroup p _))
    have hmem_iff : ∀ l : ℕ, l < p →
        (projU p (ω + deltaElem p (l : ZMod p)) ∈ nhdSubgroup p 1 ↔
          (l : ZMod p) = -(u 1)) := fun l _ ↦ by
      rw [hproj_add l, mem_nhdSubgroup_iff]
      constructor
      · intro h
        have h1 := h 1 (by omega)
        rw [LcVilenkinGroup.add_apply, deltaElem_apply, ite_eq_left rfl] at h1
        exact eq_neg_of_add_eq_zero_right h1
      · intro hl j hj
        rw [LcVilenkinGroup.add_apply, deltaElem_apply]
        by_cases hj1 : j = 1
        · subst hj1; rw [ite_eq_left rfl, hl, add_neg_cancel]
        · rw [ite_eq_right hj1, add_zero]
          exact mem_nhdSubgroup_iff.mp (by rwa [← unitSubgroup_def]) j (by omega)
    set l₀ := (-(u 1)).val
    have hl₀ : l₀ < p := ZMod.val_lt (-(u 1))
    rw [Finset.sum_eq_single l₀]
    · rw [refinementMask_unitIndicatorFun hp,
        Set.indicator_of_mem ((hmem_iff l₀ hl₀).mpr (ZMod.natCast_zmod_val _)),
        norm_one, one_pow]
    · intro l hl hne
      have hl' : l < p := Finset.mem_range.mp hl
      have hnot : projU p (ω + deltaElem p (l : ZMod p)) ∉
          (nhdSubgroup p 1 : Set (LcVilenkinGroup p)) := fun hm ↦ hne (by
        have heq := (hmem_iff l hl').mp hm
        have := congr_arg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hl'] at this)
      rw [refinementMask_unitIndicatorFun hp, Set.indicator_of_notMem hnot,
        norm_zero, zero_pow (by omega)]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hl₀) hnot
  have hU_comp : IsCompact (unitSubgroup p : Set (LcVilenkinGroup p)) := by
    have himg : (unitSubgroup p : Set (LcVilenkinGroup p)) = cosetEmbed p 0 '' Set.univ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, cosetEmbed_apply, hElem_zero,
        zero_add]
      exact ⟨fun hx ↦ ⟨toVilenkinGroup p x, ofVilenkinGroup_toVilenkinGroup_of_mem hx⟩,
        fun ⟨g, hg⟩ ↦ hg ▸ ofVilenkinGroup_mem_unitSubgroup g⟩
    rw [himg]; exact isCompact_univ.image (continuous_cosetEmbed p 0)
  have hU_open : IsOpen (unitSubgroup p : Set (LcVilenkinGroup p)) := by
    rw [unitSubgroup_def]; exact isOpen_nhdSubgroup p 0
  have hU_nhd : (unitSubgroup p : Set (LcVilenkinGroup p)) ∈ 𝓝 (0 : LcVilenkinGroup p) :=
    hU_open.mem_nhds (unitSubgroup p).zero_mem
  have hcohen : SatisfiesModifiedCohen p 1 (fun _ ↦ (p : ℂ)⁻¹) := by
    rw [satisfiesModifiedCohen_iff]
    refine ⟨(unitSubgroup p : Set (LcVilenkinGroup p)), hU_comp, hU_nhd, ?_, 1,
      zero_lt_one, fun j ω hω ↦ ?_⟩
    · exact (isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp _).mpr
        ⟨measurableSet_unitSubgroup p,
         ⟨fun x hx ↦ by rw [projU_eq_self_of_mem hx]; exact hx,
          fun x hx y hy hxy ↦ by rwa [projU_eq_self_of_mem hx, projU_eq_self_of_mem hy] at hxy,
          fun y hy ↦ ⟨y, hy, projU_eq_self_of_mem hy⟩⟩⟩
    · have hdil : dilate p (-((j : ℤ) + 1)) ω ∈ (nhdSubgroup p 1 : Set (LcVilenkinGroup p)) := by
        rw [SetLike.mem_coe, mem_nhdSubgroup_dilate_iff]
        exact nhdSubgroup_antitone p (by omega : (1 : ℤ) + -((j : ℤ) + 1) ≤ 0)
          (by rwa [← unitSubgroup_def])
      have hproj_eq : projU p (dilate p (-((j : ℤ) + 1)) ω) = dilate p (-((j : ℤ) + 1)) ω :=
        projU_eq_self_of_mem (by
          rw [unitSubgroup_def]; exact nhdSubgroup_antitone p (by omega : (0 : ℤ) ≤ 1) hdil)
      rw [refinementMask_unitIndicatorFun hp, hproj_eq, Set.indicator_of_mem hdil, norm_one]
  have hno : ¬ ∃ M : Set (LcVilenkinGroup p), IsBlockedSet p 1 (fun _ ↦ (p : ℂ)⁻¹) M :=
    (satisfiesModifiedCohen_iff_not_exists_isBlockedSet hp hm0).mp hcohen
  have hmra : GeneratesVilenkinMRA p hp (hφ.memLp.toLp (unitIndicatorFun p)) :=
    (generatesVilenkinMRA_iff_satisfiesModifiedCohen hp hφ hφ0 hm0 hcqf).mpr hcohen
  exact ⟨hcqf, hcohen, hno, hmra⟩

end Papers.arxiv_2008_06185
