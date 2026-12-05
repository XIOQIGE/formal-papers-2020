module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02009.RadialTestFunctions

/-!
# Truncated Product Boxes, Exhaustion, and Homogeneous Herz Lower Bounds

This module defines the inner-truncated product boxes `padicUnitsBox p m l` and bounded weight
truncations `padicTruncWeight p m ψ l M` on $(\mathbb{Z}_p^*)^m$, proves their monotone
exhaustion of $(\mathbb{Z}_p^*)^m$ and weighted `lintegral`s, computes the action of $H^{p, m}_\psi$
and $H^{p, m, *}_\psi$ on radial power functions, and establishes the truncated-weight lower
bounds on homogeneous Herz spaces $\dot{K}^{\alpha_0, P_0}_{Q_0}$.

## Main declarations

* `Papers.arxiv_2003_02009.padicUnitsBox`: inner-truncated box
  $\{t \in (\mathbb{Q}_p)^m : \forall i, p^{-l} \le |t_i|_p\}$.
* `Papers.arxiv_2003_02009.padicTruncWeight`: box-and-height weight truncation
  $\psi_{l, M}(t) = \mathbf{1}_{t \in \mathrm{padicUnitsBox}(l)} \min(\psi(t), M)$.
* `Papers.arxiv_2003_02009.lintegral_padicUnitsPow_eq_iSup_trunc`: monotone exhaustion of
  weighted Lebesgue integrals over $(\mathbb{Z}_p^*)^m$.
* `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardy_trunc_ge`,
  `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge`:
  sharp lower bounds on radial test functions in homogeneous Herz spaces.

## Source correspondence

* `main.tex`:
  - Section 2 (lines 154–176): truncated inner-ball estimates and limit $\varepsilon \to 0^+$
  - Section 3 (lines 225–285): radial scaling identities and truncated box exhaustion
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section TruncatedBoxesAndExhaustion

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

/-- Inner-truncated product box $\{t \in (\mathbb{Q}_p)^m : \forall i, p^{-l} \le |t_i|_p\}$
exhausting $(\mathbb{Z}_p^*)^m$ as $l \to \infty$. -/
def padicUnitsBox (l : ℕ) : Set (Fin m → ℚ_[p]) :=
  {t : Fin m → ℚ_[p] | ∀ i : Fin m, (p : ℝ) ^ (-(l : ℤ)) ≤ ‖t i‖}

theorem mem_padicUnitsBox_iff {l : ℕ} {t : Fin m → ℚ_[p]} :
    t ∈ padicUnitsBox p m l ↔ ∀ i : Fin m, (p : ℝ) ^ (-(l : ℤ)) ≤ ‖t i‖ := Iff.rfl

theorem padicUnitsBox_mono : Monotone (padicUnitsBox p m) := by
  intro l₁ l₂ h t ht i
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact (zpow_le_zpow_right₀ hp1 (by omega)).trans (ht i)

theorem ne_zero_of_mem_padicUnitsBox {l : ℕ} {t : Fin m → ℚ_[p]}
    (ht : t ∈ padicUnitsBox p m l) (i : Fin m) : t i ≠ 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hle := ht i
  intro h0
  rw [h0, norm_zero] at hle
  linarith [zpow_pos hp_pos (-(l : ℤ))]

@[measurability]
theorem measurableSet_padicUnitsBox [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (l : ℕ) :
    MeasurableSet (padicUnitsBox p m l) := by
  have heq : padicUnitsBox p m l =
      Set.univ.pi fun _ : Fin m ↦ {y : ℚ_[p] | (p : ℝ) ^ (-(l : ℤ)) ≤ ‖y‖} := by
    ext t
    simp [padicUnitsBox]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦
    (isClosed_le continuous_const continuous_norm).measurableSet

/-- Every tuple $t \in \mathbb{Q}_p^m$ whose coordinates lie in $\mathbb{Z}_p^*$ belongs to
`padicUnitsBox p m l` for some $l \in \mathbb{N}$. -/
theorem ae_mem_iUnion_padicUnitsBox [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ∀ᵐ t ∂(padicUnitsPowMeasure p m), t ∈ ⋃ l : ℕ, padicUnitsBox p m l := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
  rw [mem_iUnion]
  choose j hj using fun i : Fin m ↦ exists_norm_eq_neg_nat_of_mem_padicUnitsSet p (ht i)
  refine ⟨Finset.univ.sup j, fun i ↦ ?_⟩
  rw [hj i]
  have hle : j i ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ i)
  exact zpow_le_zpow_right₀ hp1 (neg_le_neg (Int.ofNat_le.mpr hle))

/-- Bounded box-and-height truncation of a weight $\psi : \mathbb{Q}_p^m \to [0, \infty]$:
$\psi_{l, M}(t) = \mathbf{1}_{t \in \mathrm{padicUnitsBox}(l)} \min(\psi(t), M)$. -/
noncomputable def padicTruncWeight (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ) :
    (Fin m → ℚ_[p]) → ℝ≥0∞ :=
  (padicUnitsBox p m l).indicator fun t ↦ min (ψ t) (M : ℝ≥0∞)

theorem padicTruncWeight_def (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ) :
    padicTruncWeight p m ψ l M =
      (padicUnitsBox p m l).indicator fun t ↦ min (ψ t) (M : ℝ≥0∞) := rfl

theorem padicTruncWeight_le (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ) (t : Fin m → ℚ_[p]) :
    padicTruncWeight p m ψ l M t ≤ ψ t := by
  by_cases ht : t ∈ padicUnitsBox p m l
  · simp [padicTruncWeight, ht]
  · simp [padicTruncWeight, ht]

theorem padicTruncWeight_le_nat (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ) (t : Fin m → ℚ_[p]) :
    padicTruncWeight p m ψ l M t ≤ (M : ℝ≥0∞) := by
  by_cases ht : t ∈ padicUnitsBox p m l
  · simp [padicTruncWeight, ht]
  · simp [padicTruncWeight, ht]

theorem padicTruncWeight_ne_top (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ) (t : Fin m → ℚ_[p]) :
    padicTruncWeight p m ψ l M t ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n := M)) (padicTruncWeight_le_nat p m ψ l M t)

theorem padicTruncWeight_toReal_nonneg (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) (l M : ℕ)
    (t : Fin m → ℚ_[p]) :
    0 ≤ (padicTruncWeight p m ψ l M t).toReal :=
  ENNReal.toReal_nonneg

theorem padicTruncWeight_toReal_le_of_lt_top {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} {t : Fin m → ℚ_[p]}
    (ht : ψ t < ∞) (l M : ℕ) :
    (padicTruncWeight p m ψ l M t).toReal ≤ (ψ t).toReal :=
  ENNReal.toReal_mono ht.ne (padicTruncWeight_le p m ψ l M t)

theorem measurable_padicTruncWeight [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : Measurable ψ) (l M : ℕ) :
    Measurable (padicTruncWeight p m ψ l M) :=
  (hψ.min measurable_const).indicator (measurableSet_padicUnitsBox p m l)

theorem aemeasurable_padicTruncWeight [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) (l M : ℕ) :
    AEMeasurable (padicTruncWeight p m ψ l M) (padicUnitsPowMeasure p m) :=
  (measurable_padicTruncWeight p m hψ.measurable_mk l M).aemeasurable.congr (by
    filter_upwards [hψ.ae_eq_mk] with t ht
    by_cases h : t ∈ padicUnitsBox p m l <;> simp [padicTruncWeight, h, ht])

/-- Monotone exhaustion of weighted `lintegral` over $(\mathbb{Z}_p^*)^m$ via
`padicTruncWeight p m ψ l M`. -/
theorem lintegral_padicUnitsPow_eq_iSup_trunc [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {G : (Fin m → ℚ_[p]) → ℝ≥0∞} (hG : Measurable G)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) :
    ∫⁻ t, G t * ψ t ∂(padicUnitsPowMeasure p m) =
      ⨆ l : ℕ, ⨆ M : ℕ,
        ∫⁻ t, G t * padicTruncWeight p m ψ l M t ∂(padicUnitsPowMeasure p m) := by
  have hae : (fun t ↦ G t * ψ t) =ᵐ[padicUnitsPowMeasure p m]
      fun t ↦ G t * hψ.mk ψ t := by
    filter_upwards [hψ.ae_eq_mk] with t ht
    rw [ht]
  have hae_trunc : ∀ l M : ℕ,
      (fun t ↦ G t * padicTruncWeight p m ψ l M t) =ᵐ[padicUnitsPowMeasure p m]
        fun t ↦ G t * padicTruncWeight p m (hψ.mk ψ) l M t := by
    intro l M
    filter_upwards [hψ.ae_eq_mk] with t ht
    congr 1
    by_cases h : t ∈ padicUnitsBox p m l <;> simp [padicTruncWeight, h, ht]
  rw [lintegral_congr_ae hae]
  simp_rw [fun l M ↦ lintegral_congr_ae (hae_trunc l M)]
  have hstep1 : (∫⁻ t, G t * hψ.mk ψ t ∂(padicUnitsPowMeasure p m)) =
      ⨆ l : ℕ, ∫⁻ t, (padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) t
        ∂(padicUnitsPowMeasure p m) := by
    have hae_box : (fun t ↦ G t * hψ.mk ψ t) =ᵐ[padicUnitsPowMeasure p m]
        (⋃ l : ℕ, padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) := by
      filter_upwards [ae_mem_iUnion_padicUnitsBox p m] with t ht
      rw [Set.indicator_of_mem ht]
    have hind : ∀ t, (⋃ l : ℕ, padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) t =
        ⨆ l : ℕ, (padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) t := by
      intro t
      by_cases ht : t ∈ ⋃ l : ℕ, padicUnitsBox p m l
      · rw [Set.indicator_of_mem ht]
        obtain ⟨l₀, hl₀⟩ := mem_iUnion.mp ht
        refine le_antisymm ?_ ?_
        · exact (le_iSup (fun l : ℕ ↦
            (padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) t) l₀).trans_eq'
            (Set.indicator_of_mem hl₀ _)
        · refine iSup_le fun l ↦ ?_
          by_cases hl : t ∈ padicUnitsBox p m l
          · rw [Set.indicator_of_mem hl]
          · rw [Set.indicator_of_notMem hl]
            exact bot_le
      · rw [Set.indicator_of_notMem ht]
        refine le_antisymm bot_le (iSup_le fun l ↦ ?_)
        have hl : t ∉ padicUnitsBox p m l := fun h ↦ ht (mem_iUnion.mpr ⟨l, h⟩)
        rw [Set.indicator_of_notMem hl]
    rw [lintegral_congr_ae hae_box]
    simp_rw [hind]
    exact lintegral_iSup
      (fun l ↦ (hG.mul hψ.measurable_mk).indicator (measurableSet_padicUnitsBox p m l))
      (fun l₁ l₂ h t ↦ Set.indicator_le_indicator_of_subset (padicUnitsBox_mono p m h)
        (fun _ ↦ bot_le) t)
  rw [hstep1]
  refine iSup_congr fun l ↦ ?_
  have hind2 : ∀ t, (padicUnitsBox p m l).indicator (fun t ↦ G t * hψ.mk ψ t) t =
      ⨆ M : ℕ, G t * padicTruncWeight p m (hψ.mk ψ) l M t := by
    intro t
    by_cases ht : t ∈ padicUnitsBox p m l
    · rw [Set.indicator_of_mem ht]
      have htrunc_eq : ∀ M : ℕ,
          padicTruncWeight p m (hψ.mk ψ) l M t = min (hψ.mk ψ t) (M : ℝ≥0∞) :=
        fun M ↦ Set.indicator_of_mem ht _
      simp_rw [htrunc_eq]
      have hmin : hψ.mk ψ t = ⨆ M : ℕ, min (hψ.mk ψ t) (M : ℝ≥0∞) := by
        rcases eq_or_ne (hψ.mk ψ t) ∞ with htop | hfin
        · simp only [htop, min_top_left]
          symm
          by_contra hne
          have hlt : (⨆ M : ℕ, (M : ℝ≥0∞)) < ∞ := lt_top_iff_ne_top.mpr hne
          obtain ⟨M, hM⟩ := exists_nat_gt (⨆ M : ℕ, (M : ℝ≥0∞)).toReal
          have hleM : (M : ℝ≥0∞) ≤ ⨆ M : ℕ, (M : ℝ≥0∞) := le_iSup (Nat.cast : ℕ → ℝ≥0∞) M
          have hlt2 : (⨆ M : ℕ, (M : ℝ≥0∞)) < (M : ℝ≥0∞) := by
            calc ⨆ M : ℕ, (M : ℝ≥0∞)
              _ = ENNReal.ofReal (⨆ M : ℕ, (M : ℝ≥0∞)).toReal :=
                  (ENNReal.ofReal_toReal hlt.ne).symm
              _ < ENNReal.ofReal M :=
                  (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hM)).mpr hM
              _ = (M : ℝ≥0∞) := ENNReal.ofReal_natCast M
          exact (lt_of_le_of_lt hleM hlt2).false
        · refine le_antisymm ?_ (iSup_le fun M ↦ min_le_left _ _)
          obtain ⟨M, hM⟩ := exists_nat_ge (hψ.mk ψ t).toReal
          refine le_iSup_of_le M ?_
          rw [min_eq_left]
          calc hψ.mk ψ t = ENNReal.ofReal (hψ.mk ψ t).toReal := (ENNReal.ofReal_toReal hfin).symm
            _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
            _ = (M : ℝ≥0∞) := ENNReal.ofReal_natCast M
      conv_lhs => rw [hmin]
      exact ENNReal.mul_iSup _ _
    · rw [Set.indicator_of_notMem ht]
      have htrunc0 : ∀ M : ℕ, padicTruncWeight p m (hψ.mk ψ) l M t = 0 :=
        fun M ↦ Set.indicator_of_notMem ht _
      simp [htrunc0]
  simp_rw [hind2]
  refine lintegral_iSup (fun M ↦ hG.mul (measurable_padicTruncWeight p m hψ.measurable_mk l M))
    (fun M₁ M₂ h t ↦ ?_)
  dsimp only [padicTruncWeight]
  gcongr

end TruncatedBoxesAndExhaustion

section HardyActionOnRadialTestFunctions

variable (p : ℕ) [Fact p.Prime] (n m : ℕ)

/-- On `t ∈ padicUnitsBox p m l` and `x ∈ padicOriginSphere p n k` with `(l : ℤ) ≤ k`,
`padicPowerTail p n s (t i • x) = (p : ℝ) ^ (-(k : ℝ) * s) * ‖t i‖ ^ (-s)`. -/
theorem padicPowerTail_smul_of_mem_box {l : ℕ} {t : Fin m → ℚ_[p]}
    (ht : t ∈ padicUnitsBox p m l)
    {k : ℤ} (hk : (l : ℤ) ≤ k) {x : Fin n → ℚ_[p]} (hx : x ∈ padicOriginSphere p n k)
    (s : ℝ) (i : Fin m) :
    padicPowerTail p n s (t i • x) = (p : ℝ) ^ (-(k : ℝ) * s) * ‖t i‖ ^ (-s) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [mem_padicOriginSphere_iff] at hx
  have ht_ge : (p : ℝ) ^ (-(l : ℤ)) ≤ ‖t i‖ := ht i
  have hsmul_ge : 1 ≤ ‖t i • x‖ := by
    rw [norm_smul, hx]
    calc (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) := (zpow_zero _).symm
      _ ≤ (p : ℝ) ^ (-(l : ℤ) + k) := zpow_le_zpow_right₀ hp1 (by omega)
      _ = (p : ℝ) ^ (-(l : ℤ)) * (p : ℝ) ^ k := zpow_add₀ hp_pos.ne' _ _
      _ ≤ ‖t i‖ * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right ht_ge (by positivity)
  rw [padicPowerTail_def]
  simp only [hsmul_ge, ↓reduceIte]
  rw [norm_smul, hx, Real.mul_rpow (norm_nonneg _) (by positivity),
    ← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, mul_neg, neg_mul, mul_comm]

/-- On `t ∈ padicUnitsBox p m l` and `x ∈ padicOriginSphere p n (-k)` with `(l : ℤ) ≤ k`,
`padicPowerHead p n s ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ)) =
  (p : ℝ) ^ ((k : ℝ) * s) * ‖t i‖ ^ (s - n)`. -/
theorem padicPowerHead_inv_smul_of_mem_box {l : ℕ} {t : Fin m → ℚ_[p]}
    (ht : t ∈ padicUnitsBox p m l)
    {k : ℤ} (hk : (l : ℤ) ≤ k) {x : Fin n → ℚ_[p]} (hx : x ∈ padicOriginSphere p n (-k))
    (s : ℝ) (i : Fin m) :
    padicPowerHead p n s ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ)) =
      (p : ℝ) ^ ((k : ℝ) * s) * ‖t i‖ ^ (s - n) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hx0 : x ≠ 0 := ne_zero_of_mem_padicOriginSphere p n hx
  have ht_nz : t i ≠ 0 := ne_zero_of_mem_padicUnitsBox p m ht i
  have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
  have hsmul_nz : (t i)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero ht_nz) hx0
  have hsmul_pos : 0 < ‖(t i)⁻¹ • x‖ := norm_pos_iff.mpr hsmul_nz
  rw [mem_padicOriginSphere_iff] at hx
  have ht_ge : (p : ℝ) ^ (-(l : ℤ)) ≤ ‖t i‖ := ht i
  have hinv_le : ‖(t i)⁻¹‖ ≤ (p : ℝ) ^ (l : ℤ) := by
    rw [norm_inv, inv_le_comm₀ ht_pos (zpow_pos hp_pos _), ← zpow_neg]
    exact ht_ge
  have hsmul_le : ‖(t i)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, hx]
    calc ‖(t i)⁻¹‖ * (p : ℝ) ^ (-k)
      _ ≤ (p : ℝ) ^ (l : ℤ) * (p : ℝ) ^ (-k) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (p : ℝ) ^ ((l : ℤ) + -k) := (zpow_add₀ hp_pos.ne' _ _).symm
      _ ≤ (p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      _ = 1 := zpow_zero _
  rw [padicPowerHead_def]
  split_ifs with hcond
  · rw [norm_smul, norm_inv, hx, Real.mul_rpow (inv_nonneg.mpr ht_pos.le) (by positivity),
      ← Real.rpow_neg_one ‖t i‖, ← Real.rpow_mul ht_pos.le, neg_one_mul, neg_neg,
      ← Real.rpow_intCast (p : ℝ) (-k), Int.cast_neg, ← Real.rpow_mul hp_pos.le, neg_mul,
      mul_neg, neg_neg, mul_comm (‖t i‖ ^ s) ((p : ℝ) ^ ((k : ℝ) * s)),
      mul_assoc ((p : ℝ) ^ ((k : ℝ) * s)), ← Real.rpow_add ht_pos, sub_eq_add_neg]
  · exact False.elim (hcond ⟨hsmul_pos, hsmul_le⟩)

/-- Global radial product identity for `padicPowerFn`. -/
theorem prod_padicPowerFn_smul {t : Fin m → ℚ_[p]} (ht_nz : ∀ i, t i ≠ 0)
    {x : Fin n → ℚ_[p]} (hx : x ≠ 0) (s : Fin m → ℝ) :
    (∏ i : Fin m, padicPowerFn p n (s i) (t i • x)) =
      (∏ i : Fin m, ‖t i‖ ^ (-s i)) * ‖x‖ ^ (-∑ i : Fin m, s i) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hterm : ∀ i : Fin m,
      padicPowerFn p n (s i) (t i • x) = ‖t i‖ ^ (-s i) * ‖x‖ ^ (-s i) := by
    intro i
    have hsmul_nz : ‖t i • x‖ ≠ 0 := norm_ne_zero_iff.mpr (smul_ne_zero (ht_nz i) hx)
    simp only [padicPowerFn_def, hsmul_nz, ↓reduceIte]
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) hx_pos.le]
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hx_pos, Finset.sum_neg_distrib]

/-- Global dual radial product identity for `padicPowerFn`. -/
theorem prod_padicPowerFn_inv_smul {t : Fin m → ℚ_[p]} (ht_nz : ∀ i, t i ≠ 0)
    {x : Fin n → ℚ_[p]} (hx : x ≠ 0) (s : Fin m → ℝ) :
    (∏ i : Fin m, padicPowerFn p n (s i) ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) =
      (∏ i : Fin m, ‖t i‖ ^ (s i - n)) * ‖x‖ ^ (-∑ i : Fin m, s i) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hterm : ∀ i : Fin m,
      padicPowerFn p n (s i) ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ)) =
        ‖t i‖ ^ (s i - n) * ‖x‖ ^ (-s i) := by
    intro i
    have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr (ht_nz i)
    have hsmul_nz : ‖(t i)⁻¹ • x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (smul_ne_zero (inv_ne_zero (ht_nz i)) hx)
    simp only [padicPowerFn_def, hsmul_nz, ↓reduceIte]
    rw [norm_smul, norm_inv, Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hx_pos.le,
      ← Real.rpow_neg_one ‖t i‖, ← Real.rpow_mul ht_pos.le, neg_one_mul, neg_neg,
      mul_assoc, mul_comm (‖x‖ ^ (-s i)), ← mul_assoc, ← Real.rpow_add ht_pos, sub_eq_add_neg]
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hx_pos, Finset.sum_neg_distrib]

end HardyActionOnRadialTestFunctions

section HomHerzTruncatedLowerBounds

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

lemma integrable_rpow_prod_mul_trunc {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞}
    (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m)) (l M : ℕ) (s : Fin m → ℝ) :
    Integrable (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ s i) * (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ s i) * (padicTruncWeight p m ψ l M t).toReal)
      (padicUnitsPowMeasure p m) := by
    refine AEStronglyMeasurable.mul ?_
      (aemeasurable_padicTruncWeight p m hψ l M).ennreal_toReal.aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (continuous_norm.measurable.pow_const (s i)).comp
        (measurable_pi_apply i) |>.aestronglyMeasurable
  let C : Fin m → ℝ := fun i ↦ max ((p : ℝ) ^ (-(l : ℤ) * s i)) 1
  have hC_nonneg : ∀ i, 0 ≤ C i := fun _ ↦ zero_le_one.trans (le_max_right _ _)
  refine Integrable.of_bound hmeas ((∏ i : Fin m, C i) * M) ?_
  filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hbox : t ∈ padicUnitsBox p m l
  · refine mul_le_mul ?_ ?_ ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ hC_nonneg i)
    · refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
      have ht_ge : (p : ℝ) ^ (-(l : ℤ)) ≤ ‖t i‖ := hbox i
      have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
      rcases le_total 0 (s i) with hs | hs
      · exact (Real.rpow_le_one (norm_nonneg _) ht_le hs).trans (le_max_right _ _)
      · have hrp : ‖t i‖ ^ s i ≤ ((p : ℝ) ^ (-(l : ℤ))) ^ s i :=
          Real.rpow_le_rpow_of_nonpos (zpow_pos hp_pos _) ht_ge hs
        rw [← Real.rpow_intCast (p : ℝ) (-(l : ℤ)), ← Real.rpow_mul hp_pos.le, Int.cast_neg,
          Int.cast_natCast] at hrp
        exact hrp.trans (le_max_left _ _)
    · calc (padicTruncWeight p m ψ l M t).toReal
        _ ≤ ((M : ℝ≥0∞)).toReal :=
            ENNReal.toReal_mono (ENNReal.natCast_ne_top (n := M))
              (padicTruncWeight_le_nat p m ψ l M t)
        _ = M := ENNReal.toReal_natCast M
  · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
    rw [h0, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hC_nonneg i) (Nat.cast_nonneg M)

lemma mul_toReal_le_of_mul_ne_top {a : ℝ} (ha : 0 ≤ a) {u v : ℝ≥0∞}
    (huv : u ≤ v) (hav : ENNReal.ofReal a * v ≠ ∞) :
    a * u.toReal ≤ a * v.toReal := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hv : v ≠ ∞ := fun hv_top ↦ by
      rw [hv_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne'] at hav
      exact hav rfl
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hv huv) ha

lemma ennreal_sphere_rpow_term_eq {p : ℝ} (hp_pos : 0 < p) {c I P₀ Q₀ e₁ e₂ e₃ d₁ d₂ : ℝ}
    (hI : 0 ≤ I) (hP₀ : 0 < P₀)
    (hsub : 0 < 1 - p ^ (-c)) (hexp : (e₁ + e₂ + e₃) * P₀ = d₁ * P₀ + d₂) :
    (ENNReal.ofReal (p ^ e₁) * ENNReal.ofReal ((1 - p ^ (-c)) ^ (1 / Q₀) * p ^ e₂ *
        (p ^ e₃ * I))) ^ P₀ =
      (ENNReal.ofReal I * ENNReal.ofReal (p ^ d₁) *
        ENNReal.ofReal ((1 - p ^ (-c)) ^ (1 / Q₀))) ^ P₀ * ENNReal.ofReal (p ^ d₂) := by
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · simp [ENNReal.zero_rpow_of_pos hP₀]
  · have hL_pos : 0 < p ^ e₁ * ((1 - p ^ (-c)) ^ (1 / Q₀) * p ^ e₂ * (p ^ e₃ * I)) :=
      by positivity
    have hR_pos : 0 < I * p ^ d₁ * (1 - p ^ (-c)) ^ (1 / Q₀) := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hL_pos,
      ← ENNReal.ofReal_mul hI_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hI_pos.le (by positivity)),
      ENNReal.ofReal_rpow_of_pos hR_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hsub.le _) (by positivity)) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hsub.le _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hI_pos.le,
      Real.mul_rpow (mul_nonneg hI_pos.le (by positivity)) (Real.rpow_nonneg hsub.le _),
      Real.mul_rpow hI_pos.le (by positivity),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le]
    have hcomm1 :
        p ^ (e₁ * P₀) * (((1 - p ^ (-c)) ^ (1 / Q₀)) ^ P₀ * p ^ (e₂ * P₀) *
          (p ^ (e₃ * P₀) * I ^ P₀)) =
        I ^ P₀ * ((1 - p ^ (-c)) ^ (1 / Q₀)) ^ P₀ *
          (p ^ (e₁ * P₀) * p ^ (e₂ * P₀) * p ^ (e₃ * P₀)) := by ring
    have hcomm2 :
        I ^ P₀ * p ^ (d₁ * P₀) * ((1 - p ^ (-c)) ^ (1 / Q₀)) ^ P₀ * p ^ d₂ =
        I ^ P₀ * ((1 - p ^ (-c)) ^ (1 / Q₀)) ^ P₀ * (p ^ (d₁ * P₀) * p ^ d₂) := by ring
    rw [hcomm1, hcomm2, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    congr 2
    calc e₁ * P₀ + e₂ * P₀ + e₃ * P₀
      _ = (e₁ + e₂ + e₃) * P₀ := by ring
      _ = d₁ * P₀ + d₂ := hexp

/-- Truncated-weight lower bound on $\dot{K}^{\alpha_0, P_0}_{Q_0}$ for $H^{p, m}_\psi$ applied
to `padicPowerTail`. -/
theorem padicHomHerzENorm_padicMultilinearHardy_trunc_ge [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (l M : ℕ) :
    padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
          (padicTruncWeight p m ψ l M) *
        ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
        (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
          (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M)
          (fun i ↦ padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  let s : Fin m → ℝ := fun i ↦ α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ := fun i ↦ padicPowerTail p n (s i)
  let I : ℝ := ∫ t, (∏ i : Fin m, ‖t i‖ ^ (-s i)) *
    (padicTruncWeight p m ψ l M t).toReal ∂(padicUnitsPowMeasure p m)
  have hI_int : Integrable (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ (-s i)) *
      (padicTruncWeight p m ψ l M t).toReal) (padicUnitsPowMeasure p m) :=
    integrable_rpow_prod_mul_trunc p m hψ l M (fun i ↦ -s i)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ENNReal.toReal_nonneg
  have hW_le_I : padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (padicTruncWeight p m ψ l M) ≤ ENNReal.ofReal I := by
    rw [padicMultilinearHardyHomWeight_def, ofReal_integral_eq_lintegral_ofReal hI_int
      (ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have htoReal : ENNReal.ofReal ((padicTruncWeight p m ψ l M t).toReal) =
          padicTruncWeight p m ψ l M t :=
        ENNReal.ofReal_toReal (padicTruncWeight_ne_top p m ψ l M t)
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        htoReal]
      gcongr
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have ht_nz : t i ≠ 0 := ne_zero_of_mem_padicUnitsBox p m hbox i
      have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
      have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos ht_pos]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le (by
        dsimp only [s]
        linarith))
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hsum_s : ∑ i : Fin m, s i = α₀ + (n : ℝ) / Q₀ + (m : ℝ) * ε := by
    simp only [s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hα]
    field_simp
  have heval_sphere : ∀ {k : ℤ}, (l : ℤ) ≤ k → ∀ {x : Fin n → ℚ_[p]},
      x ∈ padicOriginSphere p n k →
      padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f x =
        (p : ℝ) ^ (-(k : ℝ) * (α₀ + (n : ℝ) / Q₀ + (m : ℝ) * ε)) * I := by
    intro k hk x hx
    rw [padicMultilinearHardy_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have hprod : (∏ i : Fin m, f i (t i • x)) =
          (p : ℝ) ^ (-(k : ℝ) * (α₀ + (n : ℝ) / Q₀ + (m : ℝ) * ε)) *
            (∏ i : Fin m, ‖t i‖ ^ (-s i)) := by
        simp_rw [f, padicPowerTail_smul_of_mem_box p n m hbox hk hx]
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hp_pos]
        congr 2
        rw [← Finset.mul_sum, hsum_s]
      rw [hprod, mul_assoc]
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hmeas_op : AEStronglyMeasurable
      (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerTail p n (s i))
  rw [padicHomHerzENorm_eq_tsum p n α₀ hP₀ Q₀]
  have hge_tail :
      ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((((l : ℤ) + r_idx : ℤ) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n ((l : ℤ) + r_idx)))) ^ P₀ ≤
      ∑' k : ℤ,
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ^ P₀ := by
    let u : ℤ → ℝ≥0∞ := fun k ↦
      if (l : ℤ) ≤ k then
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ^ P₀
      else 0
    have hu_eq : ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((((l : ℤ) + r_idx : ℤ) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n ((l : ℤ) + r_idx)))) ^ P₀ =
        ∑' k : ℤ, u k := by
      rw [tsum_int_of_ge_nat_support l u (fun k hk ↦ by
        dsimp only [u]
        split_ifs with hle
        · exact False.elim (not_le.mpr hk hle)
        · rfl)]
      refine tsum_congr fun r_idx ↦ ?_
      have hle : (l : ℤ) ≤ (l : ℤ) + (r_idx : ℤ) := by omega
      dsimp only [u]
      simp only [hle, ↓reduceIte]
    rw [hu_eq]
    refine _root_.tsum_le_tsum fun k ↦ ?_
    dsimp only [u]
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hterm_eq : ∀ r_idx : ℕ,
      (ENNReal.ofReal ((p : ℝ) ^ ((((l : ℤ) + r_idx : ℤ) : ℝ) * α₀)) *
        eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
          ((padicVecHaar p n).restrict (padicOriginSphere p n ((l : ℤ) + r_idx)))) ^ P₀ =
      (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
        (ENNReal.ofReal ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε)))) ^ r_idx := by
    intro r_idx
    set k : ℤ := (l : ℤ) + r_idx
    have hk : (l : ℤ) ≤ k := by omega
    rw [eLpNorm_sphere_of_eq_const p n hQ₀ k (mul_nonneg (by positivity) hI_nonneg) hmeas_op
      (fun x hx ↦ heval_sphere hk hx),
      ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε))),
      ← Real.rpow_mul hp_pos.le (-((m : ℝ) * P₀ * ε)) (r_idx : ℝ)]
    refine ennreal_sphere_rpow_term_eq hp_pos hI_nonneg hP₀ hsub_pos ?_
    have hk_cast : (k : ℝ) = (l : ℝ) + (r_idx : ℝ) := by
      dsimp only [k]
      push_cast
      rfl
    rw [hk_cast]
    ring
  have hge_prod :
      padicMultilinearHardyHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
            (padicTruncWeight p m ψ l M) *
          ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
          (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
            (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) ≤
        (∑' r_idx : ℕ,
          (ENNReal.ofReal ((p : ℝ) ^ ((((l : ℤ) + r_idx : ℤ) : ℝ) * α₀)) *
            eLpNorm (padicMultilinearHardy p n m (padicTruncWeight p m ψ l M) f) (ENNReal.ofReal Q₀)
              ((padicVecHaar p n).restrict (padicOriginSphere p n ((l : ℤ) + r_idx)))) ^ P₀) ^
          (1 / P₀) := by
    simp_rw [hterm_eq]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hP₀.ne', ENNReal.rpow_one,
      prod_padicHomHerzENorm_padicPowerTail p n m α ε hP₀ hQ₀,
      mul_assoc (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))))]
    gcongr
  exact hge_prod.trans (ENNReal.rpow_le_rpow hge_tail (by positivity))

/-- Truncated-weight lower bound on $\dot{K}^{\alpha_0, P_0}_{Q_0}$ for $H^{p, m, *}_\psi$
applied to `padicPowerHead`. -/
theorem padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge [NeZero n] (m : ℕ) [NeZero m]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (l M : ℕ) :
    padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
          (padicTruncWeight p m ψ l M) *
        ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
        (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
          (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) ≤
      padicHomHerzENorm p n α₀ P₀ Q₀
        (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M)
          (fun i ↦ padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  let s : Fin m → ℝ := fun i ↦ α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε
  let f : Fin m → (Fin n → ℚ_[p]) → ℝ := fun i ↦ padicPowerHead p n (s i)
  let I : ℝ := ∫ t, (∏ i : Fin m, ‖t i‖ ^ (s i - n)) *
    (padicTruncWeight p m ψ l M t).toReal ∂(padicUnitsPowMeasure p m)
  have hI_int : Integrable (fun t ↦ (∏ i : Fin m, ‖t i‖ ^ (s i - n)) *
      (padicTruncWeight p m ψ l M t).toReal) (padicUnitsPowMeasure p m) :=
    integrable_rpow_prod_mul_trunc p m hψ l M (fun i ↦ s i - n)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ENNReal.toReal_nonneg
  have hW_le_I : padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
      (padicTruncWeight p m ψ l M) ≤ ENNReal.ofReal I := by
    rw [padicMultilinearHardyDualHomWeight_def, ofReal_integral_eq_lintegral_ofReal hI_int
      (ae_of_all _ fun t ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have htoReal : ENNReal.ofReal ((padicTruncWeight p m ψ l M t).toReal) =
          padicTruncWeight p m ψ l M t :=
        ENNReal.ofReal_toReal (padicTruncWeight_ne_top p m ψ l M t)
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        htoReal]
      gcongr
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have ht_nz : t i ≠ 0 := ne_zero_of_mem_padicUnitsBox p m hbox i
      have ht_pos : 0 < ‖t i‖ := norm_pos_iff.mpr ht_nz
      have ht_le : ‖t i‖ ≤ 1 := norm_le_one_of_mem_padicUnitsSet p (ht i)
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_rpow_of_pos ht_pos]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le ?_)
      dsimp only [s]
      ring_nf
      linarith
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hsum_s : ∑ i : Fin m, s i = α₀ + (n : ℝ) / Q₀ - (m : ℝ) * ε := by
    simp only [s, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hα]
    field_simp
  have heval_sphere : ∀ {k : ℤ}, (l : ℤ) ≤ k → ∀ {x : Fin n → ℚ_[p]},
      x ∈ padicOriginSphere p n (-k) →
      padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f x =
        (p : ℝ) ^ ((k : ℝ) * (α₀ + (n : ℝ) / Q₀ - (m : ℝ) * ε)) * I := by
    intro k hk x hx
    rw [padicMultilinearHardyDual_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t _
    by_cases hbox : t ∈ padicUnitsBox p m l
    · have hprod : (∏ i : Fin m, f i ((t i)⁻¹ • x) * ‖t i‖ ^ (-(n : ℝ))) =
          (p : ℝ) ^ ((k : ℝ) * (α₀ + (n : ℝ) / Q₀ - (m : ℝ) * ε)) *
            (∏ i : Fin m, ‖t i‖ ^ (s i - n)) := by
        simp_rw [f, padicPowerHead_inv_smul_of_mem_box p n m hbox hk hx]
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hp_pos]
        congr 2
        rw [← Finset.mul_sum, hsum_s]
      rw [hprod, mul_assoc]
    · have h0 : padicTruncWeight p m ψ l M t = 0 := Set.indicator_of_notMem hbox _
      simp [h0]
  have hmeas_op : AEStronglyMeasurable
      (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m
      (aemeasurable_padicTruncWeight p m hψ l M)
      (fun i ↦ aestronglyMeasurable_padicPowerHead p n (s i))
  rw [padicHomHerzENorm_eq_tsum p n α₀ hP₀ Q₀]
  have hge_tail :
      ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ ≤
      ∑' k : ℤ,
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ^ P₀ := by
    let u : ℤ → ℝ≥0∞ := fun k ↦
      if k ≤ -(l : ℤ) then
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ^ P₀
      else 0
    have hu_eq : ∑' r_idx : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
          eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
            (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ =
        ∑' k : ℤ, u k := by
      rw [tsum_int_of_le_support (-(l : ℤ)) u (fun k hk ↦ by
        dsimp only [u]
        split_ifs with hle
        · exact False.elim (not_le.mpr hk hle)
        · rfl)]
      refine tsum_congr fun r_idx ↦ ?_
      have hsub : -(l : ℤ) - (r_idx : ℤ) = -((l : ℤ) + r_idx) := by omega
      have hle' : -((l : ℤ) + (r_idx : ℤ)) ≤ -(l : ℤ) := by omega
      dsimp only [u]
      rw [hsub]
      simp only [hle', ↓reduceIte, Int.cast_neg]
    rw [hu_eq]
    refine _root_.tsum_le_tsum fun k ↦ ?_
    dsimp only [u]
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hterm_eq : ∀ r_idx : ℕ,
      (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
        eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
          (ENNReal.ofReal Q₀)
          ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀ =
      (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀))) ^ P₀ *
        (ENNReal.ofReal ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε)))) ^ r_idx := by
    intro r_idx
    set k : ℤ := (l : ℤ) + r_idx
    have hk : (l : ℤ) ≤ k := by omega
    rw [eLpNorm_sphere_of_eq_const p n hQ₀ (-k) (mul_nonneg (by positivity) hI_nonneg) hmeas_op
      (fun x hx ↦ heval_sphere hk hx),
      ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε))),
      ← Real.rpow_mul hp_pos.le (-((m : ℝ) * P₀ * ε)) (r_idx : ℝ)]
    refine ennreal_sphere_rpow_term_eq hp_pos hI_nonneg hP₀ hsub_pos ?_
    have hk_cast : (k : ℝ) = (l : ℝ) + (r_idx : ℝ) := by
      dsimp only [k]
      push_cast
      rfl
    have hneg_k_cast : ((-k : ℤ) : ℝ) = -((l : ℝ) + (r_idx : ℝ)) := by
      rw [Int.cast_neg, hk_cast]
    rw [hneg_k_cast, hk_cast]
    ring
  have hge_prod :
      padicMultilinearHardyDualHomWeight p n m α (fun _ ↦ (m : ℝ) * Q₀)
            (padicTruncWeight p m ψ l M) *
          ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))) *
          (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
            (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) ≤
        (∑' r_idx : ℕ,
          (ENNReal.ofReal ((p : ℝ) ^ ((-(((l : ℤ) + r_idx : ℤ)) : ℝ) * α₀)) *
            eLpNorm (padicMultilinearHardyDual p n m (padicTruncWeight p m ψ l M) f)
              (ENNReal.ofReal Q₀)
              ((padicVecHaar p n).restrict (padicOriginSphere p n (-((l : ℤ) + r_idx))))) ^ P₀) ^
          (1 / P₀) := by
    simp_rw [hterm_eq]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hP₀.ne', ENNReal.rpow_one,
      prod_padicHomHerzENorm_padicPowerHead p n m α ε hP₀ hQ₀,
      mul_assoc (ENNReal.ofReal I * ENNReal.ofReal ((p : ℝ) ^ (-(l : ℝ) * ((m : ℝ) * ε))))]
    gcongr
  exact hge_prod.trans (ENNReal.rpow_le_rpow hge_tail (by positivity))

end HomHerzTruncatedLowerBounds

end Papers.arxiv_2003_02009
