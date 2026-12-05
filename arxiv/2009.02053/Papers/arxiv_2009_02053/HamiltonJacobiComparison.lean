module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.HamiltonJacobi

/-!
# HJB Viscosity Comparison Principle, Uniqueness, and Stage Control Existence

This module establishes the viscosity comparison principle, uniqueness of solutions, Lipschitz
regularity, and optimal threshold control attainment for the single-stage HJB problem of
Vartika Singh and Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"*
(`arXiv:2009.02053v1`).

## Main declarations

- `stageValueFun_le_of_subsolution` and `le_stageValueFun_of_supersolution`: viscosity comparison
  bounds against subsolutions and supersolutions via polynomial growth barriers.
- `comparison_isStageHJB` and `eqOn_of_isStageHJBSolution`: full comparison principle and
  uniqueness of continuous viscosity solutions on $[0, T] \times \mathbb{R}$.
- `thm_existance`: bundled single-stage theorem combining HJB viscosity uniqueness, Lipschitz
  regularity, and optimal threshold control existence.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Theorem 3 (`CDC_Partial_2M_Locks.tex:387-395`) and `kav_appendix.tex`:
  viscosity solution existence/uniqueness, Lipschitz regularity, and optimal control attainment.
-/

@[expose] public section

open MeasureTheory Filter Set TauCeti.PDE
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Auxiliary Comparison Barrier Lemmas -/

private noncomputable def coneWeight (β T x₀ s x : ℝ) : ℝ :=
  Real.sqrt (1 + (x - x₀) ^ 2) + (β + 1) * (T - s)

private noncomputable def polyBarrier (ε M R₁ : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  2 * ε * y + M * (y / R₁) ^ k

private lemma isClosed_Icc_prod_le {T : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ)) :
    IsClosed { q : ℝ × ℝ |
      q ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) ∧ f q.1 q.2 ≤ g q.1 q.2 } := by
  have h_eq : { q : ℝ × ℝ | q ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) ∧
      f q.1 q.2 ≤ g q.1 q.2 } =
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) ∩
        (fun q : ℝ × ℝ ↦ f q.1 q.2 - g q.1 q.2) ⁻¹' Set.Iic 0 := by
    ext q
    simp
  rw [h_eq]
  exact (hf.sub hg).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic

private lemma coneWeight_nonneg {β T x₀ s x : ℝ} (hβ : 0 ≤ β) (hsT : s ≤ T) :
    0 ≤ coneWeight β T x₀ s x := by
  dsimp only [coneWeight]
  have h1 : 0 ≤ Real.sqrt (1 + (x - x₀) ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ (β + 1) * (T - s) := mul_nonneg (by linarith only [hβ]) (sub_nonneg.mpr hsT)
  linarith only [h1, h2]

private lemma coneWeight_ge_one {β T x₀ s x : ℝ} (hβ : 0 ≤ β) (hsT : s ≤ T) :
    1 ≤ coneWeight β T x₀ s x := by
  dsimp only [coneWeight]
  have h1 : 1 ≤ Real.sqrt (1 + (x - x₀) ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (x - x₀) ^ 2) := Real.sqrt_le_sqrt (by linarith only [sq_nonneg (x - x₀)])
  have h2 : 0 ≤ (β + 1) * (T - s) := mul_nonneg (by linarith only [hβ]) (sub_nonneg.mpr hsT)
  linarith only [h1, h2]

private lemma coneWeight_at_center_le {β T x₀ s₀ : ℝ} (hβ : 0 ≤ β) (hs₀ : s₀ ∈ Set.Ioo 0 T) :
    coneWeight β T x₀ s₀ x₀ ≤ 1 + (β + 1) * T := by
  dsimp only [coneWeight]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one]
  nlinarith only [hβ, hs₀.1]

private lemma coneWeight_ge_on_bdry {β T x₀ s x R : ℝ} (hβ : 0 ≤ β) (hsT : s ≤ T)
    (hR : 0 < R) (hx : x = x₀ - (R + 1) ∨ x = x₀ + (R + 1)) :
    R + 1 ≤ coneWeight β T x₀ s x := by
  dsimp only [coneWeight]
  have hsq : R + 1 ≤ Real.sqrt (1 + (x - x₀) ^ 2) := by
    rcases hx with rfl | rfl
    · calc R + 1 = |-(R + 1)| := by rw [abs_neg, abs_of_pos (by linarith only [hR])]
        _ = Real.sqrt ((-(R + 1)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (1 + ((x₀ - (R + 1)) - x₀) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          ring_nf
          linarith only
    · calc R + 1 = Real.sqrt ((R + 1) ^ 2) := (Real.sqrt_sq (by linarith only [hR])).symm
        _ ≤ Real.sqrt (1 + ((x₀ + (R + 1)) - x₀) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          ring_nf
          linarith only
  have h2 : 0 ≤ (β + 1) * (T - s) := mul_nonneg (by linarith only [hβ]) (sub_nonneg.mpr hsT)
  linarith only [hsq, h2]

private lemma exists_barrier_exponent {δ M R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ k : ℕ, M * (R / (R + 1 / 2)) ^ k < δ / 4 ∧ (1 : ℝ) ≤ ((R + 1) / (R + 1 / 2)) ^ k := by
  have hR₁_pos : 0 < R + 1 / 2 := by linarith only [hR]
  have hratio_lt : R / (R + 1 / 2) < 1 := (div_lt_one hR₁_pos).mpr (by linarith only)
  have hratio_gt : 1 < (R + 1) / (R + 1 / 2) := (one_lt_div hR₁_pos).mpr (by linarith only)
  have htend1 : Tendsto (fun k : ℕ ↦ M * (R / (R + 1 / 2)) ^ k) atTop (𝓝 (M * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt)
  rw [mul_zero] at htend1
  have hev1 : ∀ᶠ k : ℕ in atTop, M * (R / (R + 1 / 2)) ^ k < δ / 4 :=
    htend1.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ ((R + 1) / (R + 1 / 2)) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt hratio_gt).eventually (eventually_ge_atTop 1)
  exact (hev1.and hev2).exists

private lemma polyBarrier_continuous (ε M R₁ : ℝ) (k : ℕ) :
    Continuous (polyBarrier ε M R₁ k) :=
  (continuous_const.mul continuous_id).add
    (continuous_const.mul ((continuous_id.div_const R₁).pow k))

private lemma polyBarrier_contDiffAt (ε M R₁ : ℝ) (k : ℕ) (y : ℝ) :
    ContDiffAt ℝ 1 (polyBarrier ε M R₁ k) y :=
  ((contDiff_const.mul contDiff_id).add
    (contDiff_const.mul ((contDiff_id.div_const R₁).pow k))).contDiffAt.of_le le_top

private lemma coneWeight_continuous (β T x₀ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ coneWeight β T x₀ q.1 q.2) :=
  ((continuous_const.add ((continuous_snd.sub continuous_const).pow 2)).sqrt).add
    (continuous_const.mul (continuous_const.sub continuous_fst))

private lemma subsolution_contradiction {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hT_pos : 0 < T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₁ : ℝ → ℝ → ℝ} (hsub : IsStageHJBSubsolution h ν β T u₁)
    {s₀ x₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 T)
    (hlt : ¬ u₁ s₀ x₀ ≤ extStageValue h ν β T hT s₀ x₀) : False := by
  let w := extStageValue h ν β T hT
  have hw_cont : Continuous (Function.uncurry w) := continuous_extStageValue hT hh
  set δ := u₁ s₀ x₀ - w s₀ x₀
  have hδ : 0 < δ := sub_pos.mpr (not_le.mp hlt)
  set R : ℝ := 1 + (β + 1) * T
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith only [hβ, hT]
  set R₁ : ℝ := R + 1 / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith only [hR_pos]
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1))
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(s₀, x₀), ⟨⟨hs₀.1.le, hs₀.2.le⟩, ⟨by linarith only [hR_pos],
    by linarith only [hR_pos]⟩⟩⟩
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 - w q.1 q.2) K :=
    (hsub.1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))).sub hw_cont.continuousOn
  obtain ⟨q_max, _, hq_max⟩ := hK_compact.exists_isMaxOn hK_ne hdiff_cont
  set M : ℝ := max (u₁ q_max.1 q_max.2 - w q_max.1 q_max.2) 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : ∀ q ∈ K, u₁ q.1 q.2 - w q.1 q.2 < M := fun q hq ↦ by
    have hle1 : u₁ q.1 q.2 - w q.1 q.2 ≤ u₁ q_max.1 q_max.2 - w q_max.1 q_max.2 := hq_max hq
    have hle2 : u₁ q_max.1 q_max.2 - w q_max.1 q_max.2 ≤
        max (u₁ q_max.1 q_max.2 - w q_max.1 q_max.2) 0 := le_max_left _ _
    linarith only [hle1, hle2]
  have hq₀_le : coneWeight β T x₀ s₀ x₀ ≤ R := coneWeight_at_center_le hβ hs₀
  have hq₀_ge : 1 ≤ coneWeight β T x₀ s₀ x₀ := coneWeight_ge_one hβ hs₀.2.le
  obtain ⟨k, hk1, hk2⟩ := exists_barrier_exponent (M := M) hδ hR_pos.le
  have hM_pow : M ≤ M * ((R + 1) / R₁) ^ k := le_mul_of_one_le_right hM_pos.le hk2
  have hq₀_pow : M * (coneWeight β T x₀ s₀ x₀ / R₁) ^ k < δ / 4 := by
    have h1 : (coneWeight β T x₀ s₀ x₀ / R₁) ^ k ≤ (R / R₁) ^ k :=
      pow_le_pow_left₀ (div_nonneg (by linarith only [hq₀_ge]) hR₁_pos.le)
        (div_le_div_of_nonneg_right hq₀_le hR₁_pos.le) k
    exact (mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_lt hk1
  set A : ℝ := (T - s₀) + 2 * coneWeight β T x₀ s₀ x₀
  have hA_pos : 0 < A := by dsimp only [A]; linarith only [hs₀.2, hq₀_ge]
  set ε : ℝ := δ / (16 * A)
  have hε_pos : 0 < ε := by positivity
  set η : ℝ := δ * s₀ / 16
  have hη_pos : 0 < η := by positivity [hs₀.1]
  let ψ : ℝ → ℝ → ℝ := fun s x ↦
    w s x + ε * (T - s) + η / s + polyBarrier ε M R₁ k (coneWeight β T x₀ s x)
  have hψ₀_lt : ψ s₀ x₀ - w s₀ x₀ < δ / 2 := by
    have h_lin : ε * (T - s₀) + 2 * ε * coneWeight β T x₀ s₀ x₀ = δ / 16 := by
      have hAne : A ≠ 0 := hA_pos.ne'
      dsimp only [ε]
      calc δ / (16 * A) * (T - s₀) + 2 * (δ / (16 * A)) * coneWeight β T x₀ s₀ x₀
          = (δ / 16) * (A / A) := by dsimp only [A]; field_simp [hAne]
        _ = δ / 16 := by rw [div_self hAne, mul_one]
    have h_eta : η / s₀ = δ / 16 := by
      have hs₀_ne : s₀ ≠ 0 := hs₀.1.ne'
      dsimp only [η]
      field_simp [hs₀_ne]
    dsimp only [ψ, polyBarrier]
    linarith only [h_lin, h_eta, hq₀_pow, hδ]
  set v₀ : ℝ := u₁ s₀ x₀ - ψ s₀ x₀
  have hv₀_pos : 0 < v₀ := by dsimp only [v₀, δ] at hψ₀_lt ⊢; linarith only [hψ₀_lt, hδ]
  have hM_v₀ : 1 ≤ M - v₀ := by
    have h1 : 0 ≤ ε * (T - s₀) := mul_nonneg hε_pos.le (sub_nonneg.mpr hs₀.2.le)
    have h2 : 0 ≤ η / s₀ := div_nonneg hη_pos.le hs₀.1.le
    have h3 : 0 ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ s₀ x₀) := by
      dsimp only [polyBarrier]
      have hnn := coneWeight_nonneg hβ hs₀.2.le (x₀ := x₀) (x := x₀)
      positivity
    have hmem0 : (s₀, x₀) ∈ K :=
      ⟨⟨hs₀.1.le, hs₀.2.le⟩, ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩
    have hle_M : u₁ s₀ x₀ - w s₀ x₀ ≤ M - 1 := by
      have hmax0 : u₁ s₀ x₀ - w s₀ x₀ ≤ u₁ q_max.1 q_max.2 - w q_max.1 q_max.2 := hq_max hmem0
      have hmax1 : u₁ q_max.1 q_max.2 - w q_max.1 q_max.2 ≤
          max (u₁ q_max.1 q_max.2 - w q_max.1 q_max.2) 0 := le_max_left _ _
      linarith only [hmax0, hmax1]
    dsimp only [v₀, ψ]
    linarith only [h1, h2, h3, hle_M]
  have hMv₀_pos : 0 < M - v₀ := by linarith only [hM_v₀]
  set s_cut : ℝ := min (s₀ / 2) (η / (M - v₀))
  have hs_cut_pos : 0 < s_cut := lt_min (half_pos hs₀.1) (div_pos hη_pos hMv₀_pos)
  have hs_cut_lt : s_cut < s₀ := (min_le_left _ _).trans_lt (half_lt_self hs₀.1)
  let K_rect : Set (ℝ × ℝ) := Set.Icc s_cut T ×ˢ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1))
  have hK_rect_compact : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
  have hK_rect_ne : K_rect.Nonempty := ⟨(s₀, x₀), ⟨⟨hs_cut_lt.le, hs₀.2.le⟩,
    ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩⟩
  have hK_rect_sub : K_rect ⊆ K := Set.prod_mono (Set.Icc_subset_Icc_left hs_cut_pos.le) Subset.rfl
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) K_rect := by
    have heta_cont : ContinuousOn (fun q : ℝ × ℝ ↦ η / q.1) K_rect :=
      continuousOn_const.div continuous_fst.continuousOn
        fun q hq ↦ (hs_cut_pos.trans_le hq.1.1).ne'
    exact (((hw_cont.continuousOn.mono hK_rect_sub).add
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn).add
      heta_cont).add
      ((polyBarrier_continuous ε M R₁ k).comp (coneWeight_continuous β T x₀)).continuousOn
  have hsub_ψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u₁ q.1 q.2 - ψ q.1 q.2) K_rect :=
    (hsub.1.mono (hK_rect_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _)))).sub hψ_cont
  obtain ⟨⟨sStar, xStar⟩, hsStar, hmax⟩ := hK_rect_compact.exists_isMaxOn hK_rect_ne hsub_ψ_cont
  have hsStar_mem : sStar ∈ Set.Icc s_cut T := hsStar.1
  have hxStar_mem : xStar ∈ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1)) := hsStar.2
  have hmem_rect : (s₀, x₀) ∈ K_rect := ⟨⟨hs_cut_lt.le, hs₀.2.le⟩,
    ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩
  have hv_ge : v₀ ≤ u₁ sStar xStar - ψ sStar xStar := hmax hmem_rect
  have hφ₀_nn : ∀ s x : ℝ, s ≤ T → 0 ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ s x) :=
    fun s x hsT ↦ by
      have hq_nn := coneWeight_nonneg hβ hsT (x₀ := x₀) (x := x)
      dsimp only [polyBarrier]
      positivity
  have hsStar_gt : s_cut < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with h_eq | hlt_cut
    · exfalso
      have hsc_T : s_cut ≤ T := h_eq ▸ hsStar_mem.2
      rw [← h_eq] at hv_ge
      have h1 : u₁ s_cut xStar - w s_cut xStar < M :=
        hM_gt (s_cut, xStar) ⟨⟨hs_cut_pos.le, hsc_T⟩, hxStar_mem⟩
      have h2 : M - v₀ ≤ η / s_cut := by
        have hle : s_cut ≤ η / (M - v₀) := min_le_right _ _
        rw [le_div_iff₀ hs_cut_pos, mul_comm, ← le_div_iff₀ hMv₀_pos]
        exact hle
      have h3 : 0 ≤ ε * (T - s_cut) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsc_T)
      have h4 := hφ₀_nn s_cut xStar hsc_T
      dsimp only [ψ] at hv_ge
      linarith only [h1, h2, h3, h4, hv_ge]
    · exact hlt_cut
  have hsStar_lt : sStar < T := by
    rcases eq_or_lt_of_le hsStar_mem.2 with h_eq | hlt_T
    · exfalso
      rw [h_eq] at hv_ge
      have h1 : u₁ T xStar ≤ w T xStar := by
        dsimp only [w]
        rw [extStageValue_terminal hT xStar]
        exact hsub.2.1 xStar
      have h2 : 0 < η / T := div_pos hη_pos hT_pos
      have h3 := hφ₀_nn T xStar le_rfl
      dsimp only [ψ] at hv_ge
      linarith only [h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_T
  have hxStar_gt : x₀ - (R + 1) < xStar := by
    rcases eq_or_lt_of_le hxStar_mem.1 with h_eq | hlt_l
    · exfalso
      rw [← h_eq] at hv_ge
      have hq_ge := coneWeight_ge_on_bdry (β := β) (T := T) (x₀ := x₀) hβ hsStar_mem.2 hR_pos
        (Or.inl rfl)
      have hφ_ge : M ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar (x₀ - (R + 1))) := by
        have hpow : ((R + 1) / R₁) ^ k ≤ (coneWeight β T x₀ sStar (x₀ - (R + 1)) / R₁) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq_ge hR₁_pos.le) k
        have h2 : M ≤ M * (coneWeight β T x₀ sStar (x₀ - (R + 1)) / R₁) ^ k :=
          hM_pow.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)
        have h1 : 0 ≤ 2 * ε * coneWeight β T x₀ sStar (x₀ - (R + 1)) := by
          linarith only [mul_nonneg hε_pos.le (coneWeight_nonneg hβ hsStar_mem.2
            (x₀ := x₀) (x := x₀ - (R + 1)))]
        dsimp only [polyBarrier]
        linarith only [h1, h2]
      have h1 : u₁ sStar (x₀ - (R + 1)) - w sStar (x₀ - (R + 1)) < M :=
        hM_gt (sStar, x₀ - (R + 1))
          ⟨⟨hs_cut_pos.le.trans hsStar_mem.1, hsStar_mem.2⟩, ⟨le_rfl, by linarith only [hR_pos]⟩⟩
      have h2 : 0 ≤ ε * (T - sStar) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsStar_mem.2)
      have h3 : 0 ≤ η / sStar := div_nonneg hη_pos.le (hs_cut_pos.trans hsStar_gt).le
      dsimp only [ψ] at hv_ge
      linarith only [hφ_ge, h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_l
  have hxStar_lt : xStar < x₀ + (R + 1) := by
    rcases eq_or_lt_of_le hxStar_mem.2 with h_eq | hlt_r
    · exfalso
      rw [h_eq] at hv_ge
      have hq_ge := coneWeight_ge_on_bdry (β := β) (T := T) (x₀ := x₀) hβ hsStar_mem.2 hR_pos
        (Or.inr rfl)
      have hφ_ge : M ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar (x₀ + (R + 1))) := by
        have hpow : ((R + 1) / R₁) ^ k ≤ (coneWeight β T x₀ sStar (x₀ + (R + 1)) / R₁) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq_ge hR₁_pos.le) k
        have h2 : M ≤ M * (coneWeight β T x₀ sStar (x₀ + (R + 1)) / R₁) ^ k :=
          hM_pow.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)
        have h1 : 0 ≤ 2 * ε * coneWeight β T x₀ sStar (x₀ + (R + 1)) := by
          linarith only [mul_nonneg hε_pos.le (coneWeight_nonneg hβ hsStar_mem.2
            (x₀ := x₀) (x := x₀ + (R + 1)))]
        dsimp only [polyBarrier]
        linarith only [h1, h2]
      have h1 : u₁ sStar (x₀ + (R + 1)) - w sStar (x₀ + (R + 1)) < M :=
        hM_gt (sStar, x₀ + (R + 1))
          ⟨⟨hs_cut_pos.le.trans hsStar_mem.1, hsStar_mem.2⟩, ⟨by linarith only [hR_pos], le_rfl⟩⟩
      have h2 : 0 ≤ ε * (T - sStar) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsStar_mem.2)
      have h3 : 0 ≤ η / sStar := div_nonneg hη_pos.le (hs_cut_pos.trans hsStar_gt).le
      dsimp only [ψ] at hv_ge
      linarith only [hφ_ge, h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_r
  have hsStar_pos : 0 < sStar := hs_cut_pos.trans hsStar_gt
  let φ : ℝ → ℝ → ℝ := fun s x ↦ ψ s x + (u₁ sStar xStar - ψ sStar xStar)
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (sStar, xStar) := by
    have hw_cd := contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar
    have hlin_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ε * (T - q.1)) (sStar, xStar) :=
      (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt.of_le le_top
    have heta_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ η / q.1) (sStar, xStar) :=
      contDiffAt_const.div contDiffAt_fst hsStar_pos.ne'
    have hcomp_cd : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ q.1 q.2)) (sStar, xStar) :=
      (polyBarrier_contDiffAt ε M R₁ k _).comp (sStar, xStar)
        (coneWeight_contDiffAt β T x₀ sStar xStar)
    exact (((hw_cd.add hlin_cd).add heta_cd).add hcomp_cd).add contDiffAt_const
  have htouch : TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u₁ φ sStar xStar := by
    rw [touchesEvoFromAboveOn_iff]
    refine ⟨⟨hsStar_pos, hsStar_lt⟩, trivial, by simp [φ], ?_⟩
    have hnhd : K_rect ∈ 𝓝 (sStar, xStar) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds hsStar_gt hsStar_lt)
        (Icc_mem_nhds hxStar_gt hxStar_lt)
    filter_upwards [nhdsWithin_le_nhds hnhd] with q hq
    have hle : u₁ q.1 q.2 - ψ q.1 q.2 ≤ u₁ sStar xStar - ψ sStar xStar := hmax hq
    dsimp only [φ]
    linarith only [hle]
  have hpde_sub := hsub.2.2 sStar xStar φ hφ_cd htouch
  have hw_diff_s : DifferentiableAt ℝ (fun s ↦ w s xStar) sStar := by
    change DifferentiableAt ℝ ((Function.uncurry w) ∘ fun s ↦ (s, xStar)) sStar
    exact ((contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar).differentiableAt
      one_ne_zero).comp sStar (differentiableAt_id.prodMk (differentiableAt_const xStar))
  have hw_diff_x : DifferentiableAt ℝ (w sStar) xStar := by
    change DifferentiableAt ℝ ((Function.uncurry w) ∘ fun x ↦ (sStar, x)) xStar
    exact ((contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar).differentiableAt
      one_ne_zero).comp xStar ((differentiableAt_const sStar).prodMk differentiableAt_id)
  set Dφ₀ : ℝ := 2 * ε + M * (k : ℝ) * (coneWeight β T x₀ sStar xStar / R₁) ^ (k - 1) * (1 / R₁)
  have hDφ₀_ge : 2 * ε ≤ Dφ₀ := by
    have hq_nn := coneWeight_nonneg hβ hsStar_lt.le (x₀ := x₀) (x := xStar)
    have hterm : 0 ≤ M * (k : ℝ) * (coneWeight β T x₀ sStar xStar / R₁) ^ (k - 1) * (1 / R₁) := by
      positivity
    dsimp only [Dφ₀]
    linarith only [hterm]
  have hφ₀_deriv : HasDerivAt (polyBarrier ε M R₁ k) Dφ₀ (coneWeight β T x₀ sStar xStar) :=
    polyBarrier_hasDerivAt ε M R₁ k (coneWeight β T x₀ sStar xStar)
  have hcw_s : HasDerivAt (fun t ↦ coneWeight β T x₀ t xStar) (-(β + 1)) sStar :=
    coneWeight_deriv_s β T x₀ sStar xStar
  have hcw_x : HasDerivAt (fun y ↦ coneWeight β T x₀ sStar y)
      ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2)) xStar :=
    coneWeight_deriv_x β T x₀ sStar xStar
  have hd_s : deriv (fun s ↦ φ s xStar) sStar =
      deriv (fun s ↦ w s xStar) sStar - ε - η / sStar ^ 2 - Dφ₀ * (β + 1) := by
    have h1 : HasDerivAt (fun s ↦ w s xStar + ε * (T - s))
        (deriv (fun s ↦ w s xStar) sStar - ε) sStar := by
      have hlin : HasDerivAt (fun s ↦ ε * (T - s)) (-ε) sStar :=
        (((hasDerivAt_id sStar).const_sub T).const_mul ε).congr_deriv (by ring)
      exact (hw_diff_s.hasDerivAt.add hlin).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ η / s) (-η / sStar ^ 2) sStar :=
      ((hasDerivAt_inv hsStar_pos.ne').const_mul η).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ s xStar))
        (Dφ₀ * -(β + 1)) sStar :=
      HasDerivAt.comp (h := fun t ↦ coneWeight β T x₀ t xStar) (h₂ := polyBarrier ε M R₁ k)
        sStar hφ₀_deriv hcw_s
    have htot := ((h1.add h2).add h3).add_const (u₁ sStar xStar - ψ sStar xStar)
    change HasDerivAt (fun s ↦ φ s xStar)
      (deriv (fun s ↦ w s xStar) sStar - ε + -η / sStar ^ 2 + Dφ₀ * -(β + 1)) sStar at htot
    rw [htot.deriv]
    ring
  have hd_x : deriv (φ sStar) xStar =
      deriv (w sStar) xStar + Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2)) := by
    have h1 : HasDerivAt (fun x ↦ w sStar x + ε * (T - sStar) + η / sStar)
        (deriv (w sStar) xStar) xStar :=
      (hw_diff_x.hasDerivAt.add_const _).add_const _
    have h2 : HasDerivAt (fun x ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar x))
        (Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2))) xStar :=
      HasDerivAt.comp xStar hφ₀_deriv hcw_x
    have htot := (h1.add h2).add_const (u₁ sStar xStar - ψ sStar xStar)
    change HasDerivAt (φ sStar)
      (deriv (w sStar) xStar + Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2))) xStar
      at htot
    rw [htot.deriv]
  have hH_le : hjbHamiltonian h ν β sStar xStar (deriv (φ sStar) xStar) ≤
      hjbHamiltonian h ν β sStar xStar (deriv (w sStar) xStar) + β * Dφ₀ := by
    have hlip := lipschitz_hjbHamiltonian_p h ν hβ sStar xStar
      (deriv (φ sStar) xStar) (deriv (w sStar) xStar)
    have hle_abs : hjbHamiltonian h ν β sStar xStar (deriv (φ sStar) xStar) -
        hjbHamiltonian h ν β sStar xStar (deriv (w sStar) xStar) ≤
        β * |deriv (φ sStar) xStar - deriv (w sStar) xStar| :=
      (le_abs_self _).trans hlip
    have hdiff_x : |deriv (φ sStar) xStar - deriv (w sStar) xStar| ≤ Dφ₀ := by
      rw [hd_x, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith only [hε_pos, hDφ₀_ge])]
      exact mul_le_of_le_one_right (by linarith only [hε_pos, hDφ₀_ge])
        (abs_div_sqrt_one_add_sq_le_one _)
    have hmul := mul_le_mul_of_nonneg_left hdiff_x hβ
    linarith only [hle_abs, hmul]
  have hpde_w := extStageValue_pde_eq (ν := ν) hT hβ hh hanti ⟨hsStar_pos.le, hsStar_lt⟩ xStar
  have heta_pos : 0 < η / sStar ^ 2 := div_pos hη_pos (sq_pos_of_pos hsStar_pos)
  have h_expand : Dφ₀ * (β + 1) = β * Dφ₀ + Dφ₀ := by ring
  dsimp only [w] at hd_s hH_le
  linarith only [hpde_sub, hpde_w, hH_le, hd_s, hε_pos, heta_pos, hDφ₀_ge, h_expand]

private lemma supersolution_contradiction {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hT_pos : 0 < T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₂ : ℝ → ℝ → ℝ} (hsup : IsStageHJBSupersolution h ν β T u₂)
    {s₀ x₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 T)
    (hlt : ¬ extStageValue h ν β T hT s₀ x₀ ≤ u₂ s₀ x₀) : False := by
  let w := extStageValue h ν β T hT
  have hw_cont : Continuous (Function.uncurry w) := continuous_extStageValue hT hh
  set δ := w s₀ x₀ - u₂ s₀ x₀
  have hδ : 0 < δ := sub_pos.mpr (not_le.mp hlt)
  set R : ℝ := 1 + (β + 1) * T
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith only [hβ, hT]
  set R₁ : ℝ := R + 1 / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith only [hR_pos]
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1))
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(s₀, x₀), ⟨⟨hs₀.1.le, hs₀.2.le⟩, ⟨by linarith only [hR_pos],
    by linarith only [hR_pos]⟩⟩⟩
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2 - u₂ q.1 q.2) K :=
    hw_cont.continuousOn.sub (hsup.1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  obtain ⟨q_max, _, hq_max⟩ := hK_compact.exists_isMaxOn hK_ne hdiff_cont
  set M : ℝ := max (w q_max.1 q_max.2 - u₂ q_max.1 q_max.2) 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : ∀ q ∈ K, w q.1 q.2 - u₂ q.1 q.2 < M := fun q hq ↦ by
    have hle1 : w q.1 q.2 - u₂ q.1 q.2 ≤ w q_max.1 q_max.2 - u₂ q_max.1 q_max.2 := hq_max hq
    have hle2 : w q_max.1 q_max.2 - u₂ q_max.1 q_max.2 ≤
        max (w q_max.1 q_max.2 - u₂ q_max.1 q_max.2) 0 := le_max_left _ _
    linarith only [hle1, hle2]
  have hq₀_le : coneWeight β T x₀ s₀ x₀ ≤ R := coneWeight_at_center_le hβ hs₀
  have hq₀_ge : 1 ≤ coneWeight β T x₀ s₀ x₀ := coneWeight_ge_one hβ hs₀.2.le
  obtain ⟨k, hk1, hk2⟩ := exists_barrier_exponent (M := M) hδ hR_pos.le
  have hM_pow : M ≤ M * ((R + 1) / R₁) ^ k := le_mul_of_one_le_right hM_pos.le hk2
  have hq₀_pow : M * (coneWeight β T x₀ s₀ x₀ / R₁) ^ k < δ / 4 := by
    have h1 : (coneWeight β T x₀ s₀ x₀ / R₁) ^ k ≤ (R / R₁) ^ k :=
      pow_le_pow_left₀ (div_nonneg (by linarith only [hq₀_ge]) hR₁_pos.le)
        (div_le_div_of_nonneg_right hq₀_le hR₁_pos.le) k
    exact (mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_lt hk1
  set A : ℝ := (T - s₀) + 2 * coneWeight β T x₀ s₀ x₀
  have hA_pos : 0 < A := by dsimp only [A]; linarith only [hs₀.2, hq₀_ge]
  set ε : ℝ := δ / (16 * A)
  have hε_pos : 0 < ε := by positivity
  set η : ℝ := δ * s₀ / 16
  have hη_pos : 0 < η := by positivity [hs₀.1]
  let ψ : ℝ → ℝ → ℝ := fun s x ↦
    w s x - ε * (T - s) - η / s - polyBarrier ε M R₁ k (coneWeight β T x₀ s x)
  have hψ₀_lt : w s₀ x₀ - ψ s₀ x₀ < δ / 2 := by
    have h_lin : ε * (T - s₀) + 2 * ε * coneWeight β T x₀ s₀ x₀ = δ / 16 := by
      have hAne : A ≠ 0 := hA_pos.ne'
      dsimp only [ε]
      calc δ / (16 * A) * (T - s₀) + 2 * (δ / (16 * A)) * coneWeight β T x₀ s₀ x₀
          = (δ / 16) * (A / A) := by dsimp only [A]; field_simp [hAne]
        _ = δ / 16 := by rw [div_self hAne, mul_one]
    have h_eta : η / s₀ = δ / 16 := by
      have hs₀_ne : s₀ ≠ 0 := hs₀.1.ne'
      dsimp only [η]
      field_simp [hs₀_ne]
    dsimp only [ψ, polyBarrier]
    linarith only [h_lin, h_eta, hq₀_pow, hδ]
  set v₀ : ℝ := ψ s₀ x₀ - u₂ s₀ x₀
  have hv₀_pos : 0 < v₀ := by dsimp only [v₀, δ] at hψ₀_lt ⊢; linarith only [hψ₀_lt, hδ]
  have hM_v₀ : 1 ≤ M - v₀ := by
    have h1 : 0 ≤ ε * (T - s₀) := mul_nonneg hε_pos.le (sub_nonneg.mpr hs₀.2.le)
    have h2 : 0 ≤ η / s₀ := div_nonneg hη_pos.le hs₀.1.le
    have h3 : 0 ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ s₀ x₀) := by
      dsimp only [polyBarrier]
      have hnn := coneWeight_nonneg hβ hs₀.2.le (x₀ := x₀) (x := x₀)
      positivity
    have hmem0 : (s₀, x₀) ∈ K :=
      ⟨⟨hs₀.1.le, hs₀.2.le⟩, ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩
    have hle_M : w s₀ x₀ - u₂ s₀ x₀ ≤ M - 1 := by
      have hmax0 : w s₀ x₀ - u₂ s₀ x₀ ≤ w q_max.1 q_max.2 - u₂ q_max.1 q_max.2 := hq_max hmem0
      have hmax1 : w q_max.1 q_max.2 - u₂ q_max.1 q_max.2 ≤
          max (w q_max.1 q_max.2 - u₂ q_max.1 q_max.2) 0 := le_max_left _ _
      linarith only [hmax0, hmax1]
    dsimp only [v₀, ψ]
    linarith only [h1, h2, h3, hle_M]
  have hMv₀_pos : 0 < M - v₀ := by linarith only [hM_v₀]
  set s_cut : ℝ := min (s₀ / 2) (η / (M - v₀))
  have hs_cut_pos : 0 < s_cut := lt_min (half_pos hs₀.1) (div_pos hη_pos hMv₀_pos)
  have hs_cut_lt : s_cut < s₀ := (min_le_left _ _).trans_lt (half_lt_self hs₀.1)
  let K_rect : Set (ℝ × ℝ) := Set.Icc s_cut T ×ˢ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1))
  have hK_rect_compact : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
  have hK_rect_ne : K_rect.Nonempty := ⟨(s₀, x₀), ⟨⟨hs_cut_lt.le, hs₀.2.le⟩,
    ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩⟩
  have hK_rect_sub : K_rect ⊆ K := Set.prod_mono (Set.Icc_subset_Icc_left hs_cut_pos.le) Subset.rfl
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) K_rect := by
    have heta_cont : ContinuousOn (fun q : ℝ × ℝ ↦ η / q.1) K_rect :=
      continuousOn_const.div continuous_fst.continuousOn
        fun q hq ↦ (hs_cut_pos.trans_le hq.1.1).ne'
    exact (((hw_cont.continuousOn.mono hK_rect_sub).sub
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn).sub
      heta_cont).sub
      ((polyBarrier_continuous ε M R₁ k).comp (coneWeight_continuous β T x₀)).continuousOn
  have hψ_sub_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 - u₂ q.1 q.2) K_rect :=
    hψ_cont.sub (hsup.1.mono (hK_rect_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))))
  obtain ⟨⟨sStar, xStar⟩, hsStar, hmax⟩ := hK_rect_compact.exists_isMaxOn hK_rect_ne hψ_sub_cont
  have hsStar_mem : sStar ∈ Set.Icc s_cut T := hsStar.1
  have hxStar_mem : xStar ∈ Set.Icc (x₀ - (R + 1)) (x₀ + (R + 1)) := hsStar.2
  have hmem_rect : (s₀, x₀) ∈ K_rect := ⟨⟨hs_cut_lt.le, hs₀.2.le⟩,
    ⟨by linarith only [hR_pos], by linarith only [hR_pos]⟩⟩
  have hv_ge : v₀ ≤ ψ sStar xStar - u₂ sStar xStar := hmax hmem_rect
  have hφ₀_nn : ∀ s x : ℝ, s ≤ T → 0 ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ s x) :=
    fun s x hsT ↦ by
      have hq_nn := coneWeight_nonneg hβ hsT (x₀ := x₀) (x := x)
      dsimp only [polyBarrier]
      positivity
  have hsStar_gt : s_cut < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with h_eq | hlt_cut
    · exfalso
      have hsc_T : s_cut ≤ T := h_eq ▸ hsStar_mem.2
      rw [← h_eq] at hv_ge
      have h1 : w s_cut xStar - u₂ s_cut xStar < M :=
        hM_gt (s_cut, xStar) ⟨⟨hs_cut_pos.le, hsc_T⟩, hxStar_mem⟩
      have h2 : M - v₀ ≤ η / s_cut := by
        have hle : s_cut ≤ η / (M - v₀) := min_le_right _ _
        rw [le_div_iff₀ hs_cut_pos, mul_comm, ← le_div_iff₀ hMv₀_pos]
        exact hle
      have h3 : 0 ≤ ε * (T - s_cut) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsc_T)
      have h4 := hφ₀_nn s_cut xStar hsc_T
      dsimp only [ψ] at hv_ge
      linarith only [h1, h2, h3, h4, hv_ge]
    · exact hlt_cut
  have hsStar_lt : sStar < T := by
    rcases eq_or_lt_of_le hsStar_mem.2 with h_eq | hlt_T
    · exfalso
      rw [h_eq] at hv_ge
      have h1 : w T xStar ≤ u₂ T xStar := by
        dsimp only [w]
        rw [extStageValue_terminal hT xStar]
        exact hsup.2.1 xStar
      have h2 : 0 < η / T := div_pos hη_pos hT_pos
      have h3 := hφ₀_nn T xStar le_rfl
      dsimp only [ψ] at hv_ge
      linarith only [h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_T
  have hxStar_gt : x₀ - (R + 1) < xStar := by
    rcases eq_or_lt_of_le hxStar_mem.1 with h_eq | hlt_l
    · exfalso
      rw [← h_eq] at hv_ge
      have hq_ge := coneWeight_ge_on_bdry (β := β) (T := T) (x₀ := x₀) hβ hsStar_mem.2 hR_pos
        (Or.inl rfl)
      have hφ_ge : M ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar (x₀ - (R + 1))) := by
        have hpow : ((R + 1) / R₁) ^ k ≤ (coneWeight β T x₀ sStar (x₀ - (R + 1)) / R₁) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq_ge hR₁_pos.le) k
        have h2 : M ≤ M * (coneWeight β T x₀ sStar (x₀ - (R + 1)) / R₁) ^ k :=
          hM_pow.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)
        have h1 : 0 ≤ 2 * ε * coneWeight β T x₀ sStar (x₀ - (R + 1)) := by
          linarith only [mul_nonneg hε_pos.le (coneWeight_nonneg hβ hsStar_mem.2
            (x₀ := x₀) (x := x₀ - (R + 1)))]
        dsimp only [polyBarrier]
        linarith only [h1, h2]
      have h1 : w sStar (x₀ - (R + 1)) - u₂ sStar (x₀ - (R + 1)) < M :=
        hM_gt (sStar, x₀ - (R + 1))
          ⟨⟨hs_cut_pos.le.trans hsStar_mem.1, hsStar_mem.2⟩, ⟨le_rfl, by linarith only [hR_pos]⟩⟩
      have h2 : 0 ≤ ε * (T - sStar) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsStar_mem.2)
      have h3 : 0 ≤ η / sStar := div_nonneg hη_pos.le (hs_cut_pos.trans hsStar_gt).le
      dsimp only [ψ] at hv_ge
      linarith only [hφ_ge, h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_l
  have hxStar_lt : xStar < x₀ + (R + 1) := by
    rcases eq_or_lt_of_le hxStar_mem.2 with h_eq | hlt_r
    · exfalso
      rw [h_eq] at hv_ge
      have hq_ge := coneWeight_ge_on_bdry (β := β) (T := T) (x₀ := x₀) hβ hsStar_mem.2 hR_pos
        (Or.inr rfl)
      have hφ_ge : M ≤ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar (x₀ + (R + 1))) := by
        have hpow : ((R + 1) / R₁) ^ k ≤ (coneWeight β T x₀ sStar (x₀ + (R + 1)) / R₁) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq_ge hR₁_pos.le) k
        have h2 : M ≤ M * (coneWeight β T x₀ sStar (x₀ + (R + 1)) / R₁) ^ k :=
          hM_pow.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)
        have h1 : 0 ≤ 2 * ε * coneWeight β T x₀ sStar (x₀ + (R + 1)) := by
          linarith only [mul_nonneg hε_pos.le (coneWeight_nonneg hβ hsStar_mem.2
            (x₀ := x₀) (x := x₀ + (R + 1)))]
        dsimp only [polyBarrier]
        linarith only [h1, h2]
      have h1 : w sStar (x₀ + (R + 1)) - u₂ sStar (x₀ + (R + 1)) < M :=
        hM_gt (sStar, x₀ + (R + 1))
          ⟨⟨hs_cut_pos.le.trans hsStar_mem.1, hsStar_mem.2⟩, ⟨by linarith only [hR_pos], le_rfl⟩⟩
      have h2 : 0 ≤ ε * (T - sStar) := mul_nonneg hε_pos.le (sub_nonneg.mpr hsStar_mem.2)
      have h3 : 0 ≤ η / sStar := div_nonneg hη_pos.le (hs_cut_pos.trans hsStar_gt).le
      dsimp only [ψ] at hv_ge
      linarith only [hφ_ge, h1, h2, h3, hv_ge, hv₀_pos]
    · exact hlt_r
  have hsStar_pos : 0 < sStar := hs_cut_pos.trans hsStar_gt
  let φ : ℝ → ℝ → ℝ := fun s x ↦ ψ s x + (u₂ sStar xStar - ψ sStar xStar)
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (sStar, xStar) := by
    have hw_cd := contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar
    have hlin_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ε * (T - q.1)) (sStar, xStar) :=
      (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt.of_le le_top
    have heta_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ η / q.1) (sStar, xStar) :=
      contDiffAt_const.div contDiffAt_fst hsStar_pos.ne'
    have hcomp_cd : ContDiffAt ℝ 1
        (fun q : ℝ × ℝ ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ q.1 q.2)) (sStar, xStar) :=
      (polyBarrier_contDiffAt ε M R₁ k _).comp (sStar, xStar)
        (coneWeight_contDiffAt β T x₀ sStar xStar)
    exact (((hw_cd.sub hlin_cd).sub heta_cd).sub hcomp_cd).add contDiffAt_const
  have htouch : TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u₂ φ sStar xStar := by
    rw [touchesEvoFromBelowOn_iff]
    refine ⟨⟨hsStar_pos, hsStar_lt⟩, trivial, by simp [φ], ?_⟩
    have hnhd : K_rect ∈ 𝓝 (sStar, xStar) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds hsStar_gt hsStar_lt)
        (Icc_mem_nhds hxStar_gt hxStar_lt)
    filter_upwards [nhdsWithin_le_nhds hnhd] with q hq
    have hle : ψ q.1 q.2 - u₂ q.1 q.2 ≤ ψ sStar xStar - u₂ sStar xStar := hmax hq
    dsimp only [φ]
    linarith only [hle]
  have hpde_sup := hsup.2.2 sStar xStar φ hφ_cd htouch
  have hw_diff_s : DifferentiableAt ℝ (fun s ↦ w s xStar) sStar := by
    change DifferentiableAt ℝ ((Function.uncurry w) ∘ fun s ↦ (s, xStar)) sStar
    exact ((contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar).differentiableAt
      one_ne_zero).comp sStar (differentiableAt_id.prodMk (differentiableAt_const xStar))
  have hw_diff_x : DifferentiableAt ℝ (w sStar) xStar := by
    change DifferentiableAt ℝ ((Function.uncurry w) ∘ fun x ↦ (sStar, x)) xStar
    exact ((contDiffAt_extStageValue (ν := ν) (β := β) hT hh hsStar_lt xStar).differentiableAt
      one_ne_zero).comp xStar ((differentiableAt_const sStar).prodMk differentiableAt_id)
  set Dφ₀ : ℝ := 2 * ε + M * (k : ℝ) * (coneWeight β T x₀ sStar xStar / R₁) ^ (k - 1) * (1 / R₁)
  have hDφ₀_ge : 2 * ε ≤ Dφ₀ := by
    have hq_nn := coneWeight_nonneg hβ hsStar_lt.le (x₀ := x₀) (x := xStar)
    have hterm : 0 ≤ M * (k : ℝ) * (coneWeight β T x₀ sStar xStar / R₁) ^ (k - 1) * (1 / R₁) := by
      positivity
    dsimp only [Dφ₀]
    linarith only [hterm]
  have hφ₀_deriv : HasDerivAt (polyBarrier ε M R₁ k) Dφ₀ (coneWeight β T x₀ sStar xStar) :=
    polyBarrier_hasDerivAt ε M R₁ k (coneWeight β T x₀ sStar xStar)
  have hcw_s : HasDerivAt (fun t ↦ coneWeight β T x₀ t xStar) (-(β + 1)) sStar :=
    coneWeight_deriv_s β T x₀ sStar xStar
  have hcw_x : HasDerivAt (fun y ↦ coneWeight β T x₀ sStar y)
      ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2)) xStar :=
    coneWeight_deriv_x β T x₀ sStar xStar
  have hd_s : deriv (fun s ↦ φ s xStar) sStar =
      deriv (fun s ↦ w s xStar) sStar + ε + η / sStar ^ 2 + Dφ₀ * (β + 1) := by
    have h1 : HasDerivAt (fun s ↦ w s xStar - ε * (T - s))
        (deriv (fun s ↦ w s xStar) sStar + ε) sStar := by
      have hlin : HasDerivAt (fun s ↦ ε * (T - s)) (-ε) sStar :=
        (((hasDerivAt_id sStar).const_sub T).const_mul ε).congr_deriv (by ring)
      exact (hw_diff_s.hasDerivAt.sub hlin).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ η / s) (-η / sStar ^ 2) sStar :=
      ((hasDerivAt_inv hsStar_pos.ne').const_mul η).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ s xStar))
        (Dφ₀ * -(β + 1)) sStar :=
      HasDerivAt.comp (h := fun t ↦ coneWeight β T x₀ t xStar) (h₂ := polyBarrier ε M R₁ k)
        sStar hφ₀_deriv hcw_s
    have htot := ((h1.sub h2).sub h3).add_const (u₂ sStar xStar - ψ sStar xStar)
    change HasDerivAt (fun s ↦ φ s xStar)
      (deriv (fun s ↦ w s xStar) sStar + ε - -η / sStar ^ 2 - Dφ₀ * -(β + 1)) sStar at htot
    rw [htot.deriv]
    ring
  have hd_x : deriv (φ sStar) xStar =
      deriv (w sStar) xStar - Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2)) := by
    have h1 : HasDerivAt (fun x ↦ w sStar x - ε * (T - sStar) - η / sStar)
        (deriv (w sStar) xStar) xStar :=
      (hw_diff_x.hasDerivAt.sub_const _).sub_const _
    have h2 : HasDerivAt (fun x ↦ polyBarrier ε M R₁ k (coneWeight β T x₀ sStar x))
        (Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2))) xStar :=
      HasDerivAt.comp xStar hφ₀_deriv hcw_x
    have htot := (h1.sub h2).add_const (u₂ sStar xStar - ψ sStar xStar)
    change HasDerivAt (φ sStar)
      (deriv (w sStar) xStar - Dφ₀ * ((xStar - x₀) / Real.sqrt (1 + (xStar - x₀) ^ 2))) xStar
      at htot
    rw [htot.deriv]
  have hH_ge : hjbHamiltonian h ν β sStar xStar (deriv (w sStar) xStar) - β * Dφ₀ ≤
      hjbHamiltonian h ν β sStar xStar (deriv (φ sStar) xStar) := by
    have hlip := lipschitz_hjbHamiltonian_p h ν hβ sStar xStar
      (deriv (w sStar) xStar) (deriv (φ sStar) xStar)
    have hle_abs : hjbHamiltonian h ν β sStar xStar (deriv (w sStar) xStar) -
        hjbHamiltonian h ν β sStar xStar (deriv (φ sStar) xStar) ≤
        β * |deriv (w sStar) xStar - deriv (φ sStar) xStar| :=
      (le_abs_self _).trans hlip
    have hdiff_x : |deriv (w sStar) xStar - deriv (φ sStar) xStar| ≤ Dφ₀ := by
      rw [hd_x, sub_sub_cancel, abs_mul, abs_of_nonneg (by linarith only [hε_pos, hDφ₀_ge])]
      exact mul_le_of_le_one_right (by linarith only [hε_pos, hDφ₀_ge])
        (abs_div_sqrt_one_add_sq_le_one _)
    have hmul := mul_le_mul_of_nonneg_left hdiff_x hβ
    linarith only [hle_abs, hmul]
  have hpde_w := extStageValue_pde_eq (ν := ν) hT hβ hh hanti ⟨hsStar_pos.le, hsStar_lt⟩ xStar
  have heta_pos : 0 < η / sStar ^ 2 := div_pos hη_pos (sq_pos_of_pos hsStar_pos)
  have h_expand : Dφ₀ * (β + 1) = β * Dφ₀ + Dφ₀ := by ring
  dsimp only [w] at hd_s hH_ge
  linarith only [hpde_sup, hpde_w, hH_ge, hd_s, hε_pos, heta_pos, hDφ₀_ge, h_expand]

/-! ### Comparison Principle, Uniqueness, and Single-Stage HJB Results -/

/-- Subsolution comparison bound: any continuous viscosity subsolution $u_1$ of the backward HJB
equation with $u_1(T, x) \le -\nu x e^{-x}$ satisfies $u_1(s, x) \le u(s, x)$ everywhere on
$[0, T] \times \mathbb{R}$. -/
theorem stageValueFun_le_of_subsolution {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₁ : ℝ → ℝ → ℝ} (hsub : IsStageHJBSubsolution h ν β T u₁) :
    ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ s x ≤ stageValueFun h ν β s T x := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro s hs x
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [stageValueFun_eq_closedFormValue le_rfl le_rfl hβ hh hanti x,
      ← extStageValue_eq_closedFormValue le_rfl ⟨le_rfl, le_rfl⟩ x,
      extStageValue_terminal le_rfl x]
    exact hsub.2.1 x
  · let w := extStageValue h ν β T hT
    have hclosed := isClosed_Icc_prod_le hsub.1
      (continuous_extStageValue (ν := ν) (β := β) hT hh).continuousOn
    have hIoo_le : ∀ s₀ ∈ Set.Ioo (0 : ℝ) T, ∀ x₀ : ℝ, u₁ s₀ x₀ ≤ w s₀ x₀ := fun s₀ hs₀ x₀ ↦ by
      by_contra hlt
      exact subsolution_contradiction hT hT_pos hβ hh hanti hsub hs₀ hlt
    intro s hs x
    have hmem_clos : (s, x) ∈ closure (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) := by
      rw [closure_prod_eq, closure_Ioo hT_pos.ne, closure_univ]
      exact ⟨hs, trivial⟩
    have hsub_clos : closure (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) ⊆
        { q : ℝ × ℝ | q ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) ∧ u₁ q.1 q.2 ≤ w q.1 q.2 } := by
      refine hclosed.closure_subset_iff.mpr ?_
      rintro ⟨s₀, x₀⟩ ⟨hs₀, _⟩
      exact ⟨⟨⟨hs₀.1.le, hs₀.2.le⟩, trivial⟩, hIoo_le s₀ hs₀ x₀⟩
    have hle_w := (hsub_clos hmem_clos).2
    rw [stageValueFun_eq_closedFormValue hs.1 hs.2 hβ hh hanti x,
      ← extStageValue_eq_closedFormValue hT hs x]
    exact hle_w

/-- Supersolution comparison bound: any continuous viscosity supersolution $u_2$ of the backward
HJB equation with $-\nu x e^{-x} \le u_2(T, x)$ satisfies $u(s, x) \le u_2(s, x)$ everywhere on
$[0, T] \times \mathbb{R}$. -/
theorem le_stageValueFun_of_supersolution {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₂ : ℝ → ℝ → ℝ} (hsup : IsStageHJBSupersolution h ν β T u₂) :
    ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, stageValueFun h ν β s T x ≤ u₂ s x := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro s hs x
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [stageValueFun_eq_closedFormValue le_rfl le_rfl hβ hh hanti x,
      ← extStageValue_eq_closedFormValue le_rfl ⟨le_rfl, le_rfl⟩ x,
      extStageValue_terminal le_rfl x]
    exact hsup.2.1 x
  · let w := extStageValue h ν β T hT
    have hclosed := isClosed_Icc_prod_le
      (continuous_extStageValue (ν := ν) (β := β) hT hh).continuousOn hsup.1
    have hIoo_le : ∀ s₀ ∈ Set.Ioo (0 : ℝ) T, ∀ x₀ : ℝ, w s₀ x₀ ≤ u₂ s₀ x₀ := fun s₀ hs₀ x₀ ↦ by
      by_contra hlt
      exact supersolution_contradiction hT hT_pos hβ hh hanti hsup hs₀ hlt
    intro s hs x
    have hmem_clos : (s, x) ∈ closure (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) := by
      rw [closure_prod_eq, closure_Ioo hT_pos.ne, closure_univ]
      exact ⟨hs, trivial⟩
    have hsub_clos : closure (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) ⊆
        { q : ℝ × ℝ | q ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) ∧ w q.1 q.2 ≤ u₂ q.1 q.2 } := by
      refine hclosed.closure_subset_iff.mpr ?_
      rintro ⟨s₀, x₀⟩ ⟨hs₀, _⟩
      exact ⟨⟨⟨hs₀.1.le, hs₀.2.le⟩, trivial⟩, hIoo_le s₀ hs₀ x₀⟩
    have hw_le := (hsub_clos hmem_clos).2
    rw [stageValueFun_eq_closedFormValue hs.1 hs.2 hβ hh hanti x,
      ← extStageValue_eq_closedFormValue hT hs x]
    exact hw_le

/-- Comparison principle for the backward HJB equation: if $u_1$ is a viscosity subsolution and
$u_2$ is a viscosity supersolution, then $u_1(s, x) \le u_2(s, x)$ for all
$(s, x) \in [0, T] \times \mathbb{R}$. -/
theorem comparison_isStageHJB {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsub : IsStageHJBSubsolution h ν β T u₁) (hsup : IsStageHJBSupersolution h ν β T u₂) :
    ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ s x ≤ u₂ s x := fun s hs x ↦
  (stageValueFun_le_of_subsolution hT hβ hh hanti hsub s hs x).trans
    (le_stageValueFun_of_supersolution hT hβ hh hanti hsup s hs x)

/-- Uniqueness of viscosity solutions: any two viscosity solutions $u_1, u_2$ of the backward HJB
equation coincide on $[0, T] \times \mathbb{R}$. -/
theorem eqOn_of_isStageHJBSolution {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsStageHJBSolution h ν β T u₁) (hu₂ : IsStageHJBSolution h ν β T u₂) :
    ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ s x = u₂ s x := fun s hs x ↦
  le_antisymm (comparison_isStageHJB hT hβ hh hanti hu₁.1 hu₂.2 s hs x)
    (comparison_isStageHJB hT hβ hh hanti hu₂.1 hu₁.2 s hs x)

/-- Single-stage HJB uniqueness, Lipschitz regularity, and optimal control attainment:
for any continuous antitone stage weight $h$ on $[0, T]$ with $0 \le T$ and $0 \le \beta$,
$(s, x) \mapsto u(s, x)$ is the unique continuous viscosity solution on $[0, T] \times \mathbb{R}$,
is Lipschitz on $[0, T] \times [-R, R]$ for every $R \ge 0$ and locally Lipschitz on
$[0, T] \times \mathbb{R}$, and admits an optimal admissible threshold control solving the stage
control problem for every $s \in [0, T]$ and all $x \in \mathbb{R}$. -/
theorem thm_existance {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    IsStageHJBSolution h ν β T (fun s x ↦ stageValueFun h ν β s T x) ∧
    (∀ u' : ℝ → ℝ → ℝ, IsStageHJBSolution h ν β T u' →
      ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, u' s x = stageValueFun h ν β s T x) ∧
    ((∀ R : ℝ≥0, ∃ K : ℝ≥0, LipschitzOnWith K (fun q : ℝ × ℝ ↦ stageValueFun h ν β q.1 T q.2)
      (Set.Icc 0 T ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ))) ∧
      LocallyLipschitzOn (Set.Icc 0 T ×ˢ Set.univ)
        (fun q : ℝ × ℝ ↦ stageValueFun h ν β q.1 T q.2)) ∧
    (∀ s ∈ Set.Icc 0 T, ∃ aOpt : OpenLoopPolicy,
      (∀ t, 0 ≤ aOpt t ∧ aOpt t ≤ β) ∧
      ∀ x : ℝ, IsOptimalStageControl h ν β s T x aOpt) :=
  ⟨isStageHJBSolution_stageValueFun hT hβ hh hanti,
    fun _ hu' ↦ eqOn_of_isStageHJBSolution hT hβ hh hanti hu'
      (isStageHJBSolution_stageValueFun hT hβ hh hanti),
    ⟨lipschitzOnWith_stageValueFun_rect hT hβ hh hanti,
      locallyLipschitzOn_stageValueFun hT hβ hh hanti⟩,
    fun _ hs ↦ exists_optimalStageControl hs.1 hs.2 hβ hh hanti⟩

end Papers.arxiv_2009_02053

end
