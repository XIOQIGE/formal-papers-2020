module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11071.AdditiveStabilization

/-!
# Proportional Feedback Impulse Cycle Stabilization: Additive Small-Noise Convergence

This module establishes the period-$1$ corollaries of Theorem `\label{th:additive}` and the
small-noise additive cycle convergence theorem, together with their
`IsPFUpperChargedNoise` and `IsPFDensityNoise` specializations for E. Braverman, J. Diblík,
A. Rodkina, and Z. Šmarda, *Stabilization of cycles for difference equations with a noisy PF
control* (`arXiv:2012.11071v1`, Section 4, lines 990–1053).

## Main declarations

- `ae_exists_addPFOrbit_blurred_cycle_one`, `exists_prob_gt_addPFOrbit_blurred_cycle_one`,
  `ae_liminf_limsup_addPFOrbit_blurred_cycle_one`: period-$1$ specializations of Theorem
  `\label{th:additive}` without needing `IsAddNoisePropagation`.
- `exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle`: small-noise cycle convergence theorem,
  plus `IsPFUpperChargedNoise` and `IsPFDensityNoise` specializations.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, lines 990–1053):

- Theorem `\label{th:additive}` ($k = 1$ specializations): `ae_exists_addPFOrbit_blurred_cycle_one`,
  `exists_prob_gt_addPFOrbit_blurred_cycle_one`, `ae_liminf_limsup_addPFOrbit_blurred_cycle_one`.
- Theorem `\label{theorem:l0add}`: `exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle`,
  `IsPFUpperChargedNoise.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle`,
  `IsPFDensityNoise.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle`.

## Formalization Notes

- **Positivity on $(0, \infty)$ and nonnegative noise amplitude $\ell$**: Global absorption from
  arbitrary $x_0 > 0$ in Theorem `\label{theorem:l0add}` requires $\forall x > 0,\; 0 < f(x)$, and
  the small-noise bound holds for $0 \le \ell \le \delta_0$.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2012_11071

section AdditiveSmallNoise

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Period-$1$ specialization of `ae_exists_addPFOrbit_blurred_cycle` without needing
`IsAddNoisePropagation`. -/
theorem ae_exists_addPFOrbit_blurred_cycle_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b)
    {xStar δ₀ ℓ x₀ ε : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b 1 xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hx₀ : 0 < x₀) (hε : 0 < ε)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ 1 →
      addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j) ∈
        Set.Ico
          ((f^[j - 1]) (max (f (addLowerBound f b 1 xStar δ₀) - ℓ) 0))
          ((f^[j - 1]) (f (addUpperBound f b 1 xStar δ₀) + ℓ) + ε) :=
  ae_exists_addPFOrbit_blurred_cycle hf le_rfl hxStar hδ₀ hℓ_pos hx₀
    (isAddNoisePropagation_one hf hxStar hℓ_pos.le hℓ_le) hε h_indep h_meas h_id h_bdd h_tail

/-- Period-$1$ specialization of `exists_prob_gt_addPFOrbit_blurred_cycle` without needing
`IsAddNoisePropagation`. -/
theorem exists_prob_gt_addPFOrbit_blurred_cycle_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b)
    {xStar δ₀ ℓ x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b 1 xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hx₀ : 0 < x₀) (hε : 0 < ε) (hγ : γ < 1)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ 1 →
        addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j) ∈
          Set.Ico
            ((f^[j - 1]) (max (f (addLowerBound f b 1 xStar δ₀) - ℓ) 0))
            ((f^[j - 1]) (f (addUpperBound f b 1 xStar δ₀) + ℓ) + ε)} :=
  exists_prob_gt_addPFOrbit_blurred_cycle hf le_rfl hxStar hδ₀ hℓ_pos hx₀
    (isAddNoisePropagation_one hf hxStar hℓ_pos.le hℓ_le) hε hγ h_indep h_meas h_id h_bdd h_tail

/-- Period-$1$ specialization of `ae_liminf_limsup_addPFOrbit_blurred_cycle` without needing
`IsAddNoisePropagation`. -/
theorem ae_liminf_limsup_addPFOrbit_blurred_cycle_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b)
    {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b 1 xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀) (hx₀ : 0 < x₀)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, 1 ≤ j → j ≤ 1 →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j)) ∧
      (f^[j - 1]) (max (f (addLowerBound f b 1 xStar δ₀) - ℓ) 0) ≤
        Filter.liminf
          (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ χ x₀ ω (m * 1 + j))
          Filter.atTop ≤
        (f^[j - 1]) (f (addUpperBound f b 1 xStar δ₀) + ℓ) :=
  ae_liminf_limsup_addPFOrbit_blurred_cycle hf le_rfl hxStar hδ₀ hℓ_pos hx₀
    (isAddNoisePropagation_one hf hxStar hℓ_pos.le hℓ_le) h_indep h_meas h_id h_bdd h_tail

/-- Small-noise cycle stabilization for `addPFOrbit`: for every
$1 \le k$, $x^* \in (0, f(b))$, $x_0 > 0$, $\varepsilon > 0$, and $\gamma \in (0, 1)$, there exists
$\delta_0 > 0$ (`IsAddNoiseBound f b k xStar δ₀`) such that for every $0 \le \ell \le \delta_0$,
there exists a nonrandom $M \in \mathbb{N}$ with
$\mathbb{P}\{\forall m \ge M,\; \forall j \in \{1, \dots, k\},\;
x_{m k + j} \in (f^j(\nu(x^*) x^*) - \varepsilon,\; f^j(\nu(x^*) x^*) + \varepsilon)\} \ge \gamma$.
-/
theorem exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) (hk : 1 ≤ k) {xStar x₀ ε γ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hx₀ : 0 < x₀) (hε : 0 < ε) (hγ : γ < 1)
    {χ : ℕ → Ω → ℝ} (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
          addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) (pfControlParam f b k xStar * xStar) - ε)
              ((f^[j]) (pfControlParam f b k xStar * xStar) + ε)} := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hTop_pos : 0 < B / ν := pfThreshold_div_controlParam_pos hf hk hxStar
  let phaseMap : ℕ → ℝ → ℝ → ℝ := fun j u s ↦ (f^[j - 1]) (max (f (ν * u) + s) 0)
  have hphase_cont : ∀ j : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ phaseMap j p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) := fun j ↦ by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ f (ν * p.1) + p.2) (Set.Ici 0 ×ˢ Set.univ) :=
      ContinuousOn.add
        (hf.continuousOn_nonneg.comp (continuous_const.mul continuous_fst).continuousOn
          fun _ hp ↦ mul_nonneg hν_pos.le hp.1)
        continuous_snd.continuousOn
    exact (continuousOn_iterate_nonneg_add hf (j - 1)).comp
      (ContinuousOn.sup h1 continuousOn_const)
      fun _ _ ↦ le_max_right _ _
  have hphase_at : ∀ j : ℕ, 1 ≤ j →
      ∃ ηj > 0, ∀ {u s : ℝ}, |u - xStar| < ηj → |s| < ηj →
        |phaseMap j u s - (f^[j]) (ν * xStar)| < ε := by
    intro j hj₁
    have hca : ContinuousAt (fun p : ℝ × ℝ ↦ phaseMap j p.1 p.2) (xStar, 0) :=
      (hphase_cont j).continuousAt
        (mem_nhds_prod_iff.mpr ⟨Set.Ici 0, Ici_mem_nhds hxStar.1, Set.univ, univ_mem,
          Set.Subset.rfl⟩)
    have hval : phaseMap j xStar 0 = (f^[j]) (ν * xStar) := by
      dsimp only [phaseMap]
      rw [add_zero, max_eq_left (hf.nonneg (mul_nonneg hν_pos.le hxStar.1.le)),
        ← Function.iterate_succ_apply f (j - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hj₁]
    obtain ⟨δj, hδj_pos, hδj⟩ := Metric.continuousAt_iff.mp hca ε hε
    refine ⟨δj, hδj_pos, fun {u s} hu hs ↦ ?_⟩
    have hdist : dist (phaseMap j u s) (phaseMap j xStar 0) < ε := by
      refine @hδj (u, s) ?_
      rw [Prod.dist_eq]
      dsimp only
      rw [Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hu hs
    rw [← hval, ← Real.dist_eq]
    exact hdist
  have hphase_at' : ∀ j : ℕ, ∃ ηj > 0, 1 ≤ j → ∀ {u s : ℝ}, |u - xStar| < ηj → |s| < ηj →
      |phaseMap j u s - (f^[j]) (ν * xStar)| < ε := fun j ↦
    if hj : 1 ≤ j then
      let ⟨ηj, hηj_pos, hηj⟩ := hphase_at j hj
      ⟨ηj, hηj_pos, fun _ ↦ hηj⟩
    else ⟨1, zero_lt_one, fun h1 ↦ absurd h1 hj⟩
  choose ηfn hηfn_pos hηfn using hphase_at'
  have hIcc_ne : (Finset.Icc 1 k).Nonempty := Finset.nonempty_Icc.mpr hk
  let η_ph : ℝ := (Finset.Icc 1 k).inf' hIcc_ne ηfn
  have hη_ph_pos : 0 < η_ph := (Finset.lt_inf'_iff hIcc_ne).mpr fun j _ ↦ hηfn_pos j
  obtain ⟨δMax, hδMax_pos, hδMax⟩ :=
    exists_isAddNoiseBound_addSkeleton_mem_Ioo hf hk hxStar (half_pos hη_ph_pos)
  let Mbound := min (B / ν - (f^[k]) B) (addMaxExcess f k ν xStar)
  have hMbound_pos : 0 < Mbound :=
    lt_min (pfThreshold_div_controlParam_sub_pos hf hk hxStar) (addMaxExcess_pos hf hk hxStar)
  let δ₁ := min (δMax / 2) (Mbound / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδMax_pos) (half_pos hMbound_pos)
  have hδ₁ : IsAddNoiseBound f b k xStar δ₁ :=
    ⟨hδ₁_pos, (min_le_right _ _).trans_lt (half_lt_self hMbound_pos)⟩
  obtain ⟨hy₁_mem, hy₂_mem⟩ :=
    hδMax δ₁ hδ₁_pos ((min_le_left _ _).trans_lt (half_lt_self hδMax_pos)) hδ₁
  set y₁ := addLowerSkeleton f b k xStar δ₁
  set y₂ := addUpperSkeleton f b k xStar δ₁
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₁
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₁)
  have hy₂_lt : y₂ < B / ν := addUpperSkeleton_lt_div hf hk hxStar hδ₁
  let ε₁ := min (η_ph / 4) ((B / ν - y₂) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (half_pos (sub_pos.mpr hy₂_lt))
  have hε₁_le : ε₁ ≤ B / ν - y₂ := (min_le_right _ _).trans (half_le_self (sub_pos.mpr hy₂_lt).le)
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := B / ν)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      ((hphase_cont k).mono (Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)))
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (δ₁ / 2) (half_pos hδ₁_pos)
  have hstep_val0 : ∀ u : ℝ, 0 ≤ u → phaseMap k u 0 = (f^[k]) (ν * u) := fun u hu ↦ by
    dsimp only [phaseMap]
    rw [add_zero, max_eq_left (hf.nonneg (mul_nonneg hν_pos.le hu)),
      ← Function.iterate_succ_apply f (k - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hinv : ∀ {ℓ c u : ℝ}, 0 ≤ ℓ → ℓ ≤ min 1 (δ_uc / 2) → c ∈ Set.Icc (-1 : ℝ) 1 →
      u ∈ Set.Icc y₁ (y₂ + ε₁) → phaseMap k u (ℓ * c) ∈ Set.Icc y₁ (y₂ + ε₁) := by
    intro ℓ c u hℓ_nn hℓ_le hc hu
    have hu_top : u ≤ B / ν := hu.2.trans (by linarith)
    have hlc_abs : |ℓ * c| < δ_uc := by
      rw [abs_mul, abs_of_nonneg hℓ_nn]
      have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc.1, hc.2⟩
      nlinarith [min_le_right (1 : ℝ) (δ_uc / 2)]
    have hlc_mem : ℓ * c ∈ Set.Icc (-1 : ℝ) 1 := by
      have hℓ_one : ℓ ≤ 1 := hℓ_le.trans (min_le_left _ _)
      exact ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
    have hclose : |phaseMap k u (ℓ * c) - (f^[k]) (ν * u)| < δ₁ / 2 := by
      rw [← hstep_val0 u (hy₁_pos.le.trans hu.1), ← Real.dist_eq]
      refine hδ_uc (u, ℓ * c) ⟨⟨hy₁_pos.le.trans hu.1, hu_top⟩, hlc_mem⟩
        (u, 0) ⟨⟨hy₁_pos.le.trans hu.1, hu_top⟩, ⟨by norm_num, by norm_num⟩⟩ ?_
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) hlc_abs
    obtain ⟨hclose_lo, hclose_hi⟩ := abs_lt.mp hclose
    refine ⟨?_, ?_⟩
    · have hg_ge : (f^[k]) (ν * y₁) ≤ (f^[k]) (ν * u) :=
        g_monotoneOn_Icc hf hk hxStar
          ⟨hy₁_pos.le, (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₁).le.trans hy₂_lt.le⟩
          ⟨hy₁_pos.le.trans hu.1, hu_top⟩ hu.1
      have heq_y₁ : (f^[k]) (ν * y₁) = y₁ + δ₁ :=
        sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₁)
      linarith
    · rcases le_or_gt u y₂ with huy₂ | hy₂u
      · have hg_le : (f^[k]) (ν * u) ≤ (f^[k]) (ν * y₂) :=
          g_monotoneOn_Icc hf hk hxStar ⟨hy₁_pos.le.trans hu.1, hu_top⟩ ⟨hy₂_pos.le, hy₂_lt.le⟩ huy₂
        have heq_y₂ : (f^[k]) (ν * y₂) = y₂ - δ₁ :=
          sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₁)
        linarith
      · have hgt := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₁ ⟨hy₂u, hu_top⟩
        have hratio : 0 < δ₁ * (u / y₂ - 1) :=
          mul_pos hδ₁_pos (sub_pos.mpr ((one_lt_div hy₂_pos).mpr hy₂u))
        linarith [hu.2]
  obtain ⟨M₀, hM₀⟩ := det_entry_addPFSkeleton_of_zero hf hf_pos hk hxStar hδ₁
    (half_pos hε₁_pos) ((half_le_self hε₁_pos.le).trans hε₁_le) hx₀ (fun _ ↦ 0)
  let z₀Seq : ℕ → ℝ := addPFSkeleton f k ν 0 (fun _ ↦ 0) x₀
  have hz₀_M₀ : z₀Seq M₀ ∈ Set.Icc y₁ (y₂ + ε₁ / 2) := hM₀ M₀ le_rfl
  let r₀ : ℝ := min (δ₁ / 2) (ε₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₁_pos) (half_pos hε₁_pos)
  have hz₀_M₀1 : Set.Icc (z₀Seq (M₀ + 1) - r₀) (z₀Seq (M₀ + 1) + r₀) ⊆ Set.Icc y₁ (y₂ + ε₁) := by
    have hz_eq : z₀Seq (M₀ + 1) = (f^[k]) (ν * z₀Seq M₀) := by
      dsimp only [z₀Seq]
      rw [addPFSkeleton_succ, zero_mul, add_zero]
      exact max_eq_left ((hf.iterate hk).nonneg (mul_nonneg hν_pos.le (hy₁_pos.le.trans hz₀_M₀.1)))
    have hz_top : z₀Seq M₀ ≤ B / ν := hz₀_M₀.2.trans (by linarith)
    have hg_lo : y₁ + δ₁ ≤ z₀Seq (M₀ + 1) := by
      rw [hz_eq]
      have hg_ge := g_monotoneOn_Icc hf hk hxStar
        ⟨hy₁_pos.le, (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₁).le.trans hy₂_lt.le⟩
        ⟨hy₁_pos.le.trans hz₀_M₀.1, hz_top⟩ hz₀_M₀.1
      have heq_y₁ := iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₁
      linarith
    have hg_hi : z₀Seq (M₀ + 1) ≤ y₂ + ε₁ - r₀ := by
      rw [hz_eq]
      rcases le_or_gt (z₀Seq M₀) y₂ with hle | hgt
      · have hg_le := g_monotoneOn_Icc hf hk hxStar ⟨hy₁_pos.le.trans hz₀_M₀.1, hz_top⟩
          ⟨hy₂_pos.le, hy₂_lt.le⟩ hle
        have heq_y₂ := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₁
        linarith [min_le_left (δ₁ / 2) (ε₁ / 2)]
      · have hgt_y₂ := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₁ ⟨hgt, hz_top⟩
        have hratio : 0 < δ₁ * (z₀Seq M₀ / y₂ - 1) :=
          mul_pos hδ₁_pos (sub_pos.mpr ((one_lt_div hy₂_pos).mpr hgt))
        linarith [hz₀_M₀.2, min_le_left (δ₁ / 2) (ε₁ / 2), min_le_right (δ₁ / 2) (ε₁ / 2)]
    intro u hu
    exact ⟨by linarith [hu.1, min_le_left (δ₁ / 2) (ε₁ / 2)], by linarith [hu.2]⟩
  have hiter_nn : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → 0 ≤ (f^[n]) x := by
    intro n
    induction n with
    | zero => intro _ hx; exact hx
    | succ n ih => intro _ hx; rw [Function.iterate_succ_apply']; exact hf.nonneg (ih hx)
  have hfin_cont : ∀ (m : ℕ) {r : ℝ}, 0 < r →
      ∃ δm > 0, ∀ {ℓ : ℝ} {c : ℕ → ℝ}, 0 ≤ ℓ → ℓ ≤ δm → (∀ n, c n ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ {xSeq : ℕ → ℝ}, xSeq 0 = x₀ → (∀ n, xSeq (n + 1) = phaseMap k (xSeq n) (ℓ * c n)) →
          |xSeq m - z₀Seq m| ≤ r := by
    intro m
    induction m with
    | zero =>
      intro r hr
      refine ⟨1, zero_lt_one, fun {ℓ} {c} _ _ _ {xSeq} hx0 _ ↦ ?_⟩
      simp [hx0, z₀Seq, hr.le]
    | succ m ih =>
      intro r hr
      have hzm_nn : 0 ≤ z₀Seq m := addPFSkeleton_nonneg f k ν 0 (fun _ ↦ 0) hx₀.le m
      have huc_m := ((isCompact_Icc (a := (0 : ℝ)) (b := z₀Seq m + 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
          ((hphase_cont k).mono (Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc_m r hr
      obtain ⟨δm, hδm_pos, hδm⟩ := ih (lt_min (half_pos hρ_pos) zero_lt_one)
      refine ⟨min δm (min (ρ / 2) 1), lt_min hδm_pos (lt_min (half_pos hρ_pos) zero_lt_one), ?_⟩
      intro ℓ c hℓ_nn hℓ_le hc xSeq hx0 hxsucc
      have hm_close := hδm hℓ_nn (hℓ_le.trans (min_le_left _ _)) hc hx0 hxsucc
      obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp hm_close
      have hxm_nn : 0 ≤ xSeq m := by
        clear * - hx0 hxsucc hiter_nn hx₀
        induction m with
        | zero => rw [hx0]; exact hx₀.le
        | succ n ihn =>
          rw [hxsucc]
          exact hiter_nn (k - 1) (le_max_right _ _)
      have hxm_top : xSeq m ≤ z₀Seq m + 1 := by linarith [min_le_right (ρ / 2) (1 : ℝ)]
      have hlc_mem : ℓ * c m ∈ Set.Icc (-1 : ℝ) 1 := by
        have hℓ_one : ℓ ≤ 1 := hℓ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        exact ⟨by nlinarith [(hc m).1], by nlinarith [(hc m).2]⟩
      have hlc_lt : |ℓ * c m| < ρ := by
        rw [abs_mul, abs_of_nonneg hℓ_nn]
        have hc_abs : |c m| ≤ 1 := abs_le.mpr ⟨(hc m).1, (hc m).2⟩
        have hℓ_rho : ℓ ≤ ρ / 2 := hℓ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        nlinarith
      have hzm1_eq : z₀Seq (m + 1) = phaseMap k (z₀Seq m) 0 := by
        rw [hstep_val0 (z₀Seq m) hzm_nn]
        dsimp only [z₀Seq]
        rw [addPFSkeleton_succ, zero_mul, add_zero]
        exact max_eq_left ((hf.iterate hk).nonneg (mul_nonneg hν_pos.le hzm_nn))
      rw [hxsucc, hzm1_eq, ← Real.dist_eq]
      exact (hρ (xSeq m, ℓ * c m) ⟨⟨hxm_nn, hxm_top⟩, hlc_mem⟩
        (z₀Seq m, 0) ⟨⟨hzm_nn, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
        (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
            exact max_lt (by linarith [min_le_left (ρ / 2) (1 : ℝ)]) hlc_lt)).le
  obtain ⟨δ_fin, hδ_fin_pos, hδ_fin⟩ := hfin_cont (M₀ + 1) hr₀_pos
  let δ₀ := min δ₁ (min (η_ph / 2) (min 1 (min (δ_uc / 2) δ_fin)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hδ₁_pos
      (lt_min (half_pos hη_ph_pos) (lt_min zero_lt_one (lt_min (half_pos hδ_uc_pos) hδ_fin_pos)))
  have hδ₀_bound : IsAddNoiseBound f b k xStar δ₀ :=
    ⟨hδ₀_pos, (min_le_left _ _).trans_lt hδ₁.2⟩
  refine ⟨δ₀, hδ₀_pos, hδ₀_bound, fun ℓ hℓ_nn hℓ_le ↦ ⟨M₀ + 1, ?_⟩⟩
  have hmono : {ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} ⊆
      {ω | ∀ m ≥ M₀ + 1, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        addPFOrbit f k ν ℓ χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) (ν * xStar) - ε) ((f^[j]) (ν * xStar) + ε)} := by
    intro ω hω
    have hM01_mem : addPFOrbit f k ν ℓ χ x₀ ω ((M₀ + 1) * k) ∈ Set.Icc y₁ (y₂ + ε₁) := by
      have hclose := hδ_fin hℓ_nn (hℓ_le.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (fun n ↦ hω (n * k + 1)) (xSeq := fun n ↦ addPFOrbit f k ν ℓ χ x₀ ω (n * k))
        (by simp)
        (fun n ↦ addPFOrbit_mul_succ (f := f) (ν := ν) (ℓ := ℓ) (χ := χ) (x₀ := x₀) (ω := ω) hk n)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
      exact hz₀_M₀1 ⟨by linarith, by linarith⟩
    have hstay : ∀ d : ℕ, addPFOrbit f k ν ℓ χ x₀ ω ((M₀ + 1 + d) * k) ∈ Set.Icc y₁ (y₂ + ε₁) := by
      intro d
      induction d with
      | zero => simpa using hM01_mem
      | succ d ihd =>
        rw [show M₀ + 1 + (d + 1) = (M₀ + 1 + d) + 1 by omega, addPFOrbit_mul_succ hk]
        have hℓ_min : ℓ ≤ min 1 (δ_uc / 2) := le_min
          (hℓ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (hℓ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))
        exact hinv hℓ_nn hℓ_min (hω ((M₀ + 1 + d) * k + 1)) ihd
    intro m hm j hj₁ hj₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hxm := hstay d
    have hu_close : |addPFOrbit f k ν ℓ χ x₀ ω ((M₀ + 1 + d) * k) - xStar| < ηfn j := by
      have hηj_ge : η_ph ≤ ηfn j := Finset.inf'_le ηfn (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · linarith [hy₁_mem.1, hxm.1]
      · linarith [hy₂_mem.2, hxm.2, min_le_left (η_ph / 4) ((B / ν - y₂) / 2)]
    have hs_close : |ℓ * χ ((M₀ + 1 + d) * k + 1) ω| < ηfn j := by
      have hηj_ge : η_ph ≤ ηfn j := Finset.inf'_le ηfn (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)
      rw [abs_mul, abs_of_nonneg hℓ_nn]
      have hc_abs : |χ ((M₀ + 1 + d) * k + 1) ω| ≤ 1 :=
        abs_le.mpr ⟨(hω _).1, (hω _).2⟩
      have hℓ_eta : ℓ ≤ η_ph / 2 := hℓ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith
    rw [addPFOrbit_mul_add hj₁ hj₂]
    exact abs_sub_lt_iff.mp (hηfn j hj₁ hu_close hs_close) |>
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hae_mem : ∀ᵐ ω ∂P, ∀ m ≥ M₀ + 1, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      addPFOrbit f k ν ℓ χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) (ν * xStar) - ε) ((f^[j]) (ν * xStar) + ε) := by
    filter_upwards [h_bdd] with ω hω
    exact hmono hω
  calc
    ENNReal.ofReal γ ≤ 1 := ENNReal.ofReal_le_one.mpr hγ.le
    _ = P Set.univ := measure_univ.symm
    _ = P {ω | ∀ m ≥ M₀ + 1, ∀ j : ℕ, 1 ≤ j → j ≤ k →
          addPFOrbit f k ν ℓ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) (ν * xStar) - ε) ((f^[j]) (ν * xStar) + ε)} :=
      measure_congr (eventuallyEqSet_univ.mpr hae_mem).symm

/-! ### `IsPFUpperChargedNoise` and `IsPFDensityNoise` Specializations for `addPFOrbit` -/

/-- Almost-sure eventual entry of `addPFOrbit` into the impulse-shifted cycle envelope for
arbitrary period $1 \le k$ and phase $1 \le j \le k$ under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_exists_addPFOrbit_blurred_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ico
          ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
          ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε) :=
  Papers.arxiv_2012_11071.ae_exists_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos hx₀
    hprop hε hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- High-probability nonrandom finite-time entry of `addPFOrbit` into the impulse-shifted cycle
envelope for arbitrary period $1 \le k$ and phase $1 \le j \le k$ under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_prob_gt_addPFOrbit_blurred_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε)
    (hγ : γ < 1) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ico
            ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
            ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε)} :=
  Papers.arxiv_2012_11071.exists_prob_gt_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos
    hx₀ hprop hε hγ hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- Almost-sure `liminf`/`limsup` cycle bounds for `addPFOrbit` for arbitrary period $1 \le k$ and
phase $1 \le j \le k$ under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_liminf_limsup_addPFOrbit_blurred_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      (f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0) ≤
        Filter.liminf
          (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ≤
        (f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) :=
  Papers.arxiv_2012_11071.ae_liminf_limsup_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos
    hx₀ hprop hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- Small-noise cycle stabilization for `addPFOrbit` under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    (hk : 1 ≤ k) {xStar x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hx₀ : 0 < x₀) (hε : 0 < ε) (hγ : γ < 1) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
          addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) (pfControlParam f b k xStar * xStar) - ε)
              ((f^[j]) (pfControlParam f b k xStar * xStar) + ε)} :=
  Papers.arxiv_2012_11071.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle hf hf_pos hk
    hxStar hx₀ hε hγ hχ.ae_forall_mem_Icc

/-- Almost-sure eventual entry of `addPFOrbit` into the impulse-shifted cycle envelope for
arbitrary period $1 \le k$ and phase $1 \le j \le k$ under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.ae_exists_addPFOrbit_blurred_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ico
          ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
          ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε) :=
  hχ.isPFUpperChargedNoise.ae_exists_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos hx₀
    hprop hε

/-- High-probability nonrandom finite-time entry of `addPFOrbit` into the impulse-shifted cycle
envelope for arbitrary period $1 \le k$ and phase $1 \le j \le k$ under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.exists_prob_gt_addPFOrbit_blurred_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε)
    (hγ : γ < 1) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ico
            ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
            ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε)} :=
  hχ.isPFUpperChargedNoise.exists_prob_gt_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos
    hx₀ hprop hε hγ

/-- Almost-sure `liminf`/`limsup` cycle bounds for `addPFOrbit` for arbitrary period $1 \le k$ and
phase $1 \le j \le k$ under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.ae_liminf_limsup_addPFOrbit_blurred_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      (f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0) ≤
        Filter.liminf
          (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ≤
        (f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) :=
  hχ.isPFUpperChargedNoise.ae_liminf_limsup_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos
    hx₀ hprop

/-- Small-noise cycle stabilization for `addPFOrbit` under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    (hk : 1 ≤ k) {xStar x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hx₀ : 0 < x₀) (hε : 0 < ε) (hγ : γ < 1) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
          addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) (pfControlParam f b k xStar * xStar) - ε)
              ((f^[j]) (pfControlParam f b k xStar * xStar) + ε)} :=
  hχ.isPFUpperChargedNoise.exists_isAddNoiseBound_prob_ge_addPFOrbit_near_cycle hf hf_pos hk
    hxStar hx₀ hε hγ

end AdditiveSmallNoise

end Papers.arxiv_2012_11071
