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

public import Papers.arxiv_2012_11071.Additive

/-!
# Proportional Feedback Impulse Cycle Stabilization: Additive Cycle Stabilization

This module continues the formalization of Section 4 of E. Braverman,
J. Diblík, A. Rodkina, and Z. Šmarda, *Stabilization of cycles for difference equations with a
noisy PF control* (`arXiv:2012.11071v1`), building on `Papers.arxiv_2012_11071.Additive` to
establish small-noise skeleton stabilization (`\label{prop:l0add}`, `[DCDSB2017, Theorem 4.6]`)
and the general-period blurred-cycle stabilization theorems (`\label{th:additive}`(i)–(iii)).

## Main declarations

- `exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo`: small-noise skeleton stabilization
  (`\label{prop:l0add}`, `[DCDSB2017, Theorem 4.6]`), together with `IsPFUpperChargedNoise` and
  `IsPFDensityNoise` specializations.
- `IsAddNoisePropagation`, `isAddNoisePropagation_one`, `exists_isAddNoisePropagation`:
  $k$-step additive impulse propagation compatibility.
- `ae_exists_addPFOrbit_blurred_cycle`, `exists_prob_gt_addPFOrbit_blurred_cycle`,
  `ae_liminf_limsup_addPFOrbit_blurred_cycle`: repaired blurred-cycle stabilization for arbitrary
  period $1 \le k$ and phase $1 \le j \le k$ (`\label{th:additive}`(i)–(iii)).

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, lines 925–1026):

- Lemma `\label{prop:l0add}` (`[DCDSB2017, Theorem 4.6]`):
  `exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo` and its `IsPFUpperChargedNoise` /
  `IsPFDensityNoise` specializations.
- Theorem `\label{th:additive}` (repaired bounds for arbitrary period $1 \le k$ and phase
  $1 \le j \le k$): `IsAddNoisePropagation`, `isAddNoisePropagation_one`,
  `exists_isAddNoisePropagation`, `ae_exists_addPFOrbit_blurred_cycle`,
  `exists_prob_gt_addPFOrbit_blurred_cycle`, `ae_liminf_limsup_addPFOrbit_blurred_cycle`.

## Formalization Notes

- **Impulse-shifted lower and upper phase bounds in `\label{add_2star}` and `\label{th:additive}`**:
  In `\label{4}` (line 221), the additive perturbation $\ell \chi_{m k + 1}$ is applied at step
  $m k + 1$, giving $x_{m k + j} = f^{j-1}(\max\{f(\nu x_{m k}) + \ell \chi_{m k + 1}, 0\})$ for
  $1 \le j \le k$. Equation `\label{add_2star}` (line 1008) omits the additive perturbation and
  writes $x_{m k + j} = f^j(\nu z_m)$, which only equals $x_{m k}$ when $k = 1$, and leads
  Theorem `\label{th:additive}` (lines 960, 975, 986) to state the unshifted lower bound
  $f^j(\hat{x}_1) \le x_{k m + j}$. Replacing $f^j(\hat{x}_1)$ by
  $f^{j-1}(\max\{f(\hat{x}_1) - \ell, 0\})$ and $f^j(\hat{x}_2) + \varepsilon$ by
  $f^{j-1}(f(\hat{x}_2) + \ell) + \varepsilon$ (together with `IsAddNoisePropagation`, which holds
  automatically for all $0 \le \ell \le \delta_0$ when $k = 1$ via `isAddNoisePropagation_one` and
  for all sufficiently small $\ell > 0$ for every $k \ge 1$ via `exists_isAddNoisePropagation`)
  yields the sharp repaired Theorem `\label{th:additive}`.
- **Positivity on $(0, \infty)$ and nonnegative noise amplitude $\ell$**: Global absorption from
  arbitrary $x_0 > 0$ in `\label{prop:l0add}` requires $\forall x > 0,\; 0 < f(x)$, and the
  small-noise bound holds for $0 \le \ell \le \delta_0$.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2012_11071

section SmallNoiseSkeleton

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Deterministic finite-time entry of `addPFSkeleton` with zero perturbation ($\ell = 0$) into
$[y_1, y_2 + \varepsilon_1]$. -/
lemma det_entry_addPFSkeleton_of_zero (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) (hk : 1 ≤ k) {xStar δ₀ ε₁ z₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀)
    (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀)
    (hz₀ : 0 < z₀) (χSeq : ℕ → ℝ) :
    ∃ M : ℕ, ∀ m ≥ M,
      addPFSkeleton f k (pfControlParam f b k xStar) 0 χSeq z₀ m ∈
        Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₀
  have hz_pos : ∀ m : ℕ, 0 < addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ m := by
    intro m
    induction m with
    | zero => exact hz₀
    | succ m ih =>
      rw [addPFSkeleton_succ, zero_mul, add_zero]
      exact lt_max_of_lt_left (iterate_pos_of_pos_add hf_pos k _ (mul_pos hν_pos ih))
  obtain ⟨N₀, hN₀⟩ :=
    exists_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ le_rfl hδ₀.pos.le hz₀.le
  let q_lo : ℝ := 1 + δ₀ / y₁
  have hq_lo_gt : 1 < q_lo := lt_add_of_pos_right 1 (div_pos hδ₀.pos hy₁_pos)
  have hstep_lo : ∀ {z : ℝ}, z ∈ Set.Ioo 0 y₁ →
      q_lo * z ≤ max ((f^[k]) (ν * z) + 0 * (0 : ℝ)) 0 := by
    intro z hz
    have hy₁_lt : y₁ < B / ν :=
      (addLowerSkeleton_lt_self hf hk hxStar hδ₀).trans
        (xStar_lt_pfThreshold_div_controlParam hf hk hxStar)
    have hanti : (f^[k]) (ν * y₁) / (ν * y₁) < (f^[k]) (ν * z) / (ν * z) :=
      hfk.strictAntiOn_div_Ioc
        ⟨mul_pos hν_pos hz.1, (le_div_iff₀' hν_pos).mp (hz.2.le.trans hy₁_lt.le)⟩
        ⟨mul_pos hν_pos hy₁_pos, (le_div_iff₀' hν_pos).mp hy₁_lt.le⟩
        (mul_lt_mul_of_pos_left hz.2 hν_pos)
    have heq_y₁ : (f^[k]) (ν * y₁) = y₁ + δ₀ :=
      sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₀)
    rw [heq_y₁, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap,
      div_lt_div_iff₀ hν_pos hν_pos] at hanti
    have hdiv_lt : (y₁ + δ₀) / y₁ < (f^[k]) (ν * z) / z :=
      lt_of_mul_lt_mul_right hanti hν_pos.le
    rw [lt_div_iff₀ hz.1] at hdiv_lt
    have hq_eq : q_lo * z = ((y₁ + δ₀) / y₁) * z := by
      dsimp only [q_lo]
      field_simp [hy₁_pos.ne']
    exact le_max_of_le_left (by linarith)
  have htend_lo : Tendsto (fun d : ℕ ↦ q_lo ^ d * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ N₀)
      atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq_lo_gt).atTop_mul_const (hz_pos N₀)
  obtain ⟨R₁, hR₁⟩ := (htend_lo.eventually (eventually_ge_atTop y₁)).exists
  have hm_R₁ : addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + R₁) ∈ Set.Icc y₁ (B / ν) := by
    have hlow_disj : ∀ d : ℕ,
        addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + d) ∈ Set.Icc y₁ (B / ν) ∨
          q_lo ^ d * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ N₀ ≤
            addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + d) := by
      intro d
      induction d with
      | zero => right; simp
      | succ d ihd =>
        have hidx : N₀ + (d + 1) = (N₀ + d) + 1 := (Nat.add_assoc N₀ d 1).symm
        have h0_mem : ∀ n : ℕ, (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
        have hstay_d := hN₀ (fun _ ↦ 0) h0_mem (N₀ + d) (Nat.le_add_right N₀ d)
        rcases ihd with hin | hprog
        · left
          rw [hidx, addPFSkeleton_succ]
          have htop_step := step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ le_rfl
            hδ₀.pos.le (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl
            (h0_mem (N₀ + d)) ⟨hin.1, by linarith [hin.2]⟩
          rwa [add_sub_cancel] at htop_step
        · by_cases hy₁_le : y₁ ≤ addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + d)
          · left
            rw [hidx, addPFSkeleton_succ]
            have htop_step := step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ le_rfl
              hδ₀.pos.le (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl
              (h0_mem (N₀ + d)) ⟨hy₁_le, by linarith [hstay_d.2]⟩
            rwa [add_sub_cancel] at htop_step
          · push Not at hy₁_le
            right
            rw [hidx, addPFSkeleton_succ]
            have hst := hstep_lo ⟨hz_pos (N₀ + d), hy₁_le⟩
            simp only [zero_mul, add_zero] at hst ⊢
            calc
              q_lo ^ (d + 1) * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ N₀
                = q_lo * (q_lo ^ d * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ N₀) := by ring
              _ ≤ q_lo * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + d) :=
                mul_le_mul_of_nonneg_left hprog (zero_lt_one.trans hq_lo_gt).le
              _ ≤ max ((f^[k]) (ν * addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ (N₀ + d))) 0 := hst
    refine (hlow_disj R₁).elim id fun hge ↦ ?_
    exact ⟨hR₁.trans hge, (hN₀ (fun _ ↦ 0) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (N₀ + R₁)
      (Nat.le_add_right N₀ R₁)).2⟩
  obtain ⟨R₂, hR₂⟩ := high_to_low_addPFSkeleton hf hk hxStar hδ₀ le_rfl hδ₀.pos.le hε₁_pos hε₁_le
  refine ⟨N₀ + R₁ + R₂, fun m hm ↦ ?_⟩
  have hskel_eq : ∀ n, addPFSkeleton f k ν 0 χSeq z₀ n =
      addPFSkeleton f k ν 0 (fun _ ↦ 0) z₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih]
  rw [hskel_eq m]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_assoc]
  exact hR₂ (fun _ ↦ 0) (fun _ ↦ ⟨by norm_num, by norm_num⟩) hm_R₁ (R₂ + d) (Nat.le_add_right R₂ d)

/-- Small-noise skeleton stabilization near $x^*$: for every
$\varepsilon > 0$ and $\gamma \in (0, 1)$, there exists $\delta_0 > 0$ such that for every
$0 \le \ell \le \delta_0$, there exists a nonrandom $M \in \mathbb{N}$ with
$\mathbb{P}\{\forall m \ge M,\; z_m \in (x^* - \varepsilon, x^* + \varepsilon)\} \ge \gamma$. -/
theorem exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) (hk : 1 ≤ k) {xStar z₀ ε γ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hz₀ : 0 < z₀) (hε : 0 < ε) (hγ : γ < 1)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M,
          addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
            Set.Ioo (xStar - ε) (xStar + ε)} := by
  obtain ⟨δMax, hδMax_pos, hδMax⟩ :=
    exists_isAddNoiseBound_addSkeleton_mem_Ioo hf hk hxStar (half_pos hε)
  let Mbound := min (pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k))
    (addMaxExcess f k (pfControlParam f b k xStar) xStar)
  have hMbound_pos : 0 < Mbound :=
    lt_min (pfThreshold_div_controlParam_sub_pos hf hk hxStar) (addMaxExcess_pos hf hk hxStar)
  let δ₀ := min (δMax / 2) (Mbound / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδMax_pos) (half_pos hMbound_pos)
  have hδ₀_bound : IsAddNoiseBound f b k xStar δ₀ :=
    ⟨hδ₀_pos, (min_le_right _ _).trans_lt (half_lt_self hMbound_pos)⟩
  obtain ⟨hy₁_mem, hy₂_mem⟩ :=
    hδMax δ₀ hδ₀_pos ((min_le_left _ _).trans_lt (half_lt_self hδMax_pos)) hδ₀_bound
  let ε₁ := min (ε / 4) (pfThreshold f b k / pfControlParam f b k xStar -
    addUpperSkeleton f b k xStar δ₀)
  have hε₁_pos : 0 < ε₁ :=
    lt_min (by positivity) (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀_bound))
  have hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀ := min_le_right _ _
  refine ⟨δ₀, hδ₀_pos, hδ₀_bound, fun ℓ hℓ_nonneg hℓ_le ↦ ?_⟩
  rcases hℓ_nonneg.eq_or_lt with rfl | hℓ_pos
  · obtain ⟨M, hM⟩ := det_entry_addPFSkeleton_of_zero hf hf_pos hk hxStar hδ₀_bound
      hε₁_pos hε₁_le hz₀ (fun _ ↦ 0)
    refine ⟨M, ?_⟩
    have huniv : {ω : Ω | ∀ m ≥ M,
        addPFSkeleton f k (pfControlParam f b k xStar) 0 (fun m ↦ χ (m + 1) ω) z₀ m ∈
          Set.Ioo (xStar - ε) (xStar + ε)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hskel_eq : ∀ n,
          addPFSkeleton f k (pfControlParam f b k xStar) 0 (fun m ↦ χ (m + 1) ω) z₀ n =
            addPFSkeleton f k (pfControlParam f b k xStar) 0 (fun _ ↦ 0) z₀ n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [ih]
      intro m hm
      rw [hskel_eq m]
      have hm_mem := hM m hm
      have hε₁_le' : ε₁ ≤ ε / 4 := min_le_left _ _
      exact ⟨by linarith [hy₁_mem.1, hm_mem.1], by linarith [hy₂_mem.2, hm_mem.2]⟩
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr hγ.le
  · obtain ⟨M, hM⟩ := exists_prob_gt_addPFSkeleton_mem_Icc hf hk hxStar hδ₀_bound hℓ_pos hℓ_le
      hz₀ hε₁_pos hγ h_indep h_meas h_id h_bdd h_tail
    refine ⟨M, hM.le.trans (measure_mono fun ω hω m hm ↦ ?_)⟩
    have hm_mem := hω m hm
    have hε₁_le' : ε₁ ≤ ε / 4 := min_le_left _ _
    exact ⟨by linarith [hy₁_mem.1, hm_mem.1], by linarith [hy₂_mem.2, hm_mem.2]⟩

/-- Small-noise skeleton stabilization near $x^*$ under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    (hk : 1 ≤ k) {xStar z₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hz₀ : 0 < z₀) (hε : 0 < ε) (hγ : γ < 1) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M,
          addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
            Set.Ioo (xStar - ε) (xStar + ε)} :=
  Papers.arxiv_2012_11071.exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo hf hf_pos hk
    hxStar hz₀ hε hγ hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- Small-noise skeleton stabilization near $x^*$ under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    (hk : 1 ≤ k) {xStar z₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hz₀ : 0 < z₀) (hε : 0 < ε) (hγ : γ < 1) :
    ∃ δ₀ > 0, IsAddNoiseBound f b k xStar δ₀ ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ₀ → ∃ M : ℕ,
        ENNReal.ofReal γ ≤ P {ω | ∀ m ≥ M,
          addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
            Set.Ioo (xStar - ε) (xStar + ε)} :=
  hχ.isPFUpperChargedNoise.exists_isAddNoiseBound_prob_ge_addPFSkeleton_mem_Ioo hf hf_pos hk
    hxStar hz₀ hε hγ

end SmallNoiseSkeleton

/-! ### Cycle Stabilization Theorems (`\label{th:additive}` and `\label{theorem:l0add}`) -/

section OrbitStabilization

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Noise propagation compatibility for the $k$-step additive impulse dynamics: for
$z \in [0, \max(x_0, b_k / \nu(x^*))]$ and $c \in [-1, 1]$, propagating the additive impulse
$\ell c$ through $f^{k-1}$ stays within $\pm \delta_0$ of $f^k(\nu(x^*) z)$, and for $k \ge 2$
the upper impulse $f(\hat{x}_2) + \ell$ stays strictly below $b_{k-1}$. Holds automatically
for all $0 \le \ell \le \delta_0$ when $k = 1$ (`isAddNoisePropagation_one`), and for all
sufficiently small $\ell > 0$ for every $k \ge 1$ (`exists_isAddNoisePropagation`). -/
def IsAddNoisePropagation (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ x₀ ℓ : ℝ) : Prop :=
  (∀ z ∈ Set.Icc 0 (max x₀ (pfThreshold f b k / pfControlParam f b k xStar)),
    ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      max ((f^[k]) (pfControlParam f b k xStar * z) - δ₀) 0 ≤
        (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ∧
      (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ≤
        (f^[k]) (pfControlParam f b k xStar * z) + δ₀) ∧
  (2 ≤ k → f (addUpperBound f b k xStar δ₀) + ℓ < pfThreshold f b (k - 1))

/-- Definitional unfolding of `IsAddNoisePropagation`. -/
theorem isAddNoisePropagation_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ x₀ ℓ : ℝ) :
    IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ =
      ((∀ z ∈ Set.Icc 0 (max x₀ (pfThreshold f b k / pfControlParam f b k xStar)),
        ∀ c ∈ Set.Icc (-1 : ℝ) 1,
          max ((f^[k]) (pfControlParam f b k xStar * z) - δ₀) 0 ≤
            (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ∧
          (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ≤
            (f^[k]) (pfControlParam f b k xStar * z) + δ₀) ∧
      (2 ≤ k → f (addUpperBound f b k xStar δ₀) + ℓ < pfThreshold f b (k - 1))) := rfl

@[simp, grind =]
theorem isAddNoisePropagation_iff {f : ℝ → ℝ} {b : ℝ} {k : ℕ} {xStar δ₀ x₀ ℓ : ℝ} :
    IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ ↔
      (∀ z ∈ Set.Icc 0 (max x₀ (pfThreshold f b k / pfControlParam f b k xStar)),
        ∀ c ∈ Set.Icc (-1 : ℝ) 1,
          max ((f^[k]) (pfControlParam f b k xStar * z) - δ₀) 0 ≤
            (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ∧
          (f^[k - 1]) (max (f (pfControlParam f b k xStar * z) + ℓ * c) 0) ≤
            (f^[k]) (pfControlParam f b k xStar * z) + δ₀) ∧
      (2 ≤ k → f (addUpperBound f b k xStar δ₀) + ℓ < pfThreshold f b (k - 1)) := Iff.rfl

/-- For period $k = 1$, `IsAddNoisePropagation` holds automatically for all
$0 \le \ell \le \delta_0$. -/
theorem isAddNoisePropagation_one (hf : IsPFSlopeMap f b) {xStar δ₀ x₀ ℓ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀) :
    IsAddNoisePropagation f b 1 xStar δ₀ x₀ ℓ := by
  refine ⟨fun z hz c hc ↦ ?_, fun h ↦ absurd h (by omega)⟩
  simp only [Nat.sub_self, Function.iterate_zero_apply, Function.iterate_one]
  have hlc_lo : -δ₀ ≤ ℓ * c := by nlinarith [hc.1]
  have hlc_hi : ℓ * c ≤ δ₀ := by nlinarith [hc.2]
  have hfz_nn : 0 ≤ f (pfControlParam f b 1 xStar * z) :=
    hf.nonneg (mul_nonneg (pfControlParam_pos_of_mem_Ioo hf le_rfl hxStar).le hz.1)
  exact ⟨max_le_max_right 0 (by linarith), max_le (by linarith) (by linarith)⟩

/-- For every period $k \ge 1$ and initial state $x_0 > 0$, there exists $\ell_{\max} > 0$ such
that `IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ` holds for all $0 \le \ell \le \ell_{\max}$. -/
theorem exists_isAddNoisePropagation (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hx₀ : 0 < x₀) :
    ∃ ℓMax > 0, ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ ℓMax →
      IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  let Z_max := max x₀ (B / ν)
  have hZ_pos : 0 < Z_max := hx₀.trans_le (le_max_left _ _)
  let W_max := f b + (f b / b) * (ν * Z_max) + 1
  have hW_pos : 0 < W_max := by
    have := mul_nonneg (div_nonneg hf.map_b_pos.le hf.b_pos.le) (mul_nonneg hν_pos.le hZ_pos.le)
    linarith [hf.map_b_pos]
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := W_max)).uniformContinuousOn_of_continuous
    ((continuousOn_iterate_nonneg_add hf (k - 1)).mono Set.Icc_subset_Ici_self)
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc δ₀ hδ₀.pos
  have hmargin_pos :
      0 < if 2 ≤ k then pfThreshold f b (k - 1) - f (addUpperBound f b k xStar δ₀) else 1 := by
    split_ifs with hk2
    · have hx2_pos : 0 < addUpperBound f b k xStar δ₀ :=
        (addLowerBound_pos hf hk hxStar hδ₀).trans
          ((addLowerBound_lt_controlParam_mul hf hk hxStar hδ₀).trans
            (controlParam_mul_lt_addUpperBound hf hk hxStar hδ₀))
      have hx2_lt : addUpperBound f b k xStar δ₀ < B :=
        addUpperBound_lt_pfThreshold hf hk hxStar hδ₀
      have hlt := hf.strictMonoOn_Icc ⟨hx2_pos.le, hx2_lt.le.trans (hf.pfThreshold_le_self hk)⟩
        ⟨(hf.pfThreshold_pos k).le, hf.pfThreshold_le_self hk⟩ hx2_lt
      have hstep : f B = pfThreshold f b (k - 1) := by
        have h := hf.map_pfThreshold_succ (k - 1)
        simpa [B, show (k - 1) + 1 = k by omega] using h
      linarith
    · exact zero_lt_one
  let margin := if 2 ≤ k then pfThreshold f b (k - 1) - f (addUpperBound f b k xStar δ₀) else 1
  refine ⟨min 1 (min (δ_uc / 2) (margin / 2)),
    lt_min zero_lt_one (lt_min (half_pos hδ_uc_pos) (half_pos hmargin_pos)),
    fun ℓ hℓ_nn hℓ_le ↦ ⟨fun z hz c hc ↦ ?_, fun hk2 ↦ ?_⟩⟩
  · have hfz_nn : 0 ≤ f (ν * z) := hf.nonneg (mul_nonneg hν_pos.le hz.1)
    have hfz_le : f (ν * z) ≤ f b + (f b / b) * (ν * Z_max) := by
      rcases le_or_gt (ν * z) b with hleb | hgtb
      · have h1 := hf.strictMonoOn_Icc.monotoneOn
          ⟨mul_nonneg hν_pos.le hz.1, hleb⟩ ⟨hf.b_pos.le, le_rfl⟩ hleb
        have h2 : 0 ≤ (f b / b) * (ν * Z_max) :=
          mul_nonneg (div_nonneg hf.map_b_pos.le hf.b_pos.le) (mul_nonneg hν_pos.le hZ_pos.le)
        linarith
      · have h1 : f (ν * z) ≤ (f b / b) * (ν * z) :=
          (div_le_iff₀ (hf.b_pos.trans hgtb)).mp (hf.div_lt_div_of_gt hgtb).le
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2 hν_pos.le)
          (div_nonneg hf.map_b_pos.le hf.b_pos.le)
        linarith [hf.map_b_pos]
    have hℓ_one : ℓ ≤ 1 := hℓ_le.trans (min_le_left _ _)
    have hlc_abs : |ℓ * c| ≤ ℓ := by
      rw [abs_mul, abs_of_nonneg hℓ_nn]
      exact mul_le_of_le_one_right hℓ_nn (abs_le.mpr hc)
    have hlc_lo : -ℓ ≤ ℓ * c := (abs_le.mp hlc_abs).1
    have hlc_hi : ℓ * c ≤ ℓ := (abs_le.mp hlc_abs).2
    have hy1_mem : max (f (ν * z) + ℓ * c) 0 ∈ Set.Icc 0 W_max :=
      ⟨le_max_right _ _, max_le (by dsimp [W_max]; linarith) hW_pos.le⟩
    have hy2_mem : f (ν * z) ∈ Set.Icc 0 W_max := ⟨hfz_nn, by dsimp [W_max]; linarith⟩
    have hdist : dist (max (f (ν * z) + ℓ * c) 0) (f (ν * z)) < δ_uc := by
      rw [Real.dist_eq, abs_lt]
      have hℓ_uc : ℓ ≤ δ_uc / 2 := hℓ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      refine ⟨?_, ?_⟩
      · have h1 : f (ν * z) + ℓ * c ≤ max (f (ν * z) + ℓ * c) 0 := le_max_left _ _; linarith
      · have h2 : max (f (ν * z) + ℓ * c) 0 - f (ν * z) ≤ ℓ :=
          sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
        linarith
    have hclose := hδ_uc _ hy1_mem _ hy2_mem hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hfk_split : (f^[k]) (ν * z) = (f^[k - 1]) (f (ν * z)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
    have hfk1_nn : 0 ≤ (f^[k - 1]) (max (f (ν * z) + ℓ * c) 0) := by
      have h0 : 0 ≤ max (f (ν * z) + ℓ * c) 0 := le_max_right _ _
      clear * - hf h0
      induction (k - 1) with
      | zero => exact h0
      | succ n ih => rw [Function.iterate_succ_apply']; exact hf.nonneg ih
    rw [hfk_split]
    exact ⟨max_le (by linarith [hclose.1]) hfk1_nn, by linarith [hclose.2]⟩
  · have hℓ_m : ℓ ≤ margin / 2 := hℓ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm_eq : margin = pfThreshold f b (k - 1) - f (addUpperBound f b k xStar δ₀) := by
      simp [margin, hk2]
    have hm_pos : 0 < margin := hmargin_pos
    linarith

private lemma strictMonoOn_iterate_Icc_pred_add (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {j : ℕ}
    (hj : j ≤ k - 1) : StrictMonoOn (f^[j]) (Set.Icc 0 (pfThreshold f b (k - 1))) := by
  induction j with
  | zero => exact strictMonoOn_id
  | succ i ih =>
    have hi_le : i ≤ k - 1 := Nat.le_of_succ_le hj
    have ih' := ih hi_le
    have h0 : (f^[i]) 0 = 0 := by
      clear * - hf; induction i with | zero => rfl | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, hf.map_zero]
    have hmaps : Set.MapsTo (f^[i]) (Set.Icc 0 (pfThreshold f b (k - 1))) (Set.Icc 0 b) := by
      intro u hu
      have htop : (f^[i]) (pfThreshold f b (k - 1)) ≤ b := by
        rw [show k - 1 = i + ((k - 1) - i) from (Nat.add_sub_of_le hi_le).symm,
          hf.iterate_pfThreshold_add i ((k - 1) - i)]
        exact hf.pfThreshold_le_self (by omega)
      exact ⟨by simpa [h0] using ih'.monotoneOn ⟨le_rfl, (hf.pfThreshold_pos (k - 1)).le⟩ hu hu.1,
        (ih'.monotoneOn hu ⟨(hf.pfThreshold_pos (k - 1)).le, le_rfl⟩ hu.2).trans htop⟩
    rw [Function.iterate_succ']; exact hf.strictMonoOn_Icc.comp ih' hmaps

private lemma addPFOrbit_mul_mem_Icc_init_div {Ω : Type*} (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ)
    {χ : ℕ → Ω → ℝ} {ω : Ω} (hc : ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
      Set.Icc 0 (max x₀ (pfThreshold f b k / pfControlParam f b k xStar)) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hB_pos : 0 < B := hf.pfThreshold_pos k
  have hTop_pos : 0 < B / ν := pfThreshold_div_controlParam_pos hf hk hxStar
  induction m with
  | zero => rw [Nat.zero_mul, addPFOrbit_zero]; exact ⟨hx₀.le, le_max_left _ _⟩
  | succ m ih =>
    refine ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω ((m + 1) * k), ?_⟩
    rw [addPFOrbit_mul_succ hk m]
    have hhi := (hprop.1 _ ih _ (hc (m * k + 1))).2
    rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (m * k)) (B / ν) with hle | hgt
    · have hupper_div : (f^[k]) (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + δ₀ ≤ B / ν := by
        rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (m * k))
            (addUpperSkeleton f b k xStar δ₀) with hle2 | hgt2
        · have hm2 := g_monotoneOn_Icc hf hk hxStar ⟨ih.1, hle⟩
            ⟨(addLowerSkeleton_pos hf hk hxStar hδ₀).le.trans
                (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₀).le,
              (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hle2
          dsimp only at hm2
          have heq2 := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀
          linarith [addUpperSkeleton_lt_div hf hk hxStar hδ₀]
        · have hg2 := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt2, hle⟩
          have hr : 0 < δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω (m * k) /
              addUpperSkeleton f b k xStar δ₀ - 1) :=
            mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div (hxStar.1.trans
              (self_lt_addUpperSkeleton hf hk hxStar hδ₀))).mpr hgt2))
          linarith
      exact hhi.trans (hupper_div.trans (le_max_right _ _))
    · have hgt_B : B < ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k) := (div_lt_iff₀' hν_pos).mp hgt
      have hdiv_lt := hfk.div_lt_div_of_gt hgt_B
      have hg_lt : (f^[k]) (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) <
          ((f^[k]) B / (B / ν)) * addPFOrbit f k ν ℓ χ x₀ ω (m * k) := by
        rw [div_lt_iff₀ (mul_pos hν_pos (hTop_pos.trans hgt))] at hdiv_lt
        have hq_eq : (f^[k]) B / B * (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) =
            ((f^[k]) B / (B / ν)) * addPFOrbit f k ν ℓ χ x₀ ω (m * k) := by
          field_simp [hB_pos.ne', hν_pos.ne']
        linarith
      have hq_lt_one : (f^[k]) B / (B / ν) < 1 :=
        (div_lt_one hTop_pos).mpr (sub_pos.mp (pfThreshold_div_controlParam_sub_pos hf hk hxStar))
      have hδ_lt : δ₀ ≤ (1 - (f^[k]) B / (B / ν)) * addPFOrbit f k ν ℓ χ x₀ ω (m * k) := by
        have h1 : (1 - (f^[k]) B / (B / ν)) * (B / ν) = B / ν - (f^[k]) B := by
          field_simp [hTop_pos.ne']
        nlinarith [hδ₀.lt_threshold_sub, sub_pos.mpr hq_lt_one]
      have hle_xm : (f^[k]) (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + δ₀ ≤
          addPFOrbit f k ν ℓ χ x₀ ω (m * k) := by nlinarith
      exact hhi.trans (hle_xm.trans ih.2)

private lemma step_addPFOrbit_mul_mem_Icc_of_mem_Icc {Ω : Type*} (hf : IsPFSlopeMap f b)
    (hk : 1 ≤ k) {xStar δ₀ ℓ x₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ)
    {χ : ℕ → Ω → ℝ} {ω : Ω} {m : ℕ} (hc : χ (m * k + 1) ω ∈ Set.Icc (-1 : ℝ) 1)
    (hx : addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁)) :
    addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω ((m + 1) * k) ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  have hx_mem : addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
      Set.Icc 0 (max x₀ (pfThreshold f b k / pfControlParam f b k xStar)) :=
    ⟨(addLowerSkeleton_pos hf hk hxStar hδ₀).le.trans hx.1,
      (hx.2.trans (by linarith)).trans (le_max_right _ _)⟩
  obtain ⟨hlo_p, hhi_p⟩ := hprop.1 _ hx_mem _ hc
  rw [addPFOrbit_mul_succ hk m]
  have hlo_s := (step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hδ₀.pos.le le_rfl
    hε₁_pos hε₁_le (⟨by norm_num, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hx).1
  have hhi_s := (step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hδ₀.pos.le le_rfl
    hε₁_pos hε₁_le (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hx).2
  simp only [mul_neg_one, ← sub_eq_add_neg, mul_one] at hlo_s hhi_s
  exact ⟨hlo_s.trans hlo_p, hhi_p.trans (hhi_s.trans' (le_max_left _ _))⟩

private lemma exists_addPFOrbit_mul_mem_Icc_zero_div {Ω : Type*} (hf : IsPFSlopeMap f b)
    (hk : 1 ≤ k) {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) :
    ∃ N₀ : ℕ, ∀ {χ : ℕ → Ω → ℝ} {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) → ∀ m ≥ N₀,
      addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
        Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hB_pos : 0 < B := hf.pfThreshold_pos k
  have hTop_pos : 0 < B / ν := pfThreshold_div_controlParam_pos hf hk hxStar
  let q : ℝ := (f^[k]) B / (B / ν)
  have hq_pos : 0 < q := div_pos (hfk.pos_of_mem_Ioc ⟨hB_pos, le_rfl⟩) hTop_pos
  have hq_lt_one : q < 1 :=
    (div_lt_one hTop_pos).mpr (sub_pos.mp (pfThreshold_div_controlParam_sub_pos hf hk hxStar))
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  let zFix : ℝ := δ₀ / (1 - q)
  have hzFix_lt : zFix < B / ν := by
    rw [div_lt_iff₀ h1mq_pos]
    have hq_mul : (1 - q) * (B / ν) = B / ν - (f^[k]) B := by dsimp [q]; field_simp [hTop_pos.ne']
    linarith [hδ₀.lt_threshold_sub]
  have htend : Tendsto (fun m : ℕ ↦ zFix + q ^ m * (x₀ - zFix)) atTop (𝓝 zFix) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).mul_const (x₀ - zFix))
  obtain ⟨N₀, hN₀⟩ := (htend.eventually (gt_mem_nhds hzFix_lt)).exists
  refine ⟨N₀, fun {χ ω} hc m hm ↦ ?_⟩
  have hdisj : ∀ n : ℕ, addPFOrbit f k ν ℓ χ x₀ ω (n * k) ∈ Set.Icc 0 (B / ν) ∨
      addPFOrbit f k ν ℓ χ x₀ ω (n * k) ≤ zFix + q ^ n * (x₀ - zFix) := by
    intro n
    induction n with
    | zero => right; simp
    | succ n ih =>
      have hn_mem := addPFOrbit_mul_mem_Icc_init_div hf hk hxStar hδ₀ hx₀ hprop hc n
      have hhi := (hprop.1 _ hn_mem _ (hc (n * k + 1))).2
      rw [addPFOrbit_mul_succ hk n]
      rcases ih with hin | hle
      · left
        refine ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω ((n + 1) * k) |> fun h ↦ by
          rwa [addPFOrbit_mul_succ hk n] at h, hhi.trans ?_⟩
        rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (n * k))
            (addUpperSkeleton f b k xStar δ₀) with hle2 | hgt2
        · have hm2 := g_monotoneOn_Icc hf hk hxStar hin
            ⟨(addLowerSkeleton_pos hf hk hxStar hδ₀).le.trans
                (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₀).le,
              (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hle2
          dsimp only at hm2
          have heq2 := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀
          linarith [addUpperSkeleton_lt_div hf hk hxStar hδ₀]
        · have hg2 := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt2, hin.2⟩
          have hr : 0 < δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω (n * k) /
              addUpperSkeleton f b k xStar δ₀ - 1) :=
            mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div (hxStar.1.trans
              (self_lt_addUpperSkeleton hf hk hxStar hδ₀))).mpr hgt2))
          linarith [hin.2]
      · rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (n * k)) (B / ν) with hle_top | hgt_top
        · left
          refine ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω ((n + 1) * k) |> fun h ↦ by
            rwa [addPFOrbit_mul_succ hk n] at h, hhi.trans ?_⟩
          rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (n * k))
              (addUpperSkeleton f b k xStar δ₀) with hle2 | hgt2
          · have hm2 := g_monotoneOn_Icc hf hk hxStar ⟨hn_mem.1, hle_top⟩
              ⟨(addLowerSkeleton_pos hf hk hxStar hδ₀).le.trans
                  (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₀).le,
                (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hle2
            dsimp only at hm2
            have heq2 := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀
            linarith [addUpperSkeleton_lt_div hf hk hxStar hδ₀]
          · have hg2 := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt2, hle_top⟩
            have hr : 0 < δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω (n * k) /
                addUpperSkeleton f b k xStar δ₀ - 1) :=
              mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div (hxStar.1.trans
                (self_lt_addUpperSkeleton hf hk hxStar hδ₀))).mpr hgt2))
            linarith
        · right
          have hgt_B : B < ν * addPFOrbit f k ν ℓ χ x₀ ω (n * k) := (div_lt_iff₀' hν_pos).mp hgt_top
          have hdiv_lt := hfk.div_lt_div_of_gt hgt_B
          have hg_lt : (f^[k]) (ν * addPFOrbit f k ν ℓ χ x₀ ω (n * k)) <
              q * addPFOrbit f k ν ℓ χ x₀ ω (n * k) := by
            rw [div_lt_iff₀ (mul_pos hν_pos (hTop_pos.trans hgt_top))] at hdiv_lt
            have hq_eq : (f^[k]) B / B * (ν * addPFOrbit f k ν ℓ χ x₀ ω (n * k)) =
                q * addPFOrbit f k ν ℓ χ x₀ ω (n * k) := by
              dsimp [q]; field_simp [hB_pos.ne', hν_pos.ne']
            linarith
          have hfix_id : zFix + q * (addPFOrbit f k ν ℓ χ x₀ ω (n * k) - zFix) =
              q * addPFOrbit f k ν ℓ χ x₀ ω (n * k) + δ₀ := by
            dsimp [zFix]; field_simp [h1mq_pos.ne']; ring
          calc
            (f^[k - 1]) (max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω (n * k)) +
                ℓ * χ (n * k + 1) ω) 0)
              ≤ (f^[k]) (ν * addPFOrbit f k ν ℓ χ x₀ ω (n * k)) + δ₀ := hhi
            _ ≤ zFix + q * (addPFOrbit f k ν ℓ χ x₀ ω (n * k) - zFix) := by linarith
            _ ≤ zFix + q * (zFix + q ^ n * (x₀ - zFix) - zFix) := by nlinarith [hq_pos]
            _ = zFix + q ^ (n + 1) * (x₀ - zFix) := by ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact (hdisj N₀).elim id fun hle ↦
      ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω (N₀ * k), hle.trans hN₀.le⟩
  | succ d ih =>
    have ih' := ih (Nat.le_add_right N₀ d)
    rw [← Nat.add_assoc]
    refine ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω ((N₀ + d + 1) * k), ?_⟩
    have hn_mem := addPFOrbit_mul_mem_Icc_init_div hf hk hxStar hδ₀ hx₀ hprop hc (N₀ + d)
    have hhi := (hprop.1 _ hn_mem _ (hc ((N₀ + d) * k + 1))).2
    rw [addPFOrbit_mul_succ hk (N₀ + d)]
    rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω ((N₀ + d) * k))
        (addUpperSkeleton f b k xStar δ₀) with hle2 | hgt2
    · have hm2 := g_monotoneOn_Icc hf hk hxStar ih'
        ⟨(addLowerSkeleton_pos hf hk hxStar hδ₀).le.trans
            (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₀).le,
          (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hle2
      dsimp only at hm2
      have heq2 := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀
      linarith [addUpperSkeleton_lt_div hf hk hxStar hδ₀]
    · have hg2 := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt2, ih'.2⟩
      have hr : 0 < δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω ((N₀ + d) * k) /
          addUpperSkeleton f b k xStar δ₀ - 1) :=
        mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div (hxStar.1.trans
          (self_lt_addUpperSkeleton hf hk hxStar hδ₀))).mpr hgt2))
      linarith [ih'.2]

private lemma block_entry_addPFOrbit_mul {Ω : Type*} (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀) :
    ∃ R : ℕ, ∀ {χ : ℕ → Ω → ℝ} {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ {m : ℕ},
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
          Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar) →
        (∀ i : Fin R, χ ((m + i.1) * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1) →
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω ((m + R) * k) ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₀
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  have hx1_lt_B : ν * y₁ < B :=
    (addLowerBound_lt_controlParam_mul hf hk hxStar hδ₀).trans
      ((lt_div_iff₀' hν_pos).mp (xStar_lt_pfThreshold_div_controlParam hf hk hxStar))
  have hfx1_lt_pred : f (ν * y₁) < pfThreshold f b (k - 1) := by
    have hlt := hf.strictMonoOn_Icc
      ⟨(addLowerBound_pos hf hk hxStar hδ₀).le, hx1_lt_B.le.trans (hf.pfThreshold_le_self hk)⟩
      ⟨(hf.pfThreshold_pos k).le, hf.pfThreshold_le_self hk⟩ hx1_lt_B
    have hstep : f B = pfThreshold f b (k - 1) := by
      have h := hf.map_pfThreshold_succ (k - 1)
      simpa [B, show (k - 1) + 1 = k by omega] using h
    rwa [hstep] at hlt
  let δ_step := min (ℓ / 2) ((pfThreshold f b (k - 1) - f (ν * y₁)) / 2)
  have hδ_step_pos : 0 < δ_step := lt_min (half_pos hℓ_pos) (half_pos (sub_pos.mpr hfx1_lt_pred))
  have hcont_gap : ContinuousOn
      (fun z : ℝ ↦ (f^[k - 1]) (f (ν * z) + δ_step) - (f^[k - 1]) (f (ν * z))) (Set.Icc 0 y₁) := by
    have h1 : ContinuousOn (fun z : ℝ ↦ f (ν * z)) (Set.Icc 0 y₁) :=
      (hf.continuousOn_nonneg.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz ↦ mul_nonneg hν_pos.le hz.1)
    exact ((continuousOn_iterate_nonneg_add hf (k - 1)).comp (h1.add continuousOn_const)
        fun z hz ↦ add_nonneg (hf.nonneg (mul_nonneg hν_pos.le hz.1)) hδ_step_pos.le).sub
      ((continuousOn_iterate_nonneg_add hf (k - 1)).comp h1
        fun z hz ↦ hf.nonneg (mul_nonneg hν_pos.le hz.1))
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hy₁_pos.le) hcont_gap
  have hη_up_pos : 0 < (f^[k - 1]) (f (ν * z_min) + δ_step) - (f^[k - 1]) (f (ν * z_min)) := by
    have hfz_le : f (ν * z_min) ≤ f (ν * y₁) :=
      hf.strictMonoOn_Icc.monotoneOn
        ⟨mul_nonneg hν_pos.le hz_min_mem.1, (mul_le_mul_of_nonneg_left hz_min_mem.2 hν_pos.le).trans
          (hx1_lt_B.le.trans (hf.pfThreshold_le_self hk))⟩
        ⟨(addLowerBound_pos hf hk hxStar hδ₀).le, hx1_lt_B.le.trans (hf.pfThreshold_le_self hk)⟩
        (mul_le_mul_of_nonneg_left hz_min_mem.2 hν_pos.le)
    have htop : f (ν * z_min) + δ_step ≤ pfThreshold f b (k - 1) := by
      have : δ_step ≤ (pfThreshold f b (k - 1) - f (ν * y₁)) / 2 := min_le_right _ _
      linarith
    exact sub_pos.mpr (strictMonoOn_iterate_Icc_pred_add hf hk le_rfl
      ⟨hf.nonneg (mul_nonneg hν_pos.le hz_min_mem.1),
        (le_add_of_nonneg_right hδ_step_pos.le).trans htop⟩
      ⟨add_nonneg (hf.nonneg (mul_nonneg hν_pos.le hz_min_mem.1)) hδ_step_pos.le, htop⟩
      (lt_add_of_pos_right _ hδ_step_pos))
  let η_up := (f^[k - 1]) (f (ν * z_min) + δ_step) - (f^[k - 1]) (f (ν * z_min))
  let R₁ : ℕ := Nat.floor (y₁ / η_up) + 1
  let Δ : ℝ := δ₀ * ε₁ / y₂
  have hΔ_pos : 0 < Δ := div_pos (mul_pos hδ₀.pos hε₁_pos) hy₂_pos
  let R₂ : ℕ := Nat.floor ((B / ν) / Δ) + 1
  refine ⟨R₁ + R₂, fun {χ ω} hc {m} hm hblock ↦ ?_⟩
  have hIcc_stay : ∀ d : ℕ, addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k) ∈ Set.Icc 0 (B / ν) := by
    intro d
    induction d with
    | zero => simpa using hm
    | succ d ihd =>
      refine ⟨hf.addPFOrbit_nonneg k ν ℓ χ hx₀.le ω ((m + (d + 1)) * k), ?_⟩
      have hn_mem := addPFOrbit_mul_mem_Icc_init_div hf hk hxStar hδ₀ hx₀ hprop hc (m + d)
      have hhi := (hprop.1 _ hn_mem _ (hc ((m + d) * k + 1))).2
      rw [show m + (d + 1) = (m + d) + 1 by omega, addPFOrbit_mul_succ hk (m + d)]
      rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k)) y₂ with hle2 | hgt2
      · have hm2 := g_monotoneOn_Icc hf hk hxStar ihd
          ⟨hy₂_pos.le, (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hle2
        dsimp only at hm2
        have heq2 := iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀
        have hy₂_eq : y₂ = addUpperSkeleton f b k xStar δ₀ := rfl
        linarith [addUpperSkeleton_lt_div hf hk hxStar hδ₀]
      · have hg2 := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt2, ihd.2⟩
        have hr : 0 < δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k) / y₂ - 1) :=
          mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div hy₂_pos).mpr hgt2))
        have hy₂_eq : y₂ = addUpperSkeleton f b k xStar δ₀ := rfl
        linarith [ihd.2]
  have hlow_step : ∀ {z c : ℝ}, z ∈ Set.Ico 0 y₁ → c ∈ Set.Icc (1 / 2 : ℝ) 1 →
      z + η_up ≤ (f^[k - 1]) (max (f (ν * z) + ℓ * c) 0) := by
    intro z c hz hc_mem
    have hfz_nn : 0 ≤ f (ν * z) := hf.nonneg (mul_nonneg hν_pos.le hz.1)
    have hlc_ge : δ_step ≤ ℓ * c :=
      (min_le_left _ _).trans (by nlinarith [hc_mem.1])
    have hmax_eq : max (f (ν * z) + ℓ * c) 0 = f (ν * z) + ℓ * c :=
      max_eq_left (by linarith [hδ_step_pos])
    have hg_ge_z : z ≤ (f^[k]) (ν * z) := by
      rcases hz.1.eq_or_lt with rfl | hz_pos
      · have h0 : (f^[k]) 0 = 0 := by
          clear * - hf; induction k with | zero => rfl | succ i ih =>
            rw [Function.iterate_succ_apply', ih, hf.map_zero]
        simp [h0]
      · have hy₁_lt : y₁ < B / ν :=
          (addLowerSkeleton_lt_self hf hk hxStar hδ₀).trans
            (xStar_lt_pfThreshold_div_controlParam hf hk hxStar)
        have hanti := (hf.iterate hk).strictAntiOn_div_Ioc
          ⟨mul_pos hν_pos hz_pos, (le_div_iff₀' hν_pos).mp (hz.2.le.trans hy₁_lt.le)⟩
          ⟨mul_pos hν_pos hy₁_pos, (le_div_iff₀' hν_pos).mp hy₁_lt.le⟩
          (mul_lt_mul_of_pos_left hz.2 hν_pos)
        dsimp only at hanti
        have heq_y₁ : (f^[k]) (ν * y₁) = y₁ + δ₀ :=
          sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₀)
        rw [heq_y₁, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap,
          div_lt_div_iff₀ hν_pos hν_pos] at hanti
        have h1 : 1 < (y₁ + δ₀) / y₁ := (one_lt_div hy₁_pos).mpr (by linarith [hδ₀.pos])
        have h2 : 1 < (f^[k]) (ν * z) / z :=
          h1.trans (by linarith [lt_of_mul_lt_mul_right hanti hν_pos.le])
        exact ((one_lt_div hz_pos).mp h2).le
    have hfk_split : (f^[k]) (ν * z) = (f^[k - 1]) (f (ν * z)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
    have hgap := hz_min ⟨hz.1, hz.2.le⟩
    rw [Set.mem_ofPred_eq] at hgap
    rw [hmax_eq]
    rcases hk.eq_or_lt with rfl | hk2
    · simp only [Nat.sub_self, Function.iterate_zero_apply] at hgap ⊢
      simp only [Function.iterate_one] at hg_ge_z
      have hη_eq : η_up = δ_step := by simp [η_up]
      linarith
    · have hfz_le : f (ν * z) ≤ f (ν * y₁) :=
        hf.strictMonoOn_Icc.monotoneOn
          ⟨mul_nonneg hν_pos.le hz.1, (mul_le_mul_of_nonneg_left hz.2.le hν_pos.le).trans
            (hx1_lt_B.le.trans (hf.pfThreshold_le_self hk))⟩
          ⟨(addLowerBound_pos hf hk hxStar hδ₀).le, hx1_lt_B.le.trans (hf.pfThreshold_le_self hk)⟩
          (mul_le_mul_of_nonneg_left hz.2.le hν_pos.le)
      have hx2_pos : 0 < addUpperBound f b k xStar δ₀ :=
        (addLowerBound_pos hf hk hxStar hδ₀).trans
          ((addLowerBound_lt_controlParam_mul hf hk hxStar hδ₀).trans
            (controlParam_mul_lt_addUpperBound hf hk hxStar hδ₀))
      have hx1_lt_x2 : f (ν * y₁) ≤ f (addUpperBound f b k xStar δ₀) :=
        hf.strictMonoOn_Icc.monotoneOn
          ⟨(addLowerBound_pos hf hk hxStar hδ₀).le, hx1_lt_B.le.trans (hf.pfThreshold_le_self hk)⟩
          ⟨hx2_pos.le,
            (addUpperBound_lt_pfThreshold hf hk hxStar hδ₀).le.trans (hf.pfThreshold_le_self hk)⟩
          ((addLowerBound_lt_controlParam_mul hf hk hxStar hδ₀).trans
            (controlParam_mul_lt_addUpperBound hf hk hxStar hδ₀)).le
      have htop_c : f (ν * z) + ℓ * c ≤ pfThreshold f b (k - 1) := by
        have hℓc : ℓ * c ≤ ℓ := by nlinarith [hc_mem.2]
        linarith [hprop.2 hk2]
      have hmono := (strictMonoOn_iterate_Icc_pred_add hf hk le_rfl).monotoneOn
        ⟨add_nonneg hfz_nn hδ_step_pos.le,
          (by linarith : f (ν * z) + δ_step ≤ f (ν * z) + ℓ * c).trans htop_c⟩
        ⟨add_nonneg hfz_nn (by linarith [hδ_step_pos]), htop_c⟩
        (by linarith)
      linarith
  have hlow_disj : ∀ d ≤ R₁, addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k) ∈ Set.Icc y₁ (B / ν) ∨
      (d : ℝ) * η_up ≤ addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k) := by
    intro d hd
    induction d with
    | zero => right; simp only [Nat.add_zero, Nat.cast_zero, zero_mul]; exact (hIcc_stay 0).1
    | succ d ihd =>
      have hd_lt : d < R₁ := Nat.lt_of_succ_le hd
      have hidx : m + (d + 1) = (m + d) + 1 := by omega
      rcases ihd hd_lt.le with hin | hprog
      · left; rw [hidx]
        have hs := step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀
          (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl hprop
          (hc ((m + d) * k + 1)) ⟨hin.1, by linarith [hin.2]⟩
        rwa [add_sub_cancel] at hs
      · by_cases hy₁_le : y₁ ≤ addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k)
        · left; rw [hidx]
          have hs := step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀
            (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl hprop
            (hc ((m + d) * k + 1)) ⟨hy₁_le, by linarith [(hIcc_stay d).2]⟩
          rwa [add_sub_cancel] at hs
        · push Not at hy₁_le
          have hst := hlow_step ⟨(hIcc_stay d).1, hy₁_le⟩
            (hblock ⟨d, Nat.lt_add_right R₂ hd_lt⟩)
          rw [hidx, addPFOrbit_mul_succ hk (m + d)]
          by_cases hy₁_next : y₁ ≤ (f^[k - 1])
              (max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω ((m + d) * k)) + ℓ * χ ((m + d) * k + 1) ω) 0)
          · left
            have hst_all := hIcc_stay (d + 1)
            rw [hidx, addPFOrbit_mul_succ hk (m + d)] at hst_all
            exact ⟨hy₁_next, hst_all.2⟩
          · right; rw [Nat.cast_add, Nat.cast_one]; linarith
  have hm_R₁ : addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁) * k) ∈ Set.Icc y₁ (B / ν) := by
    refine (hlow_disj R₁ le_rfl).elim id fun hcontra ↦ ?_
    have hR₁_gt : y₁ / η_up < (R₁ : ℝ) :=
      (Nat.lt_floor_add_one (y₁ / η_up)).trans_eq (by dsimp [R₁]; rw [Nat.cast_add, Nat.cast_one])
    rw [div_lt_iff₀ hη_up_pos] at hR₁_gt
    exact ⟨hR₁_gt.le.trans hcontra, (hIcc_stay R₁).2⟩
  have hhigh_disj : ∀ d ≤ R₂,
      addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) ∈ Set.Icc y₁ (y₂ + ε₁) ∨
        (addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) ∈ Set.Icc y₁ (B / ν) ∧
          addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) + Δ * (d : ℝ) ≤ B / ν) := by
    intro d hd
    induction d with
    | zero =>
      by_cases hle_hi : addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁) * k) ≤ y₂ + ε₁
      · left; simpa using ⟨hm_R₁.1, hle_hi⟩
      · right; simpa using ⟨hm_R₁.1, hm_R₁.2⟩
    | succ d ihd =>
      have hd_lt : d < R₂ := Nat.lt_of_succ_le hd
      have hidx : m + R₁ + (d + 1) = (m + R₁ + d) + 1 := by omega
      rcases ihd hd_lt.le with hin | ⟨hin_top, hprog⟩
      · left; rw [hidx]
        exact step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hε₁_pos hε₁_le hprop
          (hc ((m + R₁ + d) * k + 1)) hin
      · by_cases hle_hi : addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) ≤ y₂ + ε₁
        · left; rw [hidx]
          exact step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hε₁_pos hε₁_le hprop
            (hc ((m + R₁ + d) * k + 1)) ⟨hin_top.1, hle_hi⟩
        · right; push Not at hle_hi
          have hgt_y₂ : y₂ < addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) :=
            (lt_add_of_pos_right y₂ hε₁_pos).trans hle_hi
          have hstay_top := step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀
            (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl hprop
            (hc ((m + R₁ + d) * k + 1)) ⟨hin_top.1, by linarith [hin_top.2]⟩
          rw [add_sub_cancel] at hstay_top
          have hn_mem := addPFOrbit_mul_mem_Icc_init_div hf hk hxStar hδ₀ hx₀ hprop hc (m + R₁ + d)
          have hhi := (hprop.1 _ hn_mem _ (hc ((m + R₁ + d) * k + 1))).2
          rw [hidx]; refine ⟨hstay_top, ?_⟩
          rw [addPFOrbit_mul_succ hk (m + R₁ + d)]
          have hgt := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt_y₂, hin_top.2⟩
          have hratio_ge : Δ ≤ δ₀ * (addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) / y₂ - 1) := by
            dsimp [Δ]; rw [div_le_iff₀ hy₂_pos]
            have hdiff_gt : ε₁ ≤ addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) - y₂ := by linarith
            have hmul_div : (addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) / y₂ - 1) * y₂ =
                addPFOrbit f k ν ℓ χ x₀ ω ((m + R₁ + d) * k) - y₂ := by
              rw [sub_mul, div_mul_cancel₀ _ hy₂_pos.ne', one_mul]
            nlinarith [hδ₀.pos]
          rw [Nat.cast_add, Nat.cast_one]; linarith
  have hm_R₂ := (hhigh_disj R₂ le_rfl).elim id fun ⟨hin_top, hcontra⟩ ↦ False.elim (by
    have hR₂_gt : (B / ν) / Δ < (R₂ : ℝ) :=
      (Nat.lt_floor_add_one ((B / ν) / Δ)).trans_eq (by dsimp [R₂]; rw [Nat.cast_add, Nat.cast_one])
    rw [div_lt_iff₀ hΔ_pos] at hR₂_gt
    linarith [hy₁_pos.le.trans hin_top.1])
  rwa [← Nat.add_assoc]

private lemma orbit_phase_mem_Ico_of_mul_mem_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_nonneg : 0 ≤ ℓ)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε) :
    ∃ ε₁ > 0, ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀ ∧
      ∀ {Ω : Type*} {χ : ℕ → Ω → ℝ} {ω : Ω} {m : ℕ},
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k) ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) →
        χ (m * k + 1) ω ∈ Set.Icc (-1 : ℝ) 1 →
        ∀ j : ℕ, 1 ≤ j → j ≤ k →
          addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
            Set.Ico
              ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
              ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₀
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  have hy₂_lt : y₂ < B / ν := addUpperSkeleton_lt_div hf hk hxStar hδ₀
  have hnhds_top : ∀ᶠ y in 𝓝 y₂, 2 ≤ k → f (ν * y) + ℓ < pfThreshold f b (k - 1) := by
    by_cases hk2 : 2 ≤ k
    · have hcont : ContinuousAt (fun y : ℝ ↦ f (ν * y) + ℓ) y₂ :=
        ((hf.continuousOn_nonneg.continuousAt (Ici_mem_nhds (mul_pos hν_pos hy₂_pos))).comp
          (continuousAt_const.mul continuousAt_id)).add continuousAt_const
      exact Filter.eventually_of_mem (hcont.preimage_mem_nhds (Iio_mem_nhds (hprop.2 hk2)))
        fun _ hy _ ↦ hy
    · exact Eventually.of_forall fun _ h ↦ absurd h hk2
  have hx2_pos : 0 < addUpperBound f b k xStar δ₀ :=
    (addLowerBound_pos hf hk hxStar hδ₀).trans
      ((addLowerBound_lt_controlParam_mul hf hk hxStar hδ₀).trans
        (controlParam_mul_lt_addUpperBound hf hk hxStar hδ₀))
  have hcont_in : ContinuousAt (fun y : ℝ ↦ f (ν * y) + ℓ) y₂ :=
    ((hf.continuousOn_nonneg.continuousAt (Ici_mem_nhds (mul_pos hν_pos hy₂_pos))).comp
      (continuousAt_const.mul continuousAt_id)).add continuousAt_const
  have hupper_eq : addUpperBound f b k xStar δ₀ = ν * y₂ := rfl
  have hnhds_ph : (⋂ j ∈ Finset.Icc 1 k,
      (fun y : ℝ ↦ (f^[j - 1]) (f (ν * y) + ℓ)) ⁻¹'
        Set.Iio ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε)) ∈ 𝓝 y₂ := by
    rw [biInter_finset_mem]
    intro j _
    have hcont_j : ContinuousAt (fun y : ℝ ↦ (f^[j - 1]) (f (ν * y) + ℓ)) y₂ := by
      rw [hupper_eq] at hx2_pos
      exact ContinuousAt.comp (g := f^[j - 1]) (f := fun y : ℝ ↦ f (ν * y) + ℓ)
        ((continuousOn_iterate_nonneg_add hf (j - 1)).continuousAt
          (Ici_mem_nhds (add_pos_of_pos_of_nonneg
            (hf.pos_of_mem_Ioc ⟨hx2_pos,
              ((lt_div_iff₀' hν_pos).mp hy₂_lt).le.trans (hf.pfThreshold_le_self hk)⟩)
            hℓ_nonneg)))
        hcont_in
    exact hcont_j.preimage_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_top hnhds_ph)
  let ε₁ := min (r / 2) ((B / ν - y₂) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hy₂_lt))
  have hε₁_le : ε₁ ≤ B / ν - y₂ := (min_le_right _ _).trans (half_le_self (sub_pos.mpr hy₂_lt).le)
  refine ⟨ε₁, hε₁_pos, hε₁_le, fun {Ω χ ω m} hz hc j hj₁ hj₂ ↦ ?_⟩
  rw [addPFOrbit_mul_add hj₁ hj₂ m]
  have hz_top : addPFOrbit f k ν ℓ χ x₀ ω (m * k) ≤ B / ν := hz.2.trans (by linarith)
  have hmul_le_b : ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k) ≤ b :=
    ((le_div_iff₀' hν_pos).mp hz_top).trans (hf.pfThreshold_le_self hk)
  have hmono_lo : f (addLowerBound f b k xStar δ₀) ≤
      f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) :=
    hf.strictMonoOn_Icc.monotoneOn
      ⟨mul_nonneg hν_pos.le hy₁_pos.le, (mul_le_mul_of_nonneg_left hz.1 hν_pos.le).trans hmul_le_b⟩
      ⟨mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1), hmul_le_b⟩
      (mul_le_mul_of_nonneg_left hz.1 hν_pos.le)
  have hlc_lo : -ℓ ≤ ℓ * χ (m * k + 1) ω := by nlinarith [hc.1]
  have hlc_hi : ℓ * χ (m * k + 1) ω ≤ ℓ := by nlinarith [hc.2]
  have harg_lo : max (f (addLowerBound f b k xStar δ₀) - ℓ) 0 ≤
      max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ * χ (m * k + 1) ω) 0 :=
    max_le_max_right 0 (by linarith)
  have harg_hi : max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ * χ (m * k + 1) ω) 0 ≤
      f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ :=
    max_le (by linarith)
      (add_nonneg (hf.nonneg (mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1))) hℓ_nonneg)
  rcases hk.eq_or_lt with rfl | hk2
  · have hj_eq : j = 1 := by omega
    subst hj_eq
    simp only [Nat.sub_self, Function.iterate_zero_apply]
    refine ⟨harg_lo, ?_⟩
    rcases le_or_gt (addPFOrbit f 1 ν ℓ χ x₀ ω (m * 1)) y₂ with hle | hgt
    · have hmono_hi :
          f (ν * addPFOrbit f 1 ν ℓ χ x₀ ω (m * 1)) ≤ f (addUpperBound f b 1 xStar δ₀) :=
        hf.strictMonoOn_Icc.monotoneOn ⟨mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1), hmul_le_b⟩
          ⟨mul_nonneg hν_pos.le hy₂_pos.le,
            ((lt_div_iff₀' hν_pos).mp hy₂_lt).le.trans (hf.pfThreshold_le_self le_rfl)⟩
          (mul_le_mul_of_nonneg_left hle hν_pos.le)
      linarith
    · have hball : addPFOrbit f 1 ν ℓ χ x₀ ω (m * 1) ∈ Metric.ball y₂ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hz.2, min_le_left (r / 2) ((B / ν - y₂) / 2)]
      have hlt_eps := Set.mem_iInter₂.mp (hr hball).2 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      simp only [Nat.sub_self, Function.iterate_zero_apply,
        Set.mem_preimage, Set.mem_Iio] at hlt_eps
      linarith
  · have htop_y : f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ ≤ pfThreshold f b (k - 1) := by
      rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (m * k)) y₂ with hle | hgt
      · have hmono_hi :
            f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) ≤ f (addUpperBound f b k xStar δ₀) :=
          hf.strictMonoOn_Icc.monotoneOn ⟨mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1), hmul_le_b⟩
            ⟨mul_nonneg hν_pos.le hy₂_pos.le,
              ((lt_div_iff₀' hν_pos).mp hy₂_lt).le.trans (hf.pfThreshold_le_self hk)⟩
            (mul_le_mul_of_nonneg_left hle hν_pos.le)
        linarith [hprop.2 hk2]
      · have hball : addPFOrbit f k ν ℓ χ x₀ ω (m * k) ∈ Metric.ball y₂ r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          linarith [hz.2, min_le_left (r / 2) ((B / ν - y₂) / 2)]
        exact ((hr hball).1 hk2).le
    have hfj_mono := (strictMonoOn_iterate_Icc_pred_add hf hk (by omega : j - 1 ≤ k - 1)).monotoneOn
    refine ⟨hfj_mono ⟨le_max_right _ _, harg_lo.trans (harg_hi.trans htop_y)⟩
      ⟨le_max_right _ _, harg_hi.trans htop_y⟩ harg_lo, ?_⟩
    have hle_j := hfj_mono ⟨le_max_right _ _, harg_hi.trans htop_y⟩
      ⟨add_nonneg (hf.nonneg (mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1))) hℓ_nonneg, htop_y⟩
      harg_hi
    rcases le_or_gt (addPFOrbit f k ν ℓ χ x₀ ω (m * k)) y₂ with hle | hgt
    · have hmono_hi :
          f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) ≤ f (addUpperBound f b k xStar δ₀) :=
        hf.strictMonoOn_Icc.monotoneOn ⟨mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1), hmul_le_b⟩
          ⟨mul_nonneg hν_pos.le hy₂_pos.le,
            ((lt_div_iff₀' hν_pos).mp hy₂_lt).le.trans (hf.pfThreshold_le_self hk)⟩
          (mul_le_mul_of_nonneg_left hle hν_pos.le)
      rw [hupper_eq] at hmono_hi
      have hle_x2 := hfj_mono
        ⟨add_nonneg (hf.nonneg (mul_nonneg hν_pos.le (hy₁_pos.le.trans hz.1))) hℓ_nonneg, htop_y⟩
        ⟨add_nonneg (hf.nonneg (mul_nonneg hν_pos.le hy₂_pos.le)) hℓ_nonneg, (hprop.2 hk2).le⟩
        (by linarith)
      rw [← hupper_eq] at hle_x2
      linarith
    · have hball : addPFOrbit f k ν ℓ χ x₀ ω (m * k) ∈ Metric.ball y₂ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hz.2, min_le_left (r / 2) ((B / ν - y₂) / 2)]
      have hlt_eps := Set.mem_iInter₂.mp (hr hball).2 j (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)
      simp only [Set.mem_preimage, Set.mem_Iio] at hlt_eps
      linarith

/-- Almost-sure eventual entry of `addPFOrbit` into the impulse-shifted cycle envelope
$[f^{j-1}(\max(f(\hat{x}_1) - \ell, 0)),\; f^{j-1}(f(\hat{x}_2) + \ell) + \varepsilon)$
for arbitrary period $1 \le k$ and phase $1 \le j \le k$ (`\label{th:additive}`(i), repaired). -/
theorem ae_exists_addPFOrbit_blurred_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ico
          ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
          ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hphase⟩ :=
    orbit_phase_mem_Ico_of_mul_mem_Icc hf hk hxStar hδ₀ hℓ_pos.le hprop hε
  obtain ⟨N₀, hN₀⟩ := exists_addPFOrbit_mul_mem_Icc_zero_div (Ω := Ω) hf hk hxStar hδ₀ hx₀ hprop
  obtain ⟨R, hR⟩ :=
    block_entry_addPFOrbit_mul (Ω := Ω) hf hk hxStar hδ₀ hℓ_pos hx₀ hprop hε₁_pos hε₁_le
  filter_upwards [h_bdd,
    ae_forall_exists_ge_strideBlock_mem h_indep h_meas h_id N₀ R hk measurableSet_Icc h_tail]
    with ω hω hinf
  obtain ⟨q, _, hblock⟩ := hinf 0
  have hentry := hR hω (hN₀ hω (N₀ + q * R) (Nat.le_add_right N₀ _))
    (fun i ↦ by simpa [Nat.add_assoc] using hblock i)
  refine ⟨N₀ + q * R + R, fun m hm j hj₁ hj₂ ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hstay : ∀ s : ℕ, addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω
      ((N₀ + q * R + R + s) * k) ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
    intro s
    induction s with
    | zero => simpa using hentry
    | succ s ih =>
      rw [show N₀ + q * R + R + (s + 1) = (N₀ + q * R + R + s) + 1 by omega]
      exact step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hε₁_pos hε₁_le hprop
        (hω _) ih
  exact hphase (hstay d) (hω _) j hj₁ hj₂

/-- High-probability nonrandom finite-time entry of `addPFOrbit` into the impulse-shifted cycle
envelope for arbitrary period $1 \le k$ and phase $1 \le j \le k$ (`\label{th:additive}`(ii),
repaired). -/
theorem exists_prob_gt_addPFOrbit_blurred_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ ε γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ)
    (hx₀ : 0 < x₀) (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ) (hε : 0 < ε) (hγ : γ < 1)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ico
            ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
            ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + ε)} := by
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hphase⟩ :=
    orbit_phase_mem_Ico_of_mul_mem_Icc hf hk hxStar hδ₀ hℓ_pos.le hprop hε
  obtain ⟨N₀, hN₀⟩ := exists_addPFOrbit_mul_mem_Icc_zero_div (Ω := Ω) hf hk hxStar hδ₀ hx₀ hprop
  obtain ⟨R, hR⟩ :=
    block_entry_addPFOrbit_mul (Ω := Ω) hf hk hxStar hδ₀ hℓ_pos hx₀ hprop hε₁_pos hε₁_le
  obtain ⟨Q, hQ, _⟩ :=
    exists_prob_gt_strideBlock_mem h_indep h_meas h_id N₀ R hk measurableSet_Icc h_tail hγ
  refine ⟨N₀ + Q * R, hQ.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [h_bdd] with ω hω ⟨q, hq, hblock⟩ m hm j hj₁ hj₂
  have hentry := hR hω (hN₀ hω (N₀ + q * R) (Nat.le_add_right N₀ _))
    (fun i ↦ by simpa [Nat.add_assoc] using hblock i)
  have hle_m : N₀ + q * R + R ≤ m := by
    have hq1 : (q + 1) * R ≤ Q * R := Nat.mul_le_mul_right R hq
    calc
      N₀ + q * R + R = N₀ + (q + 1) * R := by ring
      _ ≤ N₀ + Q * R := Nat.add_le_add_left hq1 N₀
      _ ≤ m := hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle_m
  have hstay : ∀ s : ℕ, addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω
      ((N₀ + q * R + R + s) * k) ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
    intro s
    induction s with
    | zero => simpa using hentry
    | succ s ih =>
      rw [show N₀ + q * R + R + (s + 1) = (N₀ + q * R + R + s) + 1 by omega]
      exact step_addPFOrbit_mul_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hε₁_pos hε₁_le hprop
        (hω _) ih
  exact hphase (hstay d) (hω _) j hj₁ hj₂

/-- Almost-sure eventual boundedness and `liminf`/`limsup` bounds along cycle phases for
`addPFOrbit` for arbitrary period $1 \le k$ and phase $1 \le j \le k$
(`\label{th:additive}`(iii), repaired). -/
theorem ae_liminf_limsup_addPFOrbit_blurred_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ x₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hx₀ : 0 < x₀)
    (hprop : IsAddNoisePropagation f b k xStar δ₀ x₀ ℓ)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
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
        (f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ico
          ((f^[j - 1]) (max (f (addLowerBound f b k xStar δ₀) - ℓ) 0))
          ((f^[j - 1]) (f (addUpperBound f b k xStar δ₀) + ℓ) + 1 / ((n : ℝ) + 1)) :=
    ae_all_iff.mpr fun n ↦ ae_exists_addPFOrbit_blurred_cycle hf hk hxStar hδ₀ hℓ_pos hx₀
      hprop (by positivity) h_indep h_meas h_id h_bdd h_tail
  filter_upwards [hall] with ω hω j hj₁ hj₂
  obtain ⟨M₀, hM₀⟩ := hω 0
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) :=
    isBoundedUnder_of_eventually_ge
      (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm j hj₁ hj₂).1⟩)
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ addPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) :=
    isBoundedUnder_of_eventually_le
      (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm j hj₁ hj₂).2.le⟩)
  refine ⟨hbdd_ge, hbdd_le, ?_, ?_⟩
  · exact le_liminf_of_le hbdd_le.isCobounded_ge
      (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm j hj₁ hj₂).1⟩)
  · by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    obtain ⟨Mn, hMn⟩ := hω n
    have hle := limsup_le_of_le hbdd_ge.isCobounded_le
      (eventually_atTop.mpr ⟨Mn, fun m hm ↦ (hMn m hm j hj₁ hj₂).2.le⟩)
    linarith

end OrbitStabilization

end Papers.arxiv_2012_11071
