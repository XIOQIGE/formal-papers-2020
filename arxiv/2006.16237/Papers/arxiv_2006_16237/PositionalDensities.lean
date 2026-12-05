module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_16237.Defs
public import Papers.arxiv_2006_16237.Auxiliary
public import Papers.arxiv_2006_16237.Quota
public import Papers.arxiv_2006_16237.MainPartition
public import Papers.arxiv_2006_16237.ErrorDensities

/-!
# Positional Error Densities, Type-II Mean Square Extrema, and Set-Difference Densities

Supplementary formalization accompanying `arXiv:2006.16237v4` (`Papers.arxiv_2006_16237`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), establishing positional
error densities for $b(n) - \widetilde{b}(n)$ and $c(n) - \widetilde{c}(n)$, Type-II mean square
errors $d_\alpha, d_\beta, d_\gamma, \omega$, their extremal bounds and boundary witnesses, and
an exact if-and-only-if characterization of the set-difference density for
$W_\gamma \setminus \widetilde{W_\gamma}$ under $\mathbb{Q}$-linear independence of
$1, \alpha, \beta$.

## Main declarations

- `Papers.arxiv_2006_16237.tendsto_websterSeq_div_natCast`,
  `Papers.arxiv_2006_16237.tendsto_alg1CSeq_div_natCast`: asymptotic index-ratio limits
  $b(N) / N \to 1 / \beta$ and $\widetilde{c}(N) / N \to 1 / \gamma$.
- `Papers.arxiv_2006_16237.errorDensity_errorDiffB`,
  `Papers.arxiv_2006_16237.errorDensity_errorDiffC`,
  `Papers.arxiv_2006_16237.errorDensity_def2`: asymptotic value densities of
  $b(n) - \widetilde{b}(n)$ and $c(n) - \widetilde{c}(n)$ on $\{1, -1, 0\}$.
- `Papers.arxiv_2006_16237.posMSE`, `Papers.arxiv_2006_16237.densityTypeIIA`,
  `Papers.arxiv_2006_16237.densityTypeIIB`, `Papers.arxiv_2006_16237.densityTypeIIC`,
  `Papers.arxiv_2006_16237.omegaTypeII`: Type-II positional mean square deviations and total
  deviation $\omega = \alpha d_\alpha + \beta d_\beta + \gamma d_\gamma$, together with
  `densityTypeIIA_eq_zero`, `densityTypeIIB_eq`, `densityTypeIIC_eq`, and
  `omegaTypeII_eq_one_fourth`.
- `Papers.arxiv_2006_16237.typeII_extrema`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIIB_lt`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIIB_gt`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIIC_lt`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIIC_gt`: sharp bounds
  $0 < d_\beta < 1/2$, $1/4 < d_\gamma < 1/2$, invariance $\omega = 1/4$, and boundary witnesses.
- `Papers.arxiv_2006_16237.sum_posMSE_B_countingFun_eq_card_sdiff`,
  `Papers.arxiv_2006_16237.tendsto_websterSetB_sdiff_alg1BSet`,
  `Papers.arxiv_2006_16237.tendsto_websterSetC_sdiff_alg1CSet_of_half_le`,
  `Papers.arxiv_2006_16237.tendsto_websterSetC_sdiff_alg1CSet_of_gamma_lt_half`,
  `Papers.arxiv_2006_16237.not_tendsto_websterSetC_sdiff_alg1CSet_of_lt_half`,
  `Papers.arxiv_2006_16237.tendsto_websterSetC_sdiff_alg1CSet_iff`,
  `Papers.arxiv_2006_16237.abcCondition_erratum2_witness`,
  `Papers.arxiv_2006_16237.not_forall_tendsto_websterSetC_sdiff_alg1CSet_eq`: set-difference
  densities for $W_\beta \setminus \widetilde{W_\beta}$ and
  $W_\gamma \setminus \widetilde{W_\gamma}$, showing that the asymptotic limit of
  $\frac{1}{N} \#\{m \le N : m \in W_\gamma \land m \notin \widetilde{W_\gamma}\}$ equals
  $\gamma d_\gamma$ iff $1/2 \le 2\alpha + \beta$ and $1/2 \le \alpha + 3\beta/2$ (and in
  particular whenever $\gamma < 1/2$), illustrated by the boundary witness
  $(\alpha, \beta, \gamma) = (\sqrt{2}/14, \sqrt{3}/14, 1 - \sqrt{2}/14 - \sqrt{3}/14)$.

## Mathematical summary

- Positional error densities: `hasValueDensity_errorDiffB_one`,
  `hasValueDensity_errorDiffB_neg_one`, `hasValueDensity_errorDiffB_zero`,
  `errorDensity_errorDiffB`, `hasValueDensity_errorDiffC_one`,
  `hasValueDensity_errorDiffC_neg_one`, `hasValueDensity_errorDiffC_zero`,
  `errorDensity_errorDiffC`, `errorDensity_def2`.
- Type-II mean square deviations: `posMSE`, `densityTypeIIA`, `densityTypeIIB`,
  `densityTypeIIC`, `omegaTypeII`, `tendsto_posMSE_A`, `densityTypeIIA_eq_zero`,
  `tendsto_posMSE_B`, `densityTypeIIB_eq`, `tendsto_posMSE_C`, `densityTypeIIC_eq`,
  `tendsto_omegaTypeII_sq`, `tendsto_omegaTypeII_abs`.
- Extremal bounds and witnesses: `densityTypeIIB_pos`, `densityTypeIIB_lt_half`,
  `quarter_lt_densityTypeIIC`, `densityTypeIIC_lt_half`, `omegaTypeII_eq_one_fourth`,
  `typeII_extrema`, `exists_abcCondition_densityTypeIIB_lt`,
  `exists_abcCondition_densityTypeIIB_gt`, `exists_abcCondition_densityTypeIIC_lt`,
  `exists_abcCondition_densityTypeIIC_gt`.
- Set-difference densities and regime condition for $W_\gamma \setminus \widetilde{W_\gamma}$:
  `sum_posMSE_B_countingFun_eq_card_sdiff`, `tendsto_websterSetB_sdiff_alg1BSet`,
  `tendsto_websterSetC_sdiff_alg1CSet_of_half_le`,
  `tendsto_websterSetC_sdiff_alg1CSet_of_gamma_lt_half`,
  `not_tendsto_websterSetC_sdiff_alg1CSet_of_lt_half`,
  `tendsto_websterSetC_sdiff_alg1CSet_iff`, `abcCondition_erratum2_witness`,
  `not_forall_tendsto_websterSetC_sdiff_alg1CSet_eq`.
-/

public section

namespace Papers.arxiv_2006_16237

open scoped BigOperators

/-! ### Index-ratio limits and strict-monotone pullback toolkit -/

private lemma tendsto_const_div_natCast_zero (C : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ C / (N : ℝ)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) Filter.atTop (nhds (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h0
  exact h0.congr fun N ↦ (div_eq_mul_inv C (N : ℝ)).symm

/-- Asymptotic index-ratio limit $b(N) / N \to 1 / \beta$ for $0 < \beta < 1$. -/
theorem tendsto_websterSeq_div_natCast {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.Tendsto (fun N : ℕ ↦ (websterSeq β N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / β)) := by
  have hlo : Filter.Tendsto (fun N : ℕ ↦ 1 / β - (1 / (2 * β)) / (N : ℝ))
      Filter.atTop (nhds (1 / β)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast_zero (1 / (2 * β)))
  have hhi : Filter.Tendsto (fun N : ℕ ↦ 1 / β + (1 / (2 * β)) / (N : ℝ))
      Filter.atTop (nhds (1 / β)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_zero (1 / (2 * β)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hcnt := countingFun_eq_of_strictMono (websterSeq_strictMono hβ0 hβ1)
      (websterSeq_zero β) (websterSet_def β).symm N
    rw [countingFun_websterSet hβ0 hβ1 (websterSeq β N)] at hcnt
    have hle_fl : (N : ℝ) ≤ (websterSeq β N : ℝ) * β + 1 / 2 := by
      have hle := Nat.floor_le (by positivity : 0 ≤ (websterSeq β N : ℝ) * β + 1 / 2)
      rw [hcnt] at hle
      exact_mod_cast hle
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNβ : 0 < (N : ℝ) * β := mul_pos hN_pos hβ0
    have hsub : 1 / β - (1 / (2 * β)) / (N : ℝ) = ((N : ℝ) - 1 / 2) / ((N : ℝ) * β) := by
      field_simp
    have hdiv : (websterSeq β N : ℝ) / (N : ℝ) = ((websterSeq β N : ℝ) * β) / ((N : ℝ) * β) := by
      field_simp
    rw [hsub, hdiv]
    exact div_le_div_of_nonneg_right (by linarith) hNβ.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hcnt := countingFun_eq_of_strictMono (websterSeq_strictMono hβ0 hβ1)
      (websterSeq_zero β) (websterSet_def β).symm N
    rw [countingFun_websterSet hβ0 hβ1 (websterSeq β N)] at hcnt
    have hfl_lt : (websterSeq β N : ℝ) * β + 1 / 2 < (N : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one ((websterSeq β N : ℝ) * β + 1 / 2)
      rw [hcnt] at hlt
      exact_mod_cast hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNβ : 0 < (N : ℝ) * β := mul_pos hN_pos hβ0
    have hadd : 1 / β + (1 / (2 * β)) / (N : ℝ) = ((N : ℝ) + 1 / 2) / ((N : ℝ) * β) := by
      field_simp
    have hdiv : (websterSeq β N : ℝ) / (N : ℝ) = ((websterSeq β N : ℝ) * β) / ((N : ℝ) * β) := by
      field_simp
    rw [hdiv, hadd]
    exact div_le_div_of_nonneg_right (by linarith) hNβ.le

/-- Asymptotic index-ratio limit $\widetilde{c}(N) / N \to 1 / \gamma$ under `AbcCondition`. -/
theorem tendsto_alg1CSeq_div_natCast {α β γ : ℝ} (h : AbcCondition α β γ) :
    Filter.Tendsto (fun N : ℕ ↦ (alg1CSeq α β N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / γ)) := by
  have hγ0 := h.gamma_pos
  have hlo : Filter.Tendsto (fun N : ℕ ↦ 1 / γ - (3 / (2 * γ)) / (N : ℝ))
      Filter.atTop (nhds (1 / γ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast_zero (3 / (2 * γ)))
  have hhi : Filter.Tendsto (fun N : ℕ ↦ 1 / γ + (3 / (2 * γ)) / (N : ℝ))
      Filter.atTop (nhds (1 / γ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_zero (3 / (2 * γ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    set M := alg1CSeq α β N
    have hcnt_ct : countingFun (alg1CSet α β) M = N :=
      countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
        (alg1CSeq_image_eq h) N
    have herr := errorCountC_def α β γ M
    have hval := errorCountC_mem_values h M
    have hle_cnt : N ≤ countingFun (websterSet γ) M + 1 := by
      rcases hval with hv | hv | hv <;> omega
    have hle_fl : (countingFun (websterSet γ) M : ℝ) ≤ (M : ℝ) * γ + 1 / 2 := by
      rw [countingFun_websterSet hγ0 h.gamma_lt_one M]
      exact_mod_cast Nat.floor_le (by positivity : 0 ≤ (M : ℝ) * γ + 1 / 2)
    have hle_cntR : (N : ℝ) ≤ (countingFun (websterSet γ) M : ℝ) + 1 := by exact_mod_cast hle_cnt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNγ : 0 < (N : ℝ) * γ := mul_pos hN_pos hγ0
    have hsub : 1 / γ - (3 / (2 * γ)) / (N : ℝ) = ((N : ℝ) - 3 / 2) / ((N : ℝ) * γ) := by
      field_simp
    have hdiv : (M : ℝ) / (N : ℝ) = ((M : ℝ) * γ) / ((N : ℝ) * γ) := by
      field_simp
    rw [hsub, hdiv]
    exact div_le_div_of_nonneg_right (by linarith) hNγ.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    set M := alg1CSeq α β N
    have hcnt_ct : countingFun (alg1CSet α β) M = N :=
      countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
        (alg1CSeq_image_eq h) N
    have herr := errorCountC_def α β γ M
    have hval := errorCountC_mem_values h M
    have hcnt_le : countingFun (websterSet γ) M ≤ N + 1 := by
      rcases hval with hv | hv | hv <;> omega
    have hfl_lt : (M : ℝ) * γ + 1 / 2 < (countingFun (websterSet γ) M : ℝ) + 1 := by
      rw [countingFun_websterSet hγ0 h.gamma_lt_one M]
      exact_mod_cast Nat.lt_floor_add_one ((M : ℝ) * γ + 1 / 2)
    have hcnt_leR : (countingFun (websterSet γ) M : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcnt_le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNγ : 0 < (N : ℝ) * γ := mul_pos hN_pos hγ0
    have hadd : 1 / γ + (3 / (2 * γ)) / (N : ℝ) = ((N : ℝ) + 3 / 2) / ((N : ℝ) * γ) := by
      field_simp
    have hdiv : (M : ℝ) / (N : ℝ) = ((M : ℝ) * γ) / ((N : ℝ) * γ) := by
      field_simp
    rw [hdiv, hadd]
    exact div_le_div_of_nonneg_right (by linarith) hNγ.le

private lemma card_filter_comp_eq_of_strictMono {s : ℕ → ℕ} {S : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsS : s '' Set.Ioi 0 = S) {Q P : ℕ → Prop} [DecidablePred Q]
    [DecidablePred P] (hiff : ∀ n : ℕ, 1 ≤ n → (Q n ↔ P (s n)))
    (hsub : ∀ m : ℕ, 1 ≤ m → P m → m ∈ S) (N : ℕ) :
    ((Finset.Icc 1 N).filter Q).card = ((Finset.Icc 1 (s N)).filter P).card := by
  refine Finset.card_bij (fun n _ ↦ s n) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hs_pos : 0 < s n := hs0 ▸ hs hn.1.1
    exact ⟨⟨hs_pos, hs.monotone hn.1.2⟩, (hiff n hn.1.1).mp hn.2⟩
  · intro n₁ _ n₂ _ heq
    exact hs.injective heq
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨n, hn0, rfl⟩ := hsS ▸ hsub m hm.1.1 hm.2
    exact ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hn0, hs.le_iff_le.mp hm.1.2⟩, (hiff n hn0).mpr hm.2⟩, rfl⟩

private lemma tendsto_card_filter_comp_of_strictMono {s : ℕ → ℕ} {S : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsS : s '' Set.Ioi 0 = S) {Q P : ℕ → Prop} [DecidablePred Q]
    [DecidablePred P] {L R : ℝ}
    (hiff : ∀ n : ℕ, 1 ≤ n → (Q n ↔ P (s n)))
    (hsub : ∀ m : ℕ, 1 ≤ m → P m → m ∈ S)
    (hP : Filter.Tendsto (fun M : ℕ ↦ (((Finset.Icc 1 M).filter P).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds L))
    (hs_lim : Filter.Tendsto (fun N : ℕ ↦ (s N : ℝ) / (N : ℝ)) Filter.atTop (nhds R)) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter Q).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (L * R)) := by
  have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hs.id_le Filter.tendsto_id
  refine ((hP.comp hs_top).mul hs_lim).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hsN_pos : 0 < s N := hs0 ▸ hs hN
  have hsN_ne : (s N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsN_pos.ne'
  dsimp only [Function.comp_apply]
  rw [card_filter_comp_eq_of_strictMono hs hs0 hsS hiff hsub N, div_mul_div_cancel₀ hsN_ne]

private lemma tendsto_filter_sdiff {P Q R : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] {L₁ L₂ : ℝ}
    (hdisj : ∀ n : ℕ, 1 ≤ n → ¬(Q n ∧ R n))
    (hiff : ∀ n : ℕ, 1 ≤ n → (P n ↔ Q n ∨ R n))
    (hP : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds L₁))
    (hQ : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter Q).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds L₂)) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter R).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (L₁ - L₂)) := by
  refine (hP.sub hQ).congr fun N ↦ ?_
  have hunion : (Finset.Icc 1 N).filter P =
      (Finset.Icc 1 N).filter Q ∪ (Finset.Icc 1 N).filter R := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hn, hp⟩ ↦ ((hiff n (Finset.mem_Icc.mp hn).1).mp hp).imp
      (fun hq ↦ ⟨hn, hq⟩) (fun hr ↦ ⟨hn, hr⟩),
      fun h ↦ h.elim (fun ⟨hn, hq⟩ ↦ ⟨hn, (hiff n (Finset.mem_Icc.mp hn).1).mpr (Or.inl hq)⟩)
        (fun ⟨hn, hr⟩ ↦ ⟨hn, (hiff n (Finset.mem_Icc.mp hn).1).mpr (Or.inr hr)⟩)⟩
  have hd : Disjoint ((Finset.Icc 1 N).filter Q) ((Finset.Icc 1 N).filter R) :=
    Finset.disjoint_left.mpr fun n hq hr ↦
      hdisj n (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hr).2⟩
  have hcard : (((Finset.Icc 1 N).filter R).card : ℝ) =
      (((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.Icc 1 N).filter Q).card : ℝ) := by
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd] at hc
    have hcR : (((Finset.Icc 1 N).filter P).card : ℝ) =
        (((Finset.Icc 1 N).filter Q).card : ℝ) + (((Finset.Icc 1 N).filter R).card : ℝ) := by
      exact_mod_cast hc
    linarith
  rw [hcard, sub_div]

/-! ### Positional error densities -/

private lemma card_filter_classical_eq {P : ℕ → Prop} [inst : DecidablePred P] (M : ℕ) :
    (@Finset.filter ℕ P (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card =
      ((Finset.Icc 1 M).filter P).card :=
  Subsingleton.elim (fun _ ↦ Classical.propDecidable _) inst ▸ rfl

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $b(n) - \widetilde{b}(n)$ equals $1$ with asymptotic density $\alpha / 2$.
-/
theorem hasValueDensity_errorDiffB_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 1 (α / 2) := by
  classical
  rw [hasValueDensity_iff]
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := 0) (b₁ := α) (a₂ := β / 2) (b₂ := β)
    le_rfl h.alpha_pos h.alpha_lt_one.le
    (by linarith [h.beta_pos]) (by linarith [h.beta_pos]) h.beta_lt_one.le
  have hP : Filter.Tendsto
      (fun M : ℕ ↦
        (((Finset.Icc 1 M).filter fun m : ℕ ↦
          shiftFract α m < α ∧ β / 2 < shiftFract β m ∧ shiftFract β m < β).card : ℝ) /
          (M : ℝ))
      Filter.atTop (nhds (α * (β / 2))) := by
    rw [show (α - 0) * (β - β / 2) = α * (β / 2) by ring] at hbox
    refine hbox.congr fun M ↦ ?_
    have hfilt : ((Finset.Icc 1 M).filter fun m : ℕ ↦
          0 < shiftFract α m ∧ shiftFract α m < α ∧
            β / 2 < shiftFract β m ∧ shiftFract β m < β) =
        (Finset.Icc 1 M).filter fun m : ℕ ↦
          shiftFract α m < α ∧ β / 2 < shiftFract β m ∧ shiftFract β m < β :=
      Finset.filter_congr fun m _ ↦
        ⟨fun ⟨_, hu, hv1, hv2⟩ ↦ ⟨hu, hv1, hv2⟩,
          fun ⟨hu, hv1, hv2⟩ ↦ ⟨shiftFract_pos_of_irrational h.irrational_alpha m, hu, hv1, hv2⟩⟩
    rw [hfilt]
  have hlim := tendsto_card_filter_comp_of_strictMono
    (websterSeq_strictMono h.beta_pos h.beta_lt_one) (websterSeq_zero β) (websterSet_def β).symm
    (fun n hn ↦ errorDiffB_eq_one_iff h hn)
    (fun m hm hmP ↦ (mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hm).mpr hmP.2.2)
    hP (tendsto_websterSeq_div_natCast h.beta_pos h.beta_lt_one)
  have hβ_ne := h.beta_pos.ne'
  rwa [show α * (β / 2) * (1 / β) = α / 2 by field_simp] at hlim

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $b(n) - \widetilde{b}(n)$ equals $-1$ with asymptotic density $\alpha / 2$.
-/
theorem hasValueDensity_errorDiffB_neg_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) (-1) (α / 2) := by
  classical
  rw [hasValueDensity_iff]
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := 0) (b₁ := α) (a₂ := 0) (b₂ := β / 2)
    le_rfl h.alpha_pos h.alpha_lt_one.le
    le_rfl (by linarith [h.beta_pos]) (by linarith [h.beta_lt_half])
  have hP : Filter.Tendsto
      (fun M : ℕ ↦
        (((Finset.Icc 1 M).filter fun m : ℕ ↦
          shiftFract α m < α ∧ shiftFract β m < β / 2).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (α * (β / 2))) := by
    rw [show (α - 0) * (β / 2 - 0) = α * (β / 2) by ring] at hbox
    refine hbox.congr fun M ↦ ?_
    have hfilt : ((Finset.Icc 1 M).filter fun m : ℕ ↦
          0 < shiftFract α m ∧ shiftFract α m < α ∧
            0 < shiftFract β m ∧ shiftFract β m < β / 2) =
        (Finset.Icc 1 M).filter fun m : ℕ ↦
          shiftFract α m < α ∧ shiftFract β m < β / 2 :=
      Finset.filter_congr fun m _ ↦
        ⟨fun ⟨_, hu, _, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦
          ⟨shiftFract_pos_of_irrational h.irrational_alpha m, hu,
            shiftFract_pos_of_irrational h.irrational_beta m, hv⟩⟩
    rw [hfilt]
  have hlim := tendsto_card_filter_comp_of_strictMono
    (websterSeq_strictMono h.beta_pos h.beta_lt_one) (websterSeq_zero β) (websterSet_def β).symm
    (fun n hn ↦ errorDiffB_eq_neg_one_iff h hn)
    (fun m hm hmP ↦ (mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hm).mpr
      (by linarith [hmP.2, h.beta_pos]))
    hP (tendsto_websterSeq_div_natCast h.beta_pos h.beta_lt_one)
  have hβ_ne := h.beta_pos.ne'
  rwa [show α * (β / 2) * (1 / β) = α / 2 by field_simp] at hlim

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $b(n) - \widetilde{b}(n)$ equals $0$ with asymptotic density $1 - \alpha$.
-/
theorem hasValueDensity_errorDiffB_zero {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 0 (1 - α) := by
  have h0 := hasValueDensity_zero_of_pm_one (fun n _ ↦ errorDiffB_mem_values α β n)
    (hasValueDensity_errorDiffB_one h hli) (hasValueDensity_errorDiffB_neg_one h hli)
  rwa [show 1 - α / 2 - α / 2 = 1 - α by ring] at h0

/-- Complete value-density distribution of $b(n) - \widetilde{b}(n)$ on $\{1, -1, 0\}$. -/
theorem errorDensity_errorDiffB {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 1 (α / 2) ∧
      HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) (-1) (α / 2) ∧
      HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 0 (1 - α) :=
  ⟨hasValueDensity_errorDiffB_one h hli, hasValueDensity_errorDiffB_neg_one h hli,
    hasValueDensity_errorDiffB_zero h hli⟩

private def errDiffCNegOneRegion (α β γ : ℝ) (m : ℕ) : Prop :=
  α < shiftFract α m ∧ β < shiftFract β m ∧
    (2 * α < shiftFract α m ∨ 3 * β / 2 < shiftFract β m) ∧
    shiftFract α m + shiftFract β m < 3 / 2 - γ

private lemma tendsto_errDiffCNegOneRegion {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    [DecidablePred (errDiffCNegOneRegion α β γ)] :
    Filter.Tendsto
      (fun M : ℕ ↦ (((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (1 / 8 - α * β / 2)) := by
  have htri := tendsto_shiftFract_pair_triangle_lt hli (a := α) (b := β) (c := 1 / 2)
    h.alpha_pos.le h.beta_pos.le (by norm_num) (by linarith [h.alpha_lt_half])
    (by linarith [h.beta_lt_half])
  rw [show (1 / 2 : ℝ) ^ 2 / 2 = 1 / 8 by norm_num] at htri
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := α) (b₁ := 2 * α) (a₂ := β) (b₂ := 3 * β / 2)
    h.alpha_pos.le (by linarith [h.alpha_pos]) (by linarith [h.alpha_lt_half])
    h.beta_pos.le (by linarith [h.beta_pos]) (by linarith [h.beta_lt_half])
  rw [show (2 * α - α) * (3 * β / 2 - β) = α * β / 2 by ring] at hbox
  refine tendsto_filter_sdiff (R := errDiffCNegOneRegion α β γ) ?_ ?_ htri hbox
  · intro m _ ⟨⟨_, hu2, _, hv2⟩, _, _, hor, _⟩
    rcases hor with hu | hv <;> linarith
  · intro m _
    have hne_u := shiftFract_ne_two_alpha h.irrational_alpha m
    have hne_v := shiftFract_ne_three_halves_alpha h.irrational_beta m
    constructor
    · rintro ⟨hu, hv, huv⟩
      by_cases hor : 2 * α < shiftFract α m ∨ 3 * β / 2 < shiftFract β m
      · exact Or.inr ⟨hu, hv, hor, by linarith [h.sum_eq_one]⟩
      · rcases not_or.mp hor with ⟨hu2, hv2⟩
        exact Or.inl ⟨hu, lt_of_le_of_ne (not_lt.mp hu2) hne_u,
          hv, lt_of_le_of_ne (not_lt.mp hv2) hne_v⟩
    · rintro (⟨hu1, hu2, hv1, hv2⟩ | ⟨hu, hv, _, huv⟩)
      · exact ⟨hu1, hv1, by linarith [h.alpha_add_half_beta_lt_half]⟩
      · exact ⟨hu, hv, by linarith [h.sum_eq_one]⟩

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $c(n) - \widetilde{c}(n)$ equals $1$ with asymptotic density
$(1 / 8 - \alpha \beta / 2) / \gamma$. -/
theorem hasValueDensity_errorDiffC_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 1
      ((1 / 8 - α * β / 2) / γ) := by
  classical
  rw [hasValueDensity_iff]
  have hP := (hasValueDensity_iff (errorCountC α β γ) 1 (1 / 8 - α * β / 2)).mp
    (hasValueDensity_errorCountC_one h hli)
  have hlim := tendsto_card_filter_comp_of_strictMono
    (alg1CSeq_strictMono h) (alg1CSeq_zero α β) (alg1CSeq_image_eq h)
    (fun n hn ↦ (errorDiffC_eq_one_iff_counting h hn).trans
      ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨alg1CSeq_mem h hn, h1⟩⟩)
    (fun m _ hmP ↦ mem_alg1CSet_of_errorCountC_eq_one h hmP)
    hP (tendsto_alg1CSeq_div_natCast h)
  rwa [div_eq_mul_one_div]

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $c(n) - \widetilde{c}(n)$ equals $-1$ with asymptotic density
$(1 / 8 - \alpha \beta / 2) / \gamma$. -/
theorem hasValueDensity_errorDiffC_neg_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) (-1)
      ((1 / 8 - α * β / 2) / γ) := by
  classical
  rw [hasValueDensity_iff]
  have hlim := tendsto_card_filter_comp_of_strictMono
    (Q := fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = -1)
    (P := errDiffCNegOneRegion α β γ)
    (alg1CSeq_strictMono h) (alg1CSeq_zero α β) (alg1CSeq_image_eq h)
    (fun n hn ↦ by simpa only [errDiffCNegOneRegion] using errorDiffC_eq_neg_one_iff h hn)
    (fun m hm hmP ↦ by
      rw [mem_alg1CSet_iff_shiftFract h hm]
      obtain ⟨hu, hv, hor2, huv⟩ := hmP
      refine ⟨hu, hv, ?_, hor2⟩
      by_contra hneg; push Not at hneg
      linarith [h.alpha_add_half_beta_lt_half, h.gamma_pos])
    (tendsto_errDiffCNegOneRegion h hli) (tendsto_alg1CSeq_div_natCast h)
  rwa [div_eq_mul_one_div]

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
positional difference $c(n) - \widetilde{c}(n)$ equals $0$ with asymptotic density
$(\gamma - 1 / 4 + \alpha \beta) / \gamma$. -/
theorem hasValueDensity_errorDiffC_zero {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 0
      ((γ - 1 / 4 + α * β) / γ) := by
  have h0 := hasValueDensity_zero_of_pm_one (fun n _ ↦ errorDiffC_mem_values h n)
    (hasValueDensity_errorDiffC_one h hli) (hasValueDensity_errorDiffC_neg_one h hli)
  have hγ_ne := h.gamma_pos.ne'
  rwa [show 1 - (1 / 8 - α * β / 2) / γ - (1 / 8 - α * β / 2) / γ =
    (γ - 1 / 4 + α * β) / γ by field_simp; ring] at h0

/-- Complete value-density distribution of $c(n) - \widetilde{c}(n)$ on $\{1, -1, 0\}$. -/
theorem errorDensity_errorDiffC {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 1
        ((1 / 8 - α * β / 2) / γ) ∧
      HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) (-1)
        ((1 / 8 - α * β / 2) / γ) ∧
      HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 0
        ((γ - 1 / 4 + α * β) / γ) :=
  ⟨hasValueDensity_errorDiffC_one h hli, hasValueDensity_errorDiffC_neg_one h hli,
    hasValueDensity_errorDiffC_zero h hli⟩

/-- Combined asymptotic value-density theorem for both positional differences
$b(n) - \widetilde{b}(n)$ and $c(n) - \widetilde{c}(n)$. -/
theorem errorDensity_def2 {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    (HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 1 (α / 2) ∧
        HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) (-1) (α / 2) ∧
        HasValueDensity (fun n : ℕ ↦ (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)) 0 (1 - α)) ∧
      (HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 1
          ((1 / 8 - α * β / 2) / γ) ∧
        HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) (-1)
          ((1 / 8 - α * β / 2) / γ) ∧
        HasValueDensity (fun n : ℕ ↦ (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)) 0
          ((γ - 1 / 4 + α * β) / γ)) :=
  ⟨errorDensity_errorDiffB h hli, errorDensity_errorDiffC h hli⟩

/-! ### Type-II positional mean square errors and extremal bounds -/

/-- Asymptotic positional mean square discrepancy
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N (s(n) - t(n))^2$ between two sequences
$s, t : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def posMSE (s t : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ((s n : ℝ) - (t n : ℝ)) ^ 2) / (N : ℝ))

/-- Definitional unfolding of `posMSE`. -/
theorem posMSE_def (s t : ℕ → ℕ) :
    posMSE s t =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ((s n : ℝ) - (t n : ℝ)) ^ 2) / (N : ℝ)) := by
  rfl

/-- Symmetry of `posMSE` in its two sequence arguments. -/
theorem posMSE_comm (s t : ℕ → ℕ) : posMSE s t = posMSE t s := by
  rw [posMSE_def, posMSE_def]
  congr 1; ext N; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Type-II positional mean square error $d_\alpha$ for the first sequence $\widetilde{a} = a$. -/
noncomputable def densityTypeIIA (α : ℝ) : ℝ :=
  posMSE (websterSeq α) (websterSeq α)

/-- Definitional unfolding of `densityTypeIIA`. -/
theorem densityTypeIIA_def (α : ℝ) :
    densityTypeIIA α = posMSE (websterSeq α) (websterSeq α) := by rfl

/-- Type-II positional mean square error $d_\beta$ comparing $b(n)$ against $\widetilde{b}(n)$. -/
noncomputable def densityTypeIIB (α β : ℝ) : ℝ :=
  posMSE (websterSeq β) (alg1BSeq α β)

/-- Definitional unfolding of `densityTypeIIB`. -/
theorem densityTypeIIB_def (α β : ℝ) :
    densityTypeIIB α β = posMSE (websterSeq β) (alg1BSeq α β) := by rfl

/-- Type-II positional mean square error $d_\gamma$ comparing $c(n)$ against $\widetilde{c}(n)$.
-/
noncomputable def densityTypeIIC (α β γ : ℝ) : ℝ :=
  posMSE (websterSeq γ) (alg1CSeq α β)

/-- Definitional unfolding of `densityTypeIIC`. -/
theorem densityTypeIIC_def (α β γ : ℝ) :
    densityTypeIIC α β γ = posMSE (websterSeq γ) (alg1CSeq α β) := by rfl

/-- Weighted total Type-II positional mean square error
$\omega = \alpha d_\alpha + \beta d_\beta + \gamma d_\gamma$. -/
noncomputable def omegaTypeII (α β γ : ℝ) : ℝ :=
  α * densityTypeIIA α + β * densityTypeIIB α β + γ * densityTypeIIC α β γ

/-- Definitional unfolding of `omegaTypeII`. -/
theorem omegaTypeII_def (α β γ : ℝ) :
    omegaTypeII α β γ =
      α * densityTypeIIA α + β * densityTypeIIB α β + γ * densityTypeIIC α β γ := by rfl

/-- Convergence of the Cesàro positional mean square error for the first sequence to $0$. -/
theorem tendsto_posMSE_A (α : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ((websterSeq α n : ℝ) - (websterSeq α n : ℝ)) ^ 2) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  simp

/-- Since $\widetilde{a} = a$, the Type-II error $d_\alpha$ vanishes identically. -/
@[simp, grind =]
theorem densityTypeIIA_eq_zero (α : ℝ) : densityTypeIIA α = 0 := by
  rw [densityTypeIIA_def, posMSE_def]
  exact (tendsto_posMSE_A α).limUnder_eq

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
Cesàro positional mean square error of $b(n) - \widetilde{b}(n)$ converges to $\alpha$. -/
theorem tendsto_posMSE_B {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ((websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)) ^ 2) / (N : ℝ))
      Filter.atTop (nhds α) := by
  have hsq := tendsto_cesaro_sq_of_pm_one (fun n _ ↦ errorDiffB_mem_values α β n)
    (hasValueDensity_errorDiffB_one h hli) (hasValueDensity_errorDiffB_neg_one h hli)
  rw [show α / 2 + α / 2 = α by ring] at hsq
  refine hsq.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; rfl

/-- Exact evaluation $d_\beta = \alpha$ under `AbcCondition` and $\mathbb{Q}$-linear independence
of $1, \alpha, \beta$. -/
theorem densityTypeIIB_eq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIIB α β = α := by
  rw [densityTypeIIB_def, posMSE_def]
  exact (tendsto_posMSE_B h hli).limUnder_eq

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
Cesàro positional mean square error of $c(n) - \widetilde{c}(n)$ converges to
$(1 / 4 - \alpha \beta) / \gamma$. -/
theorem tendsto_posMSE_C {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ((websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ)) ^ 2) / (N : ℝ))
      Filter.atTop (nhds ((1 / 4 - α * β) / γ)) := by
  have hsq := tendsto_cesaro_sq_of_pm_one (fun n _ ↦ errorDiffC_mem_values h n)
    (hasValueDensity_errorDiffC_one h hli) (hasValueDensity_errorDiffC_neg_one h hli)
  rw [show (1 / 8 - α * β / 2) / γ + (1 / 8 - α * β / 2) / γ = (1 / 4 - α * β) / γ by ring]
    at hsq
  refine hsq.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; rfl

/-- Exact evaluation $d_\gamma = (1 / 4 - \alpha \beta) / \gamma$ under `AbcCondition` and
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$. -/
theorem densityTypeIIC_eq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIIC α β γ = (1 / 4 - α * β) / γ := by
  rw [densityTypeIIC_def, posMSE_def]
  exact (tendsto_posMSE_C h hli).limUnder_eq

/-- Weighted squared-error Cesàro limit representation of $\omega$. -/
theorem tendsto_omegaTypeII_sq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        α * ((∑ n ∈ Finset.Icc 1 N, ((websterSeq α n : ℝ) - (websterSeq α n : ℝ)) ^ 2) /
          (N : ℝ)) +
        β * ((∑ n ∈ Finset.Icc 1 N, ((websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)) ^ 2) /
          (N : ℝ)) +
        γ * ((∑ n ∈ Finset.Icc 1 N, ((websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ)) ^ 2) /
          (N : ℝ)))
      Filter.atTop (nhds (omegaTypeII α β γ)) := by
  rw [omegaTypeII_def, densityTypeIIA_eq_zero, densityTypeIIB_eq h hli, densityTypeIIC_eq h hli]
  exact (((tendsto_posMSE_A α).const_mul α).add
    ((tendsto_posMSE_B h hli).const_mul β)).add ((tendsto_posMSE_C h hli).const_mul γ)

/-- Equivalent weighted $L^1$ absolute-error Cesàro limit representation of $\omega$, reflecting
that each positional discrepancy lies in $\{-1, 0, 1\}$. -/
theorem tendsto_omegaTypeII_abs {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        α * ((∑ n ∈ Finset.Icc 1 N, |(websterSeq α n : ℝ) - (websterSeq α n : ℝ)|) / (N : ℝ)) +
        β * ((∑ n ∈ Finset.Icc 1 N, |(websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)|) / (N : ℝ)) +
        γ * ((∑ n ∈ Finset.Icc 1 N, |(websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ)|) / (N : ℝ)))
      Filter.atTop (nhds (omegaTypeII α β γ)) := by
  refine (tendsto_omegaTypeII_sq h hli).congr fun N ↦ ?_
  have hB : ∑ n ∈ Finset.Icc 1 N, |(websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)| =
      ∑ n ∈ Finset.Icc 1 N, ((websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases errorDiffB_mem_values α β n with hv | hv | hv
    · have hvR : (websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ) = 1 := by exact_mod_cast hv
      rw [hvR]; norm_num
    · have hvR : (websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ) = -1 := by exact_mod_cast hv
      rw [hvR]; norm_num
    · have hvR : (websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ) = 0 := by exact_mod_cast hv
      rw [hvR]; norm_num
  have hC : ∑ n ∈ Finset.Icc 1 N, |(websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ)| =
      ∑ n ∈ Finset.Icc 1 N, ((websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases errorDiffC_mem_values h n with hv | hv | hv
    · have hvR : (websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ) = 1 := by exact_mod_cast hv
      rw [hvR]; norm_num
    · have hvR : (websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ) = -1 := by exact_mod_cast hv
      rw [hvR]; norm_num
    · have hvR : (websterSeq γ n : ℝ) - (alg1CSeq α β n : ℝ) = 0 := by exact_mod_cast hv
      rw [hvR]; norm_num
  have hA : ∑ n ∈ Finset.Icc 1 N, |(websterSeq α n : ℝ) - (websterSeq α n : ℝ)| =
      ∑ n ∈ Finset.Icc 1 N, ((websterSeq α n : ℝ) - (websterSeq α n : ℝ)) ^ 2 := by
    simp
  rw [hA, hB, hC]

/-- Strict positivity $0 < d_\beta$. -/
theorem densityTypeIIB_pos {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    0 < densityTypeIIB α β := by
  rw [densityTypeIIB_eq h hli]
  exact h.alpha_pos

/-- Sharp upper bound $d_\beta < 1 / 2$. -/
theorem densityTypeIIB_lt_half {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIIB α β < 1 / 2 := by
  rw [densityTypeIIB_eq h hli]
  exact h.alpha_lt_half

/-- Sharp lower bound $1 / 4 < d_\gamma$. -/
theorem quarter_lt_densityTypeIIC {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    1 / 4 < densityTypeIIC α β γ := by
  rw [densityTypeIIC_eq h hli, lt_div_iff₀ h.gamma_pos]
  have h1 : 0 < α * (1 - 2 * β) := mul_pos h.alpha_pos (by linarith [h.beta_lt_half])
  have h2 : 0 < β * (1 - 2 * α) := mul_pos h.beta_pos (by linarith [h.alpha_lt_half])
  linarith [h.sum_eq_one]

/-- Sharp upper bound $d_\gamma < 1 / 2$. -/
theorem densityTypeIIC_lt_half {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIIC α β γ < 1 / 2 := by
  rw [densityTypeIIC_eq h hli, div_lt_iff₀ h.gamma_pos]
  have hprod : 0 < (1 - 2 * α) * (1 - 2 * β) :=
    mul_pos (by linarith [h.alpha_lt_half]) (by linarith [h.beta_lt_half])
  linarith [h.sum_eq_one]

/-- Parameter-independent weighted total Type-II mean square error $\omega = 1 / 4$. -/
theorem omegaTypeII_eq_one_fourth {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    omegaTypeII α β γ = 1 / 4 := by
  rw [omegaTypeII_def, densityTypeIIA_eq_zero, densityTypeIIB_eq h hli, densityTypeIIC_eq h hli]
  have hγ_ne := h.gamma_pos.ne'
  field_simp
  ring

/-- Extremal bounds and universal weighted sum identity for Type-II positional mean square
errors: $0 < d_\beta < 1 / 2$, $1 / 4 < d_\gamma < 1 / 2$, and $\omega = 1 / 4$. -/
theorem typeII_extrema {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    0 < densityTypeIIB α β ∧ densityTypeIIB α β < 1 / 2 ∧
      1 / 4 < densityTypeIIC α β γ ∧ densityTypeIIC α β γ < 1 / 2 ∧
      omegaTypeII α β γ = 1 / 4 :=
  ⟨densityTypeIIB_pos h hli, densityTypeIIB_lt_half h hli,
    quarter_lt_densityTypeIIC h hli, densityTypeIIC_lt_half h hli,
    omegaTypeII_eq_one_fourth h hli⟩

private lemma irrational_triple_of_linearIndependent {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Irrational α ∧ Irrational β ∧ Irrational (1 - α - β) := by
  have hiff := Fintype.linearIndependent_iff.mp hli
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hsum : ∑ i : Fin 3, ![-r, 1, 0] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-r : ℚ) • (1 : ℝ) + (1 : ℚ) • α + (0 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    exact one_ne_zero (hiff ![-r, 1, 0] hsum 1)
  · have hsum : ∑ i : Fin 3, ![-r, 0, 1] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-r : ℚ) • (1 : ℝ) + (0 : ℚ) • α + (1 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    exact one_ne_zero (hiff ![-r, 0, 1] hsum 2)
  · have hsum :
        ∑ i : Fin 3, ![1 - r, -1, -1] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (1 - r : ℚ) • (1 : ℝ) + (-1 : ℚ) • α + (-1 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    have h0 := hiff ![1 - r, -1, -1] hsum 1
    simp at h0

private lemma exists_scaled_sqrt_pair {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) :
    ∃ α β : ℝ,
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      Irrational α ∧ Irrational β ∧ Irrational (1 - α - β) ∧
      a₁ < α ∧ α < b₁ ∧ a₂ < β ∧ β < b₂ := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨p, hp0, hp1⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right h2pos).mpr hab₁)
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right h3pos).mpr hab₂)
  have hα_gt : a₁ < (p : ℝ) * √2 := (div_lt_iff₀ h2pos).mp hp0
  have hα_lt : (p : ℝ) * √2 < b₁ := (lt_div_iff₀ h2pos).mp hp1
  have hβ_gt : a₂ < (q : ℝ) * √3 := (div_lt_iff₀ h3pos).mp hq0
  have hβ_lt : (q : ℝ) * √3 < b₂ := (lt_div_iff₀ h3pos).mp hq1
  have hp_pos : (0 : ℝ) < (p : ℝ) := pos_of_mul_pos_left (lt_of_le_of_lt ha₁ hα_gt) h2pos.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_left (lt_of_le_of_lt ha₂ hβ_gt) h3pos.le
  have hp_ne : p ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hq_ne : q ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hli := linearIndependent_cons_one_scaled_sqrt_two_sqrt_three hp_ne hq_ne
  obtain ⟨hα_irr, hβ_irr, hγ_irr⟩ := irrational_triple_of_linearIndependent hli
  exact ⟨(p : ℝ) * √2, (q : ℝ) * √3, hli, hα_irr, hβ_irr, hγ_irr, hα_gt, hα_lt, hβ_gt, hβ_lt⟩

/-- Optimality of the lower bound $0 < d_\beta$: for every $\varepsilon > 0$, there exist
$\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with $1, \alpha, \beta$ linearly
independent over $\mathbb{Q}$ and $d_\beta < \varepsilon$. -/
theorem exists_abcCondition_densityTypeIIB_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      densityTypeIIB α β < ε := by
  let δ : ℝ := min (1 / 4) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨α, β, hli, hα_irr, hβ_irr, hγ_irr, hα0, hα_lt, hβ0, hβ_lt⟩ :=
    exists_scaled_sqrt_pair le_rfl hδ le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
  have hα_qtr : α < 1 / 4 := hα_lt.trans_le (min_le_left _ _)
  have habc := abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr hα0 hβ0 hβ_lt
    (by linarith)
  refine ⟨α, β, 1 - α - β, habc, hli, ?_⟩
  rw [densityTypeIIB_eq habc hli]
  exact hα_lt.trans_le (min_le_right _ _)

/-- Optimality of the upper bound $d_\beta < 1 / 2$: for every $\varepsilon > 0$, there exist
$\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with $1, \alpha, \beta$ linearly
independent over $\mathbb{Q}$ and $1 / 2 - \varepsilon < d_\beta$. -/
theorem exists_abcCondition_densityTypeIIB_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      1 / 2 - ε < densityTypeIIB α β := by
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨α, β, hli, hα_irr, hβ_irr, hγ_irr, hα_gt, hα_lt, hβ0, hβ_lt⟩ :=
    exists_scaled_sqrt_pair (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)
      (by linarith : 1 / 2 - δ < 1 / 2 - δ / 2) le_rfl hδ
  have habc := abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr
    (by linarith) hβ0 (by linarith) (by linarith)
  refine ⟨α, β, 1 - α - β, habc, hli, ?_⟩
  rw [densityTypeIIB_eq habc hli]
  linarith [min_le_right (1 / 4) (ε / 2)]

/-- Optimality of the lower bound $1 / 4 < d_\gamma$: for every $\varepsilon > 0$, there exist
$\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with $1, \alpha, \beta$ linearly
independent over $\mathbb{Q}$ and $d_\gamma < 1 / 4 + \varepsilon$. -/
theorem exists_abcCondition_densityTypeIIC_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      densityTypeIIC α β γ < 1 / 4 + ε := by
  let δ : ℝ := min (1 / 8) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  obtain ⟨α, β, hli, hα_irr, hβ_irr, hγ_irr, hα0, hα_lt, hβ0, hβ_lt⟩ :=
    exists_scaled_sqrt_pair le_rfl hδ le_rfl hδ
  have habc := abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr
    hα0 hβ0 (by linarith) (by linarith)
  refine ⟨α, β, 1 - α - β, habc, hli, ?_⟩
  rw [densityTypeIIC_eq habc hli, div_lt_iff₀ (by linarith : 0 < 1 - α - β)]
  have hαβ : 0 < α * β := mul_pos hα0 hβ0
  have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
  nlinarith

/-- Optimality of the upper bound $d_\gamma < 1 / 2$: for every $\varepsilon > 0$, there exist
$\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with $1, \alpha, \beta$ linearly
independent over $\mathbb{Q}$ and $1 / 2 - \varepsilon < d_\gamma$. -/
theorem exists_abcCondition_densityTypeIIC_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      1 / 2 - ε < densityTypeIIC α β γ := by
  let δ : ℝ := min (1 / 4) (ε / 3)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨α, β, hli, hα_irr, hβ_irr, hγ_irr, hα0, hα_lt, hβ_gt, hβ_lt⟩ :=
    exists_scaled_sqrt_pair le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith : (0 : ℝ) ≤ 1 / 2 - δ) (by linarith : 1 / 2 - δ < 1 / 2)
  have habc := abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr
    hα0 (by linarith) hβ_lt (by linarith)
  refine ⟨α, β, 1 - α - β, habc, hli, ?_⟩
  rw [densityTypeIIC_eq habc hli]
  have hγ_gt : 1 / 4 < 1 - α - β := by linarith
  have hprod : (1 / 2 - α) * (1 / 2 - β) < (1 / 2) * δ :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have hquot : (1 / 2 - α) * (1 / 2 - β) / (1 - α - β) < 2 * δ := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hid : 1 / 2 - (1 / 4 - α * β) / (1 - α - β) =
      (1 / 2 - α) * (1 / 2 - β) / (1 - α - β) := by
    have hγ_ne : 1 - α - β ≠ 0 := by linarith
    field_simp
    ring
  have hδ_eps : δ ≤ ε / 3 := min_le_right _ _
  linarith

/-! ### Set-difference densities for `W_β \ W_β̃` and `W_γ \ W_γ̃` -/

/-- Exact finite-horizon identity relating the squared positional discrepancies
$\sum_{n=1}^{W_\beta(N)} (b(n) - \widetilde{b}(n))^2$ to the set-difference count
$\#\{m \in \{1, \dots, N\} : m \in W_\beta \land m \notin \widetilde{W_\beta}\}$. -/
theorem sum_posMSE_B_countingFun_eq_card_sdiff {α β γ : ℝ} (h : AbcCondition α β γ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 (countingFun (websterSet β) N),
      ((websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)) ^ 2) =
    ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet β ∧ m ∉ alg1BSet α β)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) := by
  classical
  have hmem_iff : ∀ m : ℕ, 1 ≤ m →
      (m ∈ websterSet β ∧ m ∉ alg1BSet α β ↔ shiftFract α m < α ∧ shiftFract β m < β) := by
    intro m hm
    rw [mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hm, alg1BSet_eq_alg2BSet h,
      mem_alg2BSet_iff]
    constructor
    · rintro ⟨hv, hnotB⟩
      refine ⟨lt_of_le_of_ne (not_lt.mp fun hu ↦ hnotB ⟨hm, Or.inl ⟨hu, hv⟩⟩)
        (shiftFract_ne_alpha h.irrational_alpha m), hv⟩
    · rintro ⟨hu, hv⟩
      refine ⟨hv, ?_⟩
      rintro ⟨_, ⟨hu', _⟩ | ⟨hu', _⟩ | ⟨hu', _⟩⟩ <;> linarith [h.alpha_lt_half]
  have hsum_card : (∑ n ∈ Finset.Icc 1 (countingFun (websterSet β) N),
      ((websterSeq β n : ℝ) - (alg1BSeq α β n : ℝ)) ^ 2) =
      (((Finset.Icc 1 (countingFun (websterSet β) N)).filter fun n : ℕ ↦
        shiftFract α (websterSeq β n) < α).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hne := shiftFract_ne_alpha h.irrational_alpha (websterSeq β n)
    rcases alg1BSeq_three_cases h.irrational_alpha h.irrational_beta h.beta_pos h.beta_lt_one
      hn1 with ⟨hu, _, heq⟩ | ⟨hu, _, _, heq⟩ | ⟨hu, _, heq⟩
    · rw [heq, ite_eq_right_iff.mpr fun hlt ↦ absurd hu (not_lt_of_gt hlt)]
      simp
    · have hm2 : 2 ≤ websterSeq β n := two_le_websterSeq_of_lt_half h.beta_pos h.beta_lt_half hn1
      rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot]
      rw [Nat.cast_sub (by omega : 1 ≤ websterSeq β n), Nat.cast_one]
      ring
    · rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot]
      push_cast; ring
  rw [hsum_card]
  congr 1
  have hcard : ((Finset.Icc 1 (countingFun (websterSet β) N)).filter fun n : ℕ ↦
      shiftFract α (websterSeq β n) < α).card =
      ((Finset.Icc 1 N).filter fun m : ℕ ↦ m ∈ websterSet β ∧ m ∉ alg1BSet α β).card := by
    refine Finset.card_bij (fun n _ ↦ websterSeq β n) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hm_pos : 0 < websterSeq β n := websterSeq_pos h.beta_pos hn.1.1
      have hm_le : websterSeq β n ≤ N :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm n N).mpr hn.1.2
      exact ⟨⟨hm_pos, hm_le⟩, (hmem_iff _ hm_pos).mpr
        ⟨hn.2, shiftFract_websterSeq_lt h.beta_pos h.beta_lt_one hn.1.1⟩⟩
    · intro n₁ _ n₂ _ heq
      exact websterSeq_injective h.beta_pos h.beta_lt_one heq
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨n, hn, rfl⟩ := (mem_websterSet_iff).mp hm.2.1
      have hn_le : n ≤ countingFun (websterSet β) N :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm n N).mp hm.1.2
      exact ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn, hn_le⟩, ((hmem_iff _ hm.1.1).mp hm.2).1⟩, rfl⟩
  rw [hcard, ← card_filter_classical_eq]

/-- Asymptotic set-difference density for the second sequence: under `AbcCondition α β γ` and
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the density of
$W_\beta \setminus \widetilde{W_\beta}$ equals $\beta d_\beta = \alpha \beta$. -/
theorem tendsto_websterSetB_sdiff_alg1BSet {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet β ∧ m ∉ alg1BSet α β)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (β * densityTypeIIB α β)) := by
  classical
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := 0) (b₁ := α) (a₂ := 0) (b₂ := β)
    le_rfl h.alpha_pos h.alpha_lt_one.le le_rfl h.beta_pos h.beta_lt_one.le
  rw [densityTypeIIB_eq h hli]
  rw [show (α - 0) * (β - 0) = β * α by ring] at hbox
  refine hbox.congr fun M ↦ ?_
  rw [card_filter_classical_eq]
  have hfilt : ((Finset.Icc 1 M).filter fun m : ℕ ↦
        0 < shiftFract α m ∧ shiftFract α m < α ∧ 0 < shiftFract β m ∧ shiftFract β m < β) =
      (Finset.Icc 1 M).filter fun m : ℕ ↦ m ∈ websterSet β ∧ m ∉ alg1BSet α β := by
    refine Finset.filter_congr fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hm1, alg1BSet_eq_alg2BSet h,
      mem_alg2BSet_iff]
    constructor
    · rintro ⟨_, hu, _, hv⟩
      refine ⟨hv, ?_⟩
      rintro ⟨_, ⟨hu', _⟩ | ⟨hu', _⟩ | ⟨hu', _⟩⟩ <;> linarith [h.alpha_lt_half]
    · rintro ⟨hv, hnotB⟩
      exact ⟨shiftFract_pos_of_irrational h.irrational_alpha m,
        lt_of_le_of_ne (not_lt.mp fun hu ↦ hnotB ⟨hm1, Or.inl ⟨hu, hv⟩⟩)
          (shiftFract_ne_alpha h.irrational_alpha m),
        shiftFract_pos_of_irrational h.irrational_beta m, hv⟩
  rw [hfilt]

private lemma countingFun_sdiff_comm_sub_errorCountC {α β γ : ℝ} (M : ℕ) :
    (countingFun (websterSet γ \ alg1CSet α β) M : ℤ) =
      (countingFun (alg1CSet α β \ websterSet γ) M : ℤ) - errorCountC α β γ M := by
  have hdisj1 : Disjoint (websterSet γ ∩ alg1CSet α β) (websterSet γ \ alg1CSet α β) :=
    Set.disjoint_left.mpr fun _ hm1 hm2 ↦ hm2.2 hm1.2
  have hdisj2 : Disjoint (websterSet γ ∩ alg1CSet α β) (alg1CSet α β \ websterSet γ) :=
    Set.disjoint_left.mpr fun _ hm1 hm2 ↦ hm2.2 hm1.1
  have hW : countingFun (websterSet γ) M =
      countingFun (websterSet γ ∩ alg1CSet α β) M +
        countingFun (websterSet γ \ alg1CSet α β) M := by
    rw [← countingFun_disjoint_union hdisj1, Set.inter_union_sdiff]
  have hWt : countingFun (alg1CSet α β) M =
      countingFun (websterSet γ ∩ alg1CSet α β) M +
        countingFun (alg1CSet α β \ websterSet γ) M := by
    rw [← countingFun_disjoint_union hdisj2,
      Set.inter_comm (websterSet γ) (alg1CSet α β), Set.inter_union_sdiff]
  rw [errorCountC_def]
  omega

private lemma tendsto_errorCountC_div_natCast_zero {α β γ : ℝ} (h : AbcCondition α β γ) :
    Filter.Tendsto (fun M : ℕ ↦ (errorCountC α β γ M : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
  have hlo : Filter.Tendsto (fun M : ℕ ↦ (-1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_natCast_zero (-1)
  have hhi : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_natCast_zero 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hge : (-1 : ℝ) ≤ (errorCountC α β γ M : ℝ) := by
      rcases errorCountC_mem_values h M with hv | hv | hv <;> rw [hv] <;> norm_num
    exact div_le_div_of_nonneg_right hge hM_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hle : (errorCountC α β γ M : ℝ) ≤ 1 := by
      rcases errorCountC_mem_values h M with hv | hv | hv <;> rw [hv] <;> norm_num
    exact div_le_div_of_nonneg_right hle hM_pos.le

private lemma errorCountC_eq_zero_iff_of_mem_alg1CSet {α β γ : ℝ} (h : AbcCondition α β γ)
    {m : ℕ} (hm : m ∈ alg1CSet α β) :
    errorCountC α β γ m = 0 ↔
      1 / 2 < shiftFract α m + shiftFract β m ∧ shiftFract α m + shiftFract β m < 3 / 2 := by
  have hm1 : 1 ≤ m := alg1CSet_subset_Ioi α β hm
  obtain ⟨hu, _, hor1, _⟩ := (mem_alg1CSet_iff_shiftFract h hm1).mp hm
  have hu0 := shiftFract_pos_of_irrational h.irrational_alpha m
  have hv0 := shiftFract_pos_of_irrational h.irrational_beta m
  have hu1 := shiftFract_lt_one α m
  have hv1 := shiftFract_lt_one β m
  have hne1 := shiftFract_add_ne_one_half h.irrational_alpha_add_beta m
  have hne3 := shiftFract_add_ne_three_halves h.irrational_alpha_add_beta m
  rw [errorCountC_eq_zero_iff h m]
  constructor
  · rintro ⟨hnot1, hnotm1⟩
    have hle3 : shiftFract α m + shiftFract β m ≤ 3 / 2 :=
      not_lt.mp fun hgt ↦ hnot1 ⟨⟨hgt, by linarith⟩, hor1⟩
    have hge1 : 1 / 2 ≤ shiftFract α m + shiftFract β m :=
      not_lt.mp fun hlt ↦ hnotm1 ⟨⟨by linarith, hlt⟩, Or.inl hu⟩
    exact ⟨lt_of_le_of_ne hge1 hne1.symm, lt_of_le_of_ne hle3 hne3⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun ⟨⟨hgt, _⟩, _⟩ ↦ by linarith, fun ⟨⟨_, hlt⟩, _⟩ ↦ by linarith⟩

private lemma mem_websterSet_gamma_iff_of_mid {α β γ : ℝ} (h : AbcCondition α β γ) {m : ℕ}
    (hm : 0 < m) (hlo : 1 / 2 < shiftFract α m + shiftFract β m)
    (hhi : shiftFract α m + shiftFract β m < 3 / 2) :
    m ∈ websterSet γ ↔ 3 / 2 - γ < shiftFract α m + shiftFract β m := by
  rw [mem_websterSet_iff_shiftFract h.gamma_pos h.gamma_lt_one hm,
    shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma m,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  constructor <;> intro hlt <;> linarith

private lemma notMem_websterSet_gamma_iff_of_mid {α β γ : ℝ} (h : AbcCondition α β γ) {m : ℕ}
    (hm : 0 < m) (hlo : 1 / 2 < shiftFract α m + shiftFract β m)
    (hhi : shiftFract α m + shiftFract β m < 3 / 2) :
    m ∉ websterSet γ ↔ shiftFract α m + shiftFract β m < 3 / 2 - γ := by
  have hfr_eq : shiftFract γ m = 3 / 2 - (shiftFract α m + shiftFract β m) := by
    rw [shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma m,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    ring
  have hne : shiftFract α m + shiftFract β m ≠ 3 / 2 - γ := fun heq ↦
    shiftFract_ne_alpha h.irrational_gamma m (by rw [hfr_eq, heq]; ring)
  rw [mem_websterSet_gamma_iff_of_mid h hm hlo hhi, not_lt]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

private lemma mem_alg1CSet_sdiff_websterSet_imp {α β γ : ℝ} (h : AbcCondition α β γ) {m : ℕ}
    (hm : 1 ≤ m) (hmem : m ∈ alg1CSet α β \ websterSet γ) :
    errorCountC α β γ m = 1 ∨
      (errDiffCNegOneRegion α β γ m ∧ 1 / 2 < shiftFract α m + shiftFract β m) := by
  obtain ⟨hm_mem, hnotw⟩ := hmem
  rcases errorCountC_mem_values h m with he | he | he
  · exact Or.inl he
  · exact absurd (mem_websterSet_of_errorCountC_eq_neg_one h he) hnotw
  · obtain ⟨hlo, hhi⟩ := (errorCountC_eq_zero_iff_of_mem_alg1CSet h hm_mem).mp he
    have hlt := (notMem_websterSet_gamma_iff_of_mid h hm hlo hhi).mp hnotw
    obtain ⟨hu, hv, _, hor2⟩ := (mem_alg1CSet_iff_shiftFract h hm).mp hm_mem
    exact Or.inr ⟨⟨hu, hv, hor2, hlt⟩, hlo⟩

private lemma mem_alg1CSet_sdiff_websterSet_iff_of_half_le {α β γ : ℝ} (h : AbcCondition α β γ)
    (hhalf : 1 / 2 ≤ 2 * α + β ∧ 1 / 2 ≤ α + 3 * β / 2) {m : ℕ} (hm : 1 ≤ m) :
    m ∈ alg1CSet α β \ websterSet γ ↔
      errorCountC α β γ m = 1 ∨ errDiffCNegOneRegion α β γ m := by
  refine ⟨fun hmem ↦ (mem_alg1CSet_sdiff_websterSet_imp h hm hmem).imp id And.left, ?_⟩
  rintro (he | ⟨hu, hv, hor2, hlt⟩)
  · have hm_mem := mem_alg1CSet_of_errorCountC_eq_one h he
    obtain ⟨⟨hlo, hhi⟩, hor⟩ := (errorCountC_eq_one_iff h m).mp he
    have hu1 := shiftFract_lt_one α m
    have hv1 := shiftFract_lt_one β m
    have huv_lt : shiftFract α m + shiftFract β m < 3 / 2 + α + β := by
      rcases hor with hu | hv <;> linarith [hhalf.1, hhalf.2]
    have hfr : Int.fract (shiftFract α m + shiftFract β m - 1 / 2) =
        shiftFract α m + shiftFract β m - 3 / 2 := by
      rw [show shiftFract α m + shiftFract β m - 1 / 2 =
          ((1 : ℤ) : ℝ) + (shiftFract α m + shiftFract β m - 3 / 2) by push_cast; ring,
        Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hnotw : m ∉ websterSet γ := by
      rw [mem_websterSet_iff_shiftFract h.gamma_pos h.gamma_lt_one hm,
        shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma m, hfr]
      linarith [h.sum_eq_one]
    exact ⟨hm_mem, hnotw⟩
  · have hu1 := shiftFract_lt_one α m
    have hv1 := shiftFract_lt_one β m
    have hor1 : shiftFract α m < 1 - α ∨ shiftFract β m < 1 - β / 2 := by
      by_contra hneg; push Not at hneg
      linarith [h.alpha_add_half_beta_lt_half, h.gamma_pos]
    have hm_mem : m ∈ alg1CSet α β :=
      (mem_alg1CSet_iff_shiftFract h hm).mpr ⟨hu, hv, hor1, hor2⟩
    have hlo : 1 / 2 < shiftFract α m + shiftFract β m := by
      rcases hor2 with hu2 | hv2 <;> linarith [hhalf.1, hhalf.2]
    have hhi : shiftFract α m + shiftFract β m < 3 / 2 := by linarith [h.gamma_pos]
    exact ⟨hm_mem, (notMem_websterSet_gamma_iff_of_mid h hm hlo hhi).mpr hlt⟩

/-- Asymptotic set-difference density for the third sequence under the sharp boundary condition
$1 / 2 \le 2\alpha + \beta$ and $1 / 2 \le \alpha + 3\beta / 2$: the density of
$W_\gamma \setminus \widetilde{W_\gamma}$ equals $\gamma d_\gamma = 1 / 4 - \alpha \beta$. -/
theorem tendsto_websterSetC_sdiff_alg1CSet_of_half_le {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    (hhalf : 1 / 2 ≤ 2 * α + β ∧ 1 / 2 ≤ α + 3 * β / 2) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (γ * densityTypeIIC α β γ)) := by
  classical
  have hE1 := (hasValueDensity_iff (errorCountC α β γ) 1 (1 / 8 - α * β / 2)).mp
    (hasValueDensity_errorCountC_one h hli)
  have hB1 := tendsto_errDiffCNegOneRegion h hli
  have hCt_sdiff : Filter.Tendsto
      (fun M : ℕ ↦ (countingFun (alg1CSet α β \ websterSet γ) M : ℝ) / (M : ℝ))
      Filter.atTop (nhds (1 / 4 - α * β)) := by
    rw [show (1 / 4 - α * β : ℝ) = (1 / 8 - α * β / 2) + (1 / 8 - α * β / 2) by ring]
    refine (hE1.add hB1).congr fun M ↦ ?_
    rw [← add_div, countingFun_eq_card_filter]
    have hunion : (Finset.Icc 1 M).filter (· ∈ alg1CSet α β \ websterSet γ) =
        ((Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1) ∪
          ((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hm, hmem⟩ ↦ ((mem_alg1CSet_sdiff_websterSet_iff_of_half_le h hhalf
        (Finset.mem_Icc.mp hm).1).mp hmem).imp (fun h1 ↦ ⟨hm, h1⟩) (fun h2 ↦ ⟨hm, h2⟩),
        fun h0 ↦ h0.elim (fun ⟨hm, h1⟩ ↦ ⟨hm, (mem_alg1CSet_sdiff_websterSet_iff_of_half_le h hhalf
          (Finset.mem_Icc.mp hm).1).mpr (Or.inl h1)⟩)
          (fun ⟨hm, h2⟩ ↦ ⟨hm, (mem_alg1CSet_sdiff_websterSet_iff_of_half_le h hhalf
            (Finset.mem_Icc.mp hm).1).mpr (Or.inr h2)⟩)⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1)
        ((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        obtain ⟨⟨hlo, _⟩, _⟩ := (errorCountC_eq_one_iff h m).mp (Finset.mem_filter.mp hm1).2
        obtain ⟨_, _, _, hlt⟩ := (Finset.mem_filter.mp hm2).2
        linarith [h.gamma_pos]
    have hcard_eq : ((Finset.Icc 1 M).filter (· ∈ alg1CSet α β \ websterSet γ)).card =
        ((Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1).card +
          ((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [hcard_eq, Nat.cast_add]
  have hγ_ne := h.gamma_pos.ne'
  rw [densityTypeIIC_eq h hli, show γ * ((1 / 4 - α * β) / γ) = 1 / 4 - α * β by field_simp,
    show (1 / 4 - α * β : ℝ) = (1 / 4 - α * β) - 0 by ring]
  refine (hCt_sdiff.sub (tendsto_errorCountC_div_natCast_zero h)).congr fun M ↦ ?_
  have hdiff : (countingFun (websterSet γ \ alg1CSet α β) M : ℝ) =
      (countingFun (alg1CSet α β \ websterSet γ) M : ℝ) - (errorCountC α β γ M : ℝ) := by
    exact_mod_cast countingFun_sdiff_comm_sub_errorCountC M
  rw [← sub_div, ← hdiff, countingFun_eq_card_filter, card_filter_classical_eq]
  have hfilt : (Finset.Icc 1 M).filter (· ∈ websterSet γ \ alg1CSet α β) =
      (Finset.Icc 1 M).filter fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hfilt]

/-- Asymptotic set-difference density for the third sequence when $\gamma < 1 / 2$: the density
of $W_\gamma \setminus \widetilde{W_\gamma}$ equals $\gamma d_\gamma = 1 / 4 - \alpha \beta$. -/
theorem tendsto_websterSetC_sdiff_alg1CSet_of_gamma_lt_half {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) (hγ : γ < 1 / 2) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (γ * densityTypeIIC α β γ)) :=
  tendsto_websterSetC_sdiff_alg1CSet_of_half_le h hli
    ⟨by linarith [h.sum_eq_one, h.alpha_pos], by linarith [h.sum_eq_one, h.beta_pos]⟩

/-- Failure of the unguarded set-difference density identity whenever $2\alpha + \beta < 1/2$ or
$\alpha + 3\beta / 2 < 1/2$ (which forces $\gamma > 1 / 2$). -/
theorem not_tendsto_websterSetC_sdiff_alg1CSet_of_lt_half {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    (hlt : 2 * α + β < 1 / 2 ∨ α + 3 * β / 2 < 1 / 2) :
    ¬ Filter.Tendsto
      (fun M : ℕ ↦
        ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (γ * densityTypeIIC α β γ)) := by
  classical
  have hex : ∃ a₁ b₁ a₂ b₂ : ℝ,
      0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        a₁ < shiftFract α m ∧ shiftFract α m < b₁ ∧
        a₂ < shiftFract β m ∧ shiftFract β m < b₂ →
        errDiffCNegOneRegion α β γ m ∧ shiftFract α m + shiftFract β m < 1 / 2 := by
    rcases hlt with h1 | h2
    · refine ⟨2 * α, 2 * α + (1 / 2 - (2 * α + β)) / 2, β, β + (1 / 2 - (2 * α + β)) / 2,
        by linarith [h.alpha_pos], by linarith, by linarith [h.alpha_pos, h.beta_pos, h1],
        h.beta_pos.le, by linarith, by linarith [h.alpha_pos, h.beta_lt_half], ?_⟩
      rintro m _ ⟨hu1, hu2, hv1, hv2⟩
      exact ⟨⟨by linarith [h.alpha_pos], hv1, Or.inl hu1, by linarith [h.gamma_lt_one]⟩,
        by linarith⟩
    · refine ⟨α, α + (1 / 2 - (α + 3 * β / 2)) / 2, 3 * β / 2,
        3 * β / 2 + (1 / 2 - (α + 3 * β / 2)) / 2,
        h.alpha_pos.le, by linarith, by linarith [h.alpha_lt_half, h.beta_pos],
        by linarith [h.beta_pos], by linarith, by linarith [h.alpha_pos, h.beta_lt_half, h2], ?_⟩
      rintro m _ ⟨hu1, hu2, hv1, hv2⟩
      exact ⟨⟨hu1, by linarith [h.beta_pos], Or.inr hv1, by linarith [h.gamma_lt_one]⟩,
        by linarith⟩
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, hbox_prop⟩ := hex
  let Box : ℕ → Prop := fun m ↦
    a₁ < shiftFract α m ∧ shiftFract α m < b₁ ∧ a₂ < shiftFract β m ∧ shiftFract β m < b₂
  let δ : ℝ := (b₁ - a₁) * (b₂ - a₂)
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  have hBox_lim := tendsto_shiftFract_pair_mem_Ioo hli ha₁ hab₁ hb₁ ha₂ hab₂ hb₂
  have hE1 := (hasValueDensity_iff (errorCountC α β γ) 1 (1 / 8 - α * β / 2)).mp
    (hasValueDensity_errorCountC_one h hli)
  have hB1 := tendsto_errDiffCNegOneRegion h hli
  have hγ_ne := h.gamma_pos.ne'
  have hL_eq : γ * densityTypeIIC α β γ = 1 / 4 - α * β := by
    rw [densityTypeIIC_eq h hli]; field_simp
  have hRHS : Filter.Tendsto
      (fun M : ℕ ↦
        (((Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1).card : ℝ) / (M : ℝ) +
        (((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)).card : ℝ) / (M : ℝ) -
        (((Finset.Icc 1 M).filter Box).card : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ))
      Filter.atTop (nhds (γ * densityTypeIIC α β γ - δ)) := by
    rw [hL_eq, show (1 / 4 - α * β) - δ =
      (1 / 8 - α * β / 2) + (1 / 8 - α * β / 2) - δ + 0 by ring]
    exact ((hE1.add hB1).sub hBox_lim).add (tendsto_const_div_natCast_zero 1)
  intro hLHS
  have hdiff : Filter.Tendsto
      (fun M : ℕ ↦
        ((((Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1).card : ℝ) / (M : ℝ) +
          (((Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)).card : ℝ) / (M : ℝ) -
          (((Finset.Icc 1 M).filter Box).card : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ)) -
        ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (-δ)) := by
    simpa using hRHS.sub hLHS
  obtain ⟨M, hM1, hlt0⟩ :=
    ((hdiff.eventually (Iio_mem_nhds (neg_lt_zero.mpr hδ))).and
      (Filter.eventually_ge_atTop 1)).exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let S₁ := (Finset.Icc 1 M).filter fun m ↦ errorCountC α β γ m = 1
  let S₂ := (Finset.Icc 1 M).filter (errDiffCNegOneRegion α β γ)
  let FB := (Finset.Icc 1 M).filter Box
  let X := (Finset.Icc 1 M).filter (· ∈ alg1CSet α β \ websterSet γ)
  have hFB_sub : FB ⊆ S₂ := fun m hm ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, (hbox_prop m hm.1.1 hm.2).1⟩
  have hX_sub : X ⊆ S₁ ∪ (S₂ \ FB) := fun m hm ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases mem_alg1CSet_sdiff_websterSet_imp h hm.1.1 hm.2 with he1 | ⟨hreg, hgt⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, he1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hreg⟩, fun hfb ↦ ?_⟩)
      have hlt' := (hbox_prop m hm.1.1 (Finset.mem_filter.mp hfb).2).2
      linarith
  have hcard_le : X.card + FB.card ≤ S₁.card + S₂.card := by
    have h1 : X.card ≤ S₁.card + (S₂ \ FB).card :=
      (Finset.card_le_card hX_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_sdiff_add_card_eq_card hFB_sub
    omega
  have hW_card :
      (@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card =
        countingFun (websterSet γ \ alg1CSet α β) M := by
    rw [card_filter_classical_eq, countingFun_eq_card_filter]
    exact congr_arg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  have herr_ge : (-1 : ℝ) ≤ (errorCountC α β γ M : ℝ) := by
    rcases errorCountC_mem_values h M with hv | hv | hv <;> rw [hv] <;> norm_num
  have hdiff_cnt : (countingFun (websterSet γ \ alg1CSet α β) M : ℝ) =
      (X.card : ℝ) - (errorCountC α β γ M : ℝ) := by
    have hc : (countingFun (websterSet γ \ alg1CSet α β) M : ℝ) =
        (countingFun (alg1CSet α β \ websterSet γ) M : ℝ) - (errorCountC α β γ M : ℝ) := by
      exact_mod_cast countingFun_sdiff_comm_sub_errorCountC M
    rw [hc, countingFun_eq_card_filter]
  have hcard_leR : (X.card : ℝ) + (FB.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast hcard_le
  have hle_div :
      ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ) ≤
      (S₁.card : ℝ) / (M : ℝ) + (S₂.card : ℝ) / (M : ℝ) -
        (FB.card : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) := by
    rw [hW_card, hdiff_cnt, ← add_div, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
  linarith

/-- Necessary and sufficient condition under `AbcCondition α β γ` and $\mathbb{Q}$-linear
independence of $1, \alpha, \beta$ for the set-difference density of
$W_\gamma \setminus \widetilde{W_\gamma}$ to equal $\gamma d_\gamma$. -/
theorem tendsto_websterSetC_sdiff_alg1CSet_iff {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
        (fun M : ℕ ↦
          ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
            (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
        Filter.atTop (nhds (γ * densityTypeIIC α β γ)) ↔
      1 / 2 ≤ 2 * α + β ∧ 1 / 2 ≤ α + 3 * β / 2 := by
  refine ⟨fun hT ↦ ?_, tendsto_websterSetC_sdiff_alg1CSet_of_half_le h hli⟩
  by_contra hneg
  have hlt : 2 * α + β < 1 / 2 ∨ α + 3 * β / 2 < 1 / 2 := by
    rcases not_and_or.mp hneg with h1 | h2
    · exact Or.inl (not_le.mp h1)
    · exact Or.inr (not_le.mp h2)
  exact not_tendsto_websterSetC_sdiff_alg1CSet_of_lt_half h hli hlt hT

/-- Concrete witness $\alpha = \sqrt{2} / 14$, $\beta = \sqrt{3} / 14$,
$\gamma = 1 - \sqrt{2} / 14 - \sqrt{3} / 14$ satisfying `AbcCondition α β γ`,
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$, $\gamma > 1 / 2$, $2\alpha + \beta < 1 / 2$,
and $\alpha + 3\beta / 2 < 1 / 2$. -/
theorem abcCondition_erratum2_witness :
    AbcCondition (√2 / 14) (√3 / 14) (1 - √2 / 14 - √3 / 14) ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 14, √3 / 14]) ∧
      1 / 2 < 1 - √2 / 14 - √3 / 14 ∧
      2 * (√2 / 14) + √3 / 14 < 1 / 2 ∧
      √2 / 14 + 3 * (√3 / 14) / 2 < 1 / 2 := by
  have h2_lt : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h3_lt : √3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have heq_cons : (Fin.cons (1 : ℝ) ![√2 / 14, √3 / 14] : Fin 3 → ℝ) =
      Fin.cons (1 : ℝ) ![((1 / 14 : ℚ) : ℝ) * √2, ((1 / 14 : ℚ) : ℝ) * √3] := by
    ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 14, √3 / 14]) := by
    rw [heq_cons]
    exact linearIndependent_cons_one_scaled_sqrt_two_sqrt_three (by norm_num) (by norm_num)
  obtain ⟨hα_irr, hβ_irr, hγ_irr⟩ := irrational_triple_of_linearIndependent hli
  have habc := abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr
    (by positivity) (by positivity) (by linarith) (by linarith)
  exact ⟨habc, hli, by linarith, by linarith, by linarith⟩

/-- Refutation of the unguarded set-difference density identity for $W_\gamma \setminus
\widetilde{W_\gamma}$: at $\alpha = \sqrt{2} / 14$, $\beta = \sqrt{3} / 14$,
$\gamma = 1 - \alpha - \beta$, the set-difference density does not equal $\gamma d_\gamma$. -/
theorem not_forall_tendsto_websterSetC_sdiff_alg1CSet_eq :
    ¬ ∀ α β γ : ℝ, AbcCondition α β γ →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) →
      Filter.Tendsto
        (fun M : ℕ ↦
          ((@Finset.filter ℕ (fun m : ℕ ↦ m ∈ websterSet γ ∧ m ∉ alg1CSet α β)
            (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 M)).card : ℝ) / (M : ℝ))
        Filter.atTop (nhds (γ * densityTypeIIC α β γ)) := by
  intro hall
  obtain ⟨habc, hli, _, h1, _⟩ := abcCondition_erratum2_witness
  exact not_tendsto_websterSetC_sdiff_alg1CSet_of_lt_half habc hli (Or.inl h1)
    (hall _ _ _ habc hli)

end Papers.arxiv_2006_16237
