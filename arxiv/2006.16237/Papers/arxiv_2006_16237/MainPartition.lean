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

/-!
# Perturbation Bounds and Proof of the Main Three-Part Partition Theorem

Formalizes Section 6 and Theorem 2.2 (the main partition theorem) of
`main.tex` (`arXiv:2006.16237v4`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2006_16237.errorDiffB_abs_le_one`,
  `Papers.arxiv_2006_16237.errorDiffB_mem_values`,
  `Papers.arxiv_2006_16237.errorDiffB_eq_neg_one_iff`,
  `Papers.arxiv_2006_16237.errorDiffB_eq_zero_iff`,
  `Papers.arxiv_2006_16237.errorDiffB_eq_one_iff`,
  `Papers.arxiv_2006_16237.errorDiffB_eq_pieces`: supplementary termwise discrepancy bounds
  and shifted fractional-part characterizations for $b(n) - \widetilde{b}(n)$ accompanying
  Section 6.
- `Papers.arxiv_2006_16237.mem_alg1CSet_iff_shiftFract`: exact shifted fractional-part
  characterization of membership in $\widetilde{W_\gamma}$ (Lemma 6.2).
- `Papers.arxiv_2006_16237.websterSeq_pred_le_alg1CSeq`,
  `Papers.arxiv_2006_16237.alg1CSeq_le_websterSeq_succ`,
  `Papers.arxiv_2006_16237.websterSeq_sub_one_le_alg1CSeq`,
  `Papers.arxiv_2006_16237.websterSeq_sub_one_le_alg1CSeq_int`,
  `Papers.arxiv_2006_16237.mem_websterSet_of_errorCountC_eq_neg_one`,
  `Papers.arxiv_2006_16237.mem_alg1CSet_of_errorCountC_eq_one`,
  `Papers.arxiv_2006_16237.alg1CSeq_le_websterSeq_add_one`,
  `Papers.arxiv_2006_16237.alg1CSeq_abs_sub_le_one`,
  `Papers.arxiv_2006_16237.isAlmostWebster_alg1CSeq`: order bounds comparing $\widetilde{c}(n)$
  against $c(n)$ (Lemmas 6.3–6.7) and proof that $\widetilde{c}$ is an almost Webster sequence of
  density $\gamma$.
- `Papers.arxiv_2006_16237.errorDiffC_abs_le_one`,
  `Papers.arxiv_2006_16237.errorDiffC_mem_values`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_neg_one_iff_counting`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_zero_iff_counting`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_one_iff_counting`: characterization of
  $c(n) - \widetilde{c}(n)$ in terms of $E_{\widetilde{\gamma}}(\widetilde{c}(n))$ and membership
  in $W_\gamma$ (Lemma 6.8).
- `Papers.arxiv_2006_16237.errorDiffC_eq_neg_one_iff`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_zero_iff`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_one_iff`,
  `Papers.arxiv_2006_16237.errorDiffC_eq_pieces`: explicit shifted fractional-part
  characterization of $c(n) - \widetilde{c}(n)$ at $m = \widetilde{c}(n)$ (Proposition 6.1).
- `Papers.arxiv_2006_16237.alg1_isNatPartition₃_and_almostWebster`,
  `Papers.arxiv_2006_16237.main_partition_theorem`: existence of a three-part partition of
  $\mathbb{N}_{>0}$ into one exact Webster sequence of density $\alpha$ and two almost Webster
  sequences of densities $\beta$ and $\gamma$ (Theorem 2.2).

## Source correspondence

Formalized from `main.tex` (`arXiv:2006.16237v4`):

- Supplementary second-sequence bounds accompanying Section 6: `errorDiffB_abs_le_one`,
  `errorDiffB_mem_values`, `errorDiffB_eq_neg_one_iff`, `errorDiffB_eq_zero_iff`,
  `errorDiffB_eq_one_iff`, `errorDiffB_eq_pieces`.
- Lemma 6.2: `mem_alg1CSet_iff_shiftFract`.
- Lemma 6.3: `websterSeq_pred_le_alg1CSeq`.
- Lemma 6.4: `alg1CSeq_le_websterSeq_succ`.
- Lemma 6.5: `websterSeq_sub_one_le_alg1CSeq`, `websterSeq_sub_one_le_alg1CSeq_int`.
- Lemma 6.6: `mem_websterSet_of_errorCountC_eq_neg_one`, `mem_alg1CSet_of_errorCountC_eq_one`.
- Lemma 6.7: `alg1CSeq_le_websterSeq_add_one`, `alg1CSeq_abs_sub_le_one`,
  `isAlmostWebster_alg1CSeq`.
- Lemma 6.8: `errorDiffC_abs_le_one`, `errorDiffC_mem_values`, `errorDiffC_eq_neg_one_iff_counting`,
  `errorDiffC_eq_zero_iff_counting`, `errorDiffC_eq_one_iff_counting`.
- Proposition 6.1: `errorDiffC_eq_neg_one_iff`, `errorDiffC_eq_zero_iff`,
  `errorDiffC_eq_one_iff`, `errorDiffC_eq_pieces`.
- Theorem 2.2: `alg1_isNatPartition₃_and_almostWebster`, `main_partition_theorem`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Perturbation characterization for the second sequence -/

/-- For all $\alpha, \beta \in \mathbb{R}$ and $n \in \mathbb{N}$, the difference
$b(n) - \widetilde{b}(n)$ has absolute value at most $1$. -/
theorem errorDiffB_abs_le_one (α β : ℝ) (n : ℕ) :
    |(websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ)| ≤ 1 := by
  rw [abs_sub_comm]
  exact alg1BSeq_abs_sub_le_one α β n

/-- For all $\alpha, \beta \in \mathbb{R}$ and $n \in \mathbb{N}$, the difference
$b(n) - \widetilde{b}(n)$ belongs to $\{1, -1, 0\}$. -/
theorem errorDiffB_mem_values (α β : ℝ) (n : ℕ) :
    (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = 1 ∨
      (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = -1 ∨
      (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = 0 := by
  have habs := abs_le.mp (errorDiffB_abs_le_one α β n)
  omega

/-- Characterization of $b(n) - \widetilde{b}(n) = -1$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = b(n)$. -/
theorem errorDiffB_eq_neg_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = -1 ↔
      shiftFract α (websterSeq β n) < α ∧ shiftFract β (websterSeq β n) < β / 2 := by
  have hiff := alg1BSeq_eq_add_one (α := α) h.irrational_beta h.beta_pos hn
  rcases alg1BSeq_three_cases h.irrational_alpha h.irrational_beta h.beta_pos h.beta_lt_one hn
    with ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨hu, hv, heq⟩
  · rw [heq]; exact iff_of_false (by omega) (fun hc ↦ by have := hiff.mpr hc; omega)
  · rw [heq]; exact iff_of_false (by omega) (fun hc ↦ by have := hiff.mpr hc; omega)
  · rw [heq]; exact iff_of_true (by omega) ⟨hu, hv⟩

/-- Characterization of $b(n) - \widetilde{b}(n) = 0$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = b(n)$. -/
theorem errorDiffB_eq_zero_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = 0 ↔
      α < shiftFract α (websterSeq β n) ∧ shiftFract β (websterSeq β n) < β := by
  have hm_pos : 0 < websterSeq β n := websterSeq_pos h.beta_pos hn
  rcases alg1BSeq_three_cases h.irrational_alpha h.irrational_beta h.beta_pos h.beta_lt_one hn
    with ⟨hu, hv, heq⟩ | ⟨hu, _, _, heq⟩ | ⟨hu, _, heq⟩
  · rw [heq]; exact iff_of_true (by omega) ⟨hu, hv⟩
  · rw [heq]; exact iff_of_false (by omega) (fun ⟨hu', _⟩ ↦ by linarith)
  · rw [heq]; exact iff_of_false (by omega) (fun ⟨hu', _⟩ ↦ by linarith)

/-- Characterization of $b(n) - \widetilde{b}(n) = 1$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = b(n)$. -/
theorem errorDiffB_eq_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) = 1 ↔
      shiftFract α (websterSeq β n) < α ∧ β / 2 < shiftFract β (websterSeq β n) ∧
        shiftFract β (websterSeq β n) < β := by
  have hm_pos : 0 < websterSeq β n := websterSeq_pos h.beta_pos hn
  rcases alg1BSeq_three_cases h.irrational_alpha h.irrational_beta h.beta_pos h.beta_lt_one hn
    with ⟨hu, _, heq⟩ | ⟨hu, hv1, hv2, heq⟩ | ⟨_, hv1, heq⟩
  · rw [heq]; exact iff_of_false (by omega) (fun ⟨hu', _⟩ ↦ by linarith)
  · rw [heq]; exact iff_of_true (by omega) ⟨hu, hv1, hv2⟩
  · rw [heq]; exact iff_of_false (by omega) (fun ⟨_, hv1', _⟩ ↦ by linarith)

/-- Piecewise formula for $b(n) - \widetilde{b}(n)$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = b(n)$. -/
theorem errorDiffB_eq_pieces {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq β n : ℤ) - (alg1BSeq α β n : ℤ) =
      if shiftFract α (websterSeq β n) < α ∧
          shiftFract β (websterSeq β n) < β / 2 then -1
      else if α < shiftFract α (websterSeq β n) ∧
          shiftFract β (websterSeq β n) < β then 0
      else 1 := by
  split_ifs with h1 h2
  · exact (errorDiffB_eq_neg_one_iff h hn).mpr h1
  · exact (errorDiffB_eq_zero_iff h hn).mpr h2
  · rcases errorDiffB_mem_values α β n with hval | hval | hval
    · exact hval
    · exact absurd ((errorDiffB_eq_neg_one_iff h hn).mp hval) h1
    · exact absurd ((errorDiffB_eq_zero_iff h hn).mp hval) h2

/-! ### Shifted fractional-part membership criterion for the third part -/

/-- Exact shifted fractional-part criterion for membership in $\widetilde{W_\gamma}$ for $n \ge 1$.
-/
theorem mem_alg1CSet_iff_shiftFract {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    n ∈ alg1CSet α β ↔
      α < shiftFract α n ∧ β < shiftFract β n ∧
        (shiftFract α n < 1 - α ∨ shiftFract β n < 1 - β / 2) ∧
        (2 * α < shiftFract α n ∨ 3 * β / 2 < shiftFract β n) := by
  rw [alg1CSet_eq_alg2CSet h, mem_alg2CSet_iff, mem_alg2ASet_iff, mem_alg2BSet_iff]
  have hn_pos : 0 < n := hn
  have hne_u1 := shiftFract_ne_alpha h.irrational_alpha n
  have hne_v1 := shiftFract_ne_alpha h.irrational_beta n
  have hne_u2 := shiftFract_ne_one_sub_alpha h.irrational_alpha n
  have hne_v2 := shiftFract_ne_one_sub_half_alpha h.irrational_beta n
  have hne_u3 := shiftFract_ne_two_alpha h.irrational_alpha n
  have hne_v3 := shiftFract_ne_three_halves_alpha h.irrational_beta n
  constructor
  · rintro ⟨_, hnotA, hnotB⟩
    have hu : α < shiftFract α n :=
      lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnotA ⟨hn_pos, hlt⟩) hne_u1.symm
    have hv : β < shiftFract β n :=
      lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnotB ⟨hn_pos, Or.inl ⟨hu, hlt⟩⟩) hne_v1.symm
    have hor1 : shiftFract α n < 1 - α ∨ shiftFract β n < 1 - β / 2 := by
      by_contra hneg; push Not at hneg
      exact hnotB ⟨hn_pos, Or.inr (Or.inl
        ⟨lt_of_le_of_ne hneg.1 hne_u2.symm, lt_of_le_of_ne hneg.2 hne_v2.symm⟩)⟩
    have hor2 : 2 * α < shiftFract α n ∨ 3 * β / 2 < shiftFract β n := by
      by_contra hneg; push Not at hneg
      exact hnotB ⟨hn_pos, Or.inr (Or.inr
        ⟨hu, lt_of_le_of_ne hneg.1 hne_u3, hv, lt_of_le_of_ne hneg.2 hne_v3⟩)⟩
    exact ⟨hu, hv, hor1, hor2⟩
  · rintro ⟨hu, hv, hor1, hor2⟩
    refine ⟨hn_pos, fun ⟨_, hlt⟩ ↦ by linarith, ?_⟩
    rintro ⟨_, ⟨_, hlt⟩ | ⟨hu1, hv1⟩ | ⟨_, hu2, _, hv2⟩⟩
    · linarith
    · rcases hor1 with h1 | h1 <;> linarith
    · rcases hor2 with h2 | h2 <;> linarith

/-! ### Order bounds between the third sequence and the exact Webster sequence -/

/-- Coarse lower bound $c(n - 1) \le \widetilde{c}(n)$ for $n \ge 1$. -/
theorem websterSeq_pred_le_alg1CSeq {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    websterSeq γ (n - 1) ≤ alg1CSeq α β n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · by_contra hlt; push Not at hlt
    have hn1_pos : 0 < n - 1 := by omega
    have hc_pos : 0 < websterSeq γ (n - 1) := websterSeq_pos h.gamma_pos hn1_pos
    set k : ℕ := websterSeq γ (n - 1) - 1
    have hct_le : alg1CSeq α β n ≤ k := by omega
    have hcnt_ct : countingFun (alg1CSet α β) (alg1CSeq α β n) = n :=
      countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
        (alg1CSeq_image_eq h) n
    have hle_cnt : n ≤ countingFun (alg1CSet α β) k :=
      hcnt_ct ▸ countingFun_mono (alg1CSet α β) hct_le
    have hmem_c : websterSeq γ (n - 1) ∈ websterSet γ :=
      (mem_websterSet_iff).mpr ⟨n - 1, hn1_pos, rfl⟩
    have hcnt_c_succ :
        countingFun (websterSet γ) (websterSeq γ (n - 1)) =
          countingFun (websterSet γ) k + 1 :=
      (mem_iff_countingFun_eq_succ_of_strictMono
        (websterSeq_strictMono h.gamma_pos h.gamma_lt_one) (websterSeq_zero γ)
        (websterSet_def γ).symm (websterSeq γ (n - 1))).mp hmem_c
    have hcnt_c : countingFun (websterSet γ) (websterSeq γ (n - 1)) = n - 1 :=
      countingFun_eq_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
        (websterSeq_zero γ) (websterSet_def γ).symm (n - 1)
    have herr := errorCountC_def α β γ k
    rcases errorCountC_mem_values h k with he | he | he <;> omega

/-- Coarse upper bound $\widetilde{c}(n) \le c(n + 1)$ for $n \ge 1$. -/
theorem alg1CSeq_le_websterSeq_succ {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    alg1CSeq α β n ≤ websterSeq γ (n + 1) := by
  by_contra hgt; push Not at hgt
  set m : ℕ := alg1CSeq α β n
  have hm_mem : m ∈ alg1CSet α β := alg1CSeq_mem h hn
  have hm_le : websterSeq γ (n + 1) ≤ m - 1 := by omega
  have hcnt_m : countingFun (alg1CSet α β) m = n :=
    countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) n
  have hcnt_pred : countingFun (alg1CSet α β) m = countingFun (alg1CSet α β) (m - 1) + 1 :=
    (mem_iff_countingFun_eq_succ_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) m).mp hm_mem
  have hmono : countingFun (alg1CSet α β) (websterSeq γ (n + 1)) ≤
      countingFun (alg1CSet α β) (m - 1) :=
    countingFun_mono (alg1CSet α β) hm_le
  have hcnt_c : countingFun (websterSet γ) (websterSeq γ (n + 1)) = n + 1 :=
    countingFun_eq_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
      (websterSeq_zero γ) (websterSet_def γ).symm (n + 1)
  have herr := errorCountC_def α β γ (websterSeq γ (n + 1))
  rcases errorCountC_mem_values h (websterSeq γ (n + 1)) with he | he | he <;> omega

private lemma websterSeq_sub_one_le_alg1CSeq_of_half_lt {α β γ : ℝ} (h : AbcCondition α β γ)
    (hγ_gt : 1 / 2 < γ) {n : ℕ} (hn : 1 ≤ n) :
    websterSeq γ n - 1 ≤ alg1CSeq α β n := by
  by_contra hlt; push Not at hlt
  have hct_pos : 0 < alg1CSeq α β n := alg1CSet_subset_Ioi α β (alg1CSeq_mem h hn)
  have hcn_ge3 : 3 ≤ websterSeq γ n := by omega
  have hn_ge2 : 2 ≤ n := by
    by_contra hn1
    have hn_eq : n = 1 := by omega
    subst hn_eq
    have hc1 : websterSeq γ 1 ≤ 1 := by
      rw [websterSeq_of_pos γ Nat.one_pos]
      exact Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact ((div_lt_one h.gamma_pos).mpr
        (by norm_num; linarith)).le)
    omega
  have hn1_pos : 0 < n - 1 := by omega
  have hinv_lo : 1 < 1 / γ := (one_lt_div h.gamma_pos).mpr h.gamma_lt_one
  have hinv_hi : 1 / γ < 2 := (div_lt_iff₀ h.gamma_pos).mpr (by linarith)
  have hfl_one : ⌊1 / γ⌋₊ = 1 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by exact_mod_cast hinv_lo.le, by exact_mod_cast hinv_hi⟩
  have hfr_mul : Int.fract (1 / γ) * γ = 1 - γ := by
    have hfl_int : ⌊(1 / γ : ℝ)⌋ = 1 := by
      have hcast := Int.natCast_floor_eq_floor (by positivity : 0 ≤ 1 / γ)
      rw [hfl_one] at hcast
      exact hcast.symm
    have hfr : Int.fract (1 / γ) = 1 / γ - 1 := by
      rw [Int.fract, hfl_int, Int.cast_one]
    rw [hfr, sub_mul, one_div_mul_cancel h.gamma_pos.ne', one_mul]
  have hgap_or := websterSeq_succ_eq_add_floor_or_add_one h.irrational_gamma h.gamma_pos
    h.gamma_lt_one hn1_pos
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hfl_one] at hgap_or
  have hc_pred_le : websterSeq γ (n - 1) ≤ alg1CSeq α β n := websterSeq_pred_le_alg1CSeq h hn
  have hlong_gap : websterSeq γ n = websterSeq γ (n - 1) + 2 := by
    rcases hgap_or with hg | hg <;> omega
  have hct_eq : alg1CSeq α β n = websterSeq γ (n - 1) := by omega
  set m : ℕ := websterSeq γ (n - 1)
  have hm_pos : 0 < m := websterSeq_pos h.gamma_pos hn1_pos
  have hcnt_ct : countingFun (alg1CSet α β) m = n := by
    rw [← hct_eq]
    exact countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) n
  have hcnt_c : countingFun (websterSet γ) m = n - 1 :=
    countingFun_eq_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
      (websterSeq_zero γ) (websterSet_def γ).symm (n - 1)
  have herr_one : errorCountC α β γ m = 1 := by
    rw [errorCountC_def, hcnt_ct, hcnt_c]; omega
  obtain ⟨⟨huv_lo, huv_hi⟩, _⟩ := (errorCountC_eq_one_iff h m).mp herr_one
  have hwm_lt : shiftFract γ m < 1 - γ := by
    rw [← hfr_mul]
    exact (websterSet_gap_long_iff h.irrational_gamma h.gamma_pos h.gamma_lt_one hm_pos).mp
      ⟨(mem_websterSet_iff).mpr ⟨n - 1, hn1_pos, rfl⟩,
        n - 1, hn1_pos, rfl, by rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hfl_one]; omega⟩
  have hfr_uv : Int.fract (shiftFract α m + shiftFract β m - 1 / 2) =
      shiftFract α m + shiftFract β m - 3 / 2 := by
    rw [show shiftFract α m + shiftFract β m - 1 / 2 =
        ((1 : ℤ) : ℝ) + (shiftFract α m + shiftFract β m - 3 / 2) by push_cast; ring,
      Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma m, hfr_uv] at hwm_lt
  linarith

private lemma websterSeq_sub_one_le_alg1CSeq_of_lt_half {α β γ : ℝ} (h : AbcCondition α β γ)
    (hγ_lt : γ < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    websterSeq γ n - 1 ≤ alg1CSeq α β n := by
  by_contra hlt; push Not at hlt
  have hct_pos : 0 < alg1CSeq α β n := alg1CSet_subset_Ioi α β (alg1CSeq_mem h hn)
  have hcn_ge3 : 3 ≤ websterSeq γ n := by omega
  set m' : ℕ := websterSeq γ n - 2
  have hm'_eq : m' + 2 = websterSeq γ n := by omega
  have hct_le : alg1CSeq α β n ≤ m' := by omega
  have hcnt_c_m' : countingFun (websterSet γ) m' = n - 1 := by
    have hlt_n : countingFun (websterSet γ) m' < n :=
      (countingFun_lt_iff_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
        (websterSeq_zero γ) (websterSet_def γ).symm n m').mpr (by omega)
    rcases eq_or_lt_of_le hn with rfl | hn2
    · omega
    · have hn1_pos : 0 < n - 1 := by omega
      have h2le : (2 : ℝ) ≤ 1 / γ := (le_div_iff₀ h.gamma_pos).mpr (by linarith)
      have h2fl : 2 ≤ ⌊1 / γ⌋₊ := Nat.le_floor (by exact_mod_cast h2le)
      have hgap := websterSeq_succ_eq_add_floor_or_add_one h.irrational_gamma h.gamma_pos
        h.gamma_lt_one hn1_pos
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hgap
      have hpred_le : websterSeq γ (n - 1) ≤ m' := by
        rcases hgap with hg | hg <;> omega
      have hge_pred : n - 1 ≤ countingFun (websterSet γ) m' :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
          (websterSeq_zero γ) (websterSet_def γ).symm (n - 1) m').mp hpred_le
      omega
  have hcnt_ct : n ≤ countingFun (alg1CSet α β) m' := by
    have h1 := countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) n
    exact h1 ▸ countingFun_mono (alg1CSet α β) hct_le
  have herr_one : errorCountC α β γ m' = 1 := by
    have herr := errorCountC_def α β γ m'
    rcases errorCountC_mem_values h m' with he | he | he <;> omega
  obtain ⟨⟨huv_lo, huv_hi⟩, hor⟩ := (errorCountC_eq_one_iff h m').mp herr_one
  have hmem_m2 : m' + 2 ∈ websterSet γ :=
    hm'_eq.symm ▸ (mem_websterSet_iff).mpr ⟨n, hn, rfl⟩
  have hw_lt : shiftFract γ (m' + 2) < γ :=
    (mem_websterSet_iff_shiftFract h.gamma_pos h.gamma_lt_one (by omega : 0 < m' + 2)).mp hmem_m2
  have hu2 : shiftFract α (m' + 2) =
      shiftFract α m' + 2 * α - (carryDelta (shiftFract α m') (2 * α) : ℝ) := by
    have hadd := fract_add_eq ((m' : ℝ) * α + 1 / 2) (2 * α)
    have hf2a : Int.fract (2 * α) = 2 * α :=
      Int.fract_eq_self.mpr ⟨by linarith [h.alpha_pos], by linarith [h.alpha_lt_half]⟩
    rw [show ((m' : ℝ) * α + 1 / 2) + 2 * α = ((m' + 2 : ℕ) : ℝ) * α + 1 / 2 by push_cast; ring,
      ← shiftFract_def α (m' + 2), ← shiftFract_def α m', hf2a] at hadd
    exact hadd
  have hv2 : shiftFract β (m' + 2) =
      shiftFract β m' + 2 * β - (carryDelta (shiftFract β m') (2 * β) : ℝ) := by
    have hadd := fract_add_eq ((m' : ℝ) * β + 1 / 2) (2 * β)
    have hf2b : Int.fract (2 * β) = 2 * β :=
      Int.fract_eq_self.mpr ⟨by linarith [h.beta_pos], by linarith [h.beta_lt_half]⟩
    rw [show ((m' : ℝ) * β + 1 / 2) + 2 * β = ((m' + 2 : ℕ) : ℝ) * β + 1 / 2 by push_cast; ring,
      ← shiftFract_def β (m' + 2), ← shiftFract_def β m', hf2b] at hadd
    exact hadd
  have hfr_m2 : Int.fract (shiftFract α (m' + 2) + shiftFract β (m' + 2) - 1 / 2) =
      shiftFract α m' + shiftFract β m' - 2 * γ - 1 / 2 := by
    have hshift : shiftFract α (m' + 2) + shiftFract β (m' + 2) - 1 / 2 =
        ((2 - carryDelta (shiftFract α m') (2 * α) -
            carryDelta (shiftFract β m') (2 * β) : ℤ) : ℝ) +
          (shiftFract α m' + shiftFract β m' - 2 * γ - 1 / 2) := by
      rw [hu2, hv2]; push_cast; linarith [h.sum_eq_one]
    rw [hshift, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr
      ⟨by linarith [h.quarter_lt_gamma], by linarith [h.quarter_lt_gamma]⟩
  rw [shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma (m' + 2), hfr_m2] at hw_lt
  have huv_gt : 3 / 2 + γ < shiftFract α m' + shiftFract β m' := by linarith
  rcases hor with hu_lt | hv_lt
  · linarith [shiftFract_lt_one β m', h.sum_eq_one, h.beta_lt_half]
  · linarith [shiftFract_lt_one α m', h.half_lt_gamma_add_half_beta]

/-- Sharp lower bound $c(n) - 1 \le \widetilde{c}(n)$ in $\mathbb{N}$ for $n \ge 1$. -/
theorem websterSeq_sub_one_le_alg1CSeq {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    websterSeq γ n - 1 ≤ alg1CSeq α β n := by
  have hne : γ ≠ 1 / 2 := by
    simpa using h.irrational_gamma.ne_rat (1 / 2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact websterSeq_sub_one_le_alg1CSeq_of_lt_half h hlt hn
  · exact websterSeq_sub_one_le_alg1CSeq_of_half_lt h hgt hn

/-- Sharp lower bound $(c(n) : \mathbb{Z}) - 1 \le (\widetilde{c}(n) : \mathbb{Z})$ for $n \ge 1$.
-/
theorem websterSeq_sub_one_le_alg1CSeq_int {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - 1 ≤ (alg1CSeq α β n : ℤ) := by
  have hc_pos : 0 < websterSeq γ n := websterSeq_pos h.gamma_pos hn
  have hle := websterSeq_sub_one_le_alg1CSeq h hn
  omega

/-- Whenever $E_{\widetilde{\gamma}}(n) = -1$, the index $n$ belongs to $W_\gamma$. -/
theorem mem_websterSet_of_errorCountC_eq_neg_one {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (heq : errorCountC α β γ n = -1) : n ∈ websterSet γ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at heq
  obtain ⟨⟨huv_lo, huv_hi⟩, hor⟩ := (errorCountC_eq_neg_one_iff h n).mp heq
  rw [mem_websterSet_iff_shiftFract h.gamma_pos h.gamma_lt_one hn_pos,
    shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma n]
  have hfr : Int.fract (shiftFract α n + shiftFract β n - 1 / 2) =
      shiftFract α n + shiftFract β n + 1 / 2 := by
    rw [show shiftFract α n + shiftFract β n - 1 / 2 =
        ((-1 : ℤ) : ℝ) + (shiftFract α n + shiftFract β n + 1 / 2) by push_cast; ring,
      Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr]
  have hu0 := shiftFract_pos_of_irrational h.irrational_alpha n
  have hv0 := shiftFract_pos_of_irrational h.irrational_beta n
  rcases hor with hu | hv
  · linarith [h.sum_eq_one, h.beta_lt_half]
  · linarith [h.sum_eq_one, h.alpha_add_half_beta_lt_half]

/-- Whenever $E_{\widetilde{\gamma}}(n) = 1$, the index $n$ belongs to $\widetilde{W_\gamma}$. -/
theorem mem_alg1CSet_of_errorCountC_eq_one {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (heq : errorCountC α β γ n = 1) : n ∈ alg1CSet α β := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at heq
  obtain ⟨⟨huv_lo, huv_hi⟩, hor⟩ := (errorCountC_eq_one_iff h n).mp heq
  rw [mem_alg1CSet_iff_shiftFract h hn]
  have hu1 := shiftFract_lt_one α n
  have hv1 := shiftFract_lt_one β n
  refine ⟨by linarith [h.alpha_lt_half], by linarith [h.beta_lt_half], hor, ?_⟩
  by_contra hneg; push Not at hneg
  linarith [h.sum_eq_one, h.alpha_lt_half, h.quarter_lt_gamma]

/-- Sharp upper bound $\widetilde{c}(n) \le c(n) + 1$ for $n \ge 1$. -/
theorem alg1CSeq_le_websterSeq_add_one {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    alg1CSeq α β n ≤ websterSeq γ n + 1 := by
  by_contra hgt; push Not at hgt
  set m : ℕ := alg1CSeq α β n
  have hm_mem : m ∈ alg1CSet α β := alg1CSeq_mem h hn
  have hc1_le : websterSeq γ n + 1 ≤ m - 1 := by omega
  have hcnt_m : countingFun (alg1CSet α β) m = n :=
    countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) n
  have hcnt_pred : countingFun (alg1CSet α β) m = countingFun (alg1CSet α β) (m - 1) + 1 :=
    (mem_iff_countingFun_eq_succ_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) m).mp hm_mem
  have hmono_ct : countingFun (alg1CSet α β) (websterSeq γ n + 1) ≤
      countingFun (alg1CSet α β) (m - 1) :=
    countingFun_mono (alg1CSet α β) hc1_le
  have hcnt_c_eq : countingFun (websterSet γ) (websterSeq γ n) = n :=
    countingFun_eq_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
      (websterSeq_zero γ) (websterSet_def γ).symm n
  have hmono_c : n ≤ countingFun (websterSet γ) (websterSeq γ n + 1) := by
    have hle := countingFun_mono (websterSet γ) (Nat.le_succ (websterSeq γ n))
    rw [hcnt_c_eq] at hle
    exact hle
  have herr_def := errorCountC_def α β γ (websterSeq γ n + 1)
  have herr_neg_one : errorCountC α β γ (websterSeq γ n + 1) = -1 := by
    rcases errorCountC_mem_values h (websterSeq γ n + 1) with he | he | he <;> omega
  have hcnt_c1_eq : countingFun (websterSet γ) (websterSeq γ n + 1) = n := by omega
  have hmem_c1 : websterSeq γ n + 1 ∈ websterSet γ :=
    mem_websterSet_of_errorCountC_eq_neg_one h herr_neg_one
  have hsucc_eq := countingFun_succ_of_mem hmem_c1
  omega

/-- Every term of `alg1CSeq α β` differs from `websterSeq γ` by at most $1$. -/
theorem alg1CSeq_abs_sub_le_one {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlo := websterSeq_sub_one_le_alg1CSeq_int h hn
    have hhi := alg1CSeq_le_websterSeq_add_one h hn
    rw [abs_le]
    omega

/-- Under `AbcCondition α β γ`, `alg1CSeq α β` is an almost Webster sequence of density $\gamma$. -/
theorem isAlmostWebster_alg1CSeq {α β γ : ℝ} (h : AbcCondition α β γ) :
    IsAlmostWebster γ (alg1CSeq α β) :=
  (isAlmostWebster_def γ (alg1CSeq α β)).mpr
    ⟨alg1CSeq_strictMono h, alg1CSeq_zero α β, fun n _ ↦ alg1CSeq_abs_sub_le_one h n⟩

/-! ### Counting-error and shifted fractional-part characterizations of $c(n) - \widetilde{c}(n)$ -/

/-- For all $n \in \mathbb{N}$, $|c(n) - \widetilde{c}(n)| \le 1$. -/
theorem errorDiffC_abs_le_one {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    |(websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ)| ≤ 1 := by
  rw [abs_sub_comm]
  exact alg1CSeq_abs_sub_le_one h n

/-- For all $n \in \mathbb{N}$, $c(n) - \widetilde{c}(n)$ takes values only in $\{1, -1, 0\}$. -/
theorem errorDiffC_mem_values {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 1 ∨
      (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = -1 ∨
      (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 0 := by
  have habs := abs_le.mp (errorDiffC_abs_le_one h n)
  omega

private lemma errorDiffC_counting_cases {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    let m := alg1CSeq α β n
    let d := (websterSeq γ n : ℤ) - (m : ℤ)
    (d = 1 → m ∈ alg1CSet α β ∧ errorCountC α β γ m = 1) ∧
      (d = 0 → m ∈ alg1CSet α β ∧ errorCountC α β γ m = 0 ∧ m ∈ websterSet γ) ∧
      (d = -1 → m ∈ alg1CSet α β ∧
        (errorCountC α β γ m = -1 ∨ (errorCountC α β γ m = 0 ∧ m ∉ websterSet γ))) := by
  set m : ℕ := alg1CSeq α β n
  set m' : ℕ := websterSeq γ n
  have hm_mem : m ∈ alg1CSet α β := alg1CSeq_mem h hn
  have hm'_mem : m' ∈ websterSet γ := (mem_websterSet_iff).mpr ⟨n, hn, rfl⟩
  have hcnt_ct : countingFun (alg1CSet α β) m = n :=
    countingFun_eq_of_strictMono (alg1CSeq_strictMono h) (alg1CSeq_zero α β)
      (alg1CSeq_image_eq h) n
  have hcnt_c : countingFun (websterSet γ) m' = n :=
    countingFun_eq_of_strictMono (websterSeq_strictMono h.gamma_pos h.gamma_lt_one)
      (websterSeq_zero γ) (websterSet_def γ).symm n
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hm'_eq : m' = m + 1 := by omega
    have hsucc := countingFun_succ_of_mem (hm'_eq ▸ hm'_mem)
    rw [← hm'_eq, hcnt_c] at hsucc
    exact ⟨hm_mem, by rw [errorCountC_def, hcnt_ct]; omega⟩
  · intro hd
    have hm'_eq : m' = m := by omega
    rw [hm'_eq] at hcnt_c hm'_mem
    exact ⟨hm_mem, by rw [errorCountC_def, hcnt_ct, hcnt_c]; omega, hm'_mem⟩
  · intro hd
    have hm_eq : m = m' + 1 := by omega
    refine ⟨hm_mem, ?_⟩
    by_cases hw : m ∈ websterSet γ
    · left
      have hsucc := countingFun_succ_of_mem (hm_eq ▸ hw)
      rw [← hm_eq, hcnt_c] at hsucc
      rw [errorCountC_def, hcnt_ct, hsucc]; omega
    · right
      have hsucc := countingFun_succ_of_notMem (hm_eq ▸ hw)
      rw [← hm_eq, hcnt_c] at hsucc
      exact ⟨by rw [errorCountC_def, hcnt_ct, hsucc]; omega, hw⟩

/-- Characterization of $c(n) - \widetilde{c}(n) = -1$ for $n \ge 1$ via
$E_{\widetilde{\gamma}}(m)$ and $W_\gamma$ at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_neg_one_iff_counting {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = -1 ↔
      alg1CSeq α β n ∈ alg1CSet α β ∧
        (errorCountC α β γ (alg1CSeq α β n) = -1 ∨
          (errorCountC α β γ (alg1CSeq α β n) = 0 ∧ alg1CSeq α β n ∉ websterSet γ)) := by
  obtain ⟨h1, h0, hm1⟩ := errorDiffC_counting_cases h hn
  constructor
  · exact hm1
  · rintro ⟨_, he | ⟨he, hnotw⟩⟩
    · rcases errorDiffC_mem_values h n with hv | hv | hv
      · have := (h1 hv).2; omega
      · exact hv
      · have := (h0 hv).2.1; omega
    · rcases errorDiffC_mem_values h n with hv | hv | hv
      · have := (h1 hv).2; omega
      · exact hv
      · exact absurd (h0 hv).2.2 hnotw

/-- Characterization of $c(n) - \widetilde{c}(n) = 0$ for $n \ge 1$ via
$E_{\widetilde{\gamma}}(m)$ and $W_\gamma$ at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_zero_iff_counting {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 0 ↔
      alg1CSeq α β n ∈ alg1CSet α β ∧
        errorCountC α β γ (alg1CSeq α β n) = 0 ∧
        alg1CSeq α β n ∈ websterSet γ := by
  obtain ⟨h1, h0, hm1⟩ := errorDiffC_counting_cases h hn
  constructor
  · exact h0
  · rintro ⟨_, he, hw⟩
    rcases errorDiffC_mem_values h n with hv | hv | hv
    · have := (h1 hv).2; omega
    · rcases (hm1 hv).2 with he' | ⟨_, hnotw⟩
      · omega
      · exact absurd hw hnotw
    · exact hv

/-- Characterization of $c(n) - \widetilde{c}(n) = 1$ for $n \ge 1$ via
$E_{\widetilde{\gamma}}(m)$ at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_one_iff_counting {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ}
    (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 1 ↔
      alg1CSeq α β n ∈ alg1CSet α β ∧ errorCountC α β γ (alg1CSeq α β n) = 1 := by
  obtain ⟨h1, h0, hm1⟩ := errorDiffC_counting_cases h hn
  constructor
  · exact h1
  · rintro ⟨_, he⟩
    rcases errorDiffC_mem_values h n with hv | hv | hv
    · exact hv
    · rcases (hm1 hv).2 with he' | ⟨he', _⟩ <;> omega
    · have := (h0 hv).2.1; omega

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

/-- Characterization of $c(n) - \widetilde{c}(n) = -1$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_neg_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = -1 ↔
      α < shiftFract α (alg1CSeq α β n) ∧ β < shiftFract β (alg1CSeq α β n) ∧
        (2 * α < shiftFract α (alg1CSeq α β n) ∨
          3 * β / 2 < shiftFract β (alg1CSeq α β n)) ∧
        shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) < 3 / 2 - γ := by
  rw [errorDiffC_eq_neg_one_iff_counting h hn]
  set m : ℕ := alg1CSeq α β n
  have hm_mem : m ∈ alg1CSet α β := alg1CSeq_mem h hn
  have hm_pos : 0 < m := alg1CSet_subset_Ioi α β hm_mem
  obtain ⟨hu, hv, _, hor2⟩ := (mem_alg1CSet_iff_shiftFract h hm_pos).mp hm_mem
  constructor
  · rintro ⟨_, he | ⟨he0, hnotw⟩⟩
    · obtain ⟨⟨_, hlt_half⟩, _⟩ := (errorCountC_eq_neg_one_iff h m).mp he
      exact ⟨hu, hv, hor2, by linarith [h.gamma_lt_one]⟩
    · obtain ⟨hlo, hhi⟩ := (errorCountC_eq_zero_iff_of_mem_alg1CSet h hm_mem).mp he0
      exact ⟨hu, hv, hor2, (notMem_websterSet_gamma_iff_of_mid h hm_pos hlo hhi).mp hnotw⟩
  · rintro ⟨_, _, _, huv_lt⟩
    refine ⟨hm_mem, ?_⟩
    have hu0 := shiftFract_pos_of_irrational h.irrational_alpha m
    have hv0 := shiftFract_pos_of_irrational h.irrational_beta m
    rcases lt_or_gt_of_ne (shiftFract_add_ne_one_half h.irrational_alpha_add_beta m)
      with hlt_half | hgt_half
    · left
      exact (errorCountC_eq_neg_one_iff h m).mpr ⟨⟨by linarith, hlt_half⟩, Or.inl hu⟩
    · right
      have hhi : shiftFract α m + shiftFract β m < 3 / 2 := by linarith [h.gamma_pos]
      exact ⟨(errorCountC_eq_zero_iff_of_mem_alg1CSet h hm_mem).mpr ⟨hgt_half, hhi⟩,
        (notMem_websterSet_gamma_iff_of_mid h hm_pos hgt_half hhi).mpr huv_lt⟩

/-- Characterization of $c(n) - \widetilde{c}(n) = 0$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_zero_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 0 ↔
      α < shiftFract α (alg1CSeq α β n) ∧ β < shiftFract β (alg1CSeq α β n) ∧
        3 / 2 - γ < shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) ∧
        shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) < 3 / 2 := by
  rw [errorDiffC_eq_zero_iff_counting h hn]
  set m : ℕ := alg1CSeq α β n
  have hm_mem : m ∈ alg1CSet α β := alg1CSeq_mem h hn
  have hm_pos : 0 < m := alg1CSet_subset_Ioi α β hm_mem
  obtain ⟨hu, hv, _, _⟩ := (mem_alg1CSet_iff_shiftFract h hm_pos).mp hm_mem
  constructor
  · rintro ⟨_, he0, hw⟩
    obtain ⟨hlo, hhi⟩ := (errorCountC_eq_zero_iff_of_mem_alg1CSet h hm_mem).mp he0
    exact ⟨hu, hv, (mem_websterSet_gamma_iff_of_mid h hm_pos hlo hhi).mp hw, hhi⟩
  · rintro ⟨_, _, huv_lo, huv_hi⟩
    have hgt_half : 1 / 2 < shiftFract α m + shiftFract β m := by linarith [h.gamma_lt_one]
    exact ⟨hm_mem,
      (errorCountC_eq_zero_iff_of_mem_alg1CSet h hm_mem).mpr ⟨hgt_half, huv_hi⟩,
      (mem_websterSet_gamma_iff_of_mid h hm_pos hgt_half huv_hi).mpr huv_lo⟩

/-- Characterization of $c(n) - \widetilde{c}(n) = 1$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) = 1 ↔
      3 / 2 < shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) ∧
        shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) < 2 ∧
        (shiftFract α (alg1CSeq α β n) < 1 - α ∨
          shiftFract β (alg1CSeq α β n) < 1 - β / 2) := by
  rw [errorDiffC_eq_one_iff_counting h hn, errorCountC_eq_one_iff h (alg1CSeq α β n)]
  have hm_mem : alg1CSeq α β n ∈ alg1CSet α β := alg1CSeq_mem h hn
  constructor
  · rintro ⟨_, ⟨hlo, hhi⟩, hor⟩; exact ⟨hlo, hhi, hor⟩
  · rintro ⟨hlo, hhi, hor⟩; exact ⟨hm_mem, ⟨hlo, hhi⟩, hor⟩

/-- Piecewise formula for $c(n) - \widetilde{c}(n)$ for $n \ge 1$ in terms of the shifted
fractional parts at $m = \widetilde{c}(n)$. -/
theorem errorDiffC_eq_pieces {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 1 ≤ n) :
    (websterSeq γ n : ℤ) - (alg1CSeq α β n : ℤ) =
      if α < shiftFract α (alg1CSeq α β n) ∧ β < shiftFract β (alg1CSeq α β n) ∧
          (2 * α < shiftFract α (alg1CSeq α β n) ∨
            3 * β / 2 < shiftFract β (alg1CSeq α β n)) ∧
          shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) < 3 / 2 - γ then -1
      else if α < shiftFract α (alg1CSeq α β n) ∧ β < shiftFract β (alg1CSeq α β n) ∧
          3 / 2 - γ < shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) ∧
          shiftFract α (alg1CSeq α β n) + shiftFract β (alg1CSeq α β n) < 3 / 2 then 0
      else 1 := by
  split_ifs with h1 h2
  · exact (errorDiffC_eq_neg_one_iff h hn).mpr h1
  · exact (errorDiffC_eq_zero_iff h hn).mpr h2
  · rcases errorDiffC_mem_values h n with hval | hval | hval
    · exact hval
    · exact absurd ((errorDiffC_eq_neg_one_iff h hn).mp hval) h1
    · exact absurd ((errorDiffC_eq_zero_iff h hn).mp hval) h2

/-! ### Main three-part partition theorem -/

/-- Explicit partition guarantee for the sequences `websterSeq α`, `alg1BSeq α β`, and
`alg1CSeq α β`: their positive-index images partition $\mathbb{N}_{>0}$, `websterSeq α` is strictly
increasing with `websterSeq α 0 = 0`, and `alg1BSeq α β` and `alg1CSeq α β` are almost Webster
sequences of densities $\beta$ and $\gamma$. -/
theorem alg1_isNatPartition₃_and_almostWebster {α β γ : ℝ} (h : AbcCondition α β γ) :
    IsNatPartition₃ (websterSeq α '' Set.Ioi 0) (alg1BSeq α β '' Set.Ioi 0)
        (alg1CSeq α β '' Set.Ioi 0) ∧
      StrictMono (websterSeq α) ∧ websterSeq α 0 = 0 ∧
      IsAlmostWebster β (alg1BSeq α β) ∧ IsAlmostWebster γ (alg1CSeq α β) := by
  rw [← websterSet_def, ← alg1BSet_def, alg1CSeq_image_eq h]
  exact ⟨isNatPartition₃_alg1 h, websterSeq_strictMono h.alpha_pos h.alpha_lt_one,
    websterSeq_zero α, isAlmostWebster_alg1BSeq α h.beta_pos h.beta_lt_half,
    isAlmostWebster_alg1CSeq h⟩

/-- Main Partition Theorem: for any density triple $(\alpha, \beta, \gamma)$ satisfying
`AbcCondition α β γ`, there exist strictly increasing sequences $\widetilde{a}, \widetilde{b},
\widetilde{c} : \mathbb{N} \to \mathbb{N}$ sending $0 \mapsto 0$ whose positive-index images
partition $\mathbb{N}_{>0}$, such that $\widetilde{a}$ equals the exact Webster sequence of density
$\alpha$, while $\widetilde{b}$ and $\widetilde{c}$ are almost Webster sequences of densities
$\beta$ and $\gamma$. -/
theorem main_partition_theorem {α β γ : ℝ} (h : AbcCondition α β γ) :
    ∃ aSeq bSeq cSeq : ℕ → ℕ,
      StrictMono aSeq ∧ StrictMono bSeq ∧ StrictMono cSeq ∧
      aSeq 0 = 0 ∧ bSeq 0 = 0 ∧ cSeq 0 = 0 ∧
      IsNatPartition₃ (aSeq '' Set.Ioi 0) (bSeq '' Set.Ioi 0) (cSeq '' Set.Ioi 0) ∧
      (∀ n, aSeq n = websterSeq α n) ∧
      IsAlmostWebster β bSeq ∧ IsAlmostWebster γ cSeq := by
  obtain ⟨hpart, hsmA, h0A, halmB, halmC⟩ := alg1_isNatPartition₃_and_almostWebster h
  exact ⟨websterSeq α, alg1BSeq α β, alg1CSeq α β, hsmA, halmB.strictMono, halmC.strictMono,
    h0A, halmB.zero_eq, halmC.zero_eq, hpart, fun _ ↦ rfl, halmB, halmC⟩

end Papers.arxiv_2006_16237
