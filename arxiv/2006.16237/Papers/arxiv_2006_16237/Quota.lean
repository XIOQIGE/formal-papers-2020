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

/-!
# Error Counting Functions and the Quota Condition

Formalizes Section 5 (`Proof of Proposition 2.6`) and Remark 2.7 (the quota condition) of
`main.tex` (`arXiv:2006.16237v4`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 5 (`w_n` identity): `shiftFract_gamma_eq`.
- Proposition 5.1 (characterization of $E_{\widetilde{\beta}}$): `errorCountB_mem_values`,
  `errorCountB_eq_one_iff`, `errorCountB_eq_neg_one_iff`, `errorCountB_eq_zero_iff`,
  `errorCountB_eq_pieces`.
- Lemma 5.3 (three-counting sum identity): `countingFun_webster_sum` (for general
  $\alpha, \beta, \gamma \in (0, 1)$ with $\alpha + \beta + \gamma = 1$ and
  $\gamma \notin \mathbb{Q}$), `countingFun_webster_sum_of_abc`.
- Proposition 5.2 (characterization of $E_{\widetilde{\gamma}}$) and Proposition 2.6:
  `errorCountC_eq_sub`, `errorCountC_mem_values`, `errorCountC_eq_one_iff`,
  `errorCountC_eq_neg_one_iff`, `errorCountC_eq_zero_iff`, `errorCountC_eq_pieces`.
- Remark 2.7 (Quota Condition): `quotaConditionFor_alg1_A`, `quotaConditionFor_alg1_B`,
  `quotaConditionFor_alg1_C`, `quota_theorem`, `exists_isNatPartition₃_quotaCondition`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Shifted fractional-part identity and three-counting sum -/

/-- Shifted fractional part identity $w_n = 1 - \{u_n + v_n - 1/2\}$ for all $n \in \mathbb{N}$
when $\alpha + \beta + \gamma = 1$ and $\gamma$ is irrational. -/
theorem shiftFract_gamma_eq {α β γ : ℝ} (hsum : α + β + γ = 1) (hγ : Irrational γ) (n : ℕ) :
    shiftFract γ n = 1 - Int.fract (shiftFract α n + shiftFract β n - 1 / 2) := by
  set x : ℝ := (n : ℝ) * (α + β) - 1 / 2
  have hx_ne : Int.fract x ≠ 0 := by
    intro hx0
    have hx_eq : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx_val : x = -1 / 2 := by dsimp only [x]; norm_num
      have h2 : ((2 * ⌊x⌋ : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have h2int : 2 * ⌊x⌋ = -1 := Int.cast_injective h2
      omega
    · have hng : (n : ℝ) * γ = (n : ℝ) - (⌊x⌋ : ℝ) - 1 / 2 := by
        have hlin : (n : ℝ) * (α + β) = (⌊x⌋ : ℝ) + 1 / 2 := by dsimp only [x] at hx_eq; linarith
        linarith [show (n : ℝ) * α + (n : ℝ) * β + (n : ℝ) * γ = (n : ℝ) by
          linear_combination (n : ℝ) * hsum]
      have hrat : γ = ((((n : ℚ) - (⌊x⌋ : ℚ) - 1 / 2) / (n : ℚ) : ℚ) : ℝ) := by
        push_cast; rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm]; exact hng
      exact hγ ⟨((n : ℚ) - (⌊x⌋ : ℚ) - 1 / 2) / (n : ℚ), hrat.symm⟩
  have hdecomp : (n : ℝ) * γ + 1 / 2 = ((n : ℤ) : ℝ) + (-x) := by
    dsimp only [x]; push_cast; linear_combination (n : ℝ) * hsum
  have hfr_eq : Int.fract (shiftFract α n + shiftFract β n - 1 / 2) = Int.fract x := by
    have hflα := Int.floor_add_fract ((n : ℝ) * α + 1 / 2)
    have hflβ := Int.floor_add_fract ((n : ℝ) * β + 1 / 2)
    rw [← shiftFract_def α n] at hflα
    rw [← shiftFract_def β n] at hflβ
    have hshift : shiftFract α n + shiftFract β n - 1 / 2 =
        ((1 - ⌊(n : ℝ) * α + 1 / 2⌋ - ⌊(n : ℝ) * β + 1 / 2⌋ : ℤ) : ℝ) + x := by
      dsimp only [x]; push_cast; linarith
    rw [hshift, Int.fract_intCast_add]
  rw [shiftFract_def, hdecomp, Int.fract_intCast_add, fract_neg_of_ne_zero hx_ne, hfr_eq]

/-- Three-counting sum identity (Lemma 5.3) for general $\alpha, \beta, \gamma \in
(0, 1)$ summing to $1$ with $\gamma$ irrational. -/
theorem countingFun_webster_sum {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγ : Irrational γ) (hsum : α + β + γ = 1) (n : ℕ) :
    (countingFun (websterSet α) n : ℤ) + (countingFun (websterSet β) n : ℤ) +
        (countingFun (websterSet γ) n : ℤ) =
      (n : ℤ) - carryDelta (shiftFract α n) (shiftFract β n) +
        carryDelta (Int.fract (shiftFract α n + shiftFract β n - 1 / 2)) (1 / 2) := by
  rw [countingFun_websterSet hα0 hα1 n, countingFun_websterSet hβ0 hβ1 n,
    countingFun_websterSet hγ0 hγ1 n]
  apply Int.cast_injective (α := ℝ)
  have hcast : ∀ θ : ℝ, 0 < θ →
      (⌊(n : ℝ) * θ + 1 / 2⌋₊ : ℝ) = (n : ℝ) * θ + 1 / 2 - shiftFract θ n := by
    intro θ hθ
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor (by positivity)]
    have hfl := Int.floor_add_fract ((n : ℝ) * θ + 1 / 2)
    rw [← shiftFract_def θ n] at hfl
    linarith
  have hsub := fract_sub_eq (shiftFract α n + shiftFract β n) (1 / 2)
  have hadd := fract_add_eq (shiftFract α n) (shiftFract β n)
  have hfu : Int.fract (shiftFract α n) = shiftFract α n :=
    Int.fract_eq_self.mpr (shiftFract_mem_Ico α n)
  have hfv : Int.fract (shiftFract β n) = shiftFract β n :=
    Int.fract_eq_self.mpr (shiftFract_mem_Ico β n)
  have hfhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfu, hfv] at hadd
  rw [hadd, hfhalf] at hsub
  push_cast
  rw [hcast α hα0, hcast β hβ0, hcast γ hγ0, shiftFract_gamma_eq hsum hγ n]
  have hlin : (n : ℝ) * α + (n : ℝ) * β + (n : ℝ) * γ = (n : ℝ) := by
    linear_combination (n : ℝ) * hsum
  linarith

/-- Convenience alias of `countingFun_webster_sum` under `AbcCondition`. -/
theorem countingFun_webster_sum_of_abc {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    (countingFun (websterSet α) n : ℤ) + (countingFun (websterSet β) n : ℤ) +
        (countingFun (websterSet γ) n : ℤ) =
      (n : ℤ) - carryDelta (shiftFract α n) (shiftFract β n) +
        carryDelta (Int.fract (shiftFract α n + shiftFract β n - 1 / 2)) (1 / 2) :=
  countingFun_webster_sum h.alpha_pos h.alpha_lt_one h.beta_pos h.beta_lt_one
    h.gamma_pos h.gamma_lt_one h.irrational_gamma h.sum_eq_one n

/-! ### Characterization of `errorCountB` (Proposition 5.1) -/

private lemma websterSeq_gap_ge_two {β : ℝ} (hβ : Irrational β) (hβ0 : 0 < β)
    (hβhalf : β < 1 / 2) {k : ℕ} (hk : 0 < k) :
    websterSeq β k + 2 ≤ websterSeq β (k + 1) := by
  have hβ1 : β < 1 := hβhalf.trans (by norm_num)
  have h2le : (2 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ0).mpr (by linarith)
  have h2fl : 2 ≤ ⌊1 / β⌋₊ := Nat.le_floor (by exact_mod_cast h2le)
  rcases websterSeq_succ_eq_add_floor_or_add_one hβ hβ0 hβ1 hk with h1 | h1 <;> omega

private lemma countingFun_alg1BSet_le_succ {α β γ : ℝ} (h : AbcCondition α β γ) (m : ℕ) :
    countingFun (alg1BSet α β) m ≤ countingFun (websterSet β) m + 1 := by
  set N := countingFun (websterSet β) m
  by_contra hlt; push Not at hlt
  have hbt : alg1BSeq α β (N + 2) ≤ m :=
    (le_countingFun_iff_of_strictMono (alg1BSeq_strictMono α h.beta_pos h.beta_lt_half)
      (alg1BSeq_zero α β) (alg1BSet_def α β).symm (N + 2) m).mpr hlt
  have hb_gt : m < websterSeq β (N + 1) :=
    (countingFun_lt_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
      (websterSeq_zero β) (websterSet_def β).symm (N + 1) m).mp (by omega)
  have hgap := websterSeq_gap_ge_two h.irrational_beta h.beta_pos h.beta_lt_half
    (by omega : 0 < N + 1)
  rw [show N + 1 + 1 = N + 2 from rfl] at hgap
  have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N + 2))
  omega

private lemma countingFun_websterSet_le_alg1BSet_succ {α β γ : ℝ} (h : AbcCondition α β γ)
    (m : ℕ) : countingFun (websterSet β) m ≤ countingFun (alg1BSet α β) m + 1 := by
  set N := countingFun (websterSet β) m
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · omega
  · have hN1 : 0 < N - 1 := by omega
    have hb_le : websterSeq β N ≤ m :=
      (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
        (websterSeq_zero β) (websterSet_def β).symm N m).mpr le_rfl
    have hgap := websterSeq_gap_ge_two h.irrational_beta h.beta_pos h.beta_lt_half hN1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hgap
    have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N - 1))
    have hbt_le : alg1BSeq α β (N - 1) ≤ m := by omega
    have hle := (le_countingFun_iff_of_strictMono
      (alg1BSeq_strictMono α h.beta_pos h.beta_lt_half) (alg1BSeq_zero α β)
      (alg1BSet_def α β).symm (N - 1) m).mp hbt_le
    omega

/-- `errorCountB α β n` takes values only in `{1, -1, 0}`. -/
theorem errorCountB_mem_values {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountB α β n = 1 ∨ errorCountB α β n = -1 ∨ errorCountB α β n = 0 := by
  rw [errorCountB_def]
  have h1 := countingFun_alg1BSet_le_succ h n
  have h2 := countingFun_websterSet_le_alg1BSet_succ h n
  omega

/-- Characterization of `errorCountB α β n = 1`. -/
theorem errorCountB_eq_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountB α β n = 1 ↔ 1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n := by
  set N := countingFun (websterSet β) n
  have hle_succ := countingFun_alg1BSet_le_succ h n
  have hs1 : errorCountB α β n = 1 ↔ alg1BSeq α β (N + 1) ≤ n := by
    rw [errorCountB_def,
      le_countingFun_iff_of_strictMono (alg1BSeq_strictMono α h.beta_pos h.beta_lt_half)
        (alg1BSeq_zero α β) (alg1BSet_def α β).symm (N + 1) n]
    omega
  have hb_gt : n < websterSeq β (N + 1) :=
    (countingFun_lt_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
      (websterSeq_zero β) (websterSet_def β).symm (N + 1) n).mp (by omega)
  have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N + 1))
  have hs2 : alg1BSeq α β (N + 1) ≤ n ↔
      websterSeq β (N + 1) = n + 1 ∧ alg1BSeq α β (N + 1) = websterSeq β (N + 1) - 1 := by
    constructor
    · intro hbt; exact ⟨by omega, by omega⟩
    · rintro ⟨hb, hbt⟩; omega
  have hs3 : (websterSeq β (N + 1) = n + 1 ∧
        alg1BSeq α β (N + 1) = websterSeq β (N + 1) - 1) ↔
      (n + 1 ∈ websterSet β ∧
        shiftFract α (n + 1) < α ∧ β / 2 < shiftFract β (n + 1)) := by
    constructor
    · rintro ⟨hb, hbt⟩
      have hmem : n + 1 ∈ websterSet β := (mem_websterSet_iff).mpr ⟨N + 1, Nat.succ_pos N, hb⟩
      have hcond := (alg1BSeq_eq_sub_one h.beta_pos (Nat.succ_pos N)).mp hbt
      rw [hb] at hcond
      exact ⟨hmem, hcond⟩
    · rintro ⟨hmem, ha, hb2⟩
      obtain ⟨k, hk, hkb⟩ := (mem_websterSet_iff).mp hmem
      have hN_lt_k : N < k :=
        (countingFun_lt_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm k n).mpr (by omega)
      have hk_le : k ≤ countingFun (websterSet β) (n + 1) :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm k (n + 1)).mp (by omega)
      have hcount : countingFun (websterSet β) (n + 1) = N + 1 := countingFun_succ_of_mem hmem
      have hk_eq : k = N + 1 := by omega
      subst hk_eq
      exact ⟨hkb, (alg1BSeq_eq_sub_one h.beta_pos hk).mpr ⟨hkb ▸ ha, hkb ▸ hb2⟩⟩
  have hs4 : (n + 1 ∈ websterSet β ∧
        shiftFract α (n + 1) < α ∧ β / 2 < shiftFract β (n + 1)) ↔
      (1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) := by
    rw [mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one (Nat.succ_pos n),
      shiftFract_succ_lt_iff h.irrational_alpha h.alpha_pos h.alpha_lt_one n,
      shiftFract_succ_lt_iff h.irrational_beta h.beta_pos h.beta_lt_one n]
    constructor
    · rintro ⟨hb, ha, hb2⟩
      rw [shiftFract_succ_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hb] at hb2
      exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hb2⟩
      have hb : 1 - β < shiftFract β n := by linarith [h.beta_pos]
      rw [shiftFract_succ_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hb]
      exact ⟨hb, ha, by linarith⟩
  exact hs1.trans (hs2.trans (hs3.trans hs4))

/-- Characterization of `errorCountB α β n = -1`. -/
theorem errorCountB_eq_neg_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountB α β n = -1 ↔ shiftFract α n < α ∧ shiftFract β n < β / 2 := by
  set N := countingFun (websterSet β) n
  have hge_pred := countingFun_websterSet_le_alg1BSet_succ h n
  have hs1 : errorCountB α β n = -1 ↔ 1 ≤ N ∧ n < alg1BSeq α β N := by
    rw [errorCountB_def,
      ← countingFun_lt_iff_of_strictMono (alg1BSeq_strictMono α h.beta_pos h.beta_lt_half)
        (alg1BSeq_zero α β) (alg1BSet_def α β).symm N n]
    omega
  have hs2 : (1 ≤ N ∧ n < alg1BSeq α β N) ↔
      (1 ≤ N ∧ websterSeq β N = n ∧ alg1BSeq α β N = websterSeq β N + 1) := by
    constructor
    · rintro ⟨hN, hbt⟩
      have hb_le : websterSeq β N ≤ n :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm N n).mpr le_rfl
      have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β N)
      exact ⟨hN, by omega, by omega⟩
    · rintro ⟨hN, hb, hbt⟩; exact ⟨hN, by omega⟩
  have hs3 : (1 ≤ N ∧ websterSeq β N = n ∧ alg1BSeq α β N = websterSeq β N + 1) ↔
      (0 < n ∧ n ∈ websterSet β ∧ shiftFract α n < α ∧ shiftFract β n < β / 2) := by
    constructor
    · rintro ⟨hN, hb, hbt⟩
      have hn_pos : 0 < n := hb ▸ websterSeq_pos h.beta_pos hN
      have hmem : n ∈ websterSet β := (mem_websterSet_iff).mpr ⟨N, hN, hb⟩
      have hcond := (alg1BSeq_eq_add_one h.irrational_beta h.beta_pos hN).mp hbt
      rw [hb] at hcond
      exact ⟨hn_pos, hmem, hcond⟩
    · rintro ⟨_, hmem, ha, hb2⟩
      obtain ⟨k, hk, hkb⟩ := (mem_websterSet_iff).mp hmem
      have hN_eq : N = k := by
        dsimp only [N]; rw [← hkb]
        exact countingFun_eq_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
          (websterSeq_zero β) (websterSet_def β).symm k
      subst hN_eq
      exact ⟨hk, hkb,
        (alg1BSeq_eq_add_one h.irrational_beta h.beta_pos hk).mpr ⟨hkb ▸ ha, hkb ▸ hb2⟩⟩
  have hs4 : (0 < n ∧ n ∈ websterSet β ∧ shiftFract α n < α ∧ shiftFract β n < β / 2) ↔
      (shiftFract α n < α ∧ shiftFract β n < β / 2) := by
    constructor
    · rintro ⟨_, _, ha, hb2⟩; exact ⟨ha, hb2⟩
    · rintro ⟨ha, hb2⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, shiftFract_zero] at ha; linarith [h.alpha_lt_half]
      have hmem : n ∈ websterSet β :=
        (mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hn_pos).mpr
          (hb2.trans (by linarith [h.beta_pos]))
      exact ⟨hn_pos, hmem, ha, hb2⟩
  exact hs1.trans (hs2.trans (hs3.trans hs4))

/-- Characterization of `errorCountB α β n = 0`. -/
theorem errorCountB_eq_zero_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountB α β n = 0 ↔
      ¬(1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) ∧
        ¬(shiftFract α n < α ∧ shiftFract β n < β / 2) := by
  rw [← errorCountB_eq_one_iff h n, ← errorCountB_eq_neg_one_iff h n]
  rcases errorCountB_mem_values h n with hval | hval | hval <;>
    simp [hval]

/-- Piecewise formula for `errorCountB α β n` (Proposition 5.1). -/
theorem errorCountB_eq_pieces {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountB α β n =
      if 1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n then 1
      else if shiftFract α n < α ∧ shiftFract β n < β / 2 then -1
      else 0 := by
  split_ifs with h1 h2
  · exact (errorCountB_eq_one_iff h n).mpr h1
  · exact (errorCountB_eq_neg_one_iff h n).mpr h2
  · exact (errorCountB_eq_zero_iff h n).mpr ⟨h1, h2⟩

/-! ### Characterization of `errorCountC` (Proposition 5.2) -/

/-- Expression for `errorCountC α β γ n` in terms of `carryDelta` and `errorCountB`. -/
theorem errorCountC_eq_sub {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n =
      carryDelta (shiftFract α n) (shiftFract β n) -
        carryDelta (Int.fract (shiftFract α n + shiftFract β n - 1 / 2)) (1 / 2) -
        errorCountB α β n := by
  have hpart : (countingFun (websterSet α) n : ℤ) + (countingFun (alg1BSet α β) n : ℤ) +
      (countingFun (alg1CSet α β) n : ℤ) = (n : ℤ) := by
    exact_mod_cast (isNatPartition₃_alg1 h).countingFun_add_eq n
  have hsum := countingFun_webster_sum_of_abc h n
  rw [errorCountC_def, errorCountB_def]
  omega

private lemma carryDelta_sub_carryDelta_eq {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    let u := shiftFract α n
    let v := shiftFract β n
    let d := carryDelta u v - carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2)
    (0 < u + v ∧ u + v < 1 / 2 ∧ d = -1) ∨
      (1 / 2 < u + v ∧ u + v < 3 / 2 ∧ d = 0) ∨
      (3 / 2 < u + v ∧ u + v < 2 ∧ d = 1) := by
  set u := shiftFract α n
  set v := shiftFract β n
  have hu0 : 0 < u := shiftFract_pos_of_irrational h.irrational_alpha n
  have hu1 : u < 1 := shiftFract_lt_one α n
  have hv0 : 0 < v := shiftFract_pos_of_irrational h.irrational_beta n
  have hv1 : v < 1 := shiftFract_lt_one β n
  have hne1 : u + v ≠ 1 / 2 := shiftFract_add_ne_one_half h.irrational_alpha_add_beta n
  have hne3 : u + v ≠ 3 / 2 := shiftFract_add_ne_three_halves h.irrational_alpha_add_beta n
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · left
    have hd1 : carryDelta u v = 0 := carryDelta_eq_zero_iff.mpr (by linarith)
    have hfr : Int.fract (u + v - 1 / 2) = u + v + 1 / 2 := by
      rw [show u + v - 1 / 2 = ((-1 : ℤ) : ℝ) + (u + v + 1 / 2) by push_cast; ring,
        Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 1 :=
      carryDelta_eq_one_iff.mpr (by rw [hfr]; linarith)
    exact ⟨by linarith, hlt1, by rw [hd1, hd2]; norm_num⟩
  · rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
    · right; left
      by_cases h1 : u + v < 1
      · have hd1 : carryDelta u v = 0 := carryDelta_eq_zero_iff.mpr h1
        have hfr : Int.fract (u + v - 1 / 2) = u + v - 1 / 2 :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 0 :=
          carryDelta_eq_zero_iff.mpr (by rw [hfr]; linarith)
        exact ⟨hgt1, hlt3, by rw [hd1, hd2]; norm_num⟩
      · have hle1 : 1 ≤ u + v := not_lt.mp h1
        have hd1 : carryDelta u v = 1 := carryDelta_eq_one_iff.mpr hle1
        have hfr : Int.fract (u + v - 1 / 2) = u + v - 1 / 2 :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 1 :=
          carryDelta_eq_one_iff.mpr (by rw [hfr]; linarith)
        exact ⟨hgt1, hlt3, by rw [hd1, hd2]; norm_num⟩
    · right; right
      have hd1 : carryDelta u v = 1 := carryDelta_eq_one_iff.mpr (by linarith)
      have hfr : Int.fract (u + v - 1 / 2) = u + v - 3 / 2 := by
        rw [show u + v - 1 / 2 = ((1 : ℤ) : ℝ) + (u + v - 3 / 2) by push_cast; ring,
          Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 0 :=
        carryDelta_eq_zero_iff.mpr (by rw [hfr]; linarith)
      exact ⟨hgt3, by linarith, by rw [hd1, hd2]; norm_num⟩

/-- `errorCountC α β γ n` takes values only in `{1, -1, 0}`. -/
theorem errorCountC_mem_values {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n = 1 ∨ errorCountC α β γ n = -1 ∨ errorCountC α β γ n = 0 := by
  rw [errorCountC_eq_sub h n]
  have hab := h.alpha_add_half_beta_lt_half
  rcases carryDelta_sub_carryDelta_eq h n with ⟨_, hhi, hd⟩ | ⟨hlo, hhi, hd⟩ | ⟨hlo, _, hd⟩
  · rw [hd]
    have hne : errorCountB α β n ≠ 1 := fun h1 ↦ by
      obtain ⟨hu, hv⟩ := (errorCountB_eq_one_iff h n).mp h1
      linarith
    rcases errorCountB_mem_values h n with hb | hb | hb
    · exact absurd hb hne
    · right; right; omega
    · right; left; omega
  · rw [hd]
    have hb0 : errorCountB α β n = 0 := (errorCountB_eq_zero_iff h n).mpr
      ⟨fun ⟨hu, hv⟩ ↦ by linarith, fun ⟨hu, hv⟩ ↦ by linarith⟩
    right; right; omega
  · rw [hd]
    have hne : errorCountB α β n ≠ -1 := fun h1 ↦ by
      obtain ⟨hu, hv⟩ := (errorCountB_eq_neg_one_iff h n).mp h1
      linarith
    rcases errorCountB_mem_values h n with hb | hb | hb
    · right; right; omega
    · exact absurd hb hne
    · left; omega

/-- Characterization of `errorCountC α β γ n = 1`. -/
theorem errorCountC_eq_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n = 1 ↔
      (3 / 2 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 2) ∧
        (shiftFract α n < 1 - α ∨ shiftFract β n < 1 - β / 2) := by
  have hab := h.alpha_add_half_beta_lt_half
  have hne_u := shiftFract_ne_one_sub_alpha h.irrational_alpha n
  have hne_v := shiftFract_ne_one_sub_half_alpha h.irrational_beta n
  rw [errorCountC_eq_sub h n]
  rcases carryDelta_sub_carryDelta_eq h n with ⟨_, hhi, hd⟩ | ⟨hlo, hhi, hd⟩ | ⟨hlo, hhi, hd⟩
  · rw [hd]
    have hne : errorCountB α β n ≠ 1 := fun h1 ↦ by
      obtain ⟨hu, hv⟩ := (errorCountB_eq_one_iff h n).mp h1; linarith
    rcases errorCountB_mem_values h n with hb | hb | hb
    · exact absurd hb hne
    · exact iff_of_false (by omega) (fun ⟨⟨hgt, _⟩, _⟩ ↦ by linarith)
    · exact iff_of_false (by omega) (fun ⟨⟨hgt, _⟩, _⟩ ↦ by linarith)
  · rw [hd]
    have hb0 : errorCountB α β n = 0 := (errorCountB_eq_zero_iff h n).mpr
      ⟨fun ⟨hu, hv⟩ ↦ by linarith, fun ⟨hu, hv⟩ ↦ by linarith⟩
    rw [hb0]
    exact iff_of_false (by omega) (fun ⟨⟨hgt, _⟩, _⟩ ↦ by linarith)
  · rw [hd]
    have hne : errorCountB α β n ≠ -1 := fun h1 ↦ by
      obtain ⟨hu, hv⟩ := (errorCountB_eq_neg_one_iff h n).mp h1; linarith
    have hs1 : (1 - errorCountB α β n = 1) ↔ errorCountB α β n = 0 := by omega
    rw [hs1, errorCountB_eq_zero_iff h n]
    constructor
    · rintro ⟨hnot1, _⟩
      refine ⟨⟨hlo, hhi⟩, ?_⟩
      by_contra hor; push Not at hor
      exact hnot1 ⟨lt_of_le_of_ne hor.1 hne_u.symm, lt_of_le_of_ne hor.2 hne_v.symm⟩
    · rintro ⟨_, hor⟩
      refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ by linarith⟩
      rcases hor with hu' | hv' <;> linarith

/-- Characterization of `errorCountC α β γ n = -1`. -/
theorem errorCountC_eq_neg_one_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n = -1 ↔
      (0 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 1 / 2) ∧
        (α < shiftFract α n ∨ β / 2 < shiftFract β n) := by
  have hab := h.alpha_add_half_beta_lt_half
  have hne_u := shiftFract_ne_alpha h.irrational_alpha n
  have hne_v := shiftFract_ne_half_alpha h.irrational_beta n
  rw [errorCountC_eq_sub h n]
  rcases carryDelta_sub_carryDelta_eq h n with ⟨hlo, hhi, hd⟩ | ⟨hlo, hhi, hd⟩ | ⟨hlo, _, hd⟩
  · rw [hd]
    have hs1 : (-1 - errorCountB α β n = -1) ↔ errorCountB α β n = 0 := by omega
    rw [hs1, errorCountB_eq_zero_iff h n]
    constructor
    · rintro ⟨_, hnot2⟩
      refine ⟨⟨hlo, hhi⟩, ?_⟩
      by_contra hor; push Not at hor
      exact hnot2 ⟨lt_of_le_of_ne hor.1 hne_u, lt_of_le_of_ne hor.2 hne_v⟩
    · rintro ⟨_, hor⟩
      refine ⟨fun ⟨hu, hv⟩ ↦ by linarith, fun ⟨hu, hv⟩ ↦ ?_⟩
      rcases hor with hu' | hv' <;> linarith
  · rw [hd]
    have hb0 : errorCountB α β n = 0 := (errorCountB_eq_zero_iff h n).mpr
      ⟨fun ⟨hu, hv⟩ ↦ by linarith, fun ⟨hu, hv⟩ ↦ by linarith⟩
    rw [hb0]
    exact iff_of_false (by omega) (fun ⟨⟨_, hlt⟩, _⟩ ↦ by linarith)
  · rw [hd]
    have hne : errorCountB α β n ≠ -1 := fun h1 ↦ by
      obtain ⟨hu, hv⟩ := (errorCountB_eq_neg_one_iff h n).mp h1; linarith
    rcases errorCountB_mem_values h n with hb | hb | hb
    · exact iff_of_false (by omega) (fun ⟨⟨_, hlt⟩, _⟩ ↦ by linarith)
    · exact absurd hb hne
    · exact iff_of_false (by omega) (fun ⟨⟨_, hlt⟩, _⟩ ↦ by linarith)

/-- Characterization of `errorCountC α β γ n = 0`. -/
theorem errorCountC_eq_zero_iff {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n = 0 ↔
      ¬((3 / 2 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 2) ∧
          (shiftFract α n < 1 - α ∨ shiftFract β n < 1 - β / 2)) ∧
        ¬((0 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 1 / 2) ∧
          (α < shiftFract α n ∨ β / 2 < shiftFract β n)) := by
  rw [← errorCountC_eq_one_iff h n, ← errorCountC_eq_neg_one_iff h n]
  rcases errorCountC_mem_values h n with hval | hval | hval <;>
    simp [hval]

/-- Piecewise formula for `errorCountC α β γ n` (Proposition 5.2). -/
theorem errorCountC_eq_pieces {α β γ : ℝ} (h : AbcCondition α β γ) (n : ℕ) :
    errorCountC α β γ n =
      if (3 / 2 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 2) ∧
          (shiftFract α n < 1 - α ∨ shiftFract β n < 1 - β / 2) then 1
      else if (0 < shiftFract α n + shiftFract β n ∧ shiftFract α n + shiftFract β n < 1 / 2) ∧
          (α < shiftFract α n ∨ β / 2 < shiftFract β n) then -1
      else 0 := by
  split_ifs with h1 h2
  · exact (errorCountC_eq_one_iff h n).mpr h1
  · exact (errorCountC_eq_neg_one_iff h n).mpr h2
  · exact (errorCountC_eq_zero_iff h n).mpr ⟨h1, h2⟩

/-! ### Proof of the Quota Condition (Remark 2.7) -/

private lemma natCeil_eq_natFloor_add_one_of_irrational {θ : ℝ} (hθ : Irrational θ)
    (hθ0 : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    ⌈(n : ℝ) * θ⌉₊ = ⌊(n : ℝ) * θ⌋₊ + 1 := by
  set x : ℝ := (n : ℝ) * θ
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hθ0.le
  have hx_irr : Irrational x := by
    rw [show x = ((n : ℚ) : ℝ) * θ by dsimp only [x]; push_cast; rfl]
    exact hθ.ratCast_mul (Nat.cast_ne_zero.mpr (by omega))
  have h1 : ⌊x⌋₊ < ⌈x⌉₊ :=
    Nat.lt_ceil.mpr (lt_of_le_of_ne (Nat.floor_le hx0) (hx_irr.ne_nat ⌊x⌋₊).symm)
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
  omega

private lemma floor_add_half_sub_floor {x : ℝ} (hx : 0 ≤ x) :
    (⌊x + 1 / 2⌋₊ : ℤ) - (⌊x⌋₊ : ℤ) = carryDelta (Int.fract x) (1 / 2) := by
  have hfl := floor_add_eq x (1 / 2)
  have hfhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hflhalf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfhalf, hflhalf, add_zero] at hfl
  rw [Int.natCast_floor_eq_floor (by linarith), Int.natCast_floor_eq_floor hx, hfl]
  ring

private lemma carryDelta_fract_half_eq_zero {θ : ℝ} {n : ℕ} (hgt : 1 / 2 < shiftFract θ n) :
    carryDelta (Int.fract ((n : ℝ) * θ)) (1 / 2) = 0 := by
  by_contra hne
  rcases carryDelta_zero_or_one (Int.fract ((n : ℝ) * θ)) (1 / 2) with h0 | h1
  · exact hne h0
  · have hadd := fract_add_eq ((n : ℝ) * θ) (1 / 2)
    have hfhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfhalf, h1, ← shiftFract_def θ n] at hadd
    linarith [Int.fract_lt_one ((n : ℝ) * θ)]

private lemma carryDelta_fract_half_eq_one {θ : ℝ} {n : ℕ} (hlt : shiftFract θ n < 1 / 2) :
    carryDelta (Int.fract ((n : ℝ) * θ)) (1 / 2) = 1 := by
  by_contra hne
  rcases carryDelta_zero_or_one (Int.fract ((n : ℝ) * θ)) (1 / 2) with h0 | h1
  · have hadd := fract_add_eq ((n : ℝ) * θ) (1 / 2)
    have hfhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfhalf, h0, ← shiftFract_def θ n] at hadd
    linarith [Int.fract_nonneg ((n : ℝ) * θ)]
  · exact hne h1

private lemma quotaConditionFor_of_bounds {θ : ℝ} {S : Set ℕ} (hθ : Irrational θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hbnd : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ((countingFun S n : ℤ) - (countingFun (websterSet θ) n : ℤ)) +
          carryDelta (Int.fract ((n : ℝ) * θ)) (1 / 2) ∧
        ((countingFun S n : ℤ) - (countingFun (websterSet θ) n : ℤ)) +
          carryDelta (Int.fract ((n : ℝ) * θ)) (1 / 2) ≤ 1) :
    QuotaConditionFor θ S := by
  rw [quotaConditionFor_def]
  intro n hn
  have hceil := natCeil_eq_natFloor_add_one_of_irrational hθ hθ0 hn
  have hfl := floor_add_half_sub_floor (mul_nonneg (Nat.cast_nonneg n) hθ0.le)
  have hweb := countingFun_websterSet hθ0 hθ1 n
  obtain ⟨hlo, hhi⟩ := hbnd n hn
  rw [hweb, ← hfl] at hlo hhi
  omega

/-- The exact Webster part $W_\alpha$ satisfies the quota condition for $\alpha$. -/
theorem quotaConditionFor_alg1_A {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    QuotaConditionFor α (websterSet α) := by
  rw [quotaConditionFor_def]
  intro n _
  rw [countingFun_websterSet hα0 hα1 n]
  set x : ℝ := (n : ℝ) * α
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hα0.le
  have h1 : ⌊x⌋₊ ≤ ⌊x + 1 / 2⌋₊ := Nat.floor_mono (by linarith)
  have h2 : ⌊x + 1 / 2⌋₊ ≤ ⌈x⌉₊ := by
    have hlt : ⌊x + 1 / 2⌋₊ < ⌈x⌉₊ + 1 :=
      (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith [Nat.le_ceil x])
    omega
  have h3 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
  omega

/-- The second part $\widetilde{W_\beta}$ of Algorithm 2.3 satisfies the quota condition for
$\beta$. -/
theorem quotaConditionFor_alg1_B {α β γ : ℝ} (h : AbcCondition α β γ) :
    QuotaConditionFor β (alg1BSet α β) := by
  refine quotaConditionFor_of_bounds h.irrational_beta h.beta_pos h.beta_lt_one fun n _ ↦ ?_
  rw [← errorCountB_def]
  rcases errorCountB_mem_values h n with hval | hval | hval
  · obtain ⟨_, hv⟩ := (errorCountB_eq_one_iff h n).mp hval
    have hgt : 1 / 2 < shiftFract β n := by linarith [h.beta_lt_half]
    rw [hval, carryDelta_fract_half_eq_zero hgt]; omega
  · obtain ⟨_, hv⟩ := (errorCountB_eq_neg_one_iff h n).mp hval
    have hlt : shiftFract β n < 1 / 2 := by linarith [h.beta_lt_half]
    rw [hval, carryDelta_fract_half_eq_one hlt]; omega
  · rw [hval]
    rcases carryDelta_zero_or_one (Int.fract ((n : ℝ) * β)) (1 / 2) with hd | hd <;>
      rw [hd] <;> omega

/-- The third part $\widetilde{W_\gamma}$ of Algorithm 2.3 satisfies the quota condition for
$\gamma$. -/
theorem quotaConditionFor_alg1_C {α β γ : ℝ} (h : AbcCondition α β γ) :
    QuotaConditionFor γ (alg1CSet α β) := by
  refine quotaConditionFor_of_bounds h.irrational_gamma h.gamma_pos h.gamma_lt_one fun n _ ↦ ?_
  rw [← errorCountC_def]
  rcases errorCountC_mem_values h n with hval | hval | hval
  · obtain ⟨⟨hlo, hhi⟩, _⟩ := (errorCountC_eq_one_iff h n).mp hval
    have hfr : Int.fract (shiftFract α n + shiftFract β n - 1 / 2) =
        shiftFract α n + shiftFract β n - 3 / 2 := by
      rw [show shiftFract α n + shiftFract β n - 1 / 2 =
          ((1 : ℤ) : ℝ) + (shiftFract α n + shiftFract β n - 3 / 2) by push_cast; ring,
        Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hw : 1 / 2 < shiftFract γ n := by
      rw [shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma n, hfr]; linarith
    rw [hval, carryDelta_fract_half_eq_zero hw]; omega
  · obtain ⟨⟨hlo, hhi⟩, _⟩ := (errorCountC_eq_neg_one_iff h n).mp hval
    have hfr : Int.fract (shiftFract α n + shiftFract β n - 1 / 2) =
        shiftFract α n + shiftFract β n + 1 / 2 := by
      rw [show shiftFract α n + shiftFract β n - 1 / 2 =
          ((-1 : ℤ) : ℝ) + (shiftFract α n + shiftFract β n + 1 / 2) by push_cast; ring,
        Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hw : shiftFract γ n < 1 / 2 := by
      rw [shiftFract_gamma_eq h.sum_eq_one h.irrational_gamma n, hfr]; linarith
    rw [hval, carryDelta_fract_half_eq_one hw]; omega
  · rw [hval]
    rcases carryDelta_zero_or_one (Int.fract ((n : ℝ) * γ)) (1 / 2) with hd | hd <;>
      rw [hd] <;> omega

/-- Quota Condition (Remark 2.7): for any $(\alpha, \beta, \gamma)$ satisfying
`AbcCondition α β γ`, Algorithm 2.3 yields a three-part partition of $\mathbb{N}_{>0}$ satisfying
`QuotaConditionFor` with densities $\alpha, \beta, \gamma$. -/
theorem quota_theorem {α β γ : ℝ} (h : AbcCondition α β γ) :
    ∃ A B C : Set ℕ,
      IsNatPartition₃ A B C ∧
        QuotaConditionFor α A ∧ QuotaConditionFor β B ∧ QuotaConditionFor γ C :=
  ⟨websterSet α, alg1BSet α β, alg1CSet α β, isNatPartition₃_alg1 h,
    quotaConditionFor_alg1_A h.alpha_pos h.alpha_lt_one,
    quotaConditionFor_alg1_B h,
    quotaConditionFor_alg1_C h⟩

/-- Corollary of `quota_theorem` phrased with existential `QuotaCondition` on each part. -/
theorem exists_isNatPartition₃_quotaCondition {α β γ : ℝ} (h : AbcCondition α β γ) :
    ∃ A B C : Set ℕ,
      IsNatPartition₃ A B C ∧
        QuotaCondition A ∧ QuotaCondition B ∧ QuotaCondition C :=
  ⟨websterSet α, alg1BSet α β, alg1CSet α β, isNatPartition₃_alg1 h,
    (quotaConditionFor_alg1_A h.alpha_pos h.alpha_lt_one).quotaCondition
      ⟨h.alpha_pos, h.alpha_lt_one⟩,
    (quotaConditionFor_alg1_B h).quotaCondition ⟨h.beta_pos, h.beta_lt_one⟩,
    (quotaConditionFor_alg1_C h).quotaCondition ⟨h.gamma_pos, h.gamma_lt_one⟩⟩

end Papers.arxiv_2006_16237
