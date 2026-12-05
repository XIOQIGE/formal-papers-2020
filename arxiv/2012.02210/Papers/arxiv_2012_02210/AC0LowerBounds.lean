module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.CompositionKRW
public import Papers.arxiv_2012_02210.SurjectivityBounds
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Formula Lower Bounds for $\mathsf{AC}^0$ (`arXiv:2012.02210v3`, Theorem 1.1 / Section 8.2)

This module formalizes Section 8.2 (**Theorem 1.1**, `thm:main`) of Filmus, Meir, and Tal
(`arXiv:2012.02210v3`):

* Explicit construction of a Boolean function family `hMain : (n : ℕ) → BoolFun n` together with a
  computable family of depth-4 unbounded fan-in alternating formulas
  `hMainAltFormula : (n : ℕ) → AltFormula n 4` of gate size and leaf size at most $n^3 + 2$ for
  every $n \in \mathbb{N}$, establishing `Language.ofSlices hMain ∈ AC0`.
* Proof that for every $\varepsilon > 0$, $L(h_n) \ge n^{3 - \varepsilon}$ for all sufficiently
  large $n$ (`thm_main`), combining Beame–Machmouchi's adversary bound for surjectivity
  (`lemma_surj_amb`), Shannon's hard truth-table counting bound
  (`exists_hard_function_formulaSize`), and the Composition Theorem
  (`thm_composition_theorem_explicit`).
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter

/-! ## Subpolynomial Exponent Monotonicity, Inversion, and Asymptotic Helpers -/

/-- The map $s \mapsto s^{1 + \varepsilon_C(s)}$ is monotone on $1 \le a \le b$ for $C \ge 0$,
proved via $s^{1 + C / \sqrt{\log_2 s}} = 2^{\log_2 s + C \sqrt{\log_2 s}}$. -/
theorem rpow_one_add_balanceExp_mono {C : ℝ} (hC : 0 ≤ C) {a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ (1 + balanceExp C a) ≤ (b : ℝ) ^ (1 + balanceExp C b) := by
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    simp only [Nat.cast_one, Real.one_rpow]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hab
    have hexp_nn : 0 ≤ 1 + balanceExp C b := by linarith [balanceExp_nonneg hC b]
    calc (1 : ℝ) = (b : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (b : ℝ) ^ (1 + balanceExp C b) := Real.rpow_le_rpow_of_exponent_le hb1 hexp_nn
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := ha2.trans hab
    have ha_pos : (0 : ℝ) < a := by positivity
    have hb_pos : (0 : ℝ) < b := by positivity
    let La := Real.logb 2 (a : ℝ)
    let Lb := Real.logb 2 (b : ℝ)
    have hLa_ge1 : 1 ≤ La := by
      have : Real.logb 2 (2 : ℝ) ≤ La :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast ha2)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hLa_le_Lb : La ≤ Lb :=
      Real.logb_le_logb_of_le (by norm_num) ha_pos (by exact_mod_cast hab)
    have hLb_pos : 0 < Lb := by linarith
    have hLa_pos : 0 < La := by linarith
    have h2a : (a : ℝ) ^ (1 + balanceExp C a) = (2 : ℝ) ^ (La + C * Real.sqrt La) := by
      rw [balanceExp_of_two_le C ha2]
      have hbase : (a : ℝ) = (2 : ℝ) ^ La :=
        (Real.rpow_logb (by norm_num) (by norm_num) ha_pos).symm
      calc (a : ℝ) ^ (1 + C / Real.sqrt La)
          = ((2 : ℝ) ^ La) ^ (1 + C / Real.sqrt La) := by rw [← hbase]
        _ = (2 : ℝ) ^ (La * (1 + C / Real.sqrt La)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (La + C * Real.sqrt La) := by
            congr 1
            have hsq : Real.sqrt La * Real.sqrt La = La := Real.mul_self_sqrt hLa_pos.le
            have hne : Real.sqrt La ≠ 0 := (Real.sqrt_pos.mpr hLa_pos).ne'
            field_simp [hne]
            nlinarith
    have h2b : (b : ℝ) ^ (1 + balanceExp C b) = (2 : ℝ) ^ (Lb + C * Real.sqrt Lb) := by
      rw [balanceExp_of_two_le C hb2]
      have hbase : (b : ℝ) = (2 : ℝ) ^ Lb :=
        (Real.rpow_logb (by norm_num) (by norm_num) hb_pos).symm
      calc (b : ℝ) ^ (1 + C / Real.sqrt Lb)
          = ((2 : ℝ) ^ Lb) ^ (1 + C / Real.sqrt Lb) := by rw [← hbase]
        _ = (2 : ℝ) ^ (Lb * (1 + C / Real.sqrt Lb)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (Lb + C * Real.sqrt Lb) := by
            congr 1
            have hsq : Real.sqrt Lb * Real.sqrt Lb = Lb := Real.mul_self_sqrt hLb_pos.le
            have hne : Real.sqrt Lb ≠ 0 := (Real.sqrt_pos.mpr hLb_pos).ne'
            field_simp [hne]
            nlinarith
    rw [h2a, h2b]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsqrt_le : Real.sqrt La ≤ Real.sqrt Lb := Real.sqrt_le_sqrt hLa_le_Lb
    have hmul_le : C * Real.sqrt La ≤ C * Real.sqrt Lb :=
      mul_le_mul_of_nonneg_left hsqrt_le hC
    linarith

/-- Elementary bound $\frac{1}{2} \le \ln 2$ derived from `Real.add_one_le_exp (-1/2)`. -/
private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hneg := Real.add_one_le_exp (- (1 / 2 : ℝ))
  have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_nonneg (1 / 2 : ℝ))
  rw [← Real.exp_add, show (- (1 / 2 : ℝ)) + (1 / 2 : ℝ) = 0 by ring, Real.exp_zero] at hmul
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

/-- Elementary linear-vs-exponential bound: for any $\theta > 0$, $(k + 2) \le 2^{\theta k}$ for all
sufficiently large $k$. -/
theorem linear_le_two_rpow_eventually {θ : ℝ} (hθ : 0 < θ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, (k + 2 : ℝ) ≤ (2 : ℝ) ^ (θ * k) := by
  let K₀ : ℕ := ⌈32 / θ ^ 2⌉₊ + 2
  refine ⟨K₀, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := (Nat.le_add_left 2 _).trans hk
  have hk_r2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_ge_div : 32 / θ ^ 2 ≤ (k : ℝ) := by
    have hc : (32 / θ ^ 2 : ℝ) ≤ ⌈32 / θ ^ 2⌉₊ := Nat.le_ceil _
    have hk_r : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hK_eq : (K₀ : ℝ) = (⌈32 / θ ^ 2⌉₊ : ℝ) + 2 := by dsimp [K₀]; push_cast; ring
    linarith
  have hθ2k : 32 ≤ θ ^ 2 * k := by
    have := mul_le_mul_of_nonneg_right hk_ge_div (sq_nonneg θ)
    rwa [div_mul_cancel₀ 32 (pow_ne_zero 2 hθ.ne'), mul_comm] at this
  have hquad_le_exp : (θ * k / 4) ^ 2 ≤ (2 : ℝ) ^ (θ * k) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_half := Real.add_one_le_exp (Real.log 2 * (θ * k) / 2)
    have hlog2 := one_half_le_log_two
    have hk_nn : (0 : ℝ) ≤ θ * k := by positivity
    have hquarter : θ * k / 4 ≤ 1 + Real.log 2 * (θ * k) / 2 := by nlinarith
    have hsq : (θ * k / 4) ^ 2 ≤ Real.exp (Real.log 2 * (θ * k) / 2) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (Real.log 2 * (θ * k) / 2)]) (by linarith)
    have hexp_sq : Real.exp (Real.log 2 * (θ * k) / 2) ^ 2 = Real.exp (Real.log 2 * (θ * k)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    linarith
  have hlin_le_quad : (k + 2 : ℝ) ≤ (θ * k / 4) ^ 2 := by
    have : (θ * k / 4) ^ 2 = (θ ^ 2 * k) * k / 16 := by ring
    nlinarith
  exact hlin_le_quad.trans hquad_le_exp

/-- Polynomial-vs-exponential bound: for every $d \in \mathbb{N}$ and $\eta > 0$,
there exists $K_0$ such that for all $k \ge K_0$, $(k + 2)^d \le 2^{\eta k}$. -/
theorem nat_pow_le_two_rpow_eventually (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ((k + 2 : ℝ) ^ d) ≤ (2 : ℝ) ^ (η * k) := by
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  obtain ⟨K₀, hK₀⟩ := linear_le_two_rpow_eventually (θ := η / (d + 1)) (by positivity)
  refine ⟨K₀, fun k hk => ?_⟩
  calc ((k + 2 : ℝ) ^ d)
      ≤ ((2 : ℝ) ^ (η / (d + 1) * k)) ^ d :=
        pow_le_pow_left₀ (by positivity) (hK₀ k hk) d
    _ = (2 : ℝ) ^ (η / (d + 1) * k * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (η * k) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hd_le : (d : ℝ) ≤ d + 1 := by linarith
        have hk_nn : (0 : ℝ) ≤ η * k := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd_pos]
        nlinarith

/-- Subpolynomial balance-exponent inversion: whenever $2^{\alpha k} \le s^{1 + \varepsilon_C(s)}$
with $C \ge 0$ and $\alpha, \delta > 0$, for all sufficiently large $k$ one has
$2^{\frac{\alpha}{1 + \delta} k} \le s$. -/
theorem rpow_balanceExp_inversion {C α δ : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ s : ℕ, 1 ≤ s →
      (2 : ℝ) ^ (α * k) ≤ (s : ℝ) ^ (1 + balanceExp C s) →
      (2 : ℝ) ^ (α / (1 + δ) * k) ≤ (s : ℝ) := by
  let M : ℕ := ⌈(2 : ℝ) ^ ((C / δ) ^ 2)⌉₊ + 2
  have hM2 : 2 ≤ M := Nat.le_add_left 2 _
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_ge_pow : (2 : ℝ) ^ ((C / δ) ^ 2) ≤ (M : ℝ) := by
    have hc : (2 : ℝ) ^ ((C / δ) ^ 2) ≤ ⌈(2 : ℝ) ^ ((C / δ) ^ 2)⌉₊ := Nat.le_ceil _
    have hMeq : (M : ℝ) = (⌈(2 : ℝ) ^ ((C / δ) ^ 2)⌉₊ : ℝ) + 2 := by dsimp [M]; push_cast; ring
    linarith
  let B : ℝ := (M : ℝ) ^ (1 + balanceExp C M)
  let K₀ : ℕ := ⌈(Real.logb 2 B + 1) / α⌉₊ + 1
  refine ⟨K₀, fun k hk s hs1 hbound => ?_⟩
  have hαk_gt : Real.logb 2 B + 1 ≤ α * k := by
    have hc : (Real.logb 2 B + 1) / α ≤ ⌈(Real.logb 2 B + 1) / α⌉₊ := Nat.le_ceil _
    have hk_r : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hKeq : (K₀ : ℝ) = (⌈(Real.logb 2 B + 1) / α⌉₊ : ℝ) + 1 := by dsimp [K₀]; push_cast; ring
    have hdiv : (Real.logb 2 B + 1) / α ≤ k := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hα.le
    rwa [ mul_div_cancel₀ _ hα.ne'] at hmul
  have hB_pos : 0 < B := by positivity
  have hgt_B : B < (2 : ℝ) ^ (α * k) := by
    calc B = (2 : ℝ) ^ (Real.logb 2 B) := (Real.rpow_logb (by norm_num) (by norm_num) hB_pos).symm
      _ < (2 : ℝ) ^ (Real.logb 2 B + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ (α * k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hαk_gt
  have hs_ge_M : M ≤ s := by
    by_contra hlt
    have hs_le_M : s ≤ M := by omega
    have hmono := rpow_one_add_balanceExp_mono hC hs1 hs_le_M
    linarith
  have hs2 : 2 ≤ s := hM2.trans hs_ge_M
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs_r1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hbal_le : balanceExp C s ≤ δ := by
    rw [balanceExp_of_two_le C hs2]
    have hs_ge_rpow : (2 : ℝ) ^ ((C / δ) ^ 2) ≤ (s : ℝ) :=
      hM_ge_pow.trans (by exact_mod_cast hs_ge_M)
    have hlog_ge : (C / δ) ^ 2 ≤ Real.logb 2 (s : ℝ) := by
      have : Real.logb 2 ((2 : ℝ) ^ ((C / δ) ^ 2)) ≤ Real.logb 2 (s : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hs_ge_rpow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hsqrt_ge : C / δ ≤ Real.sqrt (Real.logb 2 (s : ℝ)) := by
      calc C / δ = Real.sqrt ((C / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.logb 2 (s : ℝ)) := Real.sqrt_le_sqrt hlog_ge
    have hlog_pos : 0 < Real.logb 2 (s : ℝ) := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (s : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs2)
      rw [Real.logb_self_eq_one (by norm_num)] at this
      linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (s : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    rw [div_le_iff₀ hsqrt_pos]
    have := mul_le_mul_of_nonneg_left hsqrt_ge hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hs_le_1d : (s : ℝ) ^ (1 + balanceExp C s) ≤ (s : ℝ) ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hs_r1 (by linarith)
  have h2_le_s1d : (2 : ℝ) ^ (α * k) ≤ (s : ℝ) ^ (1 + δ) := hbound.trans hs_le_1d
  have hinv_nn : (0 : ℝ) ≤ 1 / (1 + δ) := by positivity
  have h1d_ne : (1 + δ : ℝ) ≠ 0 := by linarith
  calc (2 : ℝ) ^ (α / (1 + δ) * k)
      = ((2 : ℝ) ^ (α * k)) ^ (1 / (1 + δ)) := by
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ ((s : ℝ) ^ (1 + δ)) ^ (1 / (1 + δ)) :=
        Real.rpow_le_rpow (by positivity) h2_le_s1d hinv_nn
    _ = (s : ℝ) := by
        rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel h1d_ne, Real.rpow_one]

/-! ## Power-of-2 Surjectivity and Exact Binary Symbol Bijection -/

/-- Block count parameter $k_n = \max \{k \le n \mid (2k + 1) \cdot 2^k \le n\}$ for Section 8.2. -/
def ac0ParamK (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => (2 * k + 1) * 2 ^ k ≤ n) n

/-- Exponent $t_k = \max \{t \le 2^k \mid 1 \le t \wedge (2 \cdot 2^t - 2) \cdot t \le 2^k\}$
selecting a power-of-2 surjectivity alphabet $s = 2^{t_k}$. -/
def ac0ParamT (k : ℕ) : ℕ :=
  Nat.findGreatest (fun t => 1 ≤ t ∧ (2 * 2 ^ t - 2) * t ≤ 2 ^ k) (2 ^ k)

private theorem ac0ParamK_spec {n : ℕ} (hn : 6 ≤ n) :
    1 ≤ ac0ParamK n ∧
    (2 * ac0ParamK n + 1) * 2 ^ ac0ParamK n ≤ n ∧
    n < (4 * ac0ParamK n + 6) * 2 ^ ac0ParamK n := by
  have h1_sat : (2 * 1 + 1) * 2 ^ 1 ≤ n := by omega
  have hk_ge1 : 1 ≤ ac0ParamK n := Nat.le_findGreatest (by omega) h1_sat
  have hk_le : (2 * ac0ParamK n + 1) * 2 ^ ac0ParamK n ≤ n :=
    @Nat.findGreatest_spec 1 (fun k => (2 * k + 1) * 2 ^ k ≤ n) _ n (by omega) h1_sat
  have hk_lt_n : ac0ParamK n < n := by
    by_contra hge
    have hkn : ac0ParamK n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
    rw [hkn] at hk_le
    have hpow : n < 2 ^ n := n.lt_two_pow_self
    nlinarith
  have hsucc := Nat.findGreatest_is_greatest (P := fun k => (2 * k + 1) * 2 ^ k ≤ n)
    (Nat.lt_succ_self (ac0ParamK n)) (by omega : ac0ParamK n + 1 ≤ n)
  have hgt : n < (2 * (ac0ParamK n + 1) + 1) * 2 ^ (ac0ParamK n + 1) := not_le.mp hsucc
  refine ⟨hk_ge1, hk_le, ?_⟩
  calc n < (2 * (ac0ParamK n + 1) + 1) * 2 ^ (ac0ParamK n + 1) := hgt
    _ = (4 * ac0ParamK n + 6) * 2 ^ ac0ParamK n := by rw [pow_succ]; ring

private theorem ac0ParamT_spec {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ac0ParamT k ∧
    (2 * 2 ^ ac0ParamT k - 2) * ac0ParamT k ≤ 2 ^ k ∧
    (2 ≤ k → 2 ^ k < 4 * k * 2 ^ ac0ParamT k) := by
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h1_sat : 1 ≤ 1 ∧ (2 * 2 ^ 1 - 2) * 1 ≤ 2 ^ k := ⟨le_rfl, by omega⟩
  have ht_ge1 : 1 ≤ ac0ParamT k := Nat.le_findGreatest (by omega) h1_sat
  have ht_le : (2 * 2 ^ ac0ParamT k - 2) * ac0ParamT k ≤ 2 ^ k :=
    (@Nat.findGreatest_spec 1 (fun t => 1 ≤ t ∧ (2 * 2 ^ t - 2) * t ≤ 2 ^ k) _ (2 ^ k)
      (by omega) h1_sat).2
  refine ⟨ht_ge1, ht_le, fun hk2 => ?_⟩
  have ht_lt_k : ac0ParamT k < k := by
    by_contra hge
    have htk : k ≤ ac0ParamT k := by omega
    have hpow_le : 2 ^ k ≤ 2 ^ ac0ParamT k := Nat.pow_le_pow_right (by norm_num) htk
    have h2k_ge4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    have hbig : 2 ^ k < (2 * 2 ^ ac0ParamT k - 2) * ac0ParamT k := by
      have : 2 * (2 * 2 ^ k - 2) ≤ (2 * 2 ^ ac0ParamT k - 2) * ac0ParamT k :=
        (mul_comm 2 (2 * 2 ^ k - 2)).trans_le
          (Nat.mul_le_mul (by omega) (hk2.trans htk))
      omega
    omega
  have ht1_le_2k : ac0ParamT k + 1 ≤ 2 ^ k :=
    (by omega : ac0ParamT k + 1 ≤ k).trans k.lt_two_pow_self.le
  have hsucc := Nat.findGreatest_is_greatest
    (P := fun t => 1 ≤ t ∧ (2 * 2 ^ t - 2) * t ≤ 2 ^ k)
    (Nat.lt_succ_self (ac0ParamT k)) ht1_le_2k
  have hgt : 2 ^ k < (2 * 2 ^ (ac0ParamT k + 1) - 2) * (ac0ParamT k + 1) := by
    by_contra hle
    exact hsucc ⟨by omega, not_lt.mp hle⟩
  calc 2 ^ k < (2 * 2 ^ (ac0ParamT k + 1) - 2) * (ac0ParamT k + 1) := hgt
    _ ≤ (2 * 2 ^ (ac0ParamT k + 1)) * k :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ = 4 * k * 2 ^ ac0ParamT k := by rw [pow_succ]; ring

/-- When $s = 2^t$, `decodeSymbol (2 ^ t)` and `encSymbol (2 ^ t)` are exact mutual inverses on
`BitString (Nat.clog 2 (2 ^ t))` and `Fin (2 ^ t)` (zero out-of-range codes). -/
theorem decodeSymbol_pow2_eq_iff (t : ℕ) (w : Cslib.BitString (Nat.clog 2 (2 ^ t)))
    (γ : Fin (2 ^ t)) :
    have : NeZero (2 ^ t) := ⟨by positivity⟩
    decodeSymbol (2 ^ t) w = γ ↔ ∀ c, w c = encSymbol (2 ^ t) γ c := by
  have hs_pos : 0 < 2 ^ t := by positivity
  have : NeZero (2 ^ t) := ⟨hs_pos.ne'⟩
  have hleft : Function.LeftInverse (decodeSymbol (2 ^ t)) (encSymbol (2 ^ t)) :=
    decodeSymbol_encSymbol
  have hinj : Function.Injective (encSymbol (2 ^ t)) := hleft.injective
  have hclog : Nat.clog 2 (2 ^ t) = t := Nat.clog_pow _ _ (by norm_num)
  have hcard : Fintype.card (Fin (2 ^ t)) =
    Fintype.card (Cslib.BitString (Nat.clog 2 (2 ^ t))) := by
    simp [Cslib.BitString, hclog]
  have hbij : Function.Bijective (encSymbol (2 ^ t)) :=
    (Fintype.bijective_iff_injective_and_card (encSymbol (2 ^ t))).mpr ⟨hinj, hcard⟩
  constructor
  · intro hdec c
    obtain ⟨γ₀, rfl⟩ := hbij.2 w
    rw [hleft γ₀] at hdec
    rw [hdec]
  · intro hall
    have hw : w = encSymbol (2 ^ t) γ := funext hall
    rw [hw]
    exact hleft γ

/-- Power-of-2 alphabet surjectivity $\mathrm{Surj}^{\mathrm{pow2}}_{2^k} : \{0, 1\}^{2^k} \to
\mathrm{Bool}$ on $2^k$ bits. -/
@[expose] def surjPow2 (k : ℕ) : BoolFun (2 ^ k) :=
  if hk : 1 ≤ k then
    let t := ac0ParamT k
    let s := 2 ^ t
    have : NeZero s := ⟨by positivity⟩
    let r := 2 * s - 2
    have hm : r * Nat.clog 2 s ≤ 2 ^ k := by
      have hclog : Nat.clog 2 s = t := Nat.clog_pow _ _ (by norm_num)
      rw [hclog]
      exact (ac0ParamT_spec hk).2.1
    fun x => surjBits s r (fun u => x (Fin.castLE hm u))
  else
    fun _ => false

theorem surjPow2_softAdversary_ge {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsConstant (surjPow2 k) ∧
    (2 : ℝ) ^ k / (8 * k) ≤ softAdversary (surjPow2 k) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ht1, hrt_le, h2k_lt⟩ := ac0ParamT_spec hk1
  let t := ac0ParamT k
  let s := 2 ^ t
  have hs2 : 2 ≤ s := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
  have : NeZero s := ⟨by positivity⟩
  let r := 2 * s - 2
  have hm : r * Nat.clog 2 s ≤ 2 ^ k := by
    have hclog : Nat.clog 2 s = t := Nat.clog_pow _ _ (by norm_num)
    rwa [hclog]
  have hdef : surjPow2 k = fun x => surjBits s r (fun u => x (Fin.castLE hm u)) := by
    simp [surjPow2, hk1, t, s, r]
  have hu : (s : ℝ) / 2 ≤ unweightedAdversary (surjPow2 k) := by
    rw [hdef]
    exact (lemma_surj_amb hs2).trans (unweightedAdversary_pad_ge hm _)
  have hadv : (s : ℝ) / 2 ≤ softAdversary (surjPow2 k) :=
    hu.trans (prop_Amb_Am (surjPow2 k))
  have hs_pos : (1 : ℝ) ≤ (s : ℝ) / 2 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    linarith
  have hnot_const : ¬ IsConstant (surjPow2 k) := by
    intro hconst
    have hL0 : formulaComplexity (surjPow2 k) = 0 := formulaComplexity_eq_zero_iff.mpr hconst
    have hleL := prop_L_Am (surjPow2 k)
    rw [hL0, Nat.cast_zero] at hleL
    have : (1 : ℝ) ≤ softAdversary (surjPow2 k) := hs_pos.trans hadv
    nlinarith
  refine ⟨hnot_const, ?_⟩
  have hlt_real : (2 : ℝ) ^ k ≤ 4 * (k : ℝ) * s := by
    have hnat := (h2k_lt hk).le
    have : ((2 ^ k : ℕ) : ℝ) ≤ ((4 * k * 2 ^ t : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [s, Nat.cast_mul, Nat.cast_pow, mul_assoc] using this
  have hk_pos : (0 : ℝ) < 8 * k := by positivity
  have hdiv : (2 : ℝ) ^ k / (8 * k) ≤ (s : ℝ) / 2 := by
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact hdiv.trans hadv

/-! ## Dual-Rail Multiplexer and Explicit Depth-4 Alternating Formula -/

/-- Dual-rail block index `(i, b) ↦ 2 * i + [b] ∈ Fin (2 * k)`. -/
@[expose] def railIdx {k : ℕ} (i : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * i.val + if b then 1 else 0, by split_ifs <;> omega⟩

/-- Dual-rail multiplexer $F_f : \{0, 1\}^{2k} \to \mathrm{Bool}$ associated to $f : \{0, 1\}^k \to
\mathrm{Bool}$ (`v019a007.tex:2354-2356`). -/
@[expose] def muxOuter {k : ℕ} (f : BoolFun k) : BoolFun (2 * k) :=
  fun z => decide (∃ y : Cslib.BitString k, f y = true ∧ ∀ i : Fin k, z (railIdx i (y i)) = true)

theorem formulaComplexity_le_muxOuter {k : ℕ} (f : BoolFun k) :
    formulaComplexity f ≤ formulaComplexity (muxOuter f) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc : IsConstant f := ⟨f Fin.elim0, fun y => congrArg f (Subsingleton.elim y Fin.elim0)⟩
    simp [formulaComplexity_eq_zero_iff.mpr hc]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let π : Projection (2 * k) k := fun u =>
      .lit ⟨u.val / 2, by omega⟩ (decide (u.val % 2 = 0))
    have hproj : projFun (muxOuter f) π = f := by
      funext w
      have hrail : ∀ (i : Fin k) (b : Bool),
          (Projection.eval π w) (railIdx i b) = (w i == b) := by
        intro i b
        simp only [Projection.eval_apply, π, railIdx, ProjVal.eval_lit]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte,
            show (2 * i.val + 0) / 2 = i.val by omega,
            show (2 * i.val + 0) % 2 = 0 by omega, Fin.eta, decide_true]
          cases w i <;> rfl
        · simp only [↓reduceIte,
            show (2 * i.val + 1) / 2 = i.val by omega,
            show (2 * i.val + 1) % 2 = 1 by omega, Fin.eta, Nat.one_ne_zero, decide_false]
          cases w i <;> rfl
      rw [Bool.eq_iff_iff]
      simp only [projFun_apply, muxOuter, decide_eq_true_iff, hrail, beq_iff_eq]
      refine ⟨fun ⟨y, hfy, hall⟩ => ?_, fun hfw => ⟨w, hfw, fun _ => rfl⟩⟩
      have hyw : y = w := funext fun i => (hall i).symm
      rwa [← hyw]
    calc formulaComplexity f
        = formulaComplexity (projFun (muxOuter f) π) := by rw [hproj]
      _ ≤ formulaComplexity (muxOuter f) := formulaComplexity_projFun_le _ _

/-- Explicit Boolean function family $h_n : \{0, 1\}^n \to \mathrm{Bool}$ for **Theorem 1.1**
(`v019a007.tex:2273-2281`, `2327-2385`). -/
@[expose] def hMain (n : ℕ) : BoolFun n :=
  if hn : 6 ≤ n then
    let k := ac0ParamK n
    have hlen : 2 ^ k + (2 * k) * 2 ^ k ≤ n := by
      have h := (ac0ParamK_spec hn).2.1
      linarith
    fun w =>
      let f_in : BoolFun k := fun y =>
        w (Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) (Cslib.BitString.equivFin k y)))
      let x_in : Cslib.BitString ((2 * k) * 2 ^ k) := fun u =>
        w (Fin.castLE hlen (Fin.natAdd (2 ^ k) u))
      blockComp (muxOuter f_in) (surjPow2 k) x_in
  else
    fun _ => false

/-- Computable depth-4 unbounded fan-in alternating formula `hMainAltFormula n : AltFormula n 4`
computing `hMain n` (evaluated with `.or` at the root). -/
def hMainAltFormula (n : ℕ) : AltFormula n 4 :=
  if hn : 6 ≤ n then
    let k := ac0ParamK n
    have hk1 : 1 ≤ k := (ac0ParamK_spec hn).1
    have hlen : 2 ^ k + (2 * k) * 2 ^ k ≤ n := by
      have h := (ac0ParamK_spec hn).2.1
      linarith
    let t := ac0ParamT k
    let s := 2 ^ t
    have : NeZero s := ⟨by positivity⟩
    let r := 2 * s - 2
    have hm : r * Nat.clog 2 s ≤ 2 ^ k := by
      have hclog : Nat.clog 2 s = t := Nat.clog_pow _ _ (by norm_num)
      rw [hclog]
      exact (ac0ParamT_spec hk1).2.1
    let ttLit (idx : Fin (2 ^ k)) : AltFormula n 2 :=
      [[(Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) idx), true)]]
    let eqCodeClause (u : Fin (2 * k)) (j : Fin r) (γ : Fin s) : AltFormula n 1 :=
      (List.finRange (Nat.clog 2 s)).map fun c =>
        let bitInBlk : Fin (2 ^ k) := Fin.castLE hm (finProdFinEquiv (j, c))
        (Fin.castLE hlen (Fin.natAdd (2 ^ k) (finProdFinEquiv (u, bitInBlk))), encSymbol s γ c)
    let surjSymClause (y : Cslib.BitString k) (i : Fin k) (γ : Fin s) : AltFormula n 2 :=
      (List.finRange r).map fun j => eqCodeClause (railIdx i (y i)) j γ
    let branchFormula (idx : Fin (2 ^ k)) : AltFormula n 3 :=
      let y := (Cslib.BitString.equivFin k).symm idx
      ttLit idx :: ((List.finRange k).flatMap fun i =>
        (List.finRange s).map fun γ => surjSymClause y i γ)
    (List.finRange (2 ^ k)).map branchFormula
  else
    AltFormula.constant n 2 .or false

private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have hls := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    calc f a + (ls.map f).sum ≤ B + ls.length * B := Nat.add_le_add ha hls
      _ = (ls.length + 1) * B := by ring

private theorem leafSize_toFormula_succ {n d : ℕ} (op : AltOp) (fs : AltFormula n (d + 1)) :
    (AltFormula.toFormula op fs).leafSize =
      (fs.map fun g => (AltFormula.toFormula op.dual g).leafSize).sum := by
  cases op <;> simp only [AltFormula.toFormula, AltOp.dual, Formula.leafSize_gate]
  · rw [← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get fs, List.map_ofFn]
    rfl
  · rw [← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get fs, List.map_ofFn]
    rfl

/-- `hMainAltFormula n` computes `hMain n` on every input length $n \in \mathbb{N}$. -/
theorem eval_hMainAltFormula (n : ℕ) :
    AltFormula.eval .or (hMainAltFormula n) = hMain n := by
  funext w
  by_cases hn : 6 ≤ n
  · set k := ac0ParamK n
    have hk1 : 1 ≤ k := (ac0ParamK_spec hn).1
    have hlen : 2 ^ k + (2 * k) * 2 ^ k ≤ n := by linarith [(ac0ParamK_spec hn).2.1]
    set t := ac0ParamT k
    set s := 2 ^ t
    have : NeZero s := ⟨by positivity⟩
    set r := 2 * s - 2
    have hm : r * Nat.clog 2 s ≤ 2 ^ k := by
      have hclog : Nat.clog 2 s = t := Nat.clog_pow _ _ (by norm_num)
      rw [hclog]; exact (ac0ParamT_spec hk1).2.1
    have hsurj_iff : ∀ (u : Fin (2 * k)),
        surjPow2 k (fun v => w (Fin.castLE hlen (Fin.natAdd (2 ^ k) (finProdFinEquiv (u, v))))) =
            true ↔
          Function.Surjective (fun j : Fin r => decodeSymbol s fun c =>
            w (Fin.castLE hlen (Fin.natAdd (2 ^ k)
              (finProdFinEquiv (u, Fin.castLE hm (finProdFinEquiv (j, c))))))) := by
      intro u
      unfold surjPow2
      simp only [hk1, ↓reduceDIte, surjBits_apply, surjectivity_eq_true_iff]
      rfl
    have hrhs_iff : hMain n w = true ↔
        ∃ y : Cslib.BitString k,
          w (Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) (Cslib.BitString.equivFin k y))) = true ∧
          ∀ i : Fin k, Function.Surjective (fun j : Fin r => decodeSymbol s fun c =>
            w (Fin.castLE hlen (Fin.natAdd (2 ^ k)
              (finProdFinEquiv (railIdx i (y i), Fin.castLE hm (finProdFinEquiv (j, c))))))) := by
      unfold hMain
      simp only [hn, ↓reduceDIte, blockComp_apply, muxOuter, decide_eq_true_eq]
      constructor
      · rintro ⟨y, hfy, hall⟩
        exact ⟨y, hfy, fun i => (hsurj_iff (railIdx i (y i))).mp (hall i)⟩
      · rintro ⟨y, hfy, hall⟩
        exact ⟨y, hfy, fun i => (hsurj_iff (railIdx i (y i))).mpr (hall i)⟩
    rw [Bool.eq_iff_iff, hrhs_iff]
    simp only [hMainAltFormula, hn, ↓reduceDIte, AltFormula.eval, List.any_map, List.any_eq_true,
      List.mem_finRange, true_and, Function.comp_def, List.all_cons, Bool.and_eq_true,
      List.all_eq_true, List.mem_flatMap, List.mem_map, forall_exists_index]
    constructor
    · rintro ⟨idx, htt, hclauses⟩
      let y := (Cslib.BitString.equivFin k).symm idx
      have hy_idx : Cslib.BitString.equivFin k y = idx :=
        (Cslib.BitString.equivFin k).apply_symm_apply idx
      have hfy : w (Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k)
          (Cslib.BitString.equivFin k y))) = true := by
        rw [hy_idx]
        simpa [AltFormula.eval, Cslib.Logic.PL.Literal.eval] using htt
      refine ⟨y, hfy, fun i γ => ?_⟩
      have hcl := hclauses _ i γ rfl
      obtain ⟨clause, hclause_mem, hclause⟩ := hcl
      rw [List.mem_map] at hclause_mem
      obtain ⟨j, _, rfl⟩ := hclause_mem
      refine ⟨j, (decodeSymbol_pow2_eq_iff t _ γ).mpr fun c => ?_⟩
      have hc := hclause _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
      simpa [Cslib.Logic.PL.Literal.eval] using hc
    · rintro ⟨y, hfy, hsurj⟩
      let idx := Cslib.BitString.equivFin k y
      have hsymm : (Cslib.BitString.equivFin k).symm idx = y :=
        (Cslib.BitString.equivFin k).symm_apply_apply y
      refine ⟨idx, ?_, ?_⟩
      · simpa [AltFormula.eval, Cslib.Logic.PL.Literal.eval] using hfy
      · rintro g i γ rfl
        rw [hsymm]
        obtain ⟨j, hj⟩ := hsurj i γ
        refine ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, fun lit hlit => ?_⟩
        rw [List.mem_map] at hlit
        obtain ⟨c, _, rfl⟩ := hlit
        have hc := (decodeSymbol_pow2_eq_iff t _ γ).mp hj c
        simpa [Cslib.Logic.PL.Literal.eval] using hc
  · simp [hMainAltFormula, hMain, hn, AltFormula.eval_constant]

/-- Uniform $n^3 + 2$ upper bound on both gate count and leaf count of `hMainAltFormula n`. -/
theorem size_and_leafSize_hMainAltFormula_le (n : ℕ) :
    AltFormula.size (hMainAltFormula n) ≤ n ^ 3 + 2 ∧
    (AltFormula.toFormula .or (hMainAltFormula n)).leafSize ≤ n ^ 3 + 2 := by
  by_cases hn : 6 ≤ n
  · simp only [hMainAltFormula, hn, ↓reduceDIte]
    set k := ac0ParamK n
    have hk1 : 1 ≤ k := (ac0ParamK_spec hn).1
    have hk_le_n : (2 * k + 1) * 2 ^ k ≤ n := (ac0ParamK_spec hn).2.1
    have hlen : 2 ^ k + 2 * k * 2 ^ k ≤ n := by linarith
    set t := ac0ParamT k
    have ht1 : 1 ≤ t := (ac0ParamT_spec hk1).1
    have hrt_le : (2 * 2 ^ t - 2) * t ≤ 2 ^ k := (ac0ParamT_spec hk1).2.1
    set s := 2 ^ t
    have hs2 : 2 ≤ s := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    set r := 2 * s - 2
    have hr_ge_s : s ≤ r := by omega
    have hr_le_2k : r ≤ 2 ^ k :=
      (Nat.le_mul_of_pos_right r ht1).trans hrt_le
    have hs_le_2k : s ≤ 2 ^ k := hr_ge_s.trans hr_le_2k
    have hclog : Nat.clog 2 s = t := Nat.clog_pow _ _ (by norm_num)
    have hm : r * Nat.clog 2 s ≤ 2 ^ k := by rw [hclog]; exact hrt_le
    have hn3 : (2 * k + 1) ^ 3 * 2 ^ (3 * k) ≤ n ^ 3 := by
      calc (2 * k + 1) ^ 3 * 2 ^ (3 * k)
          = ((2 * k + 1) * 2 ^ k) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm k 3]
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hk_le_n 3
    have h22k_ge4 : 4 ≤ 2 ^ (2 * k) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor
    · -- Part 1: AltFormula.size ≤ n ^ 3 + 2
      rw [AltFormula.size, List.map_map]
      have hbranch_le : ∀ idx ∈ List.finRange (2 ^ k),
          AltFormula.size (d := 3)
            (([[((Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) idx)), true)]] : AltFormula n 2) ::
               ((List.finRange k).flatMap fun i =>
                 (List.finRange s).map fun γ =>
                   ((List.finRange r).map fun j =>
                     ((List.finRange (Nat.clog 2 s)).map fun c =>
                       (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                         (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                           Fin.castLE hm (finProdFinEquiv (j, c))))),
                        encSymbol s γ c) : AltFormula n 1) : AltFormula n 2))) ≤
            3 + k * s * (1 + r) := by
        intro idx _
        rw [AltFormula.size, List.map_cons, List.sum_cons]
        have htt_sz : AltFormula.size (d := 2)
            ([[(Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) idx), true)]] : AltFormula n 2) =
              2 := by
          simp [AltFormula.size]
        rw [htt_sz]
        have hflat_le : ((List.map (AltFormula.size (d := 2))
            ((List.finRange k).flatMap fun i =>
              (List.finRange s).map fun γ =>
                ((List.finRange r).map fun j =>
                  ((List.finRange (Nat.clog 2 s)).map fun c =>
                    (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                      (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                        Fin.castLE hm (finProdFinEquiv (j, c))))),
                     encSymbol s γ c) : AltFormula n 1) : AltFormula n 2)))).sum ≤
            k * s * (1 + r) := by
          have hlen_flat : ((List.finRange k).flatMap fun i =>
              (List.finRange s).map fun γ =>
                ((List.finRange r).map fun j =>
                  ((List.finRange (Nat.clog 2 s)).map fun c =>
                    (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                      (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                        Fin.castLE hm (finProdFinEquiv (j, c))))),
                     encSymbol s γ c) : AltFormula n 1) : AltFormula n 2)).length =
              k * s := by
            simp [List.length_flatMap]
          rw [← hlen_flat]
          refine list_sum_map_le _ (AltFormula.size (d := 2)) (1 + r) fun cl hcl => ?_
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hcl
          obtain ⟨i, γ, rfl⟩ := hcl
          rw [AltFormula.size]
          have hinner : ∀ j ∈ List.finRange r, AltFormula.size (d := 1)
              ((List.finRange (Nat.clog 2 s)).map fun c =>
                (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                  (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                    Fin.castLE hm (finProdFinEquiv (j, c))))),
                 encSymbol s γ c) : AltFormula n 1) ≤ 1 := by
            intro j _
            simp [AltFormula.size, List.map_map, Function.comp_def]
          have := list_sum_map_le (List.finRange r) _ 1 (fun j hj => hinner j hj)
          simp only [List.map_map, Function.comp_def, List.length_finRange, mul_one] at this ⊢
          omega
        omega
      have htop := list_sum_map_le (List.finRange (2 ^ k)) _ (3 + k * s * (1 + r))
        (fun idx hidx => hbranch_le idx hidx)
      rw [List.length_finRange] at htop
      have hksr : 3 + k * s * (1 + r) ≤ (2 * k + 1) * 2 ^ (2 * k) := by
        have h1r : 1 + r ≤ 2 * 2 ^ k := by omega
        have hmul1 : k * s * (1 + r) ≤ k * 2 ^ k * (2 * 2 ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left k hs_le_2k) h1r
        have hrew : k * 2 ^ k * (2 * 2 ^ k) = 2 * k * 2 ^ (2 * k) := by
          rw [two_mul k, pow_add]; ring
        have hmul2 : 3 + 2 * k * 2 ^ (2 * k) ≤ (2 * k + 1) * 2 ^ (2 * k) := by
          have : (2 * k + 1) * 2 ^ (2 * k) = 2 * k * 2 ^ (2 * k) + 2 ^ (2 * k) := by ring
          omega
        omega
      have hprod_le : 2 ^ k * (3 + k * s * (1 + r)) ≤ (2 * k + 1) ^ 3 * 2 ^ (3 * k) := by
        calc 2 ^ k * (3 + k * s * (1 + r))
            ≤ 2 ^ k * ((2 * k + 1) * 2 ^ (2 * k)) := Nat.mul_le_mul_left _ hksr
          _ = (2 * k + 1) * 2 ^ (3 * k) := by
              rw [show 3 * k = k + 2 * k by omega, pow_add]; ring
          _ ≤ (2 * k + 1) ^ 3 * 2 ^ (3 * k) :=
              Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      exact (Nat.add_le_add_left (htop.trans (hprod_le.trans hn3)) 1).trans (by omega)
    · -- Part 2: (toFormula .or ...).leafSize ≤ n ^ 3 + 2
      rw [leafSize_toFormula_succ, AltOp.dual, List.map_map]
      have hbranch_leaf : ∀ idx ∈ List.finRange (2 ^ k),
          (AltFormula.toFormula (d := 3) .and
            (([[((Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) idx)), true)]] : AltFormula n 2) ::
               ((List.finRange k).flatMap fun i =>
                 (List.finRange s).map fun γ =>
                   ((List.finRange r).map fun j =>
                     ((List.finRange (Nat.clog 2 s)).map fun c =>
                       (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                         (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                           Fin.castLE hm (finProdFinEquiv (j, c))))),
                        encSymbol s γ c) : AltFormula n 1) : AltFormula n 2)))).leafSize ≤
            1 + k * s * (r * t) := by
        intro idx _
        rw [leafSize_toFormula_succ, AltOp.dual, List.map_cons, List.sum_cons]
        have htt_leaf : (AltFormula.toFormula (d := 2) .or
            ([[((Fin.castLE hlen
              (Fin.castAdd (2 * k * 2 ^ k) idx)), true)]] : AltFormula n 2)).leafSize = 1 := by
          simp [AltFormula.toFormula]
        rw [htt_leaf]
        have hflat_leaf : ((List.map (fun g => (AltFormula.toFormula (d := 2) .or g).leafSize)
            ((List.finRange k).flatMap fun i =>
              (List.finRange s).map fun γ =>
                ((List.finRange r).map fun j =>
                  ((List.finRange (Nat.clog 2 s)).map fun c =>
                    (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                      (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                        Fin.castLE hm (finProdFinEquiv (j, c))))),
                     encSymbol s γ c) : AltFormula n 1) : AltFormula n 2)))).sum ≤
            k * s * (r * t) := by
          have hlen_flat : ((List.finRange k).flatMap fun i =>
              (List.finRange s).map fun γ =>
                ((List.finRange r).map fun j =>
                  ((List.finRange (Nat.clog 2 s)).map fun c =>
                    (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                      (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                        Fin.castLE hm (finProdFinEquiv (j, c))))),
                     encSymbol s γ c) : AltFormula n 1) : AltFormula n 2)).length =
              k * s := by
            simp [List.length_flatMap]
          rw [← hlen_flat]
          refine list_sum_map_le _ _ (r * t) fun cl hcl => ?_
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hcl
          obtain ⟨i, γ, rfl⟩ := hcl
          rw [leafSize_toFormula_succ, AltOp.dual, List.map_map]
          have hinner : ∀ j ∈ List.finRange r,
              (AltFormula.toFormula (d := 1) .and
                ((List.finRange (Nat.clog 2 s)).map fun c =>
                  (Fin.castLE hlen (Fin.natAdd (2 ^ k)
                    (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                      Fin.castLE hm (finProdFinEquiv (j, c))))),
                   encSymbol s γ c) : AltFormula n 1)).leafSize ≤ t := by
            intro j _
            rw [leafSize_toFormula_succ, AltOp.dual, List.map_map]
            have h0 : ∀ c ∈ List.finRange (Nat.clog 2 s),
                (AltFormula.toFormula (d := 0) .or
                  ((Fin.castLE hlen (Fin.natAdd (2 ^ k)
                    (finProdFinEquiv (railIdx i ((Cslib.BitString.equivFin k).symm idx i),
                      Fin.castLE hm (finProdFinEquiv (j, c))))),
                   encSymbol s γ c) : AltFormula n 0)).leafSize ≤ 1 := by
              intro c _
              simp [AltFormula.toFormula]
            have := list_sum_map_le (List.finRange (Nat.clog 2 s)) _ 1 h0
            simp only [List.length_finRange, hclog, mul_one] at this
            exact this
          have := list_sum_map_le (List.finRange r) _ t hinner
          simpa [List.length_finRange, Function.comp_def] using this
        exact Nat.add_le_add_left hflat_leaf 1
      have htop := list_sum_map_le (List.finRange (2 ^ k)) _ (1 + k * s * (r * t))
        (fun idx hidx => hbranch_leaf idx hidx)
      rw [List.length_finRange] at htop
      have hrt : r * t ≤ 2 ^ k := hrt_le
      have hksrt : 1 + k * s * (r * t) ≤ (k + 1) * 2 ^ (2 * k) := by
        have hm1 : k * s * (r * t) ≤ k * 2 ^ k * 2 ^ k :=
          Nat.mul_le_mul (Nat.mul_le_mul_left k hs_le_2k) hrt
        have hrew : k * 2 ^ k * 2 ^ k = k * 2 ^ (2 * k) := by
          rw [two_mul k, pow_add]; ring
        have hrew2 : (k + 1) * 2 ^ (2 * k) = k * 2 ^ (2 * k) + 2 ^ (2 * k) := by ring
        omega
      have hprod_le : 2 ^ k * (1 + k * s * (r * t)) ≤ (2 * k + 1) ^ 3 * 2 ^ (3 * k) := by
        calc 2 ^ k * (1 + k * s * (r * t))
            ≤ 2 ^ k * ((k + 1) * 2 ^ (2 * k)) := Nat.mul_le_mul_left _ hksrt
          _ = (k + 1) * 2 ^ (3 * k) := by
              rw [show 3 * k = k + 2 * k by omega, pow_add]; ring
          _ ≤ (2 * k + 1) ^ 3 * 2 ^ (3 * k) := by
              refine Nat.mul_le_mul_right _ ?_
              exact (by omega : k + 1 ≤ 2 * k + 1).trans (Nat.le_self_pow (by norm_num) _)
      exact (htop.trans (hprod_le.trans hn3)).trans (Nat.le_add_right _ 2)
  · simp only [hMainAltFormula, hn, ↓reduceDIte]
    refine ⟨(AltFormula.size_constant_le n 2 .or false).trans (by omega), ?_⟩
    simp [AltFormula.constant, AltFormula.toFormula]

/-- Membership of `Language.ofSlices hMain` in $\mathsf{AC}^0$. -/
theorem hMain_mem_AC0 : Language.ofSlices hMain ∈ Cslib.Circuits.Boolean.AC0 := by
  refine ConstDepth.mem_iff.mpr ⟨5, fun n => (n ^ 3 + 2) + n, by fun_prop, fun n => ?_⟩
  obtain ⟨c, hcomp, _, hdepth, hsize⟩ := AltFormula.exists_circuit .or (hMainAltFormula n)
  rw [eval_hMainAltFormula n] at hcomp
  refine ⟨c, ?_, hdepth, ?_⟩
  · rwa [Language.slice_ofSlices]
  · rw [hsize]
    exact Nat.add_le_add_right (size_and_leafSize_hMainAltFormula_le n).1 n

/-- **Theorem 1.1** (`thm:main`, `v019a007.tex:207-215`, `2273-2386`):
there exists an explicit family `hMain : (n : ℕ) → BoolFun n` together with depth-4 unbounded fan-in
alternating formulas `hMainAltFormula : (n : ℕ) → AltFormula n 4` such that:
1. Every `hMainAltFormula n` evaluates to `hMain n`, has depth at most $4$ (both in alternating
   gates and in `Unbounded.andOrCost`), has gate size and leaf size at most $n^3 + 2$, and places
   `Language.ofSlices hMain` in `AC0`.
2. For every $\varepsilon > 0$, $L(h_n) \ge n^{3 - \varepsilon}$ for all sufficiently large $n$. -/
theorem thm_main :
    (∀ n : ℕ,
      AltFormula.eval .or (hMainAltFormula n) = hMain n ∧
      (AltFormula.toFormula .or (hMainAltFormula n)).depth ≤ 4 ∧
      (AltFormula.toFormula .or (hMainAltFormula n)).depthWith Unbounded.andOrCost ≤ 4 ∧
      AltFormula.size (hMainAltFormula n) ≤ n ^ 3 + 2 ∧
      (AltFormula.toFormula .or (hMainAltFormula n)).leafSize ≤ n ^ 3 + 2) ∧
    Language.ofSlices hMain ∈ Cslib.Circuits.Boolean.AC0 ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (3 - ε) ≤ (formulaComplexity (hMain n) : ℝ)) := by
  refine ⟨fun n => ⟨eval_hMainAltFormula n, AltFormula.depth_toFormula_le .or _,
    AltFormula.depthWith_toFormula_le .or _, (size_and_leafSize_hMainAltFormula_le n).1,
    (size_and_leafSize_hMainAltFormula_le n).2⟩, hMain_mem_AC0, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : 4 * δ ≤ ε := by
    have : δ ≤ ε / 4 := min_le_left _ _; linarith
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨B_shan, hB_shan⟩ := exists_hard_function_formulaSize
  -- Bound constant * (k + 2)^7 ≤ 2 ^ ((δ / 2) * k)
  -- Specifically, 128 * (2k)^4 * (3k) * (64 k^2) = 393216 * k^7 ≤ (k + 2)^26 for k ≥ 2!
  -- Even cleaner: bound 393216 ≤ 2 ^ 19 and (k + 2)^7 ≤ 2 ^ ((δ / 4) * k), and 2 ^ 19 ≤ 2 ^ ((δ /
  -- 4) * k)!
  obtain ⟨K_poly, hK_poly⟩ := nat_pow_le_two_rpow_eventually 7 (η := δ / 4) (by positivity)
  obtain ⟨K_n, hK_n⟩ := nat_pow_le_two_rpow_eventually 3 (η := δ / 4) (by positivity)
  obtain ⟨K_inv, hK_inv⟩ := rpow_balanceExp_inversion (C := 42)
    (α := 3 - δ / 2) (δ := δ / 2) (by norm_num) (by linarith) (by positivity)
  let K_const : ℕ := ⌈80 / δ⌉₊ + 4
  let K_all : ℕ := max (max B_shan 2) (max (max K_poly K_n) (max K_inv K_const))
  let N₀ : ℕ := max 6 ((2 * K_all + 1) * 2 ^ K_all)
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn_ge => ?_⟩
  have hn6 : 6 ≤ n := (le_max_left 6 _).trans hn_ge
  have hn_K : (2 * K_all + 1) * 2 ^ K_all ≤ n := (le_max_right 6 _).trans hn_ge
  let k := ac0ParamK n
  have hk_ge_all : K_all ≤ k :=
    Nat.le_findGreatest
      (K_all.lt_two_pow_self.le.trans
        ((Nat.le_mul_of_pos_left _ (by omega)).trans hn_K))
      hn_K
  have hk_shan : B_shan ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk_ge_all
  have hk2 : 2 ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk_ge_all
  have hk_poly : K_poly ≤ k :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk_ge_all
  have hk_n : K_n ≤ k :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk_ge_all
  have hk_inv : K_inv ≤ k :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk_ge_all
  have hk_const : K_const ≤ k :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk_ge_all
  -- Hardwire Shannon-hard f : BoolFun k into hMain n
  obtain ⟨f, hf_hard⟩ := hB_shan k hk_shan
  change 2 ^ k < 3 * k * formulaComplexity f at hf_hard
  have hf_L_pos : 1 ≤ formulaComplexity f := by
    by_contra h0
    have hf0 : formulaComplexity f = 0 := by omega
    rw [hf0, mul_zero] at hf_hard
    exact absurd hf_hard (Nat.not_lt_zero _)
  have hf_not_const : ¬ IsConstant f := fun hc => by
    have := formulaComplexity_eq_zero_iff.mpr hc; omega
  have hmux_ge : formulaComplexity f ≤ formulaComplexity (muxOuter f) :=
    formulaComplexity_le_muxOuter f
  have hmux_not_const : ¬ IsConstant (muxOuter f) := fun hc => by
    have := formulaComplexity_eq_zero_iff.mpr hc; omega
  obtain ⟨hsurj_not_const, hsurj_adv⟩ := surjPow2_softAdversary_ge hk2
  -- Hardwiring projection π_hw : Projection n (2 * k * 2 ^ k)
  have hlen : 2 ^ k + (2 * k) * 2 ^ k ≤ n := by linarith [(ac0ParamK_spec hn6).2.1]
  let π_hw : Projection n ((2 * k) * 2 ^ k) := fun u =>
    if hu1 : u.val < 2 ^ k then
      .const (f ((Cslib.BitString.equivFin k).symm ⟨u.val, hu1⟩))
    else if hu2 : u.val < 2 ^ k + (2 * k) * 2 ^ k then
      .lit ⟨u.val - 2 ^ k, by omega⟩ false
    else
      .const false
  have hproj_eq : projFun (hMain n) π_hw = blockComp (muxOuter f) (surjPow2 k) := by
    funext x
    simp only [projFun_apply, hMain, hn6, ↓reduceDIte, Projection.eval_apply]
    change blockComp
      (muxOuter fun y => (π_hw (Fin.castLE hlen
        (Fin.castAdd (2 * k * 2 ^ k) (Cslib.BitString.equivFin k y)))).eval x)
      (surjPow2 k)
      (fun u => (π_hw (Fin.castLE hlen (Fin.natAdd (2 ^ k) u))).eval x) = _
    congr 2
    · funext y
      have hval :
          (Fin.castLE hlen (Fin.castAdd (2 * k * 2 ^ k) (Cslib.BitString.equivFin k y))).val =
          (Cslib.BitString.equivFin k y).val := rfl
      have hlt : (Cslib.BitString.equivFin k y).val < 2 ^ k := (Cslib.BitString.equivFin k y).isLt
      simp only [π_hw, hval, hlt, ↓reduceDIte, ProjVal.eval_const, Fin.eta,
        Equiv.symm_apply_apply]
    · funext u
      have hval : (Fin.castLE hlen (Fin.natAdd (2 ^ k) u)).val = 2 ^ k + u.val := rfl
      have hnot1 : ¬ (2 ^ k + u.val < 2 ^ k) := by omega
      have hlt2 : 2 ^ k + u.val < 2 ^ k + (2 * k) * 2 ^ k := by omega
      have hsub : (⟨2 ^ k + u.val - 2 ^ k, by omega⟩ : Fin ((2 * k) * 2 ^ k)) = u :=
        Fin.ext (by change 2 ^ k + u.val - 2 ^ k = u.val; omega)
      simp only [π_hw, hval, hnot1, hlt2, ↓reduceDIte, hsub, ProjVal.eval_lit]
      cases x u <;> rfl
  have hcomp_le_main : formulaComplexity (blockComp (muxOuter f) (surjPow2 k)) ≤
      formulaComplexity (hMain n) := by
    rw [← hproj_eq]
    exact formulaComplexity_projFun_le _ _
  have hbc_pos : 1 ≤ formulaComplexity (blockComp (muxOuter f) (surjPow2 k)) :=
    (formulaComplexity_pos_of_not_isConstant hsurj_not_const).trans
      (formulaComplexity_inner_le_blockComp hmux_not_const _)
  have hs_main_pos : 1 ≤ formulaComplexity (hMain n) := hbc_pos.trans hcomp_le_main
  -- Apply Theorem 8.1 (thm_composition_theorem_explicit)
  have h81 := thm_composition_theorem_explicit hmux_not_const hsurj_not_const
  have hmono_s := rpow_one_add_balanceExp_mono (by norm_num : (0 : ℝ) ≤ 42) hbc_pos hcomp_le_main
  have hbound_s :
      1 / (128 * ((2 * k : ℕ) : ℝ) ^ 4) * (formulaComplexity (muxOuter f) : ℝ) *
        softAdversary (surjPow2 k) ^ 2 ≤
      (formulaComplexity (hMain n) : ℝ) ^ (1 + balanceExp 42 (formulaComplexity (hMain n))) :=
    h81.trans hmono_s
  -- Lower-bound LHS by 2 ^ ((3 - δ / 2) * k)
  have hf_real : (2 : ℝ) ^ k / (3 * k) ≤ (formulaComplexity (muxOuter f) : ℝ) := by
    have hk_pos : (0 : ℝ) < 3 * k := by positivity
    rw [div_le_iff₀ hk_pos]
    have h1 : (2 : ℝ) ^ k ≤ 3 * (k : ℝ) * formulaComplexity f := by
      have hnat := hf_hard.le
      have : ((2 ^ k : ℕ) : ℝ) ≤ ((3 * k * formulaComplexity f : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using this
    have h2 : (formulaComplexity f : ℝ) ≤ formulaComplexity (muxOuter f) := by
      exact_mod_cast hmux_ge
    nlinarith
  have hadv_sq : ((2 : ℝ) ^ k / (8 * k)) ^ 2 ≤ softAdversary (surjPow2 k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsurj_adv 2
  have hlhs_alg :
      (2 : ℝ) ^ (3 * (k : ℝ)) / (393216 * (k : ℝ) ^ 7) ≤
      1 / (128 * ((2 * k : ℕ) : ℝ) ^ 4) * (formulaComplexity (muxOuter f) : ℝ) *
        softAdversary (surjPow2 k) ^ 2 := by
    have hprod : 1 / (128 * ((2 * k : ℕ) : ℝ) ^ 4) * ((2 : ℝ) ^ k / (3 * k)) *
        (((2 : ℝ) ^ k / (8 * k)) ^ 2) ≤
        1 / (128 * ((2 * k : ℕ) : ℝ) ^ 4) * (formulaComplexity (muxOuter f) : ℝ) *
          softAdversary (surjPow2 k) ^ 2 := by
      refine mul_le_mul
        (mul_le_mul_of_nonneg_left hf_real (by positivity))
        hadv_sq (by positivity) (by positivity)
    refine le_trans ?_ hprod
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have h23k : (2 : ℝ) ^ (3 * (k : ℝ)) = ((2 : ℝ) ^ k) ^ 3 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_ofNat]
    rw [h23k, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hk_ne]
    ring_nf
    exact le_rfl
  -- Bound 393216 * k^7 ≤ 2 ^ ((δ / 2) * k)
  have h20_le : (393216 : ℝ) ≤ (2 : ℝ) ^ ((δ / 4) * k) := by
    have hδk : (20 : ℝ) ≤ (δ / 4) * k := by
      have hc : (80 / δ : ℝ) ≤ ⌈80 / δ⌉₊ := Nat.le_ceil _
      have hk_r : (K_const : ℝ) ≤ k := by exact_mod_cast hk_const
      have hKeq : (K_const : ℝ) = (⌈80 / δ⌉₊ : ℝ) + 4 := by dsimp [K_const]; push_cast; ring
      have hdiv : 80 / δ ≤ (k : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left hdiv hδ_pos.le
      rw [mul_div_cancel₀ _ hδ_pos.ne'] at hm
      linarith
    calc (393216 : ℝ) ≤ 1048576 := by norm_num
      _ = (2 : ℝ) ^ (20 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((δ / 4) * k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδk
  have hk7_le : (k : ℝ) ^ 7 ≤ (2 : ℝ) ^ ((δ / 4) * k) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ k + 2) 7).trans
      (hK_poly k hk_poly)
  have hden_le : 393216 * (k : ℝ) ^ 7 ≤ (2 : ℝ) ^ ((δ / 2) * k) := by
    calc 393216 * (k : ℝ) ^ 7
        ≤ (2 : ℝ) ^ ((δ / 4) * k) * (2 : ℝ) ^ ((δ / 4) * k) :=
          mul_le_mul h20_le hk7_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((δ / 2) * k) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h2_3md : (2 : ℝ) ^ ((3 - δ / 2) * k) ≤
      (2 : ℝ) ^ (3 * (k : ℝ)) / (393216 * (k : ℝ) ^ 7) := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ ((3 - δ / 2) * k) * (393216 * (k : ℝ) ^ 7)
        ≤ (2 : ℝ) ^ ((3 - δ / 2) * k) * (2 : ℝ) ^ ((δ / 2) * k) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (2 : ℝ) ^ (3 * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- Apply balanceExp inversion to deduce 2 ^ (((3 - δ/2)/(1 + δ/2)) * k) ≤ L(hMain n)
  have hs_lower := hK_inv k hk_inv (formulaComplexity (hMain n)) hs_main_pos
    (h2_3md.trans (hlhs_alg.trans hbound_s))
  -- Relate (n : ℝ) ^ (3 - ε) ≤ 2 ^ (((3 - δ/2)/(1 + δ/2)) * k)
  have hn_upper : (n : ℝ) ≤ (2 : ℝ) ^ ((1 + δ / 4) * k) := by
    have hn_lt := (ac0ParamK_spec hn6).2.2
    have hn_r : (n : ℝ) ≤ (4 * (k : ℝ) + 6) * (2 : ℝ) ^ k := by
      have hnat := hn_lt.le
      have : ((n : ℕ) : ℝ) ≤ (((4 * k + 6) * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [k, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using this
    have h4k6 : 4 * (k : ℝ) + 6 ≤ (k + 2 : ℝ) ^ 3 := by
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hsq : (4 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith
      calc 4 * (k : ℝ) + 6 ≤ (k + 2 : ℝ) * 4 := by linarith
        _ ≤ (k + 2 : ℝ) * (k + 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = (k + 2 : ℝ) ^ 3 := by ring
    have h4k6_pow : 4 * (k : ℝ) + 6 ≤ (2 : ℝ) ^ ((δ / 4) * k) :=
      h4k6.trans (hK_n k hk_n)
    calc (n : ℝ)
        ≤ (2 : ℝ) ^ ((δ / 4) * k) * (2 : ℝ) ^ (k : ℝ) := by
          rw [Real.rpow_natCast]
          exact hn_r.trans (mul_le_mul_of_nonneg_right h4k6_pow (by positivity))
      _ = (2 : ℝ) ^ ((1 + δ / 4) * k) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_rpow : (n : ℝ) ^ (3 - ε) ≤ (2 : ℝ) ^ ((1 + δ / 4) * (3 - 4 * δ) * k) := by
    have h1 : (n : ℝ) ^ (3 - ε) ≤ (n : ℝ) ^ (3 - 4 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h3m4d_nn : 0 ≤ 3 - 4 * δ := by linarith
    have h2 : (n : ℝ) ^ (3 - 4 * δ) ≤ ((2 : ℝ) ^ ((1 + δ / 4) * k)) ^ (3 - 4 * δ) :=
      Real.rpow_le_rpow (by positivity) hn_upper h3m4d_nn
    calc (n : ℝ) ^ (3 - ε)
        ≤ ((2 : ℝ) ^ ((1 + δ / 4) * k)) ^ (3 - 4 * δ) := h1.trans h2
      _ = (2 : ℝ) ^ ((1 + δ / 4) * (3 - 4 * δ) * k) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hexp_cmp : (1 + δ / 4) * (3 - 4 * δ) * (k : ℝ) ≤ (3 - δ / 2) / (1 + δ / 2) * k := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
    rw [le_div_iff₀ (by linarith)]
    have hpoly : (3 - δ / 2) - (1 + δ / 4) * (3 - 4 * δ) * (1 + δ / 2) =
        δ * (5 / 4 + 21 / 8 * δ + 1 / 2 * δ ^ 2) := by ring
    have hnn : 0 ≤ δ * (5 / 4 + 21 / 8 * δ + 1 / 2 * δ ^ 2) := by positivity
    linarith
  exact hn_rpow.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp).trans hs_lower)

end Papers.arxiv_2012_02210
