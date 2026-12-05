module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05301.Defs

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hadamard Kernel Characterization, Green's Function Equivalence, and Maximum Integral

Formalizes the foundational Hadamard fractional calculus and Green's function results from
Laadjal and Adjeroud (`arXiv:2008.05301v1`), using standard Lean axioms:

- **Kernel and left-inversion** (Lemma 6, Eqs. (8)--(9)): annihilation of logarithmic-power sums by
  the Hadamard fractional derivative, general kernel representation, and left-inversion formula.
- **Green's function and linear BVP equivalence** (Lemma 7, Eqs. (10)--(11)): nonnegativity of
  `hadamardGreen`, integral decomposition into Hadamard fractional integrals, continuity of the
  Green integral operator, and two-way equivalence between `IsLinearHadamardBVP` and the Fredholm
  integral equation with `hadamardGreen`.
- **Sharp maximum integral** (Lemma 8, Eq. (13)): closed-form evaluation of
  $\int_a^b |G(x, \tau)|\,\mathrm{d}\tau$, sharp upper bound `greenMaxIntegral`, attainment at
  $x^* = a (b / a)^{(\sigma - 1) / \sigma} \in (a, b)$, and `IsGreatest` / `sSup` characterizations.

## Main declarations

- `Papers.arxiv_2008_05301.lemma_l1_kernel_forward`,
  `Papers.arxiv_2008_05301.lemma_l1_kernel`,
  `Papers.arxiv_2008_05301.lemma_l1_inversion`
- `Papers.arxiv_2008_05301.hadamardGreen_nonneg`,
  `Papers.arxiv_2008_05301.integral_hadamardGreen_mul_eq_sub`,
  `Papers.arxiv_2008_05301.continuousOn_green_integral`,
  `Papers.arxiv_2008_05301.isLinearHadamardBVP_iff_green_integral`
- `Papers.arxiv_2008_05301.integral_abs_hadamardGreen_eq`,
  `Papers.arxiv_2008_05301.integral_abs_hadamardGreen_le`,
  `Papers.arxiv_2008_05301.integral_abs_hadamardGreen_at_maximizer`,
  `Papers.arxiv_2008_05301.isGreatest_integral_abs_hadamardGreen`,
  `Papers.arxiv_2008_05301.sSup_integral_abs_hadamardGreen`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2008_05301

/-! ### Kernel Characterization and Left-Inversion -/

/-- Any real linear combination of the logarithmic-power basis functions
$s \mapsto (\log(s / a))^{\sigma - i}$ ($1 \le i \le \lceil \sigma \rceil_+$) is annihilated by
the Hadamard fractional derivative of order $\sigma > 0$ at every $x > a$. -/
theorem lemma_l1_kernel_forward {σ a x : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hax : a < x)
    (c : Fin (Nat.ceil σ) → ℝ) :
    hadamardDeriv σ a
      (fun s ↦ ∑ i : Fin (Nat.ceil σ), c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) x =
      0 := by
  let n : ℕ := Nat.ceil σ
  have hceil_pos : 0 < n := Nat.ceil_pos.mpr hσ
  have hlo : (n : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff hceil_pos.ne').mp rfl).1
    rw [Nat.cast_sub hceil_pos, Nat.cast_one] at h
    exact h
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  have hx : 0 < x := ha.trans hax
  have hlog : Real.log a < Real.log x := Real.log_lt_log ha hax
  rcases hle.eq_or_lt with hEq | hlt
  · have hnat := hadamardDeriv_natCast n a
      (fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) x
    rw [← hEq] at hnat
    rw [hnat, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ hx]
    have hcomp :
        ((fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) ∘
          Real.exp) =
        fun u ↦ ∑ i : Fin n, c i * (u - Real.log a) ^ (n - (i.1 + 1)) := by
      ext u
      simp only [Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      have hsub : σ - ((i : ℕ) + 1 : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [hEq, Nat.cast_sub (Nat.succ_le_of_lt i.2)]
        push_cast
        ring
      rw [hsub, Real.rpow_natCast]
    rw [hcomp, iteratedDeriv_fun_sum (fun i _ ↦
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).contDiffAt)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hterm :
        iteratedDeriv n (fun u ↦ c i * (u - Real.log a) ^ (n - (i.1 + 1))) (Real.log x) =
          c i * hadamardDeriv (n : ℝ) a
            (fun s ↦ (Real.log (s / a)) ^ ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))) x := by
      rw [hadamardDeriv_natCast, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ hx,
        ← iteratedDeriv_const_mul_field]
      congr 1
      ext u
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      have hsub : (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt i.2)]
      rw [hsub, Real.rpow_natCast]
    rw [hterm, ← hEq,
      hadamardDeriv_log_div_rpow_eq_zero hσ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt i.2) ha hax,
      mul_zero]
  · rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder hσ hlt ha hax]
    have hcomp :
        ((fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) ∘
          Real.exp) =
        fun u ↦ ∑ i : Fin n, c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
      ext u
      simp only [Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
    change riemannLiouvilleDerivOrder n σ (Real.log a) _ (Real.log x) = 0
    rw [hcomp]
    have hβ0 : 0 < (n : ℝ) - σ := sub_pos.mpr hlt
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ᶠ y in 𝓝 (Real.log x),
          RiemannLiouvilleIntegrable ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y := by
      intro i _
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hexp : -1 < σ - ((i : ℕ) + 1 : ℝ) := by
        have hi : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.2
        linarith
      simpa [smul_eq_mul] using
        (riemannLiouvilleIntegrable_sub_rpow hβ0 hexp (Real.log a) y).smul (c i)
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ n
          (riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))))
          (Real.log x) := by
      intro i _
      have hexp : -1 < σ - ((i : ℕ) + 1 : ℝ) := by
        have hi : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.2
        linarith
      let K : ℝ := c i * (Real.Gamma (σ - ((i : ℕ) + 1 : ℝ) + 1) /
        Real.Gamma ((n : ℝ) - σ + (σ - ((i : ℕ) + 1 : ℝ)) + 1))
      have hpoly : ContDiffAt ℝ n
          (fun y ↦ K * (y - Real.log a) ^ (n - (i.1 + 1))) (Real.log x) :=
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).contDiffAt
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlog] with y hy
      have hsmul : riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
          (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y =
          c i * riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y :=
        riemannLiouvilleIntegral_const_smul ((n : ℝ) - σ) (Real.log a) (c i)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y
      rw [hsmul, riemannLiouvilleIntegral_sub_rpow hβ0 hexp hy]
      have hsub : (n : ℝ) - σ + (σ - ((i : ℕ) + 1 : ℝ)) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt i.2)]
        push_cast
        ring
      dsimp only [K]
      rw [hsub, Real.rpow_natCast]
      ring
    rw [riemannLiouvilleDerivOrder_sum Finset.univ hint hcd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul :
        riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) =
        c i * riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) :=
      riemannLiouvilleDerivOrder_smul n σ (Real.log a) (c i)
        (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x)
    rw [hsmul]
    have hterm :
        riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) =
        hadamardDeriv σ a
          (fun s ↦ (Real.log (s / a)) ^ (σ - ((i.1 + 1 : ℕ) : ℝ))) x := by
      rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder hσ hlt ha hax]
      refine riemannLiouvilleDerivOrder_congr (a := Real.log a) (b := Real.log x + 1)
        ⟨hlog, by linarith⟩ fun u _ ↦ ?_
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp,
        Nat.cast_add, Nat.cast_one]
    rw [hterm,
      hadamardDeriv_log_div_rpow_eq_zero hσ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt i.2) ha hax,
      mul_zero]

/-- General kernel representation for the Hadamard fractional derivative of order $\sigma > 0$:
a continuous function $u$ on $[a, b]$ with $J_{a^+}^{\lceil \sigma \rceil - \sigma} u \in
C^{\lceil \sigma \rceil}([a, b])$ and ${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u = 0$ on $(a, b)$
is a real linear combination of $(\log(x / a))^{\sigma - i}$ on $(a, b]$. -/
theorem lemma_l1_kernel {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hg : ContDiffOn ℝ (Nat.ceil σ)
      (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) (Icc a b))
    (hzero : ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = 0) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ x ∈ Ioc a b,
      u x = ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  obtain ⟨c, hc⟩ := hadamardDeriv_eq_zero_iff_sum hσ ha hab hu hg hzero
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hc x hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Left-inversion formula for the Hadamard fractional derivative of order $\sigma > 0$: for
$u \in C([a, b])$ with $J_{a^+}^{\lceil \sigma \rceil - \sigma} u \in
C^{\lceil \sigma \rceil}([a, b])$, there exist constants $c_1, \dots, c_{\lceil \sigma \rceil}$
such that $(J_{a^+}^\sigma {}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u)(x) =
u(x) + \sum_i c_i (\log(x / a))^{\sigma - i}$ on $(a, b]$. -/
theorem lemma_l1_inversion {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hg : ContDiffOn ℝ (Nat.ceil σ)
      (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) (Icc a b)) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ x ∈ Ioc a b,
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        u x + ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  obtain ⟨c, hc⟩ := hadamardIntegral_hadamardDeriv_eq_add_sum hσ ha hab hu hg
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hc x hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-! ### Green's Function Properties and Linear BVP Equivalence -/

/-- Nonnegativity of the Hadamard Green's function on $[a, b] \times [a, b]$ for $\sigma > 1$ and
$0 < a < b$. -/
theorem hadamardGreen_nonneg {σ a b x τ : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    0 ≤ hadamardGreen σ a b x τ := by
  have hσ0 : 0 < σ := by linarith
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hτ_pos : 0 < τ := ha.trans_le hτ.1
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hb_pos : 0 < b := ha.trans hab
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hxa : 0 ≤ Real.log (x / a) := Real.log_nonneg ((one_le_div ha).mpr hx.1)
  have hbτ : 0 ≤ Real.log (b / τ) := Real.log_nonneg ((one_le_div hτ_pos).mpr hτ.2)
  by_cases h : τ ≤ x
  · rw [hadamardGreen_of_le h]
    have hdiff : 0 ≤ (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) *
        (Real.log (b / τ)) ^ (σ - 1) - (Real.log (x / τ)) ^ (σ - 1) := by
      rw [sub_nonneg, ← Real.mul_rpow (div_nonneg hxa hL.le) hbτ]
      refine Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hτ_pos).mpr h)) ?_ (by linarith)
      have hlog_xτ : Real.log (x / τ) = Real.log (x / a) - Real.log (τ / a) := by
        rw [Real.log_div hx_pos.ne' hτ_pos.ne', Real.log_div hx_pos.ne' ha.ne',
          Real.log_div hτ_pos.ne' ha.ne']
        ring
      have hlog_bτ : Real.log (b / τ) = Real.log (b / a) - Real.log (τ / a) := by
        rw [Real.log_div hb_pos.ne' hτ_pos.ne', Real.log_div hb_pos.ne' ha.ne',
          Real.log_div hτ_pos.ne' ha.ne']
        ring
      rw [hlog_xτ, hlog_bτ]
      have ht : 0 ≤ Real.log (τ / a) := Real.log_nonneg ((one_le_div ha).mpr hτ.1)
      have hsL : Real.log (x / a) ≤ Real.log (b / a) :=
        Real.log_le_log (div_pos hx_pos ha) (div_le_div_of_nonneg_right hx.2 ha.le)
      have hid : Real.log (x / a) / Real.log (b / a) * (Real.log (b / a) - Real.log (τ / a)) -
          (Real.log (x / a) - Real.log (τ / a)) =
          Real.log (τ / a) * (Real.log (b / a) - Real.log (x / a)) / Real.log (b / a) := by
        field_simp [hL.ne']
        ring
      linarith [show 0 ≤ Real.log (τ / a) * (Real.log (b / a) - Real.log (x / a)) /
          Real.log (b / a) from div_nonneg (mul_nonneg ht (sub_nonneg.mpr hsL)) hL.le]
    exact mul_nonneg (div_nonneg zero_le_one hG.le)
      (mul_nonneg hdiff (div_nonneg zero_le_one hτ_pos.le))
  · rw [hadamardGreen_of_lt (not_le.mp h)]
    positivity

/-- Decomposition of the Green integral $\int_a^b G(x, \tau) y(\tau)\,\mathrm{d}\tau$ as a linear
combination of Hadamard fractional integrals for continuous $y$ on $[a, b]$. -/
theorem integral_hadamardGreen_mul_eq_sub {σ a b x : ℝ} {y : ℝ → ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b)
    (hy : ContinuousOn y (Icc a b)) :
    (∫ τ in a..b, hadamardGreen σ a b x τ * y τ) =
      (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * hadamardIntegral σ a y b -
        hadamardIntegral σ a y x := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hb_pos : 0 < b := ha.trans hab
  set c : ℝ := (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1)
  let k₁ : ℝ → ℝ := fun τ ↦ (Real.log (b / τ)) ^ (σ - 1) / (Real.Gamma σ * τ) * y τ
  let k₂ : ℝ → ℝ := fun τ ↦ (Real.log (x / τ)) ^ (σ - 1) / (Real.Gamma σ * τ) * y τ
  have hk₁_cont : ContinuousOn k₁ (Icc a b) := by
    have hdiv : ContinuousOn (fun τ : ℝ ↦ b / τ) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun τ hτ ↦ (ha.trans_le hτ.1).ne'
    have hlog : ContinuousOn (fun τ : ℝ ↦ Real.log (b / τ)) (Icc a b) :=
      hdiv.log fun τ hτ ↦ (div_pos hb_pos (ha.trans_le hτ.1)).ne'
    exact ((hlog.rpow_const fun _ _ ↦ Or.inr (by linarith)).div
      (continuousOn_const.mul continuousOn_id)
      fun τ hτ ↦ mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
        (ha.trans_le hτ.1).ne').mul hy
  have hk₂_cont : ContinuousOn k₂ (Icc a x) := by
    have hdiv : ContinuousOn (fun τ : ℝ ↦ x / τ) (Icc a x) :=
      continuousOn_const.div continuousOn_id fun τ hτ ↦ (ha.trans_le hτ.1).ne'
    have hlog : ContinuousOn (fun τ : ℝ ↦ Real.log (x / τ)) (Icc a x) :=
      hdiv.log fun τ hτ ↦ (div_pos hx_pos (ha.trans_le hτ.1)).ne'
    exact ((hlog.rpow_const fun _ _ ↦ Or.inr (by linarith)).div
      (continuousOn_const.mul continuousOn_id)
      fun τ hτ ↦ mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
        (ha.trans_le hτ.1).ne').mul (hy.mono (Icc_subset_Icc_right hx.2))
  have hk₁_int_ab : IntervalIntegrable k₁ volume a b := hk₁_cont.intervalIntegrable_of_Icc hab.le
  have hk₁_int_ax : IntervalIntegrable k₁ volume a x :=
    (hk₁_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hk₁_int_xb : IntervalIntegrable k₁ volume x b :=
    (hk₁_cont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
  have hk₂_int_ax : IntervalIntegrable k₂ volume a x := hk₂_cont.intervalIntegrable_of_Icc hx.1
  have hleft_eq : EqOn (fun τ ↦ hadamardGreen σ a b x τ * y τ) (fun τ ↦ c * k₁ τ - k₂ τ)
      (Ioc a x) := by
    intro τ hτ
    dsimp only
    rw [hadamardGreen_of_le hτ.2]
    dsimp only [k₁, k₂]
    ring
  have hright_eq : EqOn (fun τ ↦ hadamardGreen σ a b x τ * y τ) (fun τ ↦ c * k₁ τ)
      (Ioc x b) := by
    intro τ hτ
    dsimp only
    rw [hadamardGreen_of_lt hτ.1]
    dsimp only [k₁]
    ring
  have hint_ax : IntervalIntegrable (fun τ ↦ hadamardGreen σ a b x τ * y τ) volume a x := by
    refine ((hk₁_int_ax.const_mul c).sub hk₂_int_ax).congr ?_
    rw [uIoc_of_le hx.1]
    exact fun τ hτ ↦ (hleft_eq hτ).symm
  have hint_xb : IntervalIntegrable (fun τ ↦ hadamardGreen σ a b x τ * y τ) volume x b := by
    refine (hk₁_int_xb.const_mul c).congr ?_
    rw [uIoc_of_le hx.2]
    exact fun τ hτ ↦ (hright_eq hτ).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xb]
  have hI_ax : (∫ τ in a..x, hadamardGreen σ a b x τ * y τ) =
      (∫ τ in a..x, c * k₁ τ) - (∫ τ in a..x, k₂ τ) := by
    rw [← intervalIntegral.integral_sub (hk₁_int_ax.const_mul c) hk₂_int_ax]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le hx.1] at hτ
    exact hleft_eq hτ
  have hI_xb : (∫ τ in x..b, hadamardGreen σ a b x τ * y τ) = ∫ τ in x..b, c * k₁ τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le hx.2] at hτ
    exact hright_eq hτ
  rw [hI_ax, hI_xb, sub_add_eq_add_sub,
    intervalIntegral.integral_add_adjacent_intervals (hk₁_int_ax.const_mul c)
      (hk₁_int_xb.const_mul c),
    intervalIntegral.integral_const_mul]
  have hIb : (∫ τ in a..b, k₁ τ) = hadamardIntegral σ a y b := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, hadamardIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [k₁, smul_eq_mul]
  have hIx : (∫ τ in a..x, k₂ τ) = hadamardIntegral σ a y x := by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo, hadamardIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [k₂, smul_eq_mul]
  rw [hIb, hIx]

/-- Continuity on $[a, b]$ of the inhomogeneous Green integral operator associated with the linear
Hadamard boundary value problem. -/
theorem continuousOn_green_integral {σ a b B : ℝ} {y : ℝ → ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn
      (fun x ↦ (∫ τ in a..b, hadamardGreen σ a b x τ * y τ) +
        B * (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1))
      (Icc a b) := by
  have hdiv : ContinuousOn (fun x : ℝ ↦ x / a) (Icc a b) :=
    continuousOn_id.div continuousOn_const fun _ _ ↦ ha.ne'
  have hpow : ContinuousOn (fun x ↦ (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1)) (Icc a b) :=
    ((hdiv.log fun x hx ↦ (div_pos (ha.trans_le hx.1) ha).ne').div_const _).rpow_const
      fun _ _ ↦ Or.inr (by linarith)
  have hmain : ContinuousOn
      (fun x ↦ (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * hadamardIntegral σ a y b -
        hadamardIntegral σ a y x + B * (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1))
      (Icc a b) :=
    ((hpow.mul continuousOn_const).sub
      (continuousOn_hadamardIntegral (by linarith) ha hab.le hy)).add
      (continuousOn_const.mul hpow)
  refine hmain.congr fun x hx ↦ ?_
  rw [integral_hadamardGreen_mul_eq_sub hσ ha hab hx hy]

private lemma hadamardIntegralUnital_green_formula {σ a b C : ℝ} {y u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b) (hy : ContinuousOn y (Icc a b))
    (huv : ∀ x ∈ Icc a b, u x = C * (Real.log (x / a)) ^ (σ - 1) - hadamardIntegral σ a y x) :
    ∃ K : ℝ, ∀ x ∈ Ioo a b,
      hadamardIntegralUnital (2 - σ) a u x =
        K * Real.log (x / a) -
          riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) (Real.log x) := by
  have hσ0 : 0 < σ := by linarith
  rcases hσ2.eq_or_lt with rfl | hσ2_lt
  · refine ⟨C, fun x hx ↦ ?_⟩
    rw [sub_self, hadamardIntegralUnital_zero, huv x (Ioo_subset_Icc_self hx),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      hadamardIntegral_eq_riemannLiouvilleIntegral 2 ha hx.1.le y]
  · have hβ : 0 < 2 - σ := sub_pos.mpr hσ2_lt
    have hne : (2 - σ) ≠ 0 := hβ.ne'
    refine ⟨C * Real.Gamma σ, fun x hx ↦ ?_⟩
    rw [hadamardIntegralUnital_of_ne_zero hne]
    let f₁ : ℝ → ℝ := fun s ↦ C * (Real.log (s / a)) ^ (σ - 1)
    let f₂ : ℝ → ℝ := hadamardIntegral σ a y
    have hcongr : hadamardIntegral (2 - σ) a u x = hadamardIntegral (2 - σ) a (f₁ - f₂) x :=
      hadamardIntegral_congr fun s hs ↦
        huv s ⟨hs.1.le, hs.2.le.trans hx.2.le⟩
    have hf₁_cont : ContinuousOn f₁ (Icc a x) := by
      have hdiv : ContinuousOn (fun s : ℝ ↦ s / a) (Icc a x) :=
        continuousOn_id.div continuousOn_const fun _ _ ↦ ha.ne'
      exact continuousOn_const.mul
        ((hdiv.log fun s hs ↦ (div_pos (ha.trans_le hs.1) ha).ne').rpow_const
          fun _ _ ↦ Or.inr (by linarith))
    have hf₂_cont : ContinuousOn f₂ (Icc a x) :=
      (continuousOn_hadamardIntegral hσ0 ha hab.le hy).mono (Icc_subset_Icc_right hx.2.le)
    rw [hcongr, hadamardIntegral_sub (hf₁_cont.hadamardIntegrable hβ ha)
      (hf₂_cont.hadamardIntegrable hβ ha)]
    have h1 : hadamardIntegral (2 - σ) a f₁ x = C * Real.Gamma σ * Real.log (x / a) := by
      have hsmul : hadamardIntegral (2 - σ) a f₁ x =
          C * hadamardIntegral (2 - σ) a (fun s ↦ (Real.log (s / a)) ^ (σ - 1)) x :=
        hadamardIntegral_const_smul (2 - σ) a C (fun s ↦ (Real.log (s / a)) ^ (σ - 1)) x
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
      rw [hsmul, hadamardIntegral_log_div_rpow hβ (by linarith) ha hx.1,
        show σ - 1 + 1 = σ by ring, show 2 - σ + (σ - 1) + 1 = 2 by ring,
        show 2 - σ + (σ - 1) = 1 by ring, hG2, div_one, Real.rpow_one]
      ring
    have h2 : hadamardIntegral (2 - σ) a f₂ x =
        riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) (Real.log x) := by
      rw [hadamardIntegral_hadamardIntegral hβ hσ0 ha hx.1.le
          (hy.mono (Icc_subset_Icc_right hx.2.le)),
        show 2 - σ + σ = 2 by ring,
        hadamardIntegral_eq_riemannLiouvilleIntegral 2 ha hx.1.le y]
    rw [h1, h2]

/-- Two-way equivalence between the linear Hadamard two-point boundary value problem and its
Green's function integral equation for $1 < \sigma \le 2$, $0 < a < b$, and $y \in C([a, b])$. -/
theorem isLinearHadamardBVP_iff_green_integral {σ a b B : ℝ} {y u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b)
    (hy : ContinuousOn y (Icc a b)) :
    IsLinearHadamardBVP σ a b B y u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ x ∈ Icc a b,
          u x = (∫ τ in a..b, hadamardGreen σ a b x τ * y τ) +
            B * (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) := by
  have hσ0 : 0 < σ := by linarith
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hLpow : 0 < (Real.log (b / a)) ^ (σ - 1) := Real.rpow_pos_of_pos hL _
  constructor
  · intro hsol
    rw [isLinearHadamardBVP_iff] at hsol
    rcases hsol with ⟨hu, hg, hua, hub, heq⟩
    refine ⟨hu, fun x hx ↦ ?_⟩
    obtain ⟨c₁, hc₁⟩ := hadamardDeriv_order_two_representation hσ1 hσ2 ha hab hu hy.neg hg heq
    have hrepr : ∀ t ∈ Icc a b,
        u t = -hadamardIntegral σ a y t + (Real.log (t / a)) ^ (σ - 1) * c₁ := fun t ht ↦ by
      have h1 := hc₁ t ht
      rw [hua, ite_self, add_zero, hadamardIntegral_neg, smul_eq_mul] at h1
      exact h1
    have hbc : c₁ = (hadamardIntegral σ a y b + B) / (Real.log (b / a)) ^ (σ - 1) := by
      have hb := hrepr b (right_mem_Icc.mpr hab.le)
      rw [hub] at hb
      field_simp [hLpow.ne']
      linarith
    rw [hrepr x hx, hbc, integral_hadamardGreen_mul_eq_sub hσ1 ha hab hx hy]
    have hxa : 0 ≤ Real.log (x / a) := Real.log_nonneg ((one_le_div ha).mpr hx.1)
    rw [Real.div_rpow hxa hL.le]
    field_simp [hLpow.ne']
    ring
  · rintro ⟨hu, heq_int⟩
    rw [isLinearHadamardBVP_iff]
    set C : ℝ := (hadamardIntegral σ a y b + B) / (Real.log (b / a)) ^ (σ - 1)
    have huv : ∀ x ∈ Icc a b,
        u x = C * (Real.log (x / a)) ^ (σ - 1) - hadamardIntegral σ a y x := fun x hx ↦ by
      rw [heq_int x hx, integral_hadamardGreen_mul_eq_sub hσ1 ha hab hx hy]
      have hxa : 0 ≤ Real.log (x / a) := Real.log_nonneg ((one_le_div ha).mpr hx.1)
      rw [Real.div_rpow hxa hL.le]
      dsimp only [C]
      field_simp [hLpow.ne']
      ring
    have hua : u a = 0 := by
      rw [huv a (left_mem_Icc.mpr hab.le), div_self ha.ne', Real.log_one,
        Real.zero_rpow (by linarith), mul_zero, hadamardIntegral_of_le le_rfl, sub_zero]
    have hub : u b = B := by
      rw [huv b (right_mem_Icc.mpr hab.le)]
      dsimp only [C]
      field_simp [hLpow.ne']
      ring
    obtain ⟨K, hK⟩ := hadamardIntegralUnital_green_formula hσ1 hσ2 ha hab hy huv
    have hy_exp : ContinuousOn (y ∘ Real.exp) (Icc (Real.log a) (Real.log b)) :=
      hy.comp Real.continuous_exp.continuousOn fun t ht ↦
        ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr ht.1,
          by simpa [Real.exp_log (ha.trans hab)] using Real.exp_le_exp.mpr ht.2⟩
    have hrl_cd : ContDiffOn ℝ 2 (riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp))
        (Ioo (Real.log a) (Real.log b)) := by
      simpa using contDiffOn_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hy_exp
    have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioo a b) :=
      fun x hx ↦ (Real.contDiffAt_log.mpr (ha.trans hx.1).ne').contDiffWithinAt
    have hlog_maps : MapsTo Real.log (Ioo a b) (Ioo (Real.log a) (Real.log b)) := fun x hx ↦
      ⟨Real.log_lt_log ha hx.1, Real.log_lt_log (ha.trans hx.1) hx.2⟩
    have hg_cd : ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) := by
      have hcd_rhs : ContDiffOn ℝ 2
          (fun x ↦ K * Real.log (x / a) -
            riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) (Real.log x))
          (Ioo a b) := by
        have h1 : ContDiffOn ℝ 2 (fun x ↦ K * Real.log (x / a)) (Ioo a b) :=
          contDiffOn_const.mul fun x hx ↦
            ((Real.contDiffAt_log.mpr (div_pos (ha.trans hx.1) ha).ne').comp x
              (contDiffAt_id.div_const a)).contDiffWithinAt
        exact h1.sub (hrl_cd.comp hlog_cd hlog_maps)
      exact hcd_rhs.congr hK
    have hderiv : ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = -y x := fun x hx ↦ by
      have hceil : Nat.ceil σ = 2 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num; exact ⟨hσ1, hσ2⟩
      rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hσ0.ne'), hceil]
      have hcast : ((2 : ℕ) : ℝ) - σ = 2 - σ := by norm_num
      rw [hcast]
      rw [iteratedDeltaDeriv_congr isOpen_Ioo hK hx,
        iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp 2 _ (ha.trans hx.1)]
      have hcomp :
          ((fun t ↦ K * Real.log (t / a) -
            riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) (Real.log t)) ∘ Real.exp) =
          (fun s ↦ K * (s - Real.log a)) -
            riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) := by
        ext s
        simp only [Function.comp_apply, Pi.sub_apply,
          Real.log_div (Real.exp_pos s).ne' ha.ne', Real.log_exp]
      rw [hcomp]
      have hlogx : Real.log x ∈ Ioo (Real.log a) (Real.log b) := hlog_maps hx
      have hlin_cd : ContDiffAt ℝ 2 (fun s ↦ K * (s - Real.log a)) (Real.log x) :=
        (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffAt
      have hrl_at : ContDiffAt ℝ 2 (riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp))
          (Real.log x) :=
        hrl_cd.contDiffAt (isOpen_Ioo.mem_nhds hlogx)
      rw [iteratedDeriv_sub hlin_cd hrl_at]
      have hlin2 : iteratedDeriv 2 (fun s ↦ K * (s - Real.log a)) (Real.log x) = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun s ↦ K * (s - Real.log a)) = fun _ ↦ K := by
          ext s
          have h := ((hasDerivAt_id' s).sub_const (Real.log a)).const_mul K
          rw [h.deriv, mul_one]
        rw [hd1, deriv_const]
      have hrl2 :
          iteratedDeriv 2 (riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp)) (Real.log x) =
            y x := by
        have h := iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hy_exp hlogx
        simpa [Function.comp_apply, Real.exp_log (ha.trans hx.1)] using h
      rw [hlin2, hrl2, zero_sub]
    exact ⟨hu, hg_cd, hua, hub, hderiv⟩

/-! ### Sharp Maximum Integral of the Green's Function -/

/-- Closed-form evaluation of $\int_a^b |G(x, \tau)|\,\mathrm{d}\tau$ for $x \in [a, b]$. -/
theorem integral_abs_hadamardGreen_eq {σ a b x : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |hadamardGreen σ a b x τ|) =
      (Real.log (b / a) * (Real.log (x / a)) ^ (σ - 1) - (Real.log (x / a)) ^ σ) /
        Real.Gamma (σ + 1) := by
  have hσ0 : 0 < σ := by linarith
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hxa : 0 ≤ Real.log (x / a) := Real.log_nonneg ((one_le_div ha).mpr hx.1)
  have hcongr : (∫ τ in a..b, |hadamardGreen σ a b x τ|) =
      ∫ τ in a..b, hadamardGreen σ a b x τ * (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hab.le] at hτ
    rw [abs_of_nonneg (hadamardGreen_nonneg hσ ha hab hx hτ), mul_one]
  rw [hcongr, integral_hadamardGreen_mul_eq_sub hσ ha hab hx continuousOn_const,
    hadamardIntegral_const hσ0 ha hab.le (1 : ℝ),
    hadamardIntegral_const hσ0 ha hx.1 (1 : ℝ)]
  simp only [smul_eq_mul, mul_one]
  rw [Real.div_rpow hxa hL.le]
  have hLpow : (Real.log (b / a)) ^ σ = (Real.log (b / a)) ^ (σ - 1) * Real.log (b / a) := by
    rw [show (Real.log (b / a)) ^ σ = (Real.log (b / a)) ^ ((σ - 1) + 1) by congr 1; ring,
      Real.rpow_add hL, Real.rpow_one]
  rw [hLpow]
  have hLne : (Real.log (b / a)) ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hGne : Real.Gamma (σ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hLne, hGne]

private lemma rpow_sub_one_mul_one_sub_le {σ t : ℝ} (hσ : 1 < σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ (σ - 1) * (1 - t) ≤ (σ - 1) ^ (σ - 1) / σ ^ σ := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let w₁ : ℝ := (σ - 1) / σ
  let w₂ : ℝ := 1 / σ
  let p₁ : ℝ := (σ / (σ - 1)) * t
  let p₂ : ℝ := σ * (1 - t)
  have hw₁ : 0 ≤ w₁ := div_nonneg hσ1.le hσ0.le
  have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hσ0.le
  have hp₁ : 0 ≤ p₁ := mul_nonneg (div_nonneg hσ0.le hσ1.le) ht0
  have hp₂ : 0 ≤ p₂ := mul_nonneg hσ0.le (sub_nonneg.mpr ht1)
  have hw : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    field_simp [hσ0.ne']
    ring
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ 1 := by
    calc p₁ ^ w₁ * p₂ ^ w₂
        ≤ w₁ * p₁ + w₂ * p₂ :=
          Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
      _ = 1 := by
          dsimp only [w₁, w₂, p₁, p₂]
          field_simp [hσ0.ne', hσ1.ne']
          ring
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _)) hamgm hσ0.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _),
    ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂] at hrpow
  have hw₁σ : w₁ * σ = σ - 1 := by dsimp only [w₁]; field_simp [hσ0.ne']
  have hw₂σ : w₂ * σ = 1 := by dsimp only [w₂]; field_simp [hσ0.ne']
  rw [hw₁σ, hw₂σ, Real.rpow_one] at hrpow
  dsimp only [p₁, p₂] at hrpow
  rw [Real.mul_rpow (div_nonneg hσ0.le hσ1.le) ht0, Real.div_rpow hσ0.le hσ1.le] at hrpow
  have hσ_pow : σ ^ σ = σ ^ (σ - 1) * σ := by
    rw [show σ ^ σ = σ ^ ((σ - 1) + 1) by congr 1; ring, Real.rpow_add hσ0, Real.rpow_one]
  have hσpow_pos : 0 < σ ^ σ := Real.rpow_pos_of_pos hσ0 _
  have hσ1pow_pos : 0 < (σ - 1) ^ (σ - 1) := Real.rpow_pos_of_pos hσ1 _
  rw [le_div_iff₀ hσpow_pos]
  have hrpow' : (σ ^ (σ - 1) * σ) * (t ^ (σ - 1) * (1 - t)) ≤ (σ - 1) ^ (σ - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hrpow hσ1pow_pos.le
    rw [one_mul] at hmul
    have hlhs : σ ^ (σ - 1) / (σ - 1) ^ (σ - 1) * t ^ (σ - 1) * (σ * (1 - t)) *
        (σ - 1) ^ (σ - 1) = (σ ^ (σ - 1) * σ) * (t ^ (σ - 1) * (1 - t)) := by
      field_simp [hσ1pow_pos.ne']
    linarith
  rw [hσ_pow]
  linarith

/-- Sharp upper bound on $\int_a^b |G(x, \tau)|\,\mathrm{d}\tau$ for all $x \in [a, b]$. -/
theorem integral_abs_hadamardGreen_le {σ a b x : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |hadamardGreen σ a b x τ|) ≤ greenMaxIntegral σ a b := by
  have hσ0 : 0 < σ := by linarith
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hxa : 0 ≤ Real.log (x / a) := Real.log_nonneg ((one_le_div ha).mpr hx.1)
  have hxL : Real.log (x / a) ≤ Real.log (b / a) :=
    Real.log_le_log (div_pos (ha.trans_le hx.1) ha) (div_le_div_of_nonneg_right hx.2 ha.le)
  rw [integral_abs_hadamardGreen_eq hσ ha hab hx, greenMaxIntegral_def]
  have hG : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσ0.ne'
  have hσ_succ : σ ^ (σ + 1) = σ ^ σ * σ := by
    rw [Real.rpow_add hσ0, Real.rpow_one]
  have hGpos : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgoal_eq :
      (σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ) =
        ((σ - 1) ^ (σ - 1) / σ ^ σ * (Real.log (b / a)) ^ σ) / Real.Gamma (σ + 1) := by
    rw [hG, hσ_succ]
    have hσpow_ne : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
    have hGσ_ne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
    field_simp [hσpow_ne, hGσ_ne, hσ0.ne']
  rw [hgoal_eq]
  refine div_le_div_of_nonneg_right ?_ hGpos.le
  set t : ℝ := Real.log (x / a) / Real.log (b / a)
  have ht0 : 0 ≤ t := div_nonneg hxa hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).mpr hxL
  have hs : Real.log (x / a) = t * Real.log (b / a) := (div_mul_cancel₀ _ hL.ne').symm
  have hnum : Real.log (b / a) * (Real.log (x / a)) ^ (σ - 1) - (Real.log (x / a)) ^ σ =
      t ^ (σ - 1) * (1 - t) * (Real.log (b / a)) ^ σ := by
    rw [hs, Real.mul_rpow ht0 hL.le, Real.mul_rpow ht0 hL.le]
    have hLpow : (Real.log (b / a)) ^ σ = Real.log (b / a) * (Real.log (b / a)) ^ (σ - 1) := by
      rw [show (Real.log (b / a)) ^ σ = (Real.log (b / a)) ^ (1 + (σ - 1)) by congr 1; ring,
        Real.rpow_add hL, Real.rpow_one]
    have htpow : t ^ σ = t ^ (σ - 1) * t := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · rw [← ht0', Real.zero_rpow hσ0.ne', Real.zero_rpow (by linarith), zero_mul]
      · rw [show t ^ σ = t ^ ((σ - 1) + 1) by congr 1; ring, Real.rpow_add ht_pos, Real.rpow_one]
    rw [hLpow, htpow]
    ring
  rw [hnum]
  exact mul_le_mul_of_nonneg_right (rpow_sub_one_mul_one_sub_le hσ ht0 ht1)
    (Real.rpow_nonneg hL.le _)

/-- The unique interior maximizer $x^* = a (b / a)^{(\sigma - 1) / \sigma}$ lies in $(a, b)$ and
attains the sharp upper bound `greenMaxIntegral`. -/
theorem integral_abs_hadamardGreen_at_maximizer {σ a b : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) :
    a * (b / a) ^ ((σ - 1) / σ) ∈ Ioo a b ∧
      (∫ τ in a..b, |hadamardGreen σ a b (a * (b / a) ^ ((σ - 1) / σ)) τ|) =
        greenMaxIntegral σ a b := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hba0 : 0 < b / a := by linarith
  have hexp0 : 0 < (σ - 1) / σ := div_pos hσ1 hσ0
  have hexp1 : (σ - 1) / σ < 1 := (div_lt_one hσ0).mpr (by linarith)
  have hmem : a * (b / a) ^ ((σ - 1) / σ) ∈ Ioo a b := by
    constructor
    · have h1 : (1 : ℝ) < (b / a) ^ ((σ - 1) / σ) := Real.one_lt_rpow hba hexp0
      nlinarith
    · have h2 : (b / a) ^ ((σ - 1) / σ) < b / a := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hba hexp1
      have h3 := mul_lt_mul_of_pos_left h2 ha
      rwa [mul_div_cancel₀ _ ha.ne'] at h3
  refine ⟨hmem, ?_⟩
  rw [integral_abs_hadamardGreen_eq hσ ha hab (Ioo_subset_Icc_self hmem), greenMaxIntegral_def]
  have hlog_x : Real.log (a * (b / a) ^ ((σ - 1) / σ) / a) =
      ((σ - 1) / σ) * Real.log (b / a) := by
    rw [mul_div_cancel_left₀ _ ha.ne', Real.log_rpow hba0]
  rw [hlog_x]
  have hL : 0 < Real.log (b / a) := Real.log_pos hba
  rw [Real.mul_rpow hexp0.le hL.le, Real.mul_rpow hexp0.le hL.le,
    Real.div_rpow hσ1.le hσ0.le, Real.div_rpow hσ1.le hσ0.le]
  have hLpow : (Real.log (b / a)) ^ σ = Real.log (b / a) * (Real.log (b / a)) ^ (σ - 1) := by
    rw [show (Real.log (b / a)) ^ σ = (Real.log (b / a)) ^ (1 + (σ - 1)) by congr 1; ring,
      Real.rpow_add hL, Real.rpow_one]
  have hσ1_pow : (σ - 1) ^ σ = (σ - 1) ^ (σ - 1) * (σ - 1) := by
    rw [show (σ - 1) ^ σ = (σ - 1) ^ ((σ - 1) + 1) by congr 1; ring,
      Real.rpow_add hσ1, Real.rpow_one]
  have hσ_pow : σ ^ σ = σ ^ (σ - 1) * σ := by
    rw [show σ ^ σ = σ ^ ((σ - 1) + 1) by congr 1; ring, Real.rpow_add hσ0, Real.rpow_one]
  have hσ_succ : σ ^ (σ + 1) = σ ^ σ * σ := by
    rw [Real.rpow_add hσ0, Real.rpow_one]
  have hG : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσ0.ne'
  rw [hLpow, hσ1_pow, hσ_succ, hσ_pow, hG]
  have hσ1_ne : (σ - 1) ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ1 _).ne'
  have hσ_ne : σ ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
  have hG_ne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
  field_simp [hσ1_ne, hσ_ne, hG_ne, hσ0.ne']
  ring

/-- The quantity `greenMaxIntegral σ a b` is the greatest value of
$x \mapsto \int_a^b |G(x, \tau)|\,\mathrm{d}\tau$ on $[a, b]$. -/
theorem isGreatest_integral_abs_hadamardGreen {σ a b : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) :
    IsGreatest ((fun x ↦ ∫ τ in a..b, |hadamardGreen σ a b x τ|) '' Icc a b)
      (greenMaxIntegral σ a b) := by
  obtain ⟨hmem, heq⟩ := integral_abs_hadamardGreen_at_maximizer hσ ha hab
  refine ⟨⟨a * (b / a) ^ ((σ - 1) / σ), Ioo_subset_Icc_self hmem, heq⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact integral_abs_hadamardGreen_le hσ ha hab hx

/-- The supremum of $\int_a^b |G(x, \tau)|\,\mathrm{d}\tau$ over $x \in [a, b]$ equals
`greenMaxIntegral σ a b`. -/
theorem sSup_integral_abs_hadamardGreen {σ a b : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) :
    sSup ((fun x ↦ ∫ τ in a..b, |hadamardGreen σ a b x τ|) '' Icc a b) =
      greenMaxIntegral σ a b :=
  (isGreatest_integral_abs_hadamardGreen hσ ha hab).csSup_eq

end Papers.arxiv_2008_05301
