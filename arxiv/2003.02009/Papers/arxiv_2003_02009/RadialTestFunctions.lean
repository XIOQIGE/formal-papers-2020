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

public import Papers.arxiv_2003_02009.BanachOperators

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Radial Power Test Functions and Exact Herz / Morrey-Herz Norms

This module defines the radial power test functions on $\mathbb{Q}_p^n$ used in the necessity and
sharp operator-norm proofs of `arXiv:2003.02009v1` (Sections 2 and 3), and computes their exact
$L^q(S_k)$, homogeneous Herz $\dot{K}^{\alpha, r}_q$, and Morrey-Herz $M\dot{K}^{\alpha,
\lambda}_{r, q}$ norms.

## Main declarations

* `Papers.arxiv_2003_02009.padicPowerFn`: global radial power function
  $\mathbf{x} \mapsto \mathbf{1}_{\mathbf{x} \ne \mathbf{0}} |\mathbf{x}|_p^{-s}$.
* `Papers.arxiv_2003_02009.padicPowerTail`: exterior radial power function
  $\mathbf{x} \mapsto \mathbf{1}_{|\mathbf{x}|_p \ge 1} |\mathbf{x}|_p^{-s}$.
* `Papers.arxiv_2003_02009.padicPowerHead`: punctured interior radial power function
  $\mathbf{x} \mapsto \mathbf{1}_{0 < |\mathbf{x}|_p \le 1} |\mathbf{x}|_p^{-s}$.
* `Papers.arxiv_2003_02009.eLpNorm_padicPowerFn_sphere`,
  `Papers.arxiv_2003_02009.eLpNorm_padicPowerTail_sphere`,
  `Papers.arxiv_2003_02009.eLpNorm_padicPowerHead_sphere`: exact $L^q(S_k)$ sphere norms.
* `Papers.arxiv_2003_02009.padicHomHerzENorm_padicPowerTail`,
  `Papers.arxiv_2003_02009.padicHomHerzENorm_padicPowerHead`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicPowerFn`: exact Herz and Morrey-Herz
  norms via geometric series.

## Source correspondence

* `main.tex`:
  - Section 2 (lines 131–153): radial tail test functions and Herz norms
  - Section 3 (lines 210–224): radial power test functions and Morrey-Herz norms
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section RadialTestDefsAndSpheres

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The global radial power function on $\mathbb{Q}_p^n$ with exponent $-s$, set to $0$ at the
origin: $\mathbf{x} \mapsto \mathbf{1}_{\mathbf{x} \ne \mathbf{0}} |\mathbf{x}|_p^{-s}$. -/
noncomputable def padicPowerFn (s : ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  if ‖x‖ = 0 then 0 else ‖x‖ ^ (-s)

theorem padicPowerFn_def (s : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerFn p n s x = if ‖x‖ = 0 then 0 else ‖x‖ ^ (-s) := rfl

/-- The exterior radial power function on $\mathbb{Q}_p^n$ supported on
$\{\mathbf{x} \in \mathbb{Q}_p^n : |\mathbf{x}|_p \ge 1\}$ with exponent $-s$. -/
noncomputable def padicPowerTail (s : ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  if 1 ≤ ‖x‖ then ‖x‖ ^ (-s) else 0

theorem padicPowerTail_def (s : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerTail p n s x = if 1 ≤ ‖x‖ then ‖x‖ ^ (-s) else 0 := rfl

/-- The punctured interior radial power function on $\mathbb{Q}_p^n$ supported on
$\{\mathbf{x} \in \mathbb{Q}_p^n : 0 < |\mathbf{x}|_p \le 1\}$ with exponent $-s$. -/
noncomputable def padicPowerHead (s : ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then ‖x‖ ^ (-s) else 0

theorem padicPowerHead_def (s : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerHead p n s x = if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then ‖x‖ ^ (-s) else 0 := rfl

theorem padicPowerFn_nonneg (s : ℝ) (x : Fin n → ℚ_[p]) : 0 ≤ padicPowerFn p n s x := by
  rw [padicPowerFn_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg x) _

theorem padicPowerTail_nonneg (s : ℝ) (x : Fin n → ℚ_[p]) : 0 ≤ padicPowerTail p n s x := by
  rw [padicPowerTail_def]
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg x) _
  · exact le_rfl

theorem padicPowerHead_nonneg (s : ℝ) (x : Fin n → ℚ_[p]) : 0 ≤ padicPowerHead p n s x := by
  rw [padicPowerHead_def]
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg x) _
  · exact le_rfl

theorem padicPowerTail_le_padicPowerFn (s : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerTail p n s x ≤ padicPowerFn p n s x := by
  rw [padicPowerTail_def, padicPowerFn_def]
  split_ifs with h1 hx0
  · linarith
  · exact le_rfl
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg x) _

theorem padicPowerHead_le_padicPowerFn (s : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerHead p n s x ≤ padicPowerFn p n s x := by
  rw [padicPowerHead_def, padicPowerFn_def]
  split_ifs with h1 hx0
  · linarith [h1.1]
  · exact le_rfl
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg x) _

theorem padicPowerFn_eq_on_sphere (s : ℝ) {k : ℤ} {x : Fin n → ℚ_[p]}
    (hx : x ∈ padicOriginSphere p n k) :
    padicPowerFn p n s x = (p : ℝ) ^ (-(k : ℝ) * s) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_mem_padicOriginSphere p n hx)
  rw [mem_padicOriginSphere_iff] at hx
  rw [padicPowerFn_def]
  simp only [hx0, ↓reduceIte]
  rw [hx, ← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, mul_neg, neg_mul]

theorem padicPowerTail_eq_on_sphere (s : ℝ) {k : ℤ} {x : Fin n → ℚ_[p]}
    (hx : x ∈ padicOriginSphere p n k) :
    padicPowerTail p n s x = if 0 ≤ k then (p : ℝ) ^ (-(k : ℝ) * s) else 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [mem_padicOriginSphere_iff] at hx
  rw [padicPowerTail_def, hx]
  have hle : (1 : ℝ) ≤ (p : ℝ) ^ k ↔ 0 ≤ k := by
    rw [← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1]
  split_ifs with h1 h2 h2
  · rw [← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_neg, neg_mul]
  · exact False.elim (h2 (hle.mp h1))
  · exact False.elim (h1 (hle.mpr h2))
  · rfl

theorem padicPowerHead_eq_on_sphere (s : ℝ) {k : ℤ} {x : Fin n → ℚ_[p]}
    (hx : x ∈ padicOriginSphere p n k) :
    padicPowerHead p n s x = if k ≤ 0 then (p : ℝ) ^ (-(k : ℝ) * s) else 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (ne_zero_of_mem_padicOriginSphere p n hx)
  rw [mem_padicOriginSphere_iff] at hx
  rw [padicPowerHead_def, hx]
  have hx0' : (0 : ℝ) < (p : ℝ) ^ k := hx ▸ hx0
  have hle : (p : ℝ) ^ k ≤ 1 ↔ k ≤ 0 := by
    rw [← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1]
  split_ifs with h1 h2 h2
  · rw [← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_neg, neg_mul]
  · exact False.elim (h2 (hle.mp h1.2))
  · exact False.elim (h1 ⟨hx0', hle.mpr h2⟩)
  · rfl

end RadialTestDefsAndSpheres

section RadialTestMeasurabilityAndSpheres

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

theorem measurable_padicPowerFn (s : ℝ) : Measurable (padicPowerFn p n s) := by
  rw [funext (padicPowerFn_def p n s)]
  refine Measurable.ite (isClosed_singleton.preimage continuous_norm).measurableSet
    measurable_const (continuous_norm.measurable.pow_const _)

theorem measurable_padicPowerTail (s : ℝ) : Measurable (padicPowerTail p n s) := by
  rw [funext (padicPowerTail_def p n s)]
  refine Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
    (continuous_norm.measurable.pow_const _) measurable_const

theorem measurable_padicPowerHead (s : ℝ) : Measurable (padicPowerHead p n s) := by
  rw [funext (padicPowerHead_def p n s)]
  refine Measurable.ite
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet)
    (continuous_norm.measurable.pow_const _) measurable_const

theorem aestronglyMeasurable_padicPowerFn (s : ℝ) :
    AEStronglyMeasurable (padicPowerFn p n s) (padicVecHaar p n) :=
  (measurable_padicPowerFn p n s).aestronglyMeasurable

theorem aestronglyMeasurable_padicPowerTail (s : ℝ) :
    AEStronglyMeasurable (padicPowerTail p n s) (padicVecHaar p n) :=
  (measurable_padicPowerTail p n s).aestronglyMeasurable

theorem aestronglyMeasurable_padicPowerHead (s : ℝ) :
    AEStronglyMeasurable (padicPowerHead p n s) (padicVecHaar p n) :=
  (measurable_padicPowerHead p n s).aestronglyMeasurable

/-- Exact $L^q(S_k)$ norm of any nonnegative function taking constant value $c \ge 0$ on
$S_k$ ($n \ge 1$, $0 < q < \infty$). -/
theorem eLpNorm_sphere_of_eq_const [NeZero n] {q : ℝ} (hq : 0 < q) (k : ℤ)
    {c : ℝ} (hc : 0 ≤ c) {f : (Fin n → ℚ_[p]) → ℝ}
    (hf : AEStronglyMeasurable f (padicVecHaar p n))
    (hconst : ∀ x ∈ padicOriginSphere p n k, f x = c) :
    eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      ENNReal.ofReal
        ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) * (p : ℝ) ^ ((k : ℝ) * (n / q)) * c) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub_nonneg : 0 ≤ 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.mpr hn_pos.le))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.restrict, ENNReal.toReal_ofReal hq.le]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hset0 : ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n) = 0 := by
      rw [lintegral_eq_zero_iff' (hf.restrict.eNorm.pow_const q)]
      filter_upwards [ae_restrict_mem (measurableSet_padicOriginSphere p n k)] with x hx
      rw [Pi.zero_apply, hconst x hx, eNorm_zero, ENNReal.zero_rpow_of_pos hq]
    rw [hset0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), mul_zero, ENNReal.ofReal_zero]
  · have hset : ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n) =
        ∫⁻ _ in padicOriginSphere p n k, ENNReal.ofReal (c ^ q) ∂(padicVecHaar p n) := by
      refine setLIntegral_congr_fun (measurableSet_padicOriginSphere p n k) fun x hx ↦ ?_
      rw [hconst x hx, enorm_eq_ofReal_of_nonneg hc, ← ENNReal.ofReal_rpow_of_pos hc_pos]
    have hvol_pos : 0 < (p : ℝ) ^ ((n : ℝ) * k) * (1 - (p : ℝ) ^ (-(n : ℝ))) :=
      mul_pos (Real.rpow_pos_of_pos hp_pos _)
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos)))
    have hrpow_prod :
        (c ^ q * ((p : ℝ) ^ ((n : ℝ) * k) * (1 - (p : ℝ) ^ (-(n : ℝ))))) ^ (1 / q) =
        (1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) * (p : ℝ) ^ ((k : ℝ) * (n / q)) * c := by
      rw [Real.mul_rpow (Real.rpow_nonneg hc q) hvol_pos.le,
        Real.mul_rpow (by positivity) hsub_nonneg,
        ← Real.rpow_mul hc q (1 / q), mul_one_div_cancel hq.ne', Real.rpow_one,
        ← Real.rpow_mul hp_pos.le ((n : ℝ) * k) (1 / q)]
      have hexp : (n : ℝ) * (k : ℝ) * (1 / q) = (k : ℝ) * (n / q) := by field_simp
      rw [hexp]
      ring
    rw [hset, setLIntegral_const, padicVecHaar_padicOriginSphere_eq_ofReal p n k,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc q),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hc_pos q) hvol_pos),
      hrpow_prod]

/-- Exact $L^q(S_k)$ norm of `padicPowerFn p n s` for $n \ge 1$ and $0 < q < \infty$. -/
theorem eLpNorm_padicPowerFn_sphere [NeZero n] {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℤ) :
    eLpNorm (padicPowerFn p n s) (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) *
        (p : ℝ) ^ ((k : ℝ) * (n / q - s))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [eLpNorm_sphere_of_eq_const p n hq k (c := (p : ℝ) ^ (-(k : ℝ) * s)) (by positivity)
    (aestronglyMeasurable_padicPowerFn p n s)
    (fun _ hx ↦ padicPowerFn_eq_on_sphere p n s hx)]
  congr 1
  rw [mul_assoc, ← Real.rpow_add hp_pos]
  congr 2
  ring

/-- Exact $L^q(S_k)$ norm of `padicPowerTail p n s` for $n \ge 1$ and $0 < q < \infty$. -/
theorem eLpNorm_padicPowerTail_sphere [NeZero n] {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℤ) :
    eLpNorm (padicPowerTail p n s) (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      if 0 ≤ k then
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) *
          (p : ℝ) ^ ((k : ℝ) * (n / q - s)))
      else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    rw [eLpNorm_sphere_of_eq_const p n hq k (c := (p : ℝ) ^ (-(k : ℝ) * s)) (by positivity)
      (aestronglyMeasurable_padicPowerTail p n s) (fun x hx ↦ by
        rw [padicPowerTail_eq_on_sphere p n s hx]
        simp only [hk, ↓reduceIte])]
    congr 1
    rw [mul_assoc, ← Real.rpow_add hp_pos]
    congr 2
    ring
  · simp only [hk, ↓reduceIte]
    rw [eLpNorm_sphere_of_eq_const p n hq k (c := 0) le_rfl
      (aestronglyMeasurable_padicPowerTail p n s) (fun x hx ↦ by
        rw [padicPowerTail_eq_on_sphere p n s hx]
        simp only [hk, ↓reduceIte]),
      mul_zero, ENNReal.ofReal_zero]

/-- Exact $L^q(S_k)$ norm of `padicPowerHead p n s` for $n \ge 1$ and $0 < q < \infty$. -/
theorem eLpNorm_padicPowerHead_sphere [NeZero n] {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℤ) :
    eLpNorm (padicPowerHead p n s) (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      if k ≤ 0 then
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) *
          (p : ℝ) ^ ((k : ℝ) * (n / q - s)))
      else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hk : k ≤ 0
  · simp only [hk, ↓reduceIte]
    rw [eLpNorm_sphere_of_eq_const p n hq k (c := (p : ℝ) ^ (-(k : ℝ) * s)) (by positivity)
      (aestronglyMeasurable_padicPowerHead p n s) (fun x hx ↦ by
        rw [padicPowerHead_eq_on_sphere p n s hx]
        simp only [hk, ↓reduceIte])]
    congr 1
    rw [mul_assoc, ← Real.rpow_add hp_pos]
    congr 2
    ring
  · simp only [hk, ↓reduceIte]
    rw [eLpNorm_sphere_of_eq_const p n hq k (c := 0) le_rfl
      (aestronglyMeasurable_padicPowerHead p n s) (fun x hx ↦ by
        rw [padicPowerHead_eq_on_sphere p n s hx]
        simp only [hk, ↓reduceIte]),
      mul_zero, ENNReal.ofReal_zero]

end RadialTestMeasurabilityAndSpheres

section RadialHerzAndMorreyNorms

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Sum over $k \in \mathbb{Z}$ supported on $k \ge 0$ reduces to a sum over $\mathbb{N}$. -/
theorem tsum_int_of_nonneg_support (g : ℤ → ℝ≥0∞) (hg : ∀ k : ℤ, k < 0 → g k = 0) :
    ∑' k : ℤ, g k = ∑' r : ℕ, g r := by
  let e : ℕ ≃ {k : ℤ // k ∈ Set.range ((↑) : ℕ → ℤ)} :=
    Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective
  have hsupp : Function.support g ⊆ Set.range ((↑) : ℕ → ℤ) := by
    intro k hk
    by_contra hneg
    have hlt : k < 0 := by
      by_contra hge
      exact hneg ⟨k.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
    exact hk (hg k hlt)
  rw [← tsum_subtype_eq_of_support_subset (f := g) hsupp, ← e.tsum_eq]
  rfl

/-- Sum over $k \in \mathbb{Z}$ supported on $k \le k_0$ reduces via $k = k_0 - r$ to a sum
over $r \in \mathbb{N}$. -/
theorem tsum_int_of_le_support (k₀ : ℤ) (g : ℤ → ℝ≥0∞) (hg : ∀ k : ℤ, k₀ < k → g k = 0) :
    ∑' k : ℤ, g k = ∑' r : ℕ, g (k₀ - r) := by
  let e : ℕ ≃ {k : ℤ // k ∈ Set.range (fun r : ℕ ↦ k₀ - (r : ℤ))} :=
    Equiv.ofInjective (fun r : ℕ ↦ k₀ - (r : ℤ))
      (fun _ _ h ↦ Int.natCast_inj.mp (sub_right_injective h))
  have hsupp : Function.support g ⊆ Set.range (fun r : ℕ ↦ k₀ - (r : ℤ)) := by
    intro k hk
    by_contra hnot
    have hle : k ≤ k₀ := not_lt.mp (fun hlt ↦ hk (hg k hlt))
    refine hnot ⟨(k₀ - k).toNat, ?_⟩
    have hnn : 0 ≤ k₀ - k := sub_nonneg.mpr hle
    dsimp only
    rw [Int.toNat_of_nonneg hnn]
    ring
  rw [← tsum_subtype_eq_of_support_subset (f := g) hsupp, ← e.tsum_eq]
  rfl

/-- Sum over $k \in \mathbb{Z}$ supported on $k \ge l$ ($l : \mathbb{N}$) reduces via $k = l + r$
to a sum over $r \in \mathbb{N}$. -/
theorem tsum_int_of_ge_nat_support (l : ℕ) (g : ℤ → ℝ≥0∞) (hg : ∀ k : ℤ, k < l → g k = 0) :
    ∑' k : ℤ, g k = ∑' r : ℕ, g ((l : ℤ) + r) := by
  let e : ℕ ≃ {k : ℤ // k ∈ Set.range (fun r : ℕ ↦ (l : ℤ) + (r : ℤ))} :=
    Equiv.ofInjective (fun r : ℕ ↦ (l : ℤ) + (r : ℤ))
      (fun _ _ h ↦ Int.natCast_inj.mp (add_right_injective (l : ℤ) h))
  have hsupp : Function.support g ⊆ Set.range (fun r : ℕ ↦ (l : ℤ) + (r : ℤ)) := by
    intro k hk
    by_contra hnot
    have hle : (l : ℤ) ≤ k := not_lt.mp (fun hlt ↦ hk (hg k hlt))
    refine hnot ⟨(k - l).toNat, ?_⟩
    have hnn : 0 ≤ k - l := sub_nonneg.mpr hle
    dsimp only
    rw [Int.toNat_of_nonneg hnn]
    ring
  rw [← tsum_subtype_eq_of_support_subset (f := g) hsupp, ← e.tsum_eq]
  rfl

/-- Exact $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ norm of `padicPowerTail p n (α + n/q + ε)`
for $0 < r, q < \infty$. -/
theorem padicHomHerzENorm_padicPowerTail [NeZero n] (α : ℝ) {r q : ℝ} (ε : ℝ)
    (hr : 0 < r) (hq : 0 < q) :
    padicHomHerzENorm p n α r q (padicPowerTail p n (α + n / q + ε)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) *
        (∑' k : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(r * ε)))) ^ k) ^ (1 / r) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  rw [padicHomHerzENorm_eq_tsum p n α hr q]
  simp_rw [eLpNorm_padicPowerTail_sphere p n hq]
  have hterm : ∀ k : ℤ,
      (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        (if 0 ≤ k then ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) *
          (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q + ε)))) else 0)) ^ r =
      if 0 ≤ k then
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
          ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ k.toNat
      else 0 := by
    intro k
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hp_pos _)
          (mul_pos (Real.rpow_pos_of_pos hsub_pos _) (Real.rpow_pos_of_pos hp_pos _))),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsub_pos _),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-(r * ε))),
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) (by positivity),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le,
        ← Int.cast_natCast k.toNat, Int.toNat_of_nonneg hk]
      have hexp :
          (p : ℝ) ^ ((k : ℝ) * α * r) *
            (((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
              (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q + ε)) * r)) =
          ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
            ((p : ℝ) ^ ((k : ℝ) * α * r) *
              (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q + ε)) * r)) := by ring
      rw [hexp, ← Real.rpow_add hp_pos]
      congr 2
      ring
    · simp only [hk, ↓reduceIte, mul_zero]
      exact ENNReal.zero_rpow_of_pos hr
  simp_rw [hterm]
  rw [tsum_int_of_nonneg_support _ (fun k hk ↦ by split_ifs <;> [omega; rfl])]
  have hcast : ∀ k : ℕ, (if (0 : ℤ) ≤ k then
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
        ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ (k : ℤ).toNat else 0) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
        ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ k := by
    intro k
    have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    simp only [hk, ↓reduceIte, Int.toNat_natCast]
  simp_rw [hcast]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Exact $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ norm of `padicPowerHead p n (α + n/q - ε)`
for $0 < r, q < \infty$. -/
theorem padicHomHerzENorm_padicPowerHead [NeZero n] (α : ℝ) {r q : ℝ} (ε : ℝ)
    (hr : 0 < r) (hq : 0 < q) :
    padicHomHerzENorm p n α r q (padicPowerHead p n (α + n / q - ε)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) *
        (∑' k : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(r * ε)))) ^ k) ^ (1 / r) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))
  rw [padicHomHerzENorm_eq_tsum p n α hr q]
  simp_rw [eLpNorm_padicPowerHead_sphere p n hq]
  have hterm : ∀ k : ℤ,
      (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        (if k ≤ 0 then ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q) *
          (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q - ε)))) else 0)) ^ r =
      if k ≤ 0 then
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
          ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ (-k).toNat
      else 0 := by
    intro k
    by_cases hk : k ≤ 0
    · simp only [hk, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hp_pos _)
          (mul_pos (Real.rpow_pos_of_pos hsub_pos _) (Real.rpow_pos_of_pos hp_pos _))),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsub_pos _),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hnegk : (0 : ℤ) ≤ -k := neg_nonneg.mpr hk
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-(r * ε))),
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) (by positivity),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le,
        ← Int.cast_natCast (-k).toNat, Int.toNat_of_nonneg hnegk]
      have hexp :
          (p : ℝ) ^ ((k : ℝ) * α * r) *
            (((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
              (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q - ε)) * r)) =
          ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
            ((p : ℝ) ^ ((k : ℝ) * α * r) *
              (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q - ε)) * r)) := by ring
      rw [hexp, ← Real.rpow_add hp_pos]
      congr 2
      push_cast
      ring
    · simp only [hk, ↓reduceIte, mul_zero]
      exact ENNReal.zero_rpow_of_pos hr
  simp_rw [hterm]
  rw [tsum_int_of_le_support 0 _ (fun k hk ↦ by split_ifs <;> [omega; rfl])]
  have hidx : ∀ k : ℕ, (if (0 : ℤ) - (k : ℤ) ≤ 0 then
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
        ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ (-((0 : ℤ) - (k : ℤ))).toNat else 0) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
        ENNReal.ofReal ((p : ℝ) ^ (-(r * ε))) ^ k := by
    intro k
    have hk : (0 : ℤ) - (k : ℤ) ≤ 0 := by omega
    have hneg : -((0 : ℤ) - (k : ℤ)) = (k : ℤ) := by omega
    simp only [hk, ↓reduceIte, hneg, Int.toNat_natCast]
  simp_rw [hidx]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

private lemma prod_const_rpow_mul_rpow {m : ℕ} [NeZero m] {c P₀ Q₀ : ℝ}
    (hc : 0 < c) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (r : ℝ≥0∞)
    {f : Fin m → ℝ≥0∞}
    (hf : ∀ i : Fin m,
      f i = ENNReal.ofReal (c ^ (1 / ((m : ℝ) * Q₀))) * r ^ (1 / ((m : ℝ) * P₀))) :
    ∏ i : Fin m, f i = ENNReal.ofReal (c ^ (1 / Q₀)) * r ^ (1 / P₀) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp_rw [hf, Finset.prod_const, Finset.card_fin]
  rw [mul_pow, ← ENNReal.rpow_natCast (ENNReal.ofReal (c ^ (1 / ((m : ℝ) * Q₀)))),
    ← ENNReal.rpow_natCast (r ^ (1 / ((m : ℝ) * P₀))),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc _), ← Real.rpow_mul hc.le,
    ← ENNReal.rpow_mul r]
  congr 2
  · congr 1
    field_simp
  · field_simp

private lemma geom_rpow_product_pos_and_lt_top {p c P₀ Q₀ a : ℝ}
    (hp1 : 1 < p) (hc : 0 < c) (hP₀ : 0 < P₀) (ha : 0 < a) :
    0 < ENNReal.ofReal (c ^ (1 / Q₀)) *
        (∑' k : ℕ, (ENNReal.ofReal (p ^ (-a))) ^ k) ^ (1 / P₀) ∧
      ENNReal.ofReal (c ^ (1 / Q₀)) *
        (∑' k : ℕ, (ENNReal.ofReal (p ^ (-a))) ^ k) ^ (1 / P₀) < ∞ := by
  set r₀ : ℝ≥0∞ := ENNReal.ofReal (p ^ (-a))
  have hr₀_lt1 : r₀ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ha))
  have hsum_pos : 0 < ∑' k : ℕ, r₀ ^ k :=
    zero_lt_one.trans_le (by simpa only [pow_zero] using le_tsum (f := fun k : ℕ ↦ r₀ ^ k) 0)
  have hsum_lt_top : (∑' k : ℕ, r₀ ^ k) < ∞ := tsum_geometric_lt_top.mpr hr₀_lt1
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
    (ENNReal.rpow_pos hsum_pos hsum_lt_top.ne).ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      hsum_lt_top.ne)⟩

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma one_sub_padic_dim_pos [NeZero n] :
    0 < 1 - (p : ℝ) ^ (-(n : ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos))

/-- Exact product of homogeneous Herz norms of `padicPowerTail` when
$P_i = m P_0$ and $Q_i = m Q_0$. -/
theorem prod_padicHomHerzENorm_padicPowerTail [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ : ℝ} (ε : ℝ) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) :
    (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
        (∑' k : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε)))) ^ k) ^ (1 / P₀) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact prod_const_rpow_mul_rpow (one_sub_padic_dim_pos p n) hP₀ hQ₀ _ fun i ↦
    padicHomHerzENorm_padicPowerTail p n (α i) ε (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)

/-- Exact product of homogeneous Herz norms of `padicPowerHead` when
$P_i = m P_0$ and $Q_i = m Q_0$. -/
theorem prod_padicHomHerzENorm_padicPowerHead [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ : ℝ} (ε : ℝ) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) :
    (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerHead p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - ε))) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
        (∑' k : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-((m : ℝ) * P₀ * ε)))) ^ k) ^ (1 / P₀) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact prod_const_rpow_mul_rpow (one_sub_padic_dim_pos p n) hP₀ hQ₀ _ fun i ↦
    padicHomHerzENorm_padicPowerHead p n (α i) ε (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)

/-- The geometric-series Herz norm product of `padicPowerTail` is strictly positive and finite for
any $\varepsilon > 0$. -/
theorem prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ ε : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hε : 0 < ε) :
    0 < (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) ∧
      (∏ i : Fin m, padicHomHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀)
        (padicPowerTail p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) + ε))) < ∞ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [prod_padicHomHerzENorm_padicPowerTail p n m α ε hP₀ hQ₀]
  exact geom_rpow_product_pos_and_lt_top hp1 (one_sub_padic_dim_pos p n) hP₀ (by positivity)

/-- Exact $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$ norm of
`padicPowerFn p n (α + n/q - lam)` for $0 < r, q < \infty$. -/
theorem padicMorreyHerzENorm_padicPowerFn [NeZero n] (α : ℝ) {r q : ℝ} (lam : ℝ)
    (hr : 0 < r) (hq : 0 < q) :
    padicMorreyHerzENorm p n α r q lam (padicPowerFn p n (α + n / q - lam)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) *
        (∑' r_idx : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(r * lam)))) ^ r_idx) ^ (1 / r) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) := one_sub_padic_dim_pos p n
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have htrunc : ∀ k₀ : ℤ,
      padicMorreyHerzTruncENorm p n α r q lam k₀ (padicPowerFn p n (α + n / q - lam)) =
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) *
          (∑' r_idx : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(r * lam)))) ^ r_idx) ^ (1 / r) := by
    intro k₀
    rw [padicMorreyHerzTruncENorm_def, eFamLpNorm_eq_tsum hr0 hr_top, ENNReal.toReal_ofReal hr.le]
    have hterm : ∀ k : ℤ,
        (if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm (padicPowerFn p n (α + n / q - lam)) (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0) ^ r =
        if k ≤ k₀ then
          ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
            ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * (r * lam)))
        else 0 := by
      intro k
      by_cases hk : k ≤ k₀
      · simp only [hk, ↓reduceIte]
        rw [eLpNorm_padicPowerFn_sphere p n hq, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hp_pos _)
            (mul_pos (Real.rpow_pos_of_pos hsub_pos _) (Real.rpow_pos_of_pos hp_pos _))),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsub_pos _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) (by positivity),
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le]
        have hexp :
            (p : ℝ) ^ ((k : ℝ) * α * r) *
              (((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
                (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q - lam)) * r)) =
            ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
              ((p : ℝ) ^ ((k : ℝ) * α * r) *
                (p : ℝ) ^ ((k : ℝ) * (n / q - (α + n / q - lam)) * r)) := by ring
        rw [hexp, ← Real.rpow_add hp_pos]
        congr 2
        ring
      · simp only [hk, ↓reduceIte, ENNReal.zero_rpow_of_pos hr]
    simp_rw [hterm]
    rw [tsum_int_of_le_support k₀ _
      (fun k hk ↦ by split_ifs <;> [omega; rfl])]
    have hshift : ∀ r_idx : ℕ,
        (if k₀ - (r_idx : ℤ) ≤ k₀ then
          ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
            ENNReal.ofReal ((p : ℝ) ^ (((k₀ - (r_idx : ℤ) : ℤ) : ℝ) * (r * lam)))
        else 0) =
        (ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) ^ r *
          ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam)) ^ r) *
          ENNReal.ofReal ((p : ℝ) ^ (-(r * lam))) ^ r_idx := by
      intro r_idx
      have hk : k₀ - (r_idx : ℤ) ≤ k₀ := by omega
      simp only [hk, ↓reduceIte]
      rw [mul_assoc]
      congr 1
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp_pos _),
        ← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((p : ℝ) ^ (-(r * lam))),
        ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 2
      push_cast
      ring
    simp_rw [hshift]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hr.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    have hcancel : ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
        (ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) *
          ENNReal.ofReal ((p : ℝ) ^ ((k₀ : ℝ) * lam))) =
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / q)) := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam))), mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hp_pos, neg_mul, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    rw [← mul_assoc, hcancel]
  rw [padicMorreyHerzENorm_def]
  simp_rw [htrunc, iSup_const]

/-- Exact product of Morrey-Herz norms of `padicPowerFn` when
$P_i = m P_0$, $Q_i = m Q_0$, $\lambda_i = \lambda_0 / m$. -/
theorem prod_padicMorreyHerzENorm_padicPowerFn [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ : ℝ} (lam₀ : ℝ) (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) :
    (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) ^ (1 / Q₀)) *
        (∑' r_idx : ℕ, (ENNReal.ofReal ((p : ℝ) ^ (-(P₀ * lam₀)))) ^ r_idx) ^ (1 / P₀) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact prod_const_rpow_mul_rpow (one_sub_padic_dim_pos p n) hP₀ hQ₀ _ fun i ↦ by
    have h := padicMorreyHerzENorm_padicPowerFn p n (α i) (lam₀ / m)
      (mul_pos hm_pos hP₀) (mul_pos hm_pos hQ₀)
    have hpow_eq : ((m : ℝ) * P₀) * (lam₀ / m) = P₀ * lam₀ := by field_simp
    rwa [hpow_eq] at h

/-- The product of Morrey-Herz norms of `padicPowerFn` is strictly positive and finite for
$\lambda_0 > 0$. -/
theorem prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top [NeZero n] (m : ℕ) [NeZero m]
    (α : Fin m → ℝ) {P₀ Q₀ lam₀ : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 < Q₀) (hlam₀ : 0 < lam₀) :
    0 < (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) ∧
      (∏ i : Fin m, padicMorreyHerzENorm p n (α i) ((m : ℝ) * P₀) ((m : ℝ) * Q₀) (lam₀ / m)
        (padicPowerFn p n (α i + (n : ℝ) / ((m : ℝ) * Q₀) - lam₀ / m))) < ∞ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [prod_padicMorreyHerzENorm_padicPowerFn p n m α lam₀ hP₀ hQ₀]
  exact geom_rpow_product_pos_and_lt_top hp1 (one_sub_padic_dim_pos p n) hP₀ (by positivity)

theorem padicMorreyHerzENorm_padicPowerTail_le (α r q lam s : ℝ) :
    padicMorreyHerzENorm p n α r q lam (padicPowerTail p n s) ≤
      padicMorreyHerzENorm p n α r q lam (padicPowerFn p n s) := by
  refine padicMorreyHerzENorm_mono_ae p n α r q lam
    (aestronglyMeasurable_padicPowerTail p n s) (ae_of_all _ fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (padicPowerTail_nonneg p n s x),
    abs_of_nonneg (padicPowerFn_nonneg p n s x)]
  exact ENNReal.ofReal_le_ofReal (padicPowerTail_le_padicPowerFn p n s x)

theorem padicMorreyHerzENorm_padicPowerHead_le (α r q lam s : ℝ) :
    padicMorreyHerzENorm p n α r q lam (padicPowerHead p n s) ≤
      padicMorreyHerzENorm p n α r q lam (padicPowerFn p n s) := by
  refine padicMorreyHerzENorm_mono_ae p n α r q lam
    (aestronglyMeasurable_padicPowerHead p n s) (ae_of_all _ fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (padicPowerHead_nonneg p n s x),
    abs_of_nonneg (padicPowerFn_nonneg p n s x)]
  exact ENNReal.ofReal_le_ofReal (padicPowerHead_le_padicPowerFn p n s x)

end RadialHerzAndMorreyNorms

end Papers.arxiv_2003_02009
