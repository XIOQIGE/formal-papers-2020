module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dalby, "$X^*$ with weak* uniform
   Kadec-Klee property has Property($K^*$)", arXiv:2005.08493, https://arxiv.org/abs/2005.08493.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2005_08493.Example

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Source Discrepancy Counterexamples

This module formalizes genuine-carrier counterexamples for the mathematical discrepancies in the
compiled source text of Dalby's paper:

1. **Literal weak* uniform Kadec–Klee definition (`main.tex:101`)**:
   In `main.tex:101`, the conclusion of the weak* uniform Kadec–Klee property is printed as
   `‖x_n^*‖ < 1 - δ` rather than the limit bound `‖x^*‖ < 1 - δ` used in the proof at
   `main.tex:126`. On the real Hilbert space `ℓ²(ℕ; ℝ)`, the unit coordinate functionals have
   norm `1`, are `1`-separated (`‖u_n - u_m‖ = √2 > 1`), and converge weak* to `0`, refuting
   `HasWeakStarUniformKadecKleeLiteral ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`
   (`erratum_weakStarUKK_literal_false_on_ellTwo`).

2. **Duality-map `liminf` inequality for `p > 2` (`main.tex:152-154`)**:
   In the Example of Section 3, `main.tex:152-154` asserts that for `y_n ⇀ y_∞ ≠ 0` in `ℓ_p` and
   `y_n^* ∈ J(y_n)`, one has `liminf_{n → ∞} y_n^*(y_∞) ≥ ‖y_∞‖_p^2` (conflating the normalized
   `2`-homogeneous duality map `J = J_2` with the weak-to-weak* continuous `p`-duality map
   `J_p(y) = ‖y‖_p^{p-2} J(y)`). On `ℓ³(ℕ; ℝ)` with `y_∞ = (1/2) e_0` and `y_n = y_∞ + e_{n+1}`,
   we have `y_n ⇀ y_∞ ≠ 0`, `‖y_n - y_∞‖ = 1`, and `y_n^*(y_∞) = (9/8)^{-1/3} / 8 < 1/4 =
   ‖y_∞‖_3^2` (`exists_ellThree_duality_liminf_lt_norm_sq`,
   `erratum_example_duality_liminf_inequality_false`).

3. **Failure of Property($D$), uniform Opial's condition, and `r_X(1) > 0` on `DalbySpace`
   (`main.tex:107, 134-135, 165`)**:
   Letting the summand exponent `p = m + 2 → ∞` in `DalbySpace = (ℓ₂ ⊕ ℓ₃ ⊕ ⋯)₂` shows that
   `DalbySpace` fails Property($D$) (`erratum_dalbySpace_not_hasPropertyD`), satisfies
   `opialModulus ℝ DalbySpace 1 = 0` (`erratum_dalbySpace_opialModulus_one_eq_zero`), and fails
   the uniform Opial condition (`erratum_dalbySpace_not_hasUniformOpialCondition`), even though
   `DalbySpace` is separable and satisfies Sims's Property($K$) (`dalbySpace_hasPropertyK`),
   also refuting the `(→)` direction of the equivalence cited at `main.tex:107`
   (`erratum_hasPropertyK_not_implies_opialModulus_one_pos`,
   `erratum_hasPropertyKStar_not_implies_weakStarOpialModulus_one_pos`).

## Main declarations

* `erratum_weakStarUKK_literal_false_on_ellTwo`: refutation of
  `HasWeakStarUniformKadecKleeLiteral` on `ℓ²(ℕ; ℝ)`.
* `exists_ellThree_duality_liminf_lt_norm_sq`,
  `erratum_example_duality_liminf_inequality_false`: refutation of
  `liminf y_n^*(y_∞) ≥ ‖y_∞‖_p^2` on `ℓ³(ℕ; ℝ)`.
* `erratum_dalbySpace_not_hasPropertyD`, `erratum_dalbySpace_opialModulus_one_eq_zero`,
  `erratum_dalbySpace_not_hasUniformOpialCondition`: refutation of Property($D$),
  `0 < opialModulus ℝ DalbySpace 1`, and `HasUniformOpialCondition` on `DalbySpace`.
* `erratum_hasPropertyK_not_implies_opialModulus_one_pos`,
  `erratum_hasPropertyKStar_not_implies_weakStarOpialModulus_one_pos`: refutation of the
  implications `HasPropertyK → r_X(1) > 0` and `HasPropertyKStar → r_{X^*}(1) > 0` on separable
  Banach spaces.

## Source correspondence

- Specification file: `main.tex`.
- Section 2 Definition (`main.tex:95-103`): `erratum_weakStarUKK_literal_false_on_ellTwo`.
- Section 3 remark (`main.tex:107`): `erratum_hasPropertyK_not_implies_opialModulus_one_pos`,
  `erratum_hasPropertyKStar_not_implies_weakStarOpialModulus_one_pos`.
- Section 3 Example (`main.tex:134-135, 152-154, 165`):
  `exists_ellThree_duality_liminf_lt_norm_sq`,
  `erratum_example_duality_liminf_inequality_false`,
  `erratum_dalbySpace_not_hasPropertyD`,
  `erratum_dalbySpace_opialModulus_one_eq_zero`,
  `erratum_dalbySpace_not_hasUniformOpialCondition`.
-/

public section

namespace Papers.arxiv_2005_08493

open Filter Function NormedSpace Set
open scoped ENNReal Topology

/-- Scoped `Fact` witness that `1 ≤ (3 : ℝ≥0∞)` for `ℓ³(ℕ; ℝ)`. -/
scoped instance instFactOneLeThreeENNReal : Fact (1 ≤ (3 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

section LiteralWeakStarUKK

/-- **Counterexample to the literal weak* UKK formula**: on the real Hilbert space `ℓ²(ℕ; ℝ)`,
the unit coordinate functionals `u_n` satisfy `‖u_n‖ = 1`, are `1`-separated
(`‖u_n - u_m‖ = √2 ≥ 5/4 > 1`), and converge weak* to `0`, refuting
`HasWeakStarUniformKadecKleeLiteral ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem erratum_weakStarUKK_literal_false_on_ellTwo :
    ¬ HasWeakStarUniformKadecKleeLiteral ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hlit
  obtain ⟨δ, hδ, hprop⟩ := hasWeakStarUniformKadecKleeLiteral_iff.1 hlit zero_lt_one
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ENNReal.holderConjugate_iff.2 ENNReal.inv_two_add_inv_two
  let D := lp.dualEquiv ℝ ℕ 2 2 ENNReal.ofNat_ne_top
  let u : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦ D (lp.single 2 n 1)
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    dsimp only [u]
    rw [D.norm_map, lp.norm_single zero_lt_two, Real.norm_eq_abs, abs_one]
  have hu_le (n : ℕ) : ‖u n‖ ≤ 1 := (hu_norm n).le
  have hsqrt_ge : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) zero_lt_two]
    have hlhs : (5 / 4 : ℝ) ^ (2 : ℝ) = 25 / 16 := by
      rw [Real.rpow_two]
      norm_num
    have hrhs : ((2 : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = 2 := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    linarith
  have hu_sep : IsEpsSeparated 1 u := by
    refine isEpsSeparated_iff.2 (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5 / 4) ?_)
    rw [le_seqSep_iff]
    intro n m hnm
    have hdiff : u n - u m = D (lp.single 2 n 1 + lp.single 2 m (-1)) := by
      dsimp only [u]
      rw [← map_sub]
      congr 1
      rw [lp.single_neg]
      abel
    rw [hdiff, D.norm_map, norm_lp_single_add_single (p := 2) ENNReal.ofNat_ne_top hnm]
    simpa only [ENNReal.toReal_ofNat, abs_one, abs_neg, Real.one_rpow, one_add_one_eq_two] using
      hsqrt_ge
  have hu_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))) := by
    rw [tendsto_toWeakDual_iff_forall_eval_tendsto]
    intro v
    have heval (n : ℕ) : u n v = v n := by
      dsimp only [u]
      rw [lp.dualEquiv_apply]
      refine (tsum_eq_single n fun i hi ↦ ?_).trans ?_
      · rw [lp.single_apply_ne 2 n 1 hi, zero_mul]
      · simp
    simp only [heval, zero_apply]
    have hsumm : Summable (fun n : ℕ ↦ ‖v n‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using
        v.prop.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hrpow0 := hsumm.tendsto_atTop_zero
    have hcont : Continuous (fun t : ℝ ↦ (max 0 t) ^ (1 / (2 : ℝ))) :=
      (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (𝓝 0) := by
      have hcomp := (hcont.tendsto 0).comp hrpow0
      simp only [max_self] at hcomp
      rw [Real.zero_rpow (by norm_num)] at hcomp
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [max_eq_right (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm0
  have hlt := hprop hu_le hu_sep hu_weak 0
  rw [hu_norm 0] at hlt
  linarith

end LiteralWeakStarUKK

section DualityMapCounterexample

/-- Explicit `ℓᵖ` shifted-basis witness (`2 ≤ p < ∞`) used to compute exact normalized duality
pairings on `y_k = (1/2) e_0 + e_{k+1}`. -/
private lemma exists_lp_shifted_duality_witness {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) :
    ∃ (y : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (yInf : lp (fun _ : ℕ ↦ ℝ) p)
      (yStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p)),
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (y k)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) yInf)) ∧
      ‖yInf‖ = 1 / 2 ∧
      (∀ k, ‖y k - yInf‖ = 1) ∧
      (∀ k, yStar k ∈ TauCeti.dualitySet ℝ (y k)) ∧
      (∀ k, yStar k yInf =
        (((1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal)) ^ (2 - p.toReal) *
          (1 / 2 : ℝ) ^ p.toReal) := by
  have hp₁ : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp₂
  set P : ℝ := p.toReal
  have hP₂ : 2 ≤ P := by
    simpa only [P, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hp_top hp₂
  have hP_pos : 0 < P := by linarith
  let q : ℝ≥0∞ := p.conjExponent
  have hconj : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp₁.le).symm
  have hq_fact : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp₁).ne
  have hreal : q.toReal.HolderConjugate P :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_top hp_top
  set Q : ℝ := q.toReal
  have hQ_pos : 0 < Q := hreal.pos
  have hPQ : (P - 1) * Q = P := hreal.symm.sub_one_mul_conj
  let yInf : lp (fun _ : ℕ ↦ ℝ) p := lp.single p 0 (1 / 2)
  let y : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun k ↦ yInf + lp.single p (k + 1) 1
  set R : ℝ := ((1 / 2 : ℝ) ^ P + 1) ^ (1 / P)
  have hR_pos : 0 < R := by positivity
  have hR_pow : R ^ P = (1 / 2 : ℝ) ^ P + 1 := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hP_pos.ne', Real.rpow_one]
  let a₀ : ℝ := (1 / 2 : ℝ) ^ (P - 1)
  have ha₀_pos : 0 < a₀ := by positivity
  let D := lp.dualEquiv ℝ ℕ q p hp_top
  let b : ℕ → lp (fun _ : ℕ ↦ ℝ) q :=
    fun k ↦ lp.single q 0 a₀ + lp.single q (k + 1) 1
  let yStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) :=
    fun k ↦ (R ^ (2 - P)) • D (b k)
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (y k)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) yInf)) := by
    have h0 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
      (tendsto_toWeakSpace_lp_single_one hp₁ hp_top)
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have hg0 : Tendsto (fun k ↦ g (lp.single p (k + 1) 1)) atTop (𝓝 0) := by
      have hcomp := (h0 g).comp (tendsto_add_atTop_nat 1)
      rw [map_zero] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    simpa only [y, map_add, add_zero] using tendsto_const_nhds.add hg0
  have hyInf_norm : ‖yInf‖ = 1 / 2 := by
    dsimp only [yInf]
    rw [lp.norm_single (zero_lt_one.trans hp₁), Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hy_diff (k : ℕ) : ‖y k - yInf‖ = 1 := by
    dsimp only [y]
    rw [add_sub_cancel_left, lp.norm_single (zero_lt_one.trans hp₁), Real.norm_eq_abs, abs_one]
  have hy_norm (k : ℕ) : ‖y k‖ = R := by
    dsimp only [y, yInf]
    rw [norm_lp_single_add_single hp_top (Nat.succ_ne_zero k).symm,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_one, Real.one_rpow]
  have hb_norm (k : ℕ) : ‖b k‖ = R ^ (P - 1) := by
    dsimp only [b]
    rw [norm_lp_single_add_single hq_top (Nat.succ_ne_zero k).symm,
      abs_of_pos ha₀_pos, abs_one, Real.one_rpow]
    have ha₀Q : a₀ ^ Q = (1 / 2 : ℝ) ^ P := by
      dsimp only [a₀]
      rw [← Real.rpow_mul (by norm_num), hPQ]
    have hdiv : P * (1 / Q) = P - 1 := by
      rw [mul_one_div, div_eq_iff hQ_pos.ne', hPQ]
    change (a₀ ^ Q + 1) ^ (1 / Q) = R ^ (P - 1)
    rw [ha₀Q, ← hR_pow, ← Real.rpow_mul hR_pos.le, hdiv]
  have hDb_yInf (k : ℕ) : D (b k) yInf = (1 / 2 : ℝ) ^ P := by
    dsimp only [b, yInf, D]
    rw [map_add, add_apply, lp.dualEquiv_apply_single, lp.dualEquiv_apply_single,
      lp.single_apply_self, lp.single_apply_ne q (k + 1) 1 (Nat.succ_ne_zero k).symm,
      zero_mul, add_zero]
    dsimp only [a₀]
    calc
      (1 / 2 : ℝ) ^ (P - 1) * (1 / 2 : ℝ)
          = (1 / 2 : ℝ) ^ (P - 1) * (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 / 2 : ℝ) ^ (P - 1 + 1) := (Real.rpow_add (by norm_num) (P - 1) 1).symm
      _ = (1 / 2 : ℝ) ^ P := by ring_nf
  have hDb_ek (k : ℕ) : D (b k) (lp.single p (k + 1) 1) = 1 := by
    dsimp only [b, D]
    rw [map_add, add_apply, lp.dualEquiv_apply_single, lp.dualEquiv_apply_single]
    simp
  have hyStar_mem (k : ℕ) : yStar k ∈ TauCeti.dualitySet ℝ (y k) := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [yStar, y]
      rw [smul_apply, smul_eq_mul, map_add, hDb_yInf k, hDb_ek k, ← hR_pow, hy_norm k]
      calc
        R ^ (2 - P) * R ^ P = R ^ (2 - P + P) := (Real.rpow_add hR_pos (2 - P) P).symm
        _ = R ^ (2 : ℝ) := by ring_nf
        _ = R ^ 2 := Real.rpow_two R
    · dsimp only [yStar]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _), D.norm_map, hb_norm k,
        hy_norm k]
      calc
        R ^ (2 - P) * R ^ (P - 1) = R ^ (2 - P + (P - 1)) :=
          (Real.rpow_add hR_pos (2 - P) (P - 1)).symm
        _ = R ^ (1 : ℝ) := by ring_nf
        _ = R := Real.rpow_one R
  have hyStar_yInf (k : ℕ) : yStar k yInf = R ^ (2 - P) * (1 / 2 : ℝ) ^ P := by
    dsimp only [yStar]
    rw [smul_apply, smul_eq_mul, hDb_yInf k]
  exact ⟨y, yInf, yStar, hy_weak, hyInf_norm, hy_diff, hyStar_mem, hyStar_yInf⟩

/-- **Concrete witness on `ℓ³(ℕ; ℝ)`**: there exist `y_n ⇀ y_∞ ≠ 0` in `ℓ³(ℕ; ℝ)` with
`‖y_n - y_∞‖ → 1` and `y_n^* ∈ J(y_n)` such that `liminf_{n → ∞} y_n^*(y_∞) < ‖y_∞‖_3^2`. -/
theorem exists_ellThree_duality_liminf_lt_norm_sq :
    ∃ (y : ℕ → lp (fun _ : ℕ ↦ ℝ) 3) (yInf : lp (fun _ : ℕ ↦ ℝ) 3)
      (yStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 3)),
      Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 3) (y n)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 3) yInf)) ∧
      yInf ≠ 0 ∧
      Tendsto (fun n ↦ ‖y n - yInf‖) atTop (𝓝 1) ∧
      (∀ n, yStar n ∈ TauCeti.dualitySet ℝ (y n)) ∧
      liminf (fun n ↦ yStar n yInf) atTop < ‖yInf‖ ^ 2 := by
  obtain ⟨y, yInf, yStar, hy_weak, hyInf_norm, hy_diff, hyStar_mem, hyStar_eval⟩ :=
    exists_lp_shifted_duality_witness (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  refine ⟨y, yInf, yStar, hy_weak, ?_, ?_, hyStar_mem, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hyInf_norm
    norm_num at hyInf_norm
  · simpa only [hy_diff] using (tendsto_const_nhds (x := (1 : ℝ)))
  · set c : ℝ :=
      (((1 / 2 : ℝ) ^ (3 : ℝ) + 1) ^ (1 / (3 : ℝ))) ^ ((2 : ℝ) - 3) * (1 / 2 : ℝ) ^ (3 : ℝ)
    have hconst : (fun n ↦ yStar n yInf) = fun _ ↦ c := by
      ext n
      simpa only [ENNReal.toReal_ofNat, c] using hyStar_eval n
    rw [hconst, (tendsto_const_nhds (x := c)).liminf_eq, hyInf_norm]
    have hR_gt : 1 < ((1 / 2 : ℝ) ^ (3 : ℝ) + 1) ^ (1 / (3 : ℝ)) := by
      refine Real.one_lt_rpow ?_ (by norm_num)
      norm_num
    have hinv_lt : (((1 / 2 : ℝ) ^ (3 : ℝ) + 1) ^ (1 / (3 : ℝ))) ^ ((2 : ℝ) - 3) < 1 := by
      have hneg1 : (2 : ℝ) - 3 = -1 := by norm_num
      rw [hneg1, Real.rpow_neg_one]
      exact inv_lt_one_of_one_lt₀ hR_gt
    have hp3 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
    have hc_lt : c < 1 / 8 := by
      dsimp only [c]
      rw [hp3]
      linarith
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-- **Refutation of the `ℓ_p` duality `liminf` inequality**: on `ℓ³(ℕ; ℝ)`, weak convergence
`y_n ⇀ y_∞ ≠ 0` (even with `‖y_n - y_∞‖ → 1`) and `y_n^* ∈ J(y_n)` do not imply
`‖y_∞‖^2 ≤ liminf_{n → ∞} y_n^*(y_∞)`. -/
theorem erratum_example_duality_liminf_inequality_false :
    ¬ ∀ (y : ℕ → lp (fun _ : ℕ ↦ ℝ) 3) (yInf : lp (fun _ : ℕ ↦ ℝ) 3)
        (yStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 3)),
        Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 3) (y n)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 3) yInf)) →
        yInf ≠ 0 →
        Tendsto (fun n ↦ ‖y n - yInf‖) atTop (𝓝 1) →
        (∀ n, yStar n ∈ TauCeti.dualitySet ℝ (y n)) →
        ‖yInf‖ ^ 2 ≤ liminf (fun n ↦ yStar n yInf) atTop := by
  intro hall
  obtain ⟨y, yInf, yStar, hy_weak, hy_ne, hy_diff, hyStar, hlt⟩ :=
    exists_ellThree_duality_liminf_lt_norm_sq
  exact hlt.not_ge (hall y yInf yStar hy_weak hy_ne hy_diff hyStar)

end DualityMapCounterexample

section DalbySpaceModulusAndPropertyD

/-- **Refutation of Property($D$) on `DalbySpace`**: `DalbySpace` does not satisfy
`HasPropertyD ℝ DalbySpace`. -/
theorem erratum_dalbySpace_not_hasPropertyD : ¬ HasPropertyD ℝ DalbySpace := by
  intro hD
  obtain ⟨α, -, hα_pos, hprop⟩ := hasPropertyD_iff.1 hD
  have hα_half : 0 < α (1 / 2) := hα_pos (1 / 2) (by norm_num)
  have htend0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    refine hpow.congr fun m ↦ ?_
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  obtain ⟨m, hm⟩ := (htend0.eventually (Iio_mem_nhds hα_half)).exists
  let p : ℝ≥0∞ := (m : ℝ≥0∞) + 2
  have hp₂ : 2 ≤ p := le_add_self
  have hp_top : p ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.ofNat_ne_top⟩
  have hp_toReal : p.toReal = (m : ℝ) + 2 := by
    dsimp [p]
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.ofNat_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  obtain ⟨y, yInf, yStar, hy_weak, hyInf_norm, hy_diff, hyStar_mem, hyStar_eval⟩ :=
    exists_lp_shifted_duality_witness hp₂ hp_top
  let emb : dalbySummand m →L[ℝ] DalbySpace :=
    lp.singleContinuousLinearMap ℝ dalbySummand 2 m
  let proj : DalbySpace →L[ℝ] dalbySummand m :=
    lp.evalCLM ℝ dalbySummand 2 m
  have hemb_norm (z : dalbySummand m) : ‖emb z‖ = ‖z‖ := by
    dsimp only [emb]
    rw [lp.singleContinuousLinearMap_apply, lp.norm_single (E := dalbySummand) zero_lt_two]
  have hproj_emb (z : dalbySummand m) : proj (emb z) = z := by
    dsimp only [proj, emb]
    rw [lp.singleContinuousLinearMap_apply, lp.evalCLM_apply, lp.single_apply_self]
  let u : ℕ → DalbySpace := fun k ↦ emb (y k)
  let x : DalbySpace := emb yInf
  let uStar : ℕ → StrongDual ℝ DalbySpace := fun k ↦ (yStar k).comp proj
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ DalbySpace (u k)) atTop
      (𝓝 (toWeakSpace ℝ DalbySpace x)) :=
    tendsto_toWeakSpace_of_continuousLinearMap emb hy_weak
  have hx_norm : ‖x‖ = 1 / 2 := by
    dsimp only [x]
    rw [hemb_norm, hyInf_norm]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    norm_num at hx_norm
  have hu_diff : Tendsto (fun k ↦ ‖u k - x‖) atTop (𝓝 1) := by
    have hconst : (fun k ↦ ‖u k - x‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      dsimp only [u, x]
      rw [← map_sub, hemb_norm, hy_diff k]
    rw [hconst]
    exact tendsto_const_nhds
  have huStar_mem (k : ℕ) : uStar k ∈ TauCeti.dualitySet ℝ (u k) := by
    obtain ⟨hyk_eval, hyk_norm⟩ := TauCeti.mem_dualitySet_iff.1 (hyStar_mem k)
    have huk_norm : ‖u k‖ = ‖y k‖ := hemb_norm (y k)
    have heval : uStar k (u k) = ‖u k‖ ^ 2 := by
      dsimp only [uStar, u]
      rw [ContinuousLinearMap.comp_apply, hproj_emb, hyk_eval, huk_norm]
      rfl
    have hle : ‖uStar k‖ ≤ ‖u k‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (u k)) fun w ↦ ?_
      calc
        ‖yStar k (w m)‖ ≤ ‖yStar k‖ * ‖w m‖ := (yStar k).le_opNorm (w m)
        _ = ‖u k‖ * ‖w m‖ := by rw [hyk_norm, huk_norm]
        _ ≤ ‖u k‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero w m) (norm_nonneg _)
    have hge : ‖u k‖ ≤ ‖uStar k‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (u k)) with h0 | hpos
      · rw [← h0]
        exact norm_nonneg _
      · have hop := (uStar k).le_opNorm (u k)
        rw [heval, Real.norm_of_nonneg (sq_nonneg _), sq] at hop
        exact le_of_mul_le_mul_right hop hpos
    exact TauCeti.mem_dualitySet_iff.2 ⟨heval, le_antisymm hle hge⟩
  have hbound := hprop hu_weak hx_ne hu_diff huStar_mem
  rw [hx_norm] at hbound
  set val : ℝ :=
    (((1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal)) ^ (2 - p.toReal) * (1 / 2 : ℝ) ^ p.toReal
  have hconst_eval : (fun k ↦ RCLike.re (uStar k x)) = fun _ ↦ val := by
    ext k
    dsimp only [uStar, x, RCLike.re_to_real]
    rw [ContinuousLinearMap.comp_apply, hproj_emb, hyStar_eval k]
  rw [hconst_eval, (tendsto_const_nhds (x := val)).liminf_eq] at hbound
  have hR_ge : 1 ≤ ((1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) := by
    refine Real.one_le_rpow
      (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p.toReal]) ?_
    rw [hp_toReal]
    positivity
  have hpow_le_one : (((1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal)) ^ (2 - p.toReal) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR_ge (by rw [hp_toReal]; linarith)
  have hval_le : val ≤ (1 / 2 : ℝ) ^ ((m : ℝ) + 2) := by
    dsimp only [val]
    calc
      (((1 / 2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal)) ^ (2 - p.toReal) *
          (1 / 2 : ℝ) ^ p.toReal
          ≤ 1 * (1 / 2 : ℝ) ^ p.toReal :=
            mul_le_mul_of_nonneg_right hpow_le_one (by positivity)
      _ = (1 / 2 : ℝ) ^ ((m : ℝ) + 2) := by rw [one_mul, hp_toReal]
  have hm_lt : (1 / 2 : ℝ) ^ ((m : ℝ) + 2) < α (1 / 2) := hm
  linarith

/-- **Vanishing of Opial's modulus at `c = 1` on `DalbySpace`**:
`opialModulus ℝ DalbySpace 1 = 0`. -/
theorem erratum_dalbySpace_opialModulus_one_eq_zero :
    opialModulus ℝ DalbySpace 1 = 0 := by
  refine le_antisymm ?_ (zero_le_opialModulus_of_one_le le_rfl)
  have hle_m (m : ℕ) :
      opialModulus ℝ DalbySpace 1 ≤ (((2 : ℝ) ^ (1 / ((m : ℝ) + 2)) - 1 : ℝ) : EReal) := by
    let p : ℝ≥0∞ := (m : ℝ≥0∞) + 2
    have hp₁ : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le le_add_self
    have hp_top : p ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.ofNat_ne_top⟩
    have hp_toReal : p.toReal = (m : ℝ) + 2 := by
      dsimp [p]
      rw [ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.ofNat_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    let emb : dalbySummand m →L[ℝ] DalbySpace :=
      lp.singleContinuousLinearMap ℝ dalbySummand 2 m
    have hemb_norm (z : dalbySummand m) : ‖emb z‖ = ‖z‖ := by
      dsimp only [emb]
      rw [lp.singleContinuousLinearMap_apply, lp.norm_single (E := dalbySummand) zero_lt_two]
    let u : ℕ → DalbySpace := fun k ↦ emb (lp.single p (k + 1) 1)
    let x : DalbySpace := emb (lp.single p 0 1)
    have hx_norm : (1 : ℝ) ≤ ‖x‖ := by
      dsimp only [x]
      rw [hemb_norm, lp.norm_single (zero_lt_one.trans hp₁), Real.norm_eq_abs, abs_one]
    have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ DalbySpace (u k)) atTop
        (𝓝 (toWeakSpace ℝ DalbySpace 0)) := by
      have h0 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
        (tendsto_toWeakSpace_lp_single_one hp₁ hp_top)
      have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (dalbySummand m) (lp.single p (k + 1) 1))
          atTop (𝓝 (toWeakSpace ℝ (dalbySummand m) 0)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro g
        have hcomp := (h0 g).comp (tendsto_add_atTop_nat 1)
        exact hcomp.congr fun _ ↦ rfl
      simpa only [map_zero] using tendsto_toWeakSpace_of_continuousLinearMap emb hv_weak
    have hu_norm (k : ℕ) : ‖u k‖ = 1 := by
      dsimp only [u]
      rw [hemb_norm, lp.norm_single (zero_lt_one.trans hp₁), Real.norm_eq_abs, abs_one]
    have hu_liminf : (1 : EReal) ≤ liminf (fun k ↦ (‖u k‖ : EReal)) atTop := by
      have hconst : (fun k ↦ (‖u k‖ : EReal)) = fun _ ↦ (1 : EReal) := by
        ext k
        simp [hu_norm k]
      rw [hconst, (tendsto_const_nhds (x := (1 : EReal))).liminf_eq]
    have hux_norm (k : ℕ) : ‖u k - x‖ = (2 : ℝ) ^ (1 / ((m : ℝ) + 2)) := by
      dsimp only [u, x]
      rw [← map_sub, hemb_norm]
      have hsub :
          lp.single (E := fun _ : ℕ ↦ ℝ) p (k + 1) 1 - lp.single (E := fun _ : ℕ ↦ ℝ) p 0 1 =
            lp.single p (k + 1) 1 + lp.single p 0 (-1) := by
        rw [lp.single_neg]
        rfl
      rw [hsub, norm_lp_single_add_single hp_top (Nat.succ_ne_zero k), hp_toReal]
      simp only [abs_one, abs_neg, Real.one_rpow, one_add_one_eq_two]
    have hmod := opialModulus_le_of_witness zero_le_one hx_norm hu_weak hu_liminf
    have hconst_ux :
        (fun k ↦ (‖u k - x‖ : EReal)) =
          fun _ ↦ (((2 : ℝ) ^ (1 / ((m : ℝ) + 2)) : ℝ) : EReal) := by
      ext k
      rw [hux_norm k]
    rw [hconst_ux,
      (tendsto_const_nhds (x := (((2 : ℝ) ^ (1 / ((m : ℝ) + 2)) : ℝ) : EReal))).liminf_eq,
      ← EReal.coe_one, ← EReal.coe_sub] at hmod
    exact hmod
  have htend :
      Tendsto (fun m : ℕ ↦ (((2 : ℝ) ^ (1 / ((m : ℝ) + 2)) - 1 : ℝ) : EReal)) atTop
        (𝓝 (0 : EReal)) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring
    have hrpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 2)) - 1) atTop (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ t - 1) :=
        (Real.continuous_const_rpow (by norm_num)).sub continuous_const
      have hcomp := (hc.tendsto 0).comp hinv
      simp only [Real.rpow_zero, sub_self] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    exact (continuous_coe_real_ereal.tendsto 0).comp hrpow
  exact ge_of_tendsto htend (Eventually.of_forall hle_m)

/-- **Refutation of the uniform Opial condition on `DalbySpace`**. -/
theorem erratum_dalbySpace_not_hasUniformOpialCondition :
    ¬ HasUniformOpialCondition ℝ DalbySpace := by
  intro hunif
  have hpos := (hasUniformOpialCondition_iff.1 hunif) 1 zero_lt_one
  rw [erratum_dalbySpace_opialModulus_one_eq_zero] at hpos
  exact lt_irrefl (0 : EReal) hpos

/-- **Refutation of `HasPropertyK → r_X(1) > 0` on separable Banach spaces**: `DalbySpace` is a
separable Banach space satisfying `HasPropertyK ℝ DalbySpace` with
`opialModulus ℝ DalbySpace 1 = 0`. -/
theorem erratum_hasPropertyK_not_implies_opialModulus_one_pos :
    TopologicalSpace.SeparableSpace DalbySpace ∧
      HasPropertyK ℝ DalbySpace ∧
      opialModulus ℝ DalbySpace 1 = 0 :=
  ⟨dalbySpace_separableSpace, dalbySpace_hasPropertyK,
    erratum_dalbySpace_opialModulus_one_eq_zero⟩

private lemma weakStarOpialModulus_strongDual_le_opialModulus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (inclusionInDoubleDual ℝ E)) (c : ℝ) :
    weakStarOpialModulus ℝ (StrongDual ℝ E) c ≤ opialModulus ℝ E c := by
  let e : E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ) hE
  rw [opialModulus_def]
  refine le_sInf ?_
  rintro d ⟨u, x, hc, hx, hu_weak, hu_lim, rfl⟩
  have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (e (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual ℝ (StrongDual ℝ E)))) := by
    rw [tendsto_toWeakDual_iff_forall_eval_tendsto]
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak
    intro f
    simpa only [e, LinearIsometryEquiv.coe_ofSurjective, inclusionInDoubleDualLi,
      LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, dual_def, map_zero, zero_apply] using
      hu_weak f
  have hv_lim : (1 : EReal) ≤ liminf (fun n ↦ (‖e (u n)‖ : EReal)) atTop := by
    simpa only [e.norm_map] using hu_lim
  have hmod := weakStarOpialModulus_le_of_witness hc (by rwa [e.norm_map] : c ≤ ‖e x‖)
    hv_weak hv_lim
  simpa only [← map_sub, e.norm_map] using hmod

/-- **Refutation of `HasPropertyKStar → r_{X^*}(1) > 0` on separable Banach spaces**:
`DalbyPredual` is a separable Banach space satisfying `HasPropertyKStar ℝ DalbyPredual` with
`weakStarOpialModulus ℝ DalbyPredual 1 = 0`. -/
theorem erratum_hasPropertyKStar_not_implies_weakStarOpialModulus_one_pos :
    TopologicalSpace.SeparableSpace DalbyPredual ∧
      HasPropertyKStar ℝ DalbyPredual ∧
      weakStarOpialModulus ℝ DalbyPredual 1 = 0 := by
  refine ⟨dalbyPredual_separableSpace, dalbyPredual_hasPropertyKStar, ?_⟩
  refine le_antisymm ?_ (zero_le_weakStarOpialModulus_of_one_le le_rfl)
  rw [weakStarOpialModulus_eq_of_linearIsometryEquiv dalbySpaceDualEquiv 1]
  exact (weakStarOpialModulus_strongDual_le_opialModulus dalbySpace_reflexive 1).trans_eq
    erratum_dalbySpace_opialModulus_one_eq_zero

end DalbySpaceModulusAndPropertyD

end Papers.arxiv_2005_08493
