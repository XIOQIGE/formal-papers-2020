module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2012_11752.Section3Invariant
public import Papers.arxiv_2012_11752.Section4C4
public import Papers.arxiv_2012_11752.Section5Invariant
public import Papers.arxiv_2012_11752.Section6Fourier

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses (`arXiv:2012.11752`)

This module supplies compiling counterexamples on $\mathcal{C}_3^1$, $\mathcal{C}_4^N$, and
$\mathcal{C}_5^N$ for each statement discrepancy documented in `README.md#formalization-notes`,
together with explicit nonzero base witnesses on $\mathcal{C}_3^2$ and $\mathcal{C}_4^2$.

## Main declarations

- **Section 2 `N = 1` Laplacian eigenvalue and reversed `A_+` inequality (`C_3^1`)**:
  `c3_n1_lapOp_line186_counterexample`, `c3_n1_outerAdjOp_reversed_line199_counterexample`.
- **Missing $A_+^k$ factor in Lemma 8 & truncated sum bound $N - r$ vs $2N - r$ in Theorem 9**:
  `c4CounterexampleBase`, `c4_lem8_rhs_typo_counterexample`,
  `c4_truncated_span_not_adjOp_invariant`.
- **Sign of $R_1$ and nonzero $[I_-, I_+]$ in Theorem 10 on $\mathcal{C}_5^1$**:
  `c5Thm10SignWitness`, `c5_thm10_sign_counterexample`, `c5Thm10IntWitness`,
  `c5_thm10_internal_comm_counterexample`.
- **Twisted commutator term in Lemma 12(ii) on $\mathcal{C}_5^3$**:
  `c5Lem12Counterexample`, `c5Lem12Counterexample_mem`, `c5_lem12_part2_counterexample`.
- **Section 6 `PQ` non-self-adjointness, `FPQ` non-polynomiality, and `ker A_0` typo (`C_5^4`)**:
  `c5Line750Ind`, `c5Line750KerA0Space`, `c5_line750_ker_a0_counterexample`,
  `originDelta`, `targetDelta1122`, `c5_sslOp_originDelta_at_1122`, `c5_sslOp_not_selfAdjoint`,
  `c5_fpq_not_comm_adjOp`, `c5_fpq_not_poly_in_adjOp`.
- **Intended-domain base witnesses on $\mathcal{C}_3^2$ and $\mathcal{C}_4^2$**:
  `c3BaseWitness`, `c3SymmWitness`, `c4BaseWitness`, `c4BaseWitness_outerAdjOp_sq_ne_zero`.

## Source correspondence

References to `hl_jfaa_2020.tex` (`arXiv:2012.11752`):
- Section 2 (lines 186, 199–201): `c3_n1_lapOp_line186_counterexample`,
  `c3_n1_outerAdjOp_reversed_line199_counterexample`.
- Section 3, Lemma 5 (, line 298) & Theorem 6: `c3BaseWitness_mem`, `c3BaseWitness_outerAdjOp`,
  `c3SymmWitness_mem`, `c3SymmWitness_outerAdjOp_eq_zero`.
- Section 4, Lemma 8 (line 374) & Theorem 9 (, lines 387–401):
  `c4_lem8_rhs_typo_counterexample`, `c4_truncated_span_not_adjOp_invariant`, `c4BaseWitness_mem`,
  `c4BaseWitness_outerAdjOp_sq_ne_zero`.
- Section 5, Theorem 10 (, line 471) & Lemma 12(ii)
  (, lines 519–556): `c5_thm10_sign_counterexample`,
  `c5_thm10_internal_comm_counterexample`, `c5_lem12_part2_counterexample`.
- Section 6 (lines 725, 728, 750): `c5_sslOp_not_selfAdjoint`, `c5_fpq_not_poly_in_adjOp`,
  `c5_line750_ker_a0_counterexample`.

## Formalization Notes

All items correspond 1-to-1 to Sections 1–7 of `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_11752.Errata

open Finset

private theorem ite_true_of_decide {P : Prop} [Decidable P] (h : decide P = true) (a : ℂ) :
    (if P then a else 0) = a := ite_eq_left_iff.mpr fun hn ↦ absurd (of_decide_eq_true h) hn

private theorem ite_false_of_decide {P : Prop} [Decidable P] (h : decide P = false) (a : ℂ) :
    (if P then a else 0) = 0 := ite_eq_right_iff.mpr fun hp ↦ by simp [hp] at h

/-! ### 1. Origin Indicator on `C_4^1`: Lowering Factor and Truncated Span Counterexamples -/

/-- Unit indicator `1_{0}` of the origin vertex on `C_4^1`. -/
def c4CounterexampleBase (v : Fin 1 → ZMod 4) : ℂ := if v = 0 then 1 else 0

theorem c4CounterexampleBase_def (v : Fin 1 → ZMod 4) :
    c4CounterexampleBase v = if v = 0 then 1 else 0 := by rfl

/-- `c4CounterexampleBase` belongs to `C4.baseSpace 1 0 0` on `C_4^1`. -/
theorem c4CounterexampleBase_mem : c4CounterexampleBase ∈ C4.baseSpace 1 0 0 := by
  have hsupp : c4CounterexampleBase ∈ supportedOn (twoLevelSet 4 1 0 0) := by
    rw [mem_supportedOn_iff]; intro v hv; by_cases hv0 : v = 0
    · subst hv0; exact absurd (by rw [mem_twoLevelSet_iff]; decide) hv
    · rw [c4CounterexampleBase_def, ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim]
  exact C4.mem_baseSpace_iff.mpr ⟨hsupp,
    innerAdjOp_eq_zero_of_supportedOn_zero (C4.supportedOn_twoLevelSet_le_distLevelSet rfl hsupp)⟩

private theorem outerAdjOp_c4Base_at_level1 {x : ZMod 4} (hx : x = 1 ∨ x = 3) :
    outerAdjOp 4 1 c4CounterexampleBase (fun _ ↦ x) = 1 := by
  rw [outerAdjOp_apply_coords (by omega : 3 ≤ 4), Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fintype.sum_bool]
  rcases hx with rfl | rfl
  · rw [ite_false_of_decide (by decide), ite_true_of_decide (by decide), zero_add,
      c4CounterexampleBase_def, show ((fun _ : Fin 1 ↦ (1 : ZMod 4)) +
        Pi.single 0 (signStep 4 false)) = 0 by ext i; fin_cases i; simp]; simp
  · rw [ite_true_of_decide (by decide), ite_false_of_decide (by decide), add_zero,
      c4CounterexampleBase_def, show ((fun _ : Fin 1 ↦ (3 : ZMod 4)) +
        Pi.single 0 (signStep 4 true)) = 0 by
        ext i; fin_cases i
        simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, signStep_true]
        decide]; simp

/-- On `C_4^1` with `k = 1`, `(A_- A_+^2 1_0)(1) = 2` whereas `(m(0, 1) • 1_0)(1) = 0`. -/
theorem c4_lem8_rhs_typo_counterexample :
    innerAdjOp 4 1 ((outerAdjOp 4 1 ^ 2) c4CounterexampleBase) (fun _ ↦ (1 : ZMod 4)) = 2 ∧
    (C4.outerMultiplier 1 0 1 • c4CounterexampleBase) (fun _ ↦ (1 : ZMod 4)) = 0 := by
  have hmem := C4.mem_baseSpace_iff.mp c4CounterexampleBase_mem
  refine ⟨?_, ?_⟩
  · rw [C4.innerAdjOp_outerAdjOp_pow hmem.1 hmem.2 1, pow_one, Pi.smul_apply, smul_eq_mul,
      outerAdjOp_c4Base_at_level1 (Or.inl rfl)]
    simp [C4.outerMultiplier_succ, C4.outerMultiplier_zero]
  · rw [Pi.smul_apply, smul_eq_mul, c4CounterexampleBase_def]
    have hne : (fun _ : Fin 1 ↦ (1 : ZMod 4)) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; revert h0; decide
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]

/-- On `C_4^1` (`N = 1, p = q = r = 0`), `(A (A_+ 1_0))(2) = 2`, whereas every truncated
combination `c_0 1_0 + c_1 A_+ 1_0` (`k ≤ N - r = 1`) vanishes at vertex `2`. -/
theorem c4_truncated_span_not_adjOp_invariant :
    adjOp 4 1 (outerAdjOp 4 1 c4CounterexampleBase) (fun _ ↦ (2 : ZMod 4)) = 2 ∧
    ∀ c₀ c₁ : ℂ,
      (c₀ • c4CounterexampleBase + c₁ • outerAdjOp 4 1 c4CounterexampleBase)
        (fun _ ↦ (2 : ZMod 4)) = 0 := by
  have hsupp0 := C4.supportedOn_twoLevelSet_le_distLevelSet rfl
    (C4.mem_baseSpace_iff.mp c4CounterexampleBase_mem).1
  have hsupp1 := outerAdjOp_maps_distLevelSet hsupp0
  refine ⟨?_, fun c₀ c₁ ↦ ?_⟩
  · rw [adjOp_apply_coords (by omega : 3 ≤ 4), Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton,
      show ((fun _ : Fin 1 ↦ (2 : ZMod 4)) + Pi.single 0 1) = (fun _ ↦ (3 : ZMod 4)) by
        ext i; fin_cases i; simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_same]; decide,
      show ((fun _ : Fin 1 ↦ (2 : ZMod 4)) - Pi.single 0 1) = (fun _ ↦ (1 : ZMod 4)) by
        ext i; fin_cases i; simp only [Fin.zero_eta, Pi.sub_apply, Pi.single_eq_same]; decide,
      outerAdjOp_c4Base_at_level1 (Or.inr rfl), outerAdjOp_c4Base_at_level1 (Or.inl rfl)]
    norm_num
  · have hv0 := (mem_supportedOn_iff.mp hsupp0) (fun _ ↦ (2 : ZMod 4))
      (by rw [mem_distLevelSet_iff]; decide)
    have hv1 := (mem_supportedOn_iff.mp hsupp1) (fun _ ↦ (2 : ZMod 4))
      (by rw [mem_distLevelSet_iff]; decide)
    simp [hv0, hv1]

/-! ### 2. Sign of `R_1` and Internal Commutator `[I_-, I_+]` on `C_5^1` -/

/-- Unit vertex indicator `1_{1}` supported in `Σ_{1,0}` on `C_5^1`. -/
def c5Thm10SignWitness (v : Fin 1 → ZMod 5) : ℂ := if v = (fun _ ↦ (1 : ZMod 5)) then 1 else 0

theorem c5Thm10SignWitness_def (v : Fin 1 → ZMod 5) :
    c5Thm10SignWitness v = if v = (fun _ ↦ (1 : ZMod 5)) then 1 else 0 := by rfl

/-- `c5Thm10SignWitness` is supported in `Σ_{1,0}` on `C_5^1`. -/
theorem c5Thm10SignWitness_mem : c5Thm10SignWitness ∈ supportedOn (twoLevelSet 5 1 1 0) := by
  rw [mem_supportedOn_iff]; intro v hv; by_cases hv1 : v = (fun _ ↦ (1 : ZMod 5))
  · subst hv1; exact absurd (by rw [mem_twoLevelSet_iff]; decide) hv
  · rw [c5Thm10SignWitness_def, ite_eq_right_iff.mpr fun h ↦ (hv1 h).elim]

/-- On `C_5^1`, `(C 1_1)(1) = 0`, whereas `((2(1 - 0) - 3 · 1) 1_1 + R_1 1_1)(1) = -1`. -/
theorem c5_thm10_sign_counterexample :
    commOp 5 1 c5Thm10SignWitness (fun _ ↦ (1 : ZMod 5)) = 0 ∧
    ((((2 * ((1 : ℤ) - 0) - 3 * 1 : ℤ) : ℂ) • c5Thm10SignWitness +
      C5.levelOneReflectOp 1 c5Thm10SignWitness) (fun _ ↦ (1 : ZMod 5))) = -1 := by
  have href0 : C5.levelOneReflectOp 1 c5Thm10SignWitness (fun _ ↦ (1 : ZMod 5)) = 0 := by
    rw [C5.levelOneReflectOp_apply, Finset.sum_filter, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ite_true_of_decide (by decide), c5Thm10SignWitness_def]
    have hne : coordReflect (0 : Fin 1) (fun _ ↦ (1 : ZMod 5)) ≠ (fun _ ↦ (1 : ZMod 5)) :=
      fun h ↦ by have h0 := congrFun h 0; revert h0; rw [coordReflect_apply_same]; decide
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hval : c5Thm10SignWitness (fun _ ↦ (1 : ZMod 5)) = 1 := by simp [c5Thm10SignWitness_def]
  refine ⟨?_, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hval, href0]; norm_num⟩
  rw [C5.commOp_eq_of_supportedOn c5Thm10SignWitness_mem]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hval, href0]; norm_num

/-- Unit vertex indicator `1_{2}` supported in `Σ_{0,1}` on `C_5^1`. -/
def c5Thm10IntWitness (v : Fin 1 → ZMod 5) : ℂ := if v = (fun _ ↦ (2 : ZMod 5)) then 1 else 0

theorem c5Thm10IntWitness_def (v : Fin 1 → ZMod 5) :
    c5Thm10IntWitness v = if v = (fun _ ↦ (2 : ZMod 5)) then 1 else 0 := by rfl

/-- `c5Thm10IntWitness` is supported in `Σ_{0,1}` on `C_5^1`. -/
theorem c5Thm10IntWitness_mem : c5Thm10IntWitness ∈ supportedOn (twoLevelSet 5 1 0 1) := by
  rw [mem_supportedOn_iff]; intro v hv; by_cases hv2 : v = (fun _ ↦ (2 : ZMod 5))
  · subst hv2; exact absurd (by rw [mem_twoLevelSet_iff]; decide) hv
  · rw [c5Thm10IntWitness_def, ite_eq_right_iff.mpr fun h ↦ (hv2 h).elim]

/-- On `C_5^1`, `([I_-, I_+] 1_2)(2) = -1 ≠ 0`. -/
theorem c5_thm10_internal_comm_counterexample :
    ((C5.intInnerAdjOp 1 ∘ₗ C5.intOuterAdjOp 1 -
      C5.intOuterAdjOp 1 ∘ₗ C5.intInnerAdjOp 1) c5Thm10IntWitness)
        (fun _ ↦ (2 : ZMod 5)) = -1 := by
  rw [C5.commOp_int_eq_of_supportedOn c5Thm10IntWitness_mem, Pi.smul_apply, smul_eq_mul,
    c5Thm10IntWitness_def]; simp

/-! ### 3. Non-Commutation of `R_1` and `I_+` on `W_{2,0,0,0}` in `C_5^3` -/

/-- Explicit element of `C5.eigenBaseSpace 3 2 0 0 0` on `C_5^3` satisfying
`(R_1 (I_+ f))(0, 1, 2) = -1`. -/
def c5Lem12Counterexample (v : Fin 3 → ZMod 5) : ℂ :=
  (if v 0 = 0 ∧ coordLevel 5 (v 1) = 1 ∧ coordLevel 5 (v 2) = 1 then
      (if v 1 = 1 then (1 : ℂ) else -1) else 0) -
  (if v 2 = 0 ∧ coordLevel 5 (v 0) = 1 ∧ coordLevel 5 (v 1) = 1 then
      (if v 1 = 1 then (1 : ℂ) else -1) else 0)

theorem c5Lem12Counterexample_def (v : Fin 3 → ZMod 5) :
    c5Lem12Counterexample v =
      (if v 0 = 0 ∧ coordLevel 5 (v 1) = 1 ∧ coordLevel 5 (v 2) = 1 then
          (if v 1 = 1 then (1 : ℂ) else -1) else 0) -
      (if v 2 = 0 ∧ coordLevel 5 (v 0) = 1 ∧ coordLevel 5 (v 1) = 1 then
          (if v 1 = 1 then (1 : ℂ) else -1) else 0) := by rfl

private theorem c5Lem12_supp : c5Lem12Counterexample ∈ supportedOn (twoLevelSet 5 3 2 0) := by
  rw [mem_supportedOn_iff]; intro v hv; rw [c5Lem12Counterexample_def]
  have ht1 : (if v 0 = 0 ∧ coordLevel 5 (v 1) = 1 ∧ coordLevel 5 (v 2) = 1 then
      (if v 1 = 1 then (1 : ℂ) else -1) else 0) = 0 := by
    by_cases h : v 0 = 0 ∧ coordLevel 5 (v 1) = 1 ∧ coordLevel 5 (v 2) = 1
    · exfalso; apply hv; rw [mem_twoLevelSet_iff]
      have hc0 : coordLevel 5 (v 0) = 0 := by rw [h.1]; simp
      refine ⟨?_, ?_⟩ <;>
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three, hc0, h.2.1, h.2.2] <;>
        decide
    · exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
  have ht2 : (if v 2 = 0 ∧ coordLevel 5 (v 0) = 1 ∧ coordLevel 5 (v 1) = 1 then
      (if v 1 = 1 then (1 : ℂ) else -1) else 0) = 0 := by
    by_cases h : v 2 = 0 ∧ coordLevel 5 (v 0) = 1 ∧ coordLevel 5 (v 1) = 1
    · exfalso; apply hv; rw [mem_twoLevelSet_iff]
      have hc2 : coordLevel 5 (v 2) = 0 := by rw [h.1]; simp
      refine ⟨?_, ?_⟩ <;>
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three, hc2, h.2.1, h.2.2] <;>
        decide
    · exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
  rw [ht1, ht2, sub_self]

/-- `c5Lem12Counterexample` belongs to `C5.eigenBaseSpace 3 2 0 0 0`. -/
theorem c5Lem12Counterexample_mem : c5Lem12Counterexample ∈ C5.eigenBaseSpace 3 2 0 0 0 := by
  have hc1 : coordLevel 5 (1 : ZMod 5) = 1 := by decide
  have hc4 : coordLevel 5 (-1 : ZMod 5) = 1 := by decide
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h40 : (-1 : ZMod 5) ≠ 0 := by decide
  refine C5.mem_eigenBaseSpace_iff.mpr ⟨c5Lem12_supp, ?_, C5.intInnerAdjOp_eq_zero_of_q_zero
    c5Lem12_supp, ?_,
    by rw [C5.neutralAdjOp_eq_zero_of_supportedOn_q_zero c5Lem12_supp, zero_smul]⟩
  · ext v; rw [C5.extInnerAdjOp_apply, Pi.zero_apply, Fin.sum_univ_three]
    have hk1 : (∑ b : Bool, if coordLevel 5 (v 1) = 0 ∧ coordLevel 5 (v 1 + signStep 5 b) = 1 then
        c5Lem12Counterexample (v + Pi.single 1 (signStep 5 b)) else 0) = 0 := by
      rw [Fintype.sum_bool]; by_cases hv1 : v 1 = 0
      · rw [hv1]; rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
        simp only [c5Lem12Counterexample_def, Pi.add_apply, hv1, zero_add, signStep_true,
          signStep_false, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, hc1, hc4, true_and,
          and_true, show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte]; split_ifs <;> ring
      · have hne0 : coordLevel 5 (v 1) ≠ 0 := by rwa [ne_eq, coordLevel_eq_zero_iff]
        simp [hne0]
    have hk02 :
        (∑ b : Bool, if coordLevel 5 (v 0) = 0 ∧ coordLevel 5 (v 0 + signStep 5 b) = 1 then
          c5Lem12Counterexample (v + Pi.single 0 (signStep 5 b)) else 0) +
        (∑ b : Bool, if coordLevel 5 (v 2) = 0 ∧ coordLevel 5 (v 2 + signStep 5 b) = 1 then
          c5Lem12Counterexample (v + Pi.single 2 (signStep 5 b)) else 0) = 0 := by
      rw [Fintype.sum_bool, Fintype.sum_bool]
      by_cases hv0 : v 0 = 0 <;> by_cases hv2 : v 2 = 0
      · rw [hv0, hv2]; rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
          ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
        simp only [c5Lem12Counterexample_def, Pi.add_apply, hv0, hv2, zero_add, signStep_true,
          signStep_false, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, hc1, hc4, h10, h40,
          true_and, and_true, false_and, ↓reduceIte]; ring
      · have hne2 : coordLevel 5 (v 2) ≠ 0 := by rwa [ne_eq, coordLevel_eq_zero_iff]
        simp [hv0, hv2, hne2, c5Lem12Counterexample_def, h10, h40]
      · have hne0 : coordLevel 5 (v 0) ≠ 0 := by rwa [ne_eq, coordLevel_eq_zero_iff]
        simp [hv0, hv2, hne0, c5Lem12Counterexample_def, h10, h40]
      · have hne0 : coordLevel 5 (v 0) ≠ 0 := by rwa [ne_eq, coordLevel_eq_zero_iff]
        have hne2 : coordLevel 5 (v 2) ≠ 0 := by rwa [ne_eq, coordLevel_eq_zero_iff]
        simp [hne0, hne2]
    rw [hk1, add_zero, hk02]
  · ext v; rw [C5.levelOneReflectOp_apply, zero_smul, Pi.zero_apply, Finset.sum_filter,
      Fin.sum_univ_three]
    have hr0 : c5Lem12Counterexample (coordReflect 0 v) = c5Lem12Counterexample v := by
      simp [c5Lem12Counterexample_def, coordLevel_neg]
    have hr2 : c5Lem12Counterexample (coordReflect 2 v) = c5Lem12Counterexample v := by
      simp [c5Lem12Counterexample_def, coordLevel_neg]
    have hr1 : coordLevel 5 (v 1) = 1 →
        c5Lem12Counterexample (coordReflect 1 v) = -c5Lem12Counterexample v := fun h1 ↦ by
      have h14 : v 1 = 1 ∨ v 1 = 4 := by revert h1; generalize v 1 = x; revert x; decide
      simp only [c5Lem12Counterexample_def, coordReflect_apply_same,
        coordReflect_apply_ne (by decide : (0 : Fin 3) ≠ 1),
        coordReflect_apply_ne (by decide : (2 : Fin 3) ≠ 1), coordLevel_neg]
      rcases h14 with h | h <;> rw [h]
      · simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte]; split_ifs <;> ring
      · simp only [show (-4 : ZMod 5) = 1 by decide, show (4 : ZMod 5) ≠ 1 by decide, ↓reduceIte]
        split_ifs <;> ring
    rw [hr0, hr2]; by_cases h1 : coordLevel 5 (v 1) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, hr1 h1]
      simp only [c5Lem12Counterexample_def, h1, true_and, and_true]
      by_cases hv0 : v 0 = 0 <;> by_cases hv2 : v 2 = 0
      · simp [hv0, hv2]
      · simp only [hv0, hv2, coordLevel_zero, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
        by_cases hc2 : coordLevel 5 (v 2) = 1 <;> simp [hc2]
      · simp only [hv0, hv2, coordLevel_zero, show (0 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte,
          add_zero]
        by_cases hc0 : coordLevel 5 (v 0) = 1 <;> simp [hc0]
      · simp [hv0, hv2]
    · simp [c5Lem12Counterexample_def, h1]

/-- `c5Lem12Counterexample` belongs to `C5.baseSpace 3 2 0 0`. -/
theorem c5Lem12Counterexample_mem_baseSpace : c5Lem12Counterexample ∈ C5.baseSpace 3 2 0 0 :=
  C5.eigenBaseSpace_subset_baseSpace 3 2 0 0 0 c5Lem12Counterexample_mem

/-- On `C_5^3`, `c5Lem12Counterexample ∈ W_{2,0,0,0}` (`R_1 f = 0`) satisfies
`(R_1 (I_+ f))(0, 1, 2) = -1 ≠ 0`. -/
theorem c5_lem12_part2_counterexample :
    C5.levelOneReflectOp 3 (C5.intOuterAdjOp 3 c5Lem12Counterexample) ![0, 1, 2] = -1 ∧
    ((0 : ℂ) • C5.intOuterAdjOp 3 c5Lem12Counterexample) ![0, 1, 2] = 0 := by
  refine ⟨?_, by simp⟩
  rw [C5.levelOneReflectOp_apply, Finset.sum_filter, Fin.sum_univ_three,
    ite_false_of_decide (by decide), ite_true_of_decide (by decide),
    ite_false_of_decide (by decide), zero_add, add_zero, C5.intOuterAdjOp_apply,
    Fin.sum_univ_three, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hr : coordReflect (1 : Fin 3) ![(0 : ZMod 5), 1, 2] = ![(0 : ZMod 5), 4, 2] := by
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, coordReflect_apply_same, Matrix.cons_val_one, Matrix.cons_val_zero]
      decide
    · simp
  rw [hr, ite_false_of_decide (by decide), ite_false_of_decide (by decide),
    ite_false_of_decide (by decide), ite_false_of_decide (by decide),
    ite_false_of_decide (by decide), ite_true_of_decide (by decide)]
  simp only [add_zero, zero_add, c5Lem12Counterexample_def, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, show ![(0 : ZMod 5), 4, 2] 2 = 2 from rfl, signStep_false,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [show ((2 : ZMod 5) + -1) = 1 by decide]
  simp only [show coordLevel 5 (4 : ZMod 5) = 1 by decide,
    show coordLevel 5 (1 : ZMod 5) = 1 by decide, show (1 : ZMod 5) ≠ 0 by decide,
    show (4 : ZMod 5) ≠ 1 by decide, and_self, false_and, ↓reduceIte]; ring

/-! ### 4. Intended-Domain Non-Vacuity Witnesses on `C_3^2` and `C_4^2` -/

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-- Nonzero antisymmetric base witness on `Σ_1` in `C_3^2` in `C3.baseSpace 2 1 (-1)`. -/
def c3BaseWitness (v : Fin 2 → ZMod 3) : ℂ :=
  if v 0 = 1 ∧ v 1 = 0 then 1 else if v 0 = -1 ∧ v 1 = 0 then -1 else 0

theorem c3BaseWitness_def (v : Fin 2 → ZMod 3) :
    c3BaseWitness v =
      if v 0 = 1 ∧ v 1 = 0 then 1 else if v 0 = -1 ∧ v 1 = 0 then -1 else 0 := by rfl

/-- `c3BaseWitness` lies in `C3.baseSpace 2 1 (-1)` on `C_3^2`. -/
theorem c3BaseWitness_mem : c3BaseWitness ∈ C3.baseSpace 2 1 (-1) := by
  have hc1 : coordLevel 3 (1 : ZMod 3) = 1 := by decide
  have hc2 : coordLevel 3 (2 : ZMod 3) = 1 := by decide
  have hn1 : (-1 : ZMod 3) = 2 := by decide
  have hsupp : c3BaseWitness ∈ supportedOn (distLevelSet 3 2 1) := by
    rw [mem_supportedOn_iff]; intro v hv; rw [c3BaseWitness_def]; split_ifs with h1 h2
    · exfalso; apply hv
      rw [mem_distLevelSet_iff, pathDist_def, Fin.sum_univ_two, h1.1, h1.2]; decide
    · exfalso; apply hv
      rw [mem_distLevelSet_iff, pathDist_def, Fin.sum_univ_two, h2.1, h2.2]; decide
    · rfl
  refine C3.mem_baseSpace_iff.mpr ⟨hsupp, ?_, ?_⟩
  · have hker_supp := mem_supportedOn_iff.mp (innerAdjOp_maps_distLevelSet hsupp)
    ext v; by_cases hv0 : v = 0
    · subst hv0; rw [innerAdjOp_apply_coords (by omega : 3 ≤ 3), Pi.zero_apply, Fin.sum_univ_two,
        Fintype.sum_bool, Fintype.sum_bool]; simp only [Pi.zero_apply, zero_add]
      rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
        ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
      simp only [c3BaseWitness_def, signStep_true, signStep_false, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), hn1,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 1 by decide, and_self, false_and, ↓reduceIte]; ring
    · exact hker_supp v (by rw [mem_distLevelSet_iff, pathDist_eq_zero_iff]; exact hv0)
  · ext v
    rw [C3.neutralAdjOp_apply_c3, Pi.smul_apply, smul_eq_mul, Finset.sum_filter, Fin.sum_univ_two]
    simp only [c3BaseWitness_def, coordReflect_apply_same,
      coordReflect_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      coordReflect_apply_ne (by decide : (1 : Fin 2) ≠ 0), hn1]
    rcases zmod3_cases (v 0) with h0 | h0 | h0 <;> rcases zmod3_cases (v 1) with h1 | h1 | h1 <;>
      rw [h0, h1] <;>
      simp [hc1, hc2, show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- `c3BaseWitness` evaluates to `1` at `![1, 0]`. -/
theorem c3BaseWitness_nonzero : c3BaseWitness ![1, 0] = 1 := by simp [c3BaseWitness_def]

/-- `outerAdjOp 3 2` propagates `c3BaseWitness` to `Σ_2`: `(A_+ c3BaseWitness)(1, 1) = 1`. -/
theorem c3BaseWitness_outerAdjOp : outerAdjOp 3 2 c3BaseWitness ![1, 1] = 1 := by
  rw [C3.outerAdjOp_apply_c3, Finset.sum_filter, Fin.sum_univ_two,
    ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
  simp [c3BaseWitness_def, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ -1 by decide]

/-- Reflection-symmetric witness on `Σ_1` in `C_3^2` in `C3.baseSpace 2 1 1` with `A_+ f = 0`. -/
def c3SymmWitness (v : Fin 2 → ZMod 3) : ℂ :=
  if coordLevel 3 (v 0) = 1 ∧ v 1 = 0 then 1
  else if v 0 = 0 ∧ coordLevel 3 (v 1) = 1 then -1 else 0

theorem c3SymmWitness_def (v : Fin 2 → ZMod 3) :
    c3SymmWitness v =
      if coordLevel 3 (v 0) = 1 ∧ v 1 = 0 then 1
      else if v 0 = 0 ∧ coordLevel 3 (v 1) = 1 then -1 else 0 := by rfl

/-- `c3SymmWitness` evaluates to `1` on `(±1, 0)`, `-1` on `(0, ±1)`, and lies in
`C3.baseSpace 2 1 1`. -/
theorem c3SymmWitness_mem :
    c3SymmWitness ![1, 0] = 1 ∧ c3SymmWitness ![-1, 0] = 1 ∧
    c3SymmWitness ![0, 1] = -1 ∧ c3SymmWitness ![0, -1] = -1 ∧
    c3SymmWitness ∈ C3.baseSpace 2 1 1 := by
  have hc1 : coordLevel 3 (1 : ZMod 3) = 1 := by decide
  have hc2 : coordLevel 3 (2 : ZMod 3) = 1 := by decide
  have hcn1 : coordLevel 3 (-1 : ZMod 3) = 1 := by decide
  refine ⟨by simp [c3SymmWitness_def, hc1], by simp [c3SymmWitness_def, hcn1],
    by simp [c3SymmWitness_def, hc1, show (1 : ZMod 3) ≠ 0 by decide],
    by simp [c3SymmWitness_def, hcn1, show (-1 : ZMod 3) ≠ 0 by decide], ?_⟩
  have hsupp : c3SymmWitness ∈ supportedOn (distLevelSet 3 2 1) := by
    rw [mem_supportedOn_iff]; intro v hv; rw [c3SymmWitness_def]
    rcases zmod3_cases (v 0) with h0 | h0 | h0 <;> rcases zmod3_cases (v 1) with h1 | h1 | h1 <;>
      first
      | (exfalso; apply hv; rw [mem_distLevelSet_iff, pathDist_def, Fin.sum_univ_two, h0, h1]
         decide)
      | simp [h0, h1, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
  refine C3.mem_baseSpace_iff.mpr ⟨hsupp, ?_, ?_⟩
  · have hker_supp := mem_supportedOn_iff.mp (innerAdjOp_maps_distLevelSet hsupp)
    ext v; by_cases hv0 : v = 0
    · subst hv0; rw [innerAdjOp_apply_coords (by omega : 3 ≤ 3), Pi.zero_apply, Fin.sum_univ_two,
        Fintype.sum_bool, Fintype.sum_bool]; simp only [Pi.zero_apply, zero_add]
      rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
        ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
      simp [c3SymmWitness_def, hc1, hcn1, show (1 : ZMod 3) ≠ 0 by decide,
        show (-1 : ZMod 3) ≠ 0 by decide]
    · exact hker_supp v (by rw [mem_distLevelSet_iff, pathDist_eq_zero_iff]; exact hv0)
  · ext v; rw [C3.neutralAdjOp_apply_c3, one_smul, Finset.sum_filter, Fin.sum_univ_two]
    have hr0 : c3SymmWitness (coordReflect 0 v) = c3SymmWitness v := by
      simp [c3SymmWitness_def, coordLevel_neg]
    have hr1 : c3SymmWitness (coordReflect 1 v) = c3SymmWitness v := by
      simp [c3SymmWitness_def, coordLevel_neg]
    rw [hr0, hr1]
    rcases zmod3_cases (v 0) with h0 | h0 | h0 <;> rcases zmod3_cases (v 1) with h1 | h1 | h1 <;>
      rw [c3SymmWitness_def, h0, h1] <;>
      simp [hc1, hc2, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]

/-- On `C_3^2`, `A_+ c3SymmWitness = 0` and `C3.outerMultiplier 2 1 1 0 = 0`. -/
theorem c3SymmWitness_outerAdjOp_eq_zero :
    outerAdjOp 3 2 c3SymmWitness = 0 ∧ C3.outerMultiplier 2 1 1 0 = 0 := by
  have hc1 : coordLevel 3 (1 : ZMod 3) = 1 := by decide
  have hc2 : coordLevel 3 (2 : ZMod 3) = 1 := by decide
  refine ⟨?_, by rw [C3.outerMultiplier_zero]; norm_num⟩
  ext v; rw [C3.outerAdjOp_apply_c3, Pi.zero_apply, Finset.sum_filter, Fin.sum_univ_two,
    show c3SymmWitness (Function.update v 0 0) = if coordLevel 3 (v 1) = 1 then -1 else 0 by
      simp [c3SymmWitness_def],
    show c3SymmWitness (Function.update v 1 0) = if coordLevel 3 (v 0) = 1 then 1 else 0 by
      simp [c3SymmWitness_def]]
  rcases zmod3_cases (v 0) with h0 | h0 | h0 <;> rcases zmod3_cases (v 1) with h1 | h1 | h1 <;>
    rw [h0, h1] <;> simp [hc1, hc2]

/-- Nonzero base witness in `C4.baseSpace 2 1 0` on `C_4^2` with `(A_+^2 f)(2, 1) = 2 ≠ 0`. -/
def c4BaseWitness (v : Fin 2 → ZMod 4) : ℂ :=
  if (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) then 1
  else if (v 0 = -1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = -1) then -1 else 0

theorem c4BaseWitness_def (v : Fin 2 → ZMod 4) :
    c4BaseWitness v =
      if (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) then 1
      else if (v 0 = -1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = -1) then -1 else 0 := by rfl

/-- `c4BaseWitness` belongs to `C4.baseSpace 2 1 0` on `C_4^2`. -/
theorem c4BaseWitness_mem : c4BaseWitness ∈ C4.baseSpace 2 1 0 := by
  have hsupp : c4BaseWitness ∈ supportedOn (twoLevelSet 4 2 1 0) := by
    rw [mem_supportedOn_iff]; intro v hv; rw [c4BaseWitness_def]; split_ifs with h1 h2
    · exfalso; apply hv; rw [mem_twoLevelSet_iff]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (refine ⟨?_, ?_⟩ <;>
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two, ha, hb] <;> decide)
    · exfalso; apply hv; rw [mem_twoLevelSet_iff]
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (refine ⟨?_, ?_⟩ <;>
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two, ha, hb] <;> decide)
    · rfl
  refine C4.mem_baseSpace_iff.mpr ⟨hsupp, ?_⟩
  have hker_supp := mem_supportedOn_iff.mp
    (innerAdjOp_maps_distLevelSet (C4.supportedOn_twoLevelSet_le_distLevelSet rfl hsupp))
  ext v; by_cases hv0 : v = 0
  · subst hv0; rw [innerAdjOp_apply_coords (by omega : 3 ≤ 4), Pi.zero_apply, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool]; simp only [Pi.zero_apply, zero_add]
    rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
      ite_true_of_decide (by decide), ite_true_of_decide (by decide)]
    simp [c4BaseWitness_def, show (1 : ZMod 4) ≠ 0 by decide, show (-1 : ZMod 4) ≠ 0 by decide,
      show (-1 : ZMod 4) ≠ 1 by decide]
  · exact hker_supp v (by rw [mem_distLevelSet_iff, pathDist_eq_zero_iff]; exact hv0)

/-- `c4BaseWitness` evaluates to `1` at `![1, 0]`. -/
theorem c4BaseWitness_nonzero : c4BaseWitness ![1, 0] = 1 := by simp [c4BaseWitness_def]

private theorem outerAdjOp4_two_vec (g : (Fin 2 → ZMod 4) → ℂ) (a b : ZMod 4) :
    outerAdjOp 4 2 g ![a, b] =
      ((if coordLevel 4 (a + 1) < coordLevel 4 a then g ![a + 1, b] else 0) +
       (if coordLevel 4 (a - 1) < coordLevel 4 a then g ![a - 1, b] else 0)) +
      ((if coordLevel 4 (b + 1) < coordLevel 4 b then g ![a, b + 1] else 0) +
       (if coordLevel 4 (b - 1) < coordLevel 4 b then g ![a, b - 1] else 0)) := by
  rw [outerAdjOp_apply_coords (by omega : 3 ≤ 4), Fin.sum_univ_two, Fintype.sum_bool,
    Fintype.sum_bool,
    show ![(a : ZMod 4), b] + Pi.single 0 (signStep 4 true) = ![a + 1, b] by
      ext i; fin_cases i <;> simp,
    show ![(a : ZMod 4), b] + Pi.single 0 (signStep 4 false) = ![a - 1, b] by
      ext i; fin_cases i <;> simp [sub_eq_add_neg],
    show ![(a : ZMod 4), b] + Pi.single 1 (signStep 4 true) = ![a, b + 1] by
      ext i; fin_cases i <;> simp,
    show ![(a : ZMod 4), b] + Pi.single 1 (signStep 4 false) = ![a, b - 1] by
      ext i; fin_cases i <;> simp [sub_eq_add_neg]]
  simp [sub_eq_add_neg]; rfl

/-- On `C_4^2` (`N = 2, p = 1, q = 0, r = 1`), `(A_+^2 c4BaseWitness)(2, 1) = 2 ≠ 0`, witnessing
non-trivial propagation to `k = 2 > N - r = 1`. -/
theorem c4BaseWitness_outerAdjOp_sq_ne_zero :
    (outerAdjOp 4 2 ^ 2) c4BaseWitness ![2, 1] = 2 ∧
    (outerAdjOp 4 2 ^ 2) c4BaseWitness ![2, 1] ≠ 0 := by
  have hn : (-1 : ZMod 4) = 3 := by decide
  have ha1 : outerAdjOp 4 2 c4BaseWitness ![3, 1] = 0 := by
    rw [outerAdjOp4_two_vec, ite_true_of_decide (by decide), ite_false_of_decide (by decide),
      ite_false_of_decide (by decide), ite_true_of_decide (by decide)]
    simp [c4BaseWitness_def, hn, show ((3 : ZMod 4) + 1) = 0 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide]
  have ha2 : outerAdjOp 4 2 c4BaseWitness ![1, 1] = 2 := by
    rw [outerAdjOp4_two_vec, ite_false_of_decide (by decide), ite_true_of_decide (by decide),
      ite_false_of_decide (by decide), ite_true_of_decide (by decide)]
    simp [c4BaseWitness_def]; norm_num
  have ha3 : outerAdjOp 4 2 c4BaseWitness ![2, 0] = 0 := by
    rw [outerAdjOp4_two_vec, ite_true_of_decide (by decide), ite_true_of_decide (by decide),
      ite_false_of_decide (by decide), ite_false_of_decide (by decide)]
    simp [c4BaseWitness_def, hn, show ((2 : ZMod 4) + 1) = 3 by decide,
      show ((2 : ZMod 4) - 1) = 1 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 0 by decide]
  have heval : (outerAdjOp 4 2 ^ 2) c4BaseWitness ![2, 1] = 2 := by
    rw [show (outerAdjOp 4 2 ^ 2) c4BaseWitness =
      outerAdjOp 4 2 (outerAdjOp 4 2 c4BaseWitness) by rw [sq, mul_apply_eq_comp],
      outerAdjOp4_two_vec, ite_true_of_decide (by decide), ite_true_of_decide (by decide),
      ite_false_of_decide (by decide), ite_true_of_decide (by decide),
      show ((2 : ZMod 4) + 1) = 3 by decide, show ((2 : ZMod 4) - 1) = 1 by decide,
      show ((1 : ZMod 4) - 1) = 0 by decide, ha1, ha2, ha3]; ring
  exact ⟨heval, by rw [heval]; norm_num⟩

/-! ### 5. Section 2 Line 186 and Line 199 Discrepancies on `C_3^1` -/

/-- Line 186 counterexample on `C_3^1`: `L E_0 = 0`, whereas the printed `N = 1` formula
`2 cos(2π k / N)` evaluates to `2` at `k = 0`. -/
theorem c3_n1_lapOp_line186_counterexample :
    lapOp 3 1 (dftChar 3 1 0) 0 = 0 ∧
    ((2 : ℂ) * Complex.cos (2 * Real.pi * ((0 : Fin 1 → ZMod 3) 0).val / (1 : ℕ))) *
      dftChar 3 1 0 0 = 2 ∧
    lapOp 3 1 (dftChar 3 1 0) ≠
      ((2 : ℂ) * Complex.cos (2 * Real.pi * ((0 : Fin 1 → ZMod 3) 0).val / (1 : ℕ))) •
        dftChar 3 1 0 := by
  have hL : lapOp 3 1 (dftChar 3 1 0) 0 = 0 := by
    rw [lapOp_dftChar (by omega : 3 ≤ 3)]
    simp [dftChar_def]
  have hprint : ((2 : ℂ) * Complex.cos (2 * Real.pi * ((0 : Fin 1 → ZMod 3) 0).val / (1 : ℕ))) *
      dftChar 3 1 0 0 = 2 := by
    simp [dftChar_def]
  refine ⟨hL, hprint, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [hL, Pi.smul_apply, smul_eq_mul, hprint] at h0
  exact absurd h0 (by norm_num)

/-- Line 199 counterexample on `C_3^1`: using the reversed inequality `d(v) < d(w)` for `A_+`
(`innerAdjOp 3 1`) yields `(0, 1)` matrix entry `1 ≠ 0` despite `d(0) ≤ d(1)`, contradicting
lower-triangularity on line 201 (`outerAdjOp_indicator_eq_zero_of_le`). -/
theorem c3_n1_outerAdjOp_reversed_line199_counterexample :
    pathDist 3 1 (0 : Fin 1 → ZMod 3) ≤ pathDist 3 1 (fun _ ↦ (1 : ZMod 3)) ∧
    outerAdjOp 3 1 (fun w ↦ if w = (fun _ ↦ (1 : ZMod 3)) then (1 : ℂ) else 0) 0 = 0 ∧
    innerAdjOp 3 1 (fun w ↦ if w = (fun _ ↦ (1 : ZMod 3)) then (1 : ℂ) else 0) 0 = 1 := by
  have hle : pathDist 3 1 (0 : Fin 1 → ZMod 3) ≤ pathDist 3 1 (fun _ ↦ (1 : ZMod 3)) := by decide
  refine ⟨hle, outerAdjOp_indicator_eq_zero_of_le hle, ?_⟩
  have hl1 : coordLevel 3 (0 : ZMod 3) < coordLevel 3 1 := by decide
  have hl2 : coordLevel 3 (0 : ZMod 3) < coordLevel 3 (-1) := by decide
  have hp1 : (Pi.single 0 (1 : ZMod 3) : Fin 1 → ZMod 3) = fun _ ↦ 1 := by decide
  have hp2 : (Pi.single 0 (-1 : ZMod 3) : Fin 1 → ZMod 3) ≠ fun _ ↦ 1 := by decide
  rw [innerAdjOp_apply_coords (by omega : 3 ≤ 3), Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fintype.sum_bool]
  simp only [Pi.zero_apply, zero_add, signStep_true, signStep_false, hl1, hl2, hp1, hp2,
    ↓reduceIte]
  ring

/-! ### 6. Section 6 Line 750 Literal `ker A_0` Typo on `C_5^4` -/

/-- Indicator of `Σ_{1,0}` on `C_5^4`, witnessing the line 750 `ker A_0` typo. -/
def c5Line750Ind (v : Fin 4 → ZMod 5) : ℂ := if v ∈ twoLevelSet 5 4 1 0 then 1 else 0

/-- Literal subspace described on line 750: functions supported in `Σ_{1,0}` that are
`1`-eigenvectors of `R_1` and lie in `ker A_0` on `C_5^4`. -/
def c5Line750KerA0Space : Submodule ℂ ((Fin 4 → ZMod 5) → ℂ) where
  carrier := {f | f ∈ supportedOn (twoLevelSet 5 4 1 0) ∧
    C5.levelOneReflectOp 4 f = f ∧ neutralAdjOp 5 4 f = 0}
  add_mem' ha hb := ⟨(supportedOn _).add_mem ha.1 hb.1,
    by rw [map_add, ha.2.1, hb.2.1], by rw [map_add, ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := ⟨(supportedOn _).zero_mem, map_zero _, map_zero _⟩
  smul_mem' c f hf := ⟨(supportedOn _).smul_mem c hf.1,
    by rw [map_smul, hf.2.1], by rw [map_smul, hf.2.2, smul_zero]⟩

private lemma zmod5_level1_err {x : ZMod 5} : coordLevel 5 x = 1 ↔ x = 1 ∨ x = 4 := by
  revert x; decide

private lemma pi_single_eq_iff_err {j k : Fin 4} {c d : ZMod 5} (hc : c ≠ 0) :
    (Pi.single j c : Fin 4 → ZMod 5) = Pi.single k d ↔ j = k ∧ c = d := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hj := congrFun h j; rw [Pi.single_eq_same] at hj
  by_cases hjk : j = k
  · subst hjk; rw [Pi.single_eq_same] at hj; exact ⟨rfl, hj⟩
  · rw [Pi.single_eq_of_ne hjk] at hj; exact (hc hj).elim

private lemma single_mem_one_zero (k : Fin 4) {c : ZMod 5} (hc : coordLevel 5 c = 1) :
    (Pi.single k c : Fin 4 → ZMod 5) ∈ twoLevelSet 5 4 1 0 := by
  have h1 : (Finset.univ.filter fun j ↦
      coordLevel 5 ((Pi.single k c : Fin 4 → ZMod 5) j) = 1) = {k} := by
    ext j; by_cases hjk : j = k <;> simp [hc, hjk, Pi.single_eq_of_ne, coordLevel_zero]
  have h2 : (Finset.univ.filter fun j ↦
      coordLevel 5 ((Pi.single k c : Fin 4 → ZMod 5) j) = 2) = ∅ := by
    ext j; by_cases hjk : j = k <;> simp [hc, hjk, Pi.single_eq_of_ne, coordLevel_zero]
  exact (mem_twoLevelSet_iff 5 4 1 0 _).mpr ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

private lemma mem_one_zero_iff {v : Fin 4 → ZMod 5} :
    v ∈ twoLevelSet 5 4 1 0 ↔ ∃ k : Fin 4, v = Pi.single k 1 ∨ v = Pi.single k (-1) := by
  refine ⟨fun hv ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases (mem_twoLevelSet_iff 5 4 1 0 v).mp hv with ⟨h1, h2⟩
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h1
    have hk_mem : k ∈ Finset.univ.filter fun j ↦ coordLevel 5 (v j) = 1 :=
      hk_eq.symm ▸ Finset.mem_singleton_self k
    have hvk1 : coordLevel 5 (v k) = 1 := (Finset.mem_filter.mp hk_mem).2
    have hveq : v = Pi.single k (v k) := funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · have hn1 : coordLevel 5 (v j) ≠ 1 := fun hl1 ↦ by
          have hmem : j ∈ ({k} : Finset (Fin 4)) :=
            hk_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl1⟩
          exact hjk (Finset.mem_singleton.mp hmem)
        have hn2 : coordLevel 5 (v j) ≠ 2 := fun hl2 ↦
          Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl2⟩) h2
        have hle := C5.coordLevel_le_two (v j)
        have hz : coordLevel 5 (v j) = 0 := by omega
        rw [(coordLevel_eq_zero_iff 5).mp hz, Pi.single_eq_of_ne hjk]
    rcases zmod5_level1_err.mp hvk1 with h1' | h4'
    · exact ⟨k, Or.inl (hveq.trans (congrArg (Pi.single k) h1'))⟩
    · exact ⟨k, Or.inr
        (hveq.trans (congrArg (Pi.single k) (h4'.trans (by decide : (4 : ZMod 5) = -1))))⟩
  · rcases hk with rfl | rfl <;> exact single_mem_one_zero k (by decide)

private def errataSymmPair (k : Fin 4) (v : Fin 4 → ZMod 5) : ℂ :=
  if v = Pi.single k 1 ∨ v = Pi.single k (-1) then 1 else 0

private lemma errataSymmPair_single (k j : Fin 4) :
    errataSymmPair k (Pi.single j 1) = (if j = k then 1 else 0) ∧
    errataSymmPair k (Pi.single j (-1)) = (if j = k then 1 else 0) := by
  refine ⟨?_, ?_⟩ <;> by_cases hjk : j = k
  · subst hjk; simp [errataSymmPair]
  · simp [errataSymmPair, pi_single_eq_iff_err (by decide : (1 : ZMod 5) ≠ 0), hjk]
  · subst hjk; simp [errataSymmPair]
  · simp [errataSymmPair, pi_single_eq_iff_err (by decide : (-1 : ZMod 5) ≠ 0), hjk]

private lemma errataSymmPair_mem (k : Fin 4) : errataSymmPair k ∈ c5Line750KerA0Space := by
  have hsupp : errataSymmPair k ∈ supportedOn (twoLevelSet 5 4 1 0) :=
    mem_supportedOn_iff.mpr fun v hv ↦ by
      have hn : ¬(v = Pi.single k 1 ∨ v = Pi.single k (-1)) := by
        rintro (rfl | rfl) <;> exact hv (single_mem_one_zero k (by decide))
      simp [errataSymmPair, hn]
  refine ⟨hsupp, ?_, C5.neutralAdjOp_eq_zero_of_supportedOn_q_zero hsupp⟩
  have href := C5.levelOneReflectOp_maps_twoLevelSet hsupp
  ext v; by_cases hv : v ∈ twoLevelSet 5 4 1 0
  · obtain ⟨j, rfl | rfl⟩ := mem_one_zero_iff.mp hv
    · have hc1 : (Finset.univ.filter fun i ↦
          coordLevel 5 ((Pi.single j (1 : ZMod 5) : Fin 4 → ZMod 5) i) = 1) = {j} := by
        ext i; by_cases hij : i = j <;>
          simp [hij, Pi.single_eq_of_ne, coordLevel_zero,
            show coordLevel 5 (1 : ZMod 5) = 1 by decide]
      have href_s : coordReflect j (Pi.single j (1 : ZMod 5)) = Pi.single j (-1) := by
        ext i; by_cases hij : i = j <;> [subst hij; skip] <;>
          simp [Pi.single_eq_of_ne, coordReflect_apply_ne, *]
      rw [C5.levelOneReflectOp_apply, hc1, Finset.sum_singleton, href_s,
        (errataSymmPair_single k j).1, (errataSymmPair_single k j).2]
    · have hc1 : (Finset.univ.filter fun i ↦
          coordLevel 5 ((Pi.single j (-1 : ZMod 5) : Fin 4 → ZMod 5) i) = 1) = {j} := by
        ext i; by_cases hij : i = j <;>
          simp [hij, Pi.single_eq_of_ne, coordLevel_zero,
            show coordLevel 5 (-1 : ZMod 5) = 1 by decide]
      have href_s : coordReflect j (Pi.single j (-1 : ZMod 5)) = Pi.single j 1 := by
        ext i; by_cases hij : i = j <;> [subst hij; skip] <;>
          simp [Pi.single_eq_of_ne, coordReflect_apply_ne, *]
      rw [C5.levelOneReflectOp_apply, hc1, Finset.sum_singleton, href_s,
        (errataSymmPair_single k j).1, (errataSymmPair_single k j).2]
  · rw [(mem_supportedOn_iff.mp href) v hv, (mem_supportedOn_iff.mp hsupp) v hv]

private lemma c5Line750Ind_eq_sum : c5Line750Ind = ∑ k : Fin 4, errataSymmPair k := by
  ext v; simp only [c5Line750Ind, Finset.sum_apply]; by_cases hv : v ∈ twoLevelSet 5 4 1 0
  · obtain ⟨k0, hk0⟩ := mem_one_zero_iff.mp hv
    rw [ite_eq_left hv, Finset.sum_eq_single k0]
    · rcases hk0 with rfl | rfl <;> simp [errataSymmPair]
    · intro j _ hj; rcases hk0 with rfl | rfl
      · simp [(errataSymmPair_single j k0).1, hj.symm]
      · simp [(errataSymmPair_single j k0).2, hj.symm]
    · intro hk; exact (hk (Finset.mem_univ k0)).elim
  · rw [ite_eq_right hv]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hn : ¬(v = Pi.single k 1 ∨ v = Pi.single k (-1)) := by
      rintro (rfl | rfl) <;> exact hv (single_mem_one_zero k (by decide))
    simp [errataSymmPair, hn]

/-- On `C_5^4`, `1_{Σ_{1,0}}` lies in `c5Line750KerA0Space` (`R_1 f = f` and `A_0 f = 0`), yet
`(E_- f)(0) = 8 ≠ 0`, and `dim c5Line750KerA0Space = 4 > 3`. -/
theorem c5_line750_ker_a0_counterexample :
    c5Line750Ind ∈ c5Line750KerA0Space ∧
    C5.extInnerAdjOp 4 c5Line750Ind 0 = 8 ∧
    Module.finrank ℂ c5Line750KerA0Space = 4 := by
  have hmem : c5Line750Ind ∈ c5Line750KerA0Space := by
    rw [c5Line750Ind_eq_sum]
    exact c5Line750KerA0Space.sum_mem fun k _ ↦ errataSymmPair_mem k
  have heval : C5.extInnerAdjOp 4 c5Line750Ind 0 = 8 := by
    rw [C5.extInnerAdjOp_apply, Fin.sum_univ_four]
    have hterm (k : Fin 4) : (∑ b : Bool,
        if coordLevel 5 ((0 : Fin 4 → ZMod 5) k) = 0 ∧
           coordLevel 5 ((0 : Fin 4 → ZMod 5) k + signStep 5 b) = 1 then
          c5Line750Ind (0 + Pi.single k (signStep 5 b)) else 0) = 2 := by
      rw [Fintype.sum_bool]
      simp only [Pi.zero_apply, zero_add, coordLevel_zero, true_and, signStep_true, signStep_false,
        show coordLevel 5 (1 : ZMod 5) = 1 by decide,
        show coordLevel 5 (-1 : ZMod 5) = 1 by decide, ↓reduceIte, c5Line750Ind,
        single_mem_one_zero k (by decide : coordLevel 5 (1 : ZMod 5) = 1),
        single_mem_one_zero k (by decide : coordLevel 5 (-1 : ZMod 5) = 1)]
      norm_num
    simp only [hterm]; norm_num
  refine ⟨hmem, heval, ?_⟩
  let e : (Fin 4 → ℂ) ≃ₗ[ℂ] c5Line750KerA0Space :=
    { toFun := fun c ↦ ⟨∑ k : Fin 4, c k • errataSymmPair k,
        c5Line750KerA0Space.sum_mem fun k _ ↦ c5Line750KerA0Space.smul_mem _ (errataSymmPair_mem k)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul]
      invFun := fun f k ↦ f.1 (Pi.single k 1)
      left_inv := fun c ↦ funext fun j ↦ by simp [Finset.sum_apply, (errataSymmPair_single _ j).1]
      right_inv := fun ⟨f, hf_supp, hf_r1, _⟩ ↦ Subtype.ext <| funext fun v ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hv : v ∈ twoLevelSet 5 4 1 0
        · obtain ⟨j, rfl | rfl⟩ := mem_one_zero_iff.mp hv
          · simp_rw [(errataSymmPair_single _ j).1]; simp
          · have hsym : f (Pi.single j (-1)) = f (Pi.single j 1) := by
              have hr := congrFun hf_r1 (Pi.single j 1)
              have hc1 : (Finset.univ.filter fun i ↦
                  coordLevel 5 ((Pi.single j (1 : ZMod 5) : Fin 4 → ZMod 5) i) = 1) = {j} := by
                ext i; by_cases hij : i = j <;>
                  simp [hij, Pi.single_eq_of_ne, coordLevel_zero,
                    show coordLevel 5 (1 : ZMod 5) = 1 by decide]
              have href_s : coordReflect j (Pi.single j (1 : ZMod 5)) = Pi.single j (-1) := by
                ext i; by_cases hij : i = j <;> [subst hij; skip] <;>
                  simp [Pi.single_eq_of_ne, coordReflect_apply_ne, *]
              rwa [C5.levelOneReflectOp_apply, hc1, Finset.sum_singleton, href_s] at hr
            simp_rw [(errataSymmPair_single _ j).2]; simp [hsym]
        · rw [(mem_supportedOn_iff.mp hf_supp) v hv]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hn : ¬(v = Pi.single k 1 ∨ v = Pi.single k (-1)) := by
            rintro (rfl | rfl) <;> exact hv (single_mem_one_zero k (by decide))
          simp [errataSymmPair, hn] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ### 7. Section 6 Lines 725 and 728 Discrepancies on `C_5^4` (`PQ` and `FPQ`) -/

/-- Origin Dirac indicator `δ_0` on `(ZMod 5)^4`. -/
def originDelta (v : Fin 4 → ZMod 5) : ℂ := if v = 0 then 1 else 0

/-- Target Dirac indicator `δ_{(1,1,2,2)}` (`d = 6 > 3`) on `(ZMod 5)^4`. -/
def targetDelta1122 (v : Fin 4 → ZMod 5) : ℂ := if v = ![1, 1, 2, 2] then 1 else 0

private noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← Complex.exp_nat_mul]
  exact Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [zeta5, Complex.exp_re] at hre
  have him0 : (2 * Real.pi * Complex.I / 5).re = 0 := by simp
  have him : (2 * Real.pi * Complex.I / 5).im = 2 * Real.pi / 5 := by simp
  rw [him0, Real.exp_zero, one_mul, him, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 5) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  rw [Real.cos_zero] at hlt
  linarith

private lemma zeta5_sum_range : (∑ r ∈ Finset.range 5, zeta5 ^ r) = 0 := by
  have hgeom := mul_geom_sum zeta5 5
  rw [zeta5_pow_five, sub_self, mul_eq_zero] at hgeom
  exact hgeom.resolve_left (sub_ne_zero.mpr zeta5_ne_one)

private lemma zeta5_pow_mod_five (n : ℕ) : zeta5 ^ n = zeta5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.mod_add_div n 5]
  rw [pow_add, pow_mul, zeta5_pow_five, one_pow, mul_one]

private lemma dftChar_at_1122 (k : Fin 4 → ZMod 5) :
    dftChar 5 4 k ![1, 1, 2, 2] = zeta5 ^ (k 0 + k 1 + 2 * k 2 + 2 * k 3).val := by
  rw [dftChar_def, Fin.sum_univ_four]
  have h1 : (1 : ZMod 5).val = 1 := by decide
  have h2 : (2 : ZMod 5).val = 2 := by decide
  simp only [show ![(1 : ZMod 5), 1, 2, 2] 0 = 1 from rfl,
    show ![(1 : ZMod 5), 1, 2, 2] 1 = 1 from rfl,
    show ![(1 : ZMod 5), 1, 2, 2] 2 = 2 from rfl,
    show ![(1 : ZMod 5), 1, 2, 2] 3 = 2 from rfl, h1, h2, Nat.cast_one, Nat.cast_ofNat, mul_one]
  have he : Complex.exp (2 * Real.pi * Complex.I *
      (((k 0).val : ℂ) + ((k 1).val : ℂ) + ((k 2).val : ℂ) * 2 + ((k 3).val : ℂ) * 2) / 5) =
      zeta5 ^ ((k 0).val + (k 1).val + (k 2).val * 2 + (k 3).val * 2) := by
    rw [zeta5, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [he, zeta5_pow_mod_five]
  congr 1
  simp only [ZMod.val_add, ZMod.val_mul, show (2 : ZMod 5).val = 2 by decide]
  omega

private def cntL : Fin 4 → ZMod 5 → ℕ :=
  fun d r ↦ ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun p ↦
    coordLevel 5 p.1 + coordLevel 5 p.2 = d.val ∧ p.1 + p.2 = r).card

private def cntR : Fin 4 → ZMod 5 → ℕ :=
  fun d r ↦ ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun q ↦
    coordLevel 5 q.1 + coordLevel 5 q.2 = d.val ∧ 2 * q.1 + 2 * q.2 = r).card

private def cntLCert : Fin 4 → ZMod 5 → ℕ
  | 0, r => if r = 0 then 1 else 0
  | 1, r => if r = 1 ∨ r = 4 then 2 else 0
  | 2, r => if r = 0 then 2 else if r = 2 ∨ r = 3 then 3 else 0
  | 3, r => if r = 0 then 0 else 2

private def cntRCert : Fin 4 → ZMod 5 → ℕ
  | 0, r => if r = 0 then 1 else 0
  | 1, r => if r = 2 ∨ r = 3 then 2 else 0
  | 2, r => if r = 0 then 2 else if r = 1 ∨ r = 4 then 3 else 0
  | 3, r => if r = 0 then 0 else 2

private lemma cntL_eq_cert (d : Fin 4) (r : ZMod 5) : cntL d r = cntLCert d r := by
  fin_cases d <;> fin_cases r <;> decide

private lemma cntR_eq_cert (d : Fin 4) (r : ZMod 5) : cntR d r = cntRCert d r := by
  fin_cases d <;> fin_cases r <;> decide

private lemma ball3_dot1122_fiber_card (r : ZMod 5) :
    (∑ d1 : Fin 4, ∑ d2 : Fin 4,
      if d1.val + d2.val ≤ 3 then ∑ r1 : ZMod 5, cntL d1 r1 * cntR d2 (r - r1) else 0) =
    if r = 0 then 29 else 23 := by
  simp_rw [cntL_eq_cert, cntR_eq_cert]
  revert r; decide

private lemma sum_fin4_ite_val (a : ℕ) (f : Fin 4 → ℂ) :
    (∑ d : Fin 4, if a = d.val then f d else 0) =
      if h : a ≤ 3 then f ⟨a, Nat.lt_succ_of_le h⟩ else 0 := by
  by_cases h : a ≤ 3
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨a, Nat.lt_succ_of_le h⟩]
    · simp
    · intro d _ hd; rw [ite_eq_right_iff]; intro heq
      exact (hd (Fin.ext heq.symm)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [ite_eq_right_iff]; intro heq; omega

private lemma ball3_1122_term_eq (p q : ZMod 5 × ZMod 5) :
    (if coordLevel 5 p.1 + coordLevel 5 p.2 + (coordLevel 5 q.1 + coordLevel 5 q.2) ≤ 3 then
      zeta5 ^ (p.1 + p.2 + (2 * q.1 + 2 * q.2)).val else 0) =
    ∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
      if (coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1) ∧
         (coordLevel 5 q.1 + coordLevel 5 q.2 = d2.val ∧ 2 * q.1 + 2 * q.2 = r2) ∧
         d1.val + d2.val ≤ 3
      then zeta5 ^ (r1 + r2).val else 0 := by
  set a := coordLevel 5 p.1 + coordLevel 5 p.2
  set b := coordLevel 5 q.1 + coordLevel 5 q.2
  have hinner (d1 : Fin 4) (r1 : ZMod 5) :
      (∑ d2 : Fin 4, ∑ r2 : ZMod 5,
        if (a = d1.val ∧ p.1 + p.2 = r1) ∧ (b = d2.val ∧ 2 * q.1 + 2 * q.2 = r2) ∧
           d1.val + d2.val ≤ 3 then zeta5 ^ (r1 + r2).val else 0) =
      if a = d1.val ∧ p.1 + p.2 = r1 then
        if hb : b ≤ 3 then
          if d1.val + b ≤ 3 then zeta5 ^ (r1 + (2 * q.1 + 2 * q.2)).val else 0
        else 0
      else 0 := by
    by_cases h1 : a = d1.val ∧ p.1 + p.2 = r1
    · rw [ite_eq_left h1]
      have hs (d2 : Fin 4) : (∑ r2 : ZMod 5,
          if (a = d1.val ∧ p.1 + p.2 = r1) ∧ (b = d2.val ∧ 2 * q.1 + 2 * q.2 = r2) ∧
             d1.val + d2.val ≤ 3 then zeta5 ^ (r1 + r2).val else 0) =
          if b = d2.val then
            (if d1.val + d2.val ≤ 3 then zeta5 ^ (r1 + (2 * q.1 + 2 * q.2)).val else 0)
          else 0 := by
        by_cases h2 : b = d2.val
        · rw [ite_eq_left h2, Finset.sum_eq_single (2 * q.1 + 2 * q.2)]
          · simp [h1, h2]
          · intro r2 _ hr2; rw [ite_eq_right_iff]
            intro ⟨_, ⟨_, hq⟩, _⟩; exact (hr2 hq.symm).elim
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [ite_eq_right h2]; exact Finset.sum_eq_zero fun r2 _ ↦ by
            rw [ite_eq_right_iff]; intro ⟨_, ⟨hb2, _⟩, _⟩; exact (h2 hb2).elim
      simp_rw [hs]; exact sum_fin4_ite_val b _
    · rw [ite_eq_right h1]
      refine Finset.sum_eq_zero fun d2 _ ↦ Finset.sum_eq_zero fun r2 _ ↦ ?_
      rw [ite_eq_right_iff]; intro ⟨h, _⟩; exact (h1 h).elim
  simp_rw [hinner]
  have houter (d1 : Fin 4) : (∑ r1 : ZMod 5,
      if a = d1.val ∧ p.1 + p.2 = r1 then
        if hb : b ≤ 3 then
          if d1.val + b ≤ 3 then zeta5 ^ (r1 + (2 * q.1 + 2 * q.2)).val else 0
        else 0
      else 0) =
      if a = d1.val then
        if hb : b ≤ 3 then
          if d1.val + b ≤ 3 then zeta5 ^ (p.1 + p.2 + (2 * q.1 + 2 * q.2)).val else 0
        else 0
      else 0 := by
    by_cases h1 : a = d1.val
    · rw [ite_eq_left h1, Finset.sum_eq_single (p.1 + p.2)]
      · simp [h1]
      · intro r1 _ hr1; rw [ite_eq_right_iff]; intro ⟨_, hp⟩; exact (hr1 hp.symm).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right h1]; exact Finset.sum_eq_zero fun r1 _ ↦ by
        rw [ite_eq_right_iff]; intro ⟨ha, _⟩; exact (h1 ha).elim
  simp_rw [houter, sum_fin4_ite_val]
  by_cases hab : a + b ≤ 3
  · have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    rw [ite_eq_left hab, dite_eq_left ha, dite_eq_left hb, ite_eq_left hab]
  · rw [ite_eq_right hab]
    by_cases ha : a ≤ 3
    · rw [dite_eq_left ha]; by_cases hb : b ≤ 3
      · rw [dite_eq_left hb, ite_eq_right hab]
      · rw [dite_eq_right hb]
    · rw [dite_eq_right ha]

private lemma graphFourierOp_originDelta (k : Fin 4 → ZMod 5) :
    SSL.graphFourierOp 5 4 originDelta k = 1 := by
  rw [SSL.graphFourierOp_apply, Finset.sum_eq_single 0]
  · simp [originDelta, dftChar_def]
  · intro v _ hv; simp [originDelta, hv]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

private lemma spatialCutoffOp_originDelta : SSL.spatialCutoffOp originDelta = originDelta := by
  ext v; rw [SSL.spatialCutoffOp_apply]; by_cases hv : v = 0
  · subst hv; simp [originDelta, pathDist_zero]
  · simp [originDelta, hv]

/-- Exact evaluation `(P Q δ_0)(1, 1, 2, 2) = 6 / 625` on `C_5^4`. -/
theorem c5_sslOp_originDelta_at_1122 :
    SSL.sslOp originDelta ![1, 1, 2, 2] = 6 / 625 := by
  rw [SSL.sslOp_def, LinearMap.comp_apply, spatialCutoffOp_originDelta, SSL.spectralCutoffOp_def,
    LinearMap.comp_apply, LinearMap.comp_apply, SSL.invGraphFourierOp_apply]
  simp only [SSL.spatialCutoffOp_apply, graphFourierOp_originDelta, ite_mul, zero_mul, one_mul,
    dftChar_at_1122]
  let e4 : ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5)) ≃ (Fin 4 → ZMod 5) :=
    { toFun := fun pq ↦ ![pq.1.1, pq.1.2, pq.2.1, pq.2.2]
      invFun := fun k ↦ ((k 0, k 1), (k 2, k 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun k ↦ by ext i; fin_cases i <;> rfl }
  have hsum : (∑ k : Fin 4 → ZMod 5,
      if pathDist 5 4 k ≤ 3 then zeta5 ^ (k 0 + k 1 + 2 * k 2 + 2 * k 3).val else 0) = 6 := by
    rw [← Fintype.sum_equiv e4
      (fun pq : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) ↦
        if coordLevel 5 pq.1.1 + coordLevel 5 pq.1.2 +
            (coordLevel 5 pq.2.1 + coordLevel 5 pq.2.2) ≤ 3 then
          zeta5 ^ (pq.1.1 + pq.1.2 + (2 * pq.2.1 + 2 * pq.2.2)).val else 0)
      (fun k : Fin 4 → ZMod 5 ↦
        if pathDist 5 4 k ≤ 3 then zeta5 ^ (k 0 + k 1 + 2 * k 2 + 2 * k 3).val else 0)
      (fun pq ↦ by simp [e4, pathDist_def, Fin.sum_univ_four, add_assoc])]
    rw [Fintype.sum_prod_type]
    simp_rw [ball3_1122_term_eq]
    have hswapL (p : ZMod 5 × ZMod 5) :
        (∑ q : ZMod 5 × ZMod 5, ∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
          if (coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1) ∧
             (coordLevel 5 q.1 + coordLevel 5 q.2 = d2.val ∧ 2 * q.1 + 2 * q.2 = r2) ∧
             d1.val + d2.val ≤ 3 then zeta5 ^ (r1 + r2).val else 0) =
        ∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
          if coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1 then
            if d1.val + d2.val ≤ 3 then (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0
          else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d1 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r2 _ ↦ ?_
      by_cases hp : coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1
      · rw [ite_eq_left hp]
        by_cases hd : d1.val + d2.val ≤ 3
        · rw [ite_eq_left hd]
          have hcond (q : ZMod 5 × ZMod 5) :
              (if (coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1) ∧
                  (coordLevel 5 q.1 + coordLevel 5 q.2 = d2.val ∧ 2 * q.1 + 2 * q.2 = r2) ∧
                  d1.val + d2.val ≤ 3 then zeta5 ^ (r1 + r2).val else 0) =
              if coordLevel 5 q.1 + coordLevel 5 q.2 = d2.val ∧ 2 * q.1 + 2 * q.2 = r2 then
                zeta5 ^ (r1 + r2).val else 0 := by
            simp only [hp, hd, true_and, and_true]
          simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
        · rw [ite_eq_right hd]
          exact Finset.sum_eq_zero fun q _ ↦ by
            rw [ite_eq_right_iff]; intro h; exact (hd h.2.2).elim
      · rw [ite_eq_right hp]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [ite_eq_right_iff]; intro h; exact (hp h.1).elim
    simp_rw [hswapL]
    rw [Finset.sum_comm]
    have hfactor :
        (∑ d1 : Fin 4, ∑ p : ZMod 5 × ZMod 5, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
          if coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1 then
            if d1.val + d2.val ≤ 3 then (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0
          else 0) =
        ∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
          if d1.val + d2.val ≤ 3 then
            (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0 := by
      refine Finset.sum_congr rfl fun d1 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r2 _ ↦ ?_
      by_cases hd : d1.val + d2.val ≤ 3
      · have hcond (p : ZMod 5 × ZMod 5) :
            (if coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1 then
              if d1.val + d2.val ≤ 3 then (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0
            else 0) =
            if coordLevel 5 p.1 + coordLevel 5 p.2 = d1.val ∧ p.1 + p.2 = r1 then
              (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0 := by
          simp [hd]
        simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [ite_eq_left hd]
        rfl
      · simp only [hd, ↓reduceIte, ite_self, Finset.sum_const_zero]
    rw [hfactor]
    have hreindex :
        (∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
          if d1.val + d2.val ≤ 3 then
            (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0) =
        ∑ r : ZMod 5,
          ((∑ d1 : Fin 4, ∑ d2 : Fin 4,
            if d1.val + d2.val ≤ 3 then ∑ r1 : ZMod 5, cntL d1 r1 * cntR d2 (r - r1) else 0 : ℕ) :
              ℂ) * zeta5 ^ r.val := by
      have hswap_r (d1 : Fin 4) (d2 : Fin 4) :
          (∑ r1 : ZMod 5, ∑ r2 : ZMod 5,
            if d1.val + d2.val ≤ 3 then
              (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0) =
          ∑ r : ZMod 5, if d1.val + d2.val ≤ 3 then
            (∑ r1 : ZMod 5, (cntL d1 r1 : ℂ) * (cntR d2 (r - r1) : ℂ)) * zeta5 ^ r.val else 0 := by
        by_cases hd : d1.val + d2.val ≤ 3
        · simp_rw [ite_eq_left hd]
          have hbij (r1 : ZMod 5) :
              (∑ r2 : ZMod 5, (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val) =
              ∑ r : ZMod 5, (cntL d1 r1 : ℂ) * (cntR d2 (r - r1) : ℂ) * zeta5 ^ r.val :=
            Fintype.sum_equiv (Equiv.addLeft r1) _ _ fun r2 ↦ by simp
          simp_rw [hbij]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
        · simp [hd]
      have hreorder :
          (∑ d1 : Fin 4, ∑ r1 : ZMod 5, ∑ d2 : Fin 4, ∑ r2 : ZMod 5,
            if d1.val + d2.val ≤ 3 then
              (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0) =
          ∑ d1 : Fin 4, ∑ d2 : Fin 4, ∑ r1 : ZMod 5, ∑ r2 : ZMod 5,
            if d1.val + d2.val ≤ 3 then
              (cntL d1 r1 : ℂ) * (cntR d2 r2 : ℂ) * zeta5 ^ (r1 + r2).val else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hswap_d2 (d1 : Fin 4) :
          (∑ d2 : Fin 4, ∑ r : ZMod 5, if d1.val + d2.val ≤ 3 then
            (∑ r1 : ZMod 5, (cntL d1 r1 : ℂ) * (cntR d2 (r - r1) : ℂ)) * zeta5 ^ r.val
              else 0) =
          ∑ r : ZMod 5, ∑ d2 : Fin 4, if d1.val + d2.val ≤ 3 then
            (∑ r1 : ZMod 5, (cntL d1 r1 : ℂ) * (cntR d2 (r - r1) : ℂ)) * zeta5 ^ r.val
              else 0 :=
        Finset.sum_comm
      rw [hreorder]; simp_rw [hswap_r, hswap_d2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_mul,
        Finset.sum_mul, ite_mul, zero_mul]
    rw [hreindex]
    simp_rw [ball3_dot1122_fiber_card]
    have hsplit : (∑ r : ZMod 5,
        (((if r = 0 then 29 else 23 : ℕ) : ℂ)) * zeta5 ^ r.val) =
        23 * (∑ r : ZMod 5, zeta5 ^ r.val) + 6 := by
      have hterm (r : ZMod 5) :
          (((if r = 0 then 29 else 23 : ℕ) : ℂ)) * zeta5 ^ r.val =
          23 * zeta5 ^ r.val + (if r = 0 then 6 else 0) := by
        by_cases hr : r = 0
        · subst hr; simp; ring
        · simp [hr]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.mul_sum]
    have hzsum : (∑ r : ZMod 5, zeta5 ^ r.val) = 0 := by
      rw [Finset.sum_nbij ZMod.val (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
        (fun _ _ _ _ h ↦ ZMod.val_injective 5 h)
        (fun n hn ↦ ⟨(n : ZMod 5), Finset.mem_coe.mpr (Finset.mem_univ _), by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]⟩)
        (fun _ _ ↦ rfl)]
      exact zeta5_sum_range
    rw [hsplit, hzsum]; norm_num
  rw [hsum]; norm_num

/-- Line 725 counterexample on `C_5^4`: `sslOp` (`P Q`) is not self-adjoint, as
`⟨P Q δ_0, δ_{(1,1,2,2)}⟩ = 6 / 625 ≠ 0 = ⟨δ_0, P Q δ_{(1,1,2,2)}⟩`. -/
theorem c5_sslOp_not_selfAdjoint :
    (∑ v : Fin 4 → ZMod 5, star (SSL.sslOp originDelta v) * targetDelta1122 v) = 6 / 625 ∧
    (∑ v : Fin 4 → ZMod 5, star (originDelta v) * SSL.sslOp targetDelta1122 v) = 0 ∧
    (∑ v : Fin 4 → ZMod 5, star (SSL.sslOp originDelta v) * targetDelta1122 v) ≠
      ∑ v : Fin 4 → ZMod 5, star (originDelta v) * SSL.sslOp targetDelta1122 v := by
  have hlhs : (∑ v : Fin 4 → ZMod 5, star (SSL.sslOp originDelta v) * targetDelta1122 v) =
      6 / 625 := by
    rw [Finset.sum_eq_single ![1, 1, 2, 2]]
    · rw [c5_sslOp_originDelta_at_1122]; simp [targetDelta1122]
    · intro v _ hv; simp [targetDelta1122, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hQtarget : SSL.spatialCutoffOp targetDelta1122 = 0 := by
    ext v; rw [SSL.spatialCutoffOp_apply, Pi.zero_apply]; by_cases hv : v = ![1, 1, 2, 2]
    · subst hv; rw [ite_eq_right (by decide)]
    · simp [targetDelta1122, hv]
  have hrhs : (∑ v : Fin 4 → ZMod 5, star (originDelta v) * SSL.sslOp targetDelta1122 v) = 0 := by
    simp [SSL.sslOp_def, hQtarget]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

private lemma graphFourierOp_sslOp_apply (f : (Fin 4 → ZMod 5) → ℂ) (k : Fin 4 → ZMod 5) :
    (SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp) f k =
      if pathDist 5 4 k ≤ 3 then SSL.graphFourierOp 5 4 (SSL.spatialCutoffOp f) k else 0 := by
  rw [LinearMap.comp_apply, SSL.sslOp_def, LinearMap.comp_apply, SSL.spectralCutoffOp_def,
    LinearMap.comp_apply, LinearMap.comp_apply, SSL.graphFourierOp_invGraphFourierOp 5 4,
    SSL.spatialCutoffOp_apply]

/-- Line 728 counterexample on `C_5^4`: `F P Q` does not commute with `A` on `δ_0` at
`(2, 2, 0, 0)`, since `(F P Q (A δ_0))(2, 2, 0, 0) = 0` while `(A (F P Q δ_0))(2, 2, 0, 0) = 2`. -/
theorem c5_fpq_not_comm_adjOp :
    (SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp ∘ₗ adjOp 5 4) originDelta ![2, 2, 0, 0] = 0 ∧
    (adjOp 5 4 ∘ₗ SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp) originDelta ![2, 2, 0, 0] = 2 ∧
    SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp ∘ₗ adjOp 5 4 ≠
      adjOp 5 4 ∘ₗ SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp := by
  have hlhs :
      (SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp ∘ₗ adjOp 5 4) originDelta ![2, 2, 0, 0] = 0 := by
    rw [← LinearMap.comp_assoc, LinearMap.comp_apply, graphFourierOp_sslOp_apply,
      ite_eq_right (by decide)]
  have hfpq0 : (SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp) originDelta =
      fun k ↦ if pathDist 5 4 k ≤ 3 then (1 : ℂ) else 0 := by
    ext k; rw [graphFourierOp_sslOp_apply, spatialCutoffOp_originDelta, graphFourierOp_originDelta]
  have hrhs :
      (adjOp 5 4 ∘ₗ SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp) originDelta ![2, 2, 0, 0] = 2 := by
    rw [LinearMap.comp_apply, hfpq0, adjOp_apply_coords (by omega : 3 ≤ 5), Fin.sum_univ_four]
    have h0 : (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] + Pi.single 0 1) ≤ 3 then (1 : ℂ)
          else 0) +
        (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] - Pi.single 0 1) ≤ 3 then (1 : ℂ)
          else 0) = 1 := by
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]; ring
    have h1 : (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] + Pi.single 1 1) ≤ 3 then (1 : ℂ)
          else 0) +
        (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] - Pi.single 1 1) ≤ 3 then (1 : ℂ)
          else 0) = 1 := by
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]; ring
    have h2 : (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] + Pi.single 2 1) ≤ 3 then (1 : ℂ)
          else 0) +
        (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] - Pi.single 2 1) ≤ 3 then (1 : ℂ)
          else 0) = 0 := by
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]; ring
    have h3 : (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] + Pi.single 3 1) ≤ 3 then (1 : ℂ)
          else 0) +
        (if pathDist 5 4 (![(2 : ZMod 5), 2, 0, 0] - Pi.single 3 1) ≤ 3 then (1 : ℂ)
          else 0) = 0 := by
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]; ring
    rw [h0, h1, h2, h3]; norm_num
  refine ⟨hlhs, hrhs, fun h ↦ ?_⟩
  have hev := LinearMap.congr_fun h originDelta
  have hval := congrFun hev ![2, 2, 0, 0]
  rw [hlhs, hrhs] at hval
  exact absurd hval (by norm_num)

private lemma aeval_linearMap_comm_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (p : Polynomial ℂ) :
    Polynomial.aeval T p ∘ₗ T = T ∘ₗ Polynomial.aeval T p := by
  change Polynomial.aeval T p * T = T * Polynomial.aeval T p
  exact p.induction_on'
    (fun q r hq hr ↦ by simp only [map_add, add_mul, mul_add, hq, hr])
    (fun n a ↦ by
      rw [Polynomial.aeval_monomial, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
        Algebra.commutes, mul_assoc])

/-- Line 728 counterexample on `C_5^4`: `F P Q` is not a polynomial in `adjOp 5 4`. -/
theorem c5_fpq_not_poly_in_adjOp (p : Polynomial ℂ) :
    SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp ≠ Polynomial.aeval (adjOp 5 4) p := by
  intro h
  have hcomm :
      SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp ∘ₗ adjOp 5 4 =
        adjOp 5 4 ∘ₗ (SSL.graphFourierOp 5 4 ∘ₗ SSL.sslOp) := by
    rw [← LinearMap.comp_assoc, h]
    exact aeval_linearMap_comm_self (adjOp 5 4) p
  exact c5_fpq_not_comm_adjOp.2.2 hcomm

end Papers.arxiv_2012_11752.Errata

