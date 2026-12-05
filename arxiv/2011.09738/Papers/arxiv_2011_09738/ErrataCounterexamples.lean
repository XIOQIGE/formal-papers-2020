module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.NemitskiiFixedPoint
public import Papers.arxiv_2011_09738.Counterexamples

/-!
# Additional Errata Counterexamples for arXiv:2011.09738v1

Counterexamples on genuine carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) complementing `Papers/arxiv_2011_09738/Counterexamples.lean`:

1. **Softening convex potential remainder sign (`counterexample_softening_remainder_sign`)**:
   `softeningConvexPotential` satisfies Condition **A** (`K_low = 3 / 4`, `K_high = 5 / 4`), yet
   `W(1) < 0`, `V'(1) > 0`, and `W'(1) < 0` (`main.tex:101`).
2. **Sharpness failure of `eq:boundL` (`counterexample_boundL_sharp`)**:
   At `Ω = 2`, `κ = 0`, the `m = 1` mode gives `‖M⁻¹ q‖_{X^2}^2 = 21 / 9 > 1 / 9`
   (`main.tex:254-255`).
3. **Non-compactness of `Y^0` (`counterexample_Y0_noncompact`, `_forall`)**:
   Translates `(2 * M) • shiftModeX0 hΩ N` lie in `Y^0(M)` yet have pairwise squared distance
   `4 * M ^ 2` (`main.tex:330-338`).
4. **Failure of `nemitskiiRaw` to preserve zero mean (`counterexample_nemitskiiRaw_not_zeroMean`)**:
   The `(2, -1)` step on `(0, 1 / 3), [1 / 3, 1)` at `Ω = 2 * π` maps outside `zeroMeanSubmodule`
   (`main.tex:262-272`).
5. **Non-differentiability of `N` and `-W''(u)h ∉ X^0` (`eq:Frechet`, `main.tex:267-286`)**:
   Thin pulses `pulseX0` refute Fréchet differentiability at `0` for `nemitskiiOp` and
   `nemitskiiRaw` (`counterexample_nemitskiiOp_not_fderivAt_zero`,
   `counterexample_nemitskiiRaw_not_fderivAt_zero`), and `-W''(u)h` on the `(2, -1)` step has mean
   `-1 / 5 ≠ 0` (`counterexample_frechet_deriv_not_zeroMean`).
6. **Pointwise failure of `eq:FcN` and `S(X^0) ⊂ Y^0` (`main.tex:312-317`, `329-338`)**:
   At `Ω = 2`, `κ = 0`, `m = 1`, `L = 3000`, `altStepState 3000` refutes pointwise `eq:FcN`
   (`counterexample_FcN_pointwise_fail`) and `S(X^0) ⊂ Y^0`
   (`counterexample_fixedPointOp_not_subset_Y0`).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Complex Filter Topology ENNReal MeasureTheory
open scoped NNReal ComplexConjugate InnerProductSpace

noncomputable section

public section

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Softening Convex Potential Counterexample (`main.tex:101`) -/

/-- Strictly nonlinear smooth convex potential
`V(x) = (3 / 8) * x ^ 2 + (1 / 4) * x * arctan x - (1 / 8) * log (1 + x ^ 2)`
satisfying Condition **A** with `K_low = 3 / 4` and `K_high = 5 / 4`, yet violating
`W(x) ≥ 0` and `sign(V'(x)) = sign(W'(x))` at `x = 1`. -/
def softeningConvexPotential (x : ℝ) : ℝ :=
  (3 / 8 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x * Real.arctan x - (1 / 8 : ℝ) * Real.log (1 + x ^ 2)

lemma softeningConvexPotential_def :
    softeningConvexPotential = fun x : ℝ =>
      (3 / 8 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x * Real.arctan x -
        (1 / 8 : ℝ) * Real.log (1 + x ^ 2) := by unfold softeningConvexPotential; rfl

@[simp]
lemma softeningConvexPotential_apply (x : ℝ) :
    softeningConvexPotential x =
      (3 / 8 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x * Real.arctan x -
        (1 / 8 : ℝ) * Real.log (1 + x ^ 2) := by unfold softeningConvexPotential; rfl

lemma deriv_softeningConvexPotential (x : ℝ) :
    deriv softeningConvexPotential x = (3 / 4 : ℝ) * x + (1 / 4 : ℝ) * Real.arctan x := by
  have h1 : HasDerivAt (fun y : ℝ => (3 / 8 : ℝ) * y ^ 2) ((3 / 4 : ℝ) * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (3 / 8 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun y : ℝ => (1 / 4 : ℝ) * y * Real.arctan y)
      ((1 / 4 : ℝ) * Real.arctan x + (1 / 4 : ℝ) * x * (1 / (1 + x ^ 2))) x := by
    have hmul : HasDerivAt (fun y : ℝ => ((1 / 4 : ℝ) * y) * Real.arctan y)
        (((1 / 4 : ℝ) * 1) * Real.arctan x + ((1 / 4 : ℝ) * x) * (1 / (1 + x ^ 2))) x :=
      ((hasDerivAt_id x).const_mul (1 / 4 : ℝ)).mul (Real.hasDerivAt_arctan x)
    convert hmul using 1; ring
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have h3 : HasDerivAt (fun y : ℝ => (1 / 8 : ℝ) * Real.log (1 + y ^ 2))
      ((1 / 8 : ℝ) * ((2 * x) / (1 + x ^ 2))) x := by
    have inner : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    simpa [div_eq_mul_inv] using (inner.log h1x).const_mul (1 / 8 : ℝ)
  have htot : HasDerivAt softeningConvexPotential
      ((3 / 4 : ℝ) * x + (1 / 4 : ℝ) * Real.arctan x) x := by
    rw [softeningConvexPotential_def]; convert (h1.add h2).sub h3 using 1; field_simp; ring
  exact htot.deriv

lemma second_deriv_softeningConvexPotential (x : ℝ) :
    deriv (deriv softeningConvexPotential) x =
      (3 / 4 : ℝ) + (1 / 4 : ℝ) * (1 / (1 + x ^ 2)) := by
  rw [funext deriv_softeningConvexPotential]
  have ha : HasDerivAt (fun y : ℝ => (3 / 4 : ℝ) * y) (3 / 4 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (3 / 4 : ℝ)
  have hb : HasDerivAt (fun y : ℝ => (1 / 4 : ℝ) * Real.arctan y)
      ((1 / 4 : ℝ) * (1 / (1 + x ^ 2))) x := (Real.hasDerivAt_arctan x).const_mul (1 / 4 : ℝ)
  exact (ha.add hb).deriv

private lemma mul_arctan_nonneg (x : ℝ) : 0 ≤ x * Real.arctan x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (Real.arctan_nonneg.mpr hx)
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    simpa [Real.arctan_neg] using mul_nonneg hnx (Real.arctan_nonneg.mpr hnx)

lemma softeningConvexPotential_conditionAWith :
    PotentialConditionAWith softeningConvexPotential (3 / 4) (5 / 4) := by
  rw [potentialConditionAWith_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [Real.arctan_neg]
  · intro x
    have hlog : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
      have hpos : 0 < 1 + x ^ 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hmul := mul_arctan_nonneg x; rw [softeningConvexPotential_apply]; nlinarith [sq_nonneg x]
  · rw [softeningConvexPotential_def]
    refine (((contDiff_const.mul (contDiff_id.pow 2)).add
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_arctan))).sub (contDiff_const.mul ?_)
    exact (contDiff_const.add (contDiff_id.pow 2)).log (fun x => by positivity)
  · intro x; rw [second_deriv_softeningConvexPotential]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have h0 : 0 ≤ 1 / (1 + x ^ 2) := div_nonneg zero_le_one h1x.le
    have h1 : 1 / (1 + x ^ 2) ≤ 1 := (div_le_one h1x).mpr (by linarith [sq_nonneg x])
    exact ⟨by linarith, by linarith⟩
  · simp
  · simp [deriv_softeningConvexPotential]
  · simp [second_deriv_softeningConvexPotential]; norm_num

lemma softeningConvexPotential_conditionA : PotentialConditionA softeningConvexPotential :=
  softeningConvexPotential_conditionAWith.toConditionA

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  have hdiff : Differentiable ℝ (fun y : ℝ => y - Real.arctan y) :=
    differentiable_id.sub Real.differentiable_arctan
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y - Real.arctan y)
    (fun y : ℝ => 1 - 1 / (1 + y ^ 2)) hx hdiff.continuous.continuousOn
    (fun y _ => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y))
  simp only [sub_zero, Real.arctan_zero] at hc
  have hc_pos : 0 < c := hc_mem.1; have h1c : 0 < 1 + c ^ 2 := by positivity
  have hderiv_pos : 0 < 1 - 1 / (1 + c ^ 2) := by rw [sub_pos, div_lt_one h1c]; nlinarith
  rw [hc] at hderiv_pos; have hmul := mul_pos hderiv_pos hx
  rw [div_mul_cancel₀ _ hx.ne'] at hmul; linarith

/-- **Erratum Counterexample 1 (`main.tex:101`)**: `softeningConvexPotential` satisfies
Condition **A** with `K_low = 3 / 4` and `K_high = 5 / 4`, yet at `x = 1` the remainder
potential satisfies `W(1) < 0` while `V'(1) > 0` and `W'(1) < 0`. -/
theorem counterexample_softening_remainder_sign :
    PotentialConditionAWith softeningConvexPotential (3 / 4) (5 / 4) ∧
      remainderPotential softeningConvexPotential 1 < 0 ∧
      0 < deriv softeningConvexPotential 1 ∧
      deriv (remainderPotential softeningConvexPotential) 1 < 0 := by
  have hA := softeningConvexPotential_conditionAWith
  have hderiv_rem : ∀ c : ℝ, 0 < c → deriv (remainderPotential softeningConvexPotential) c < 0 :=
    fun c hc => by
      rw [hA.deriv_remainder_eq, deriv_softeningConvexPotential]
      linarith [arctan_lt_self_of_pos hc]
  have hrem_diff : Differentiable ℝ (remainderPotential softeningConvexPotential) :=
    hA.remainder_contDiff.differentiable (by norm_num)
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope
    (remainderPotential softeningConvexPotential)
    (deriv (remainderPotential softeningConvexPotential))
    zero_lt_one hrem_diff.continuous.continuousOn (fun y _ => hrem_diff.differentiableAt.hasDerivAt)
  rw [hA.remainder_zero_val, sub_zero, sub_zero, div_one] at hc
  have hW1 : remainderPotential softeningConvexPotential 1 < 0 := by
    rw [← hc]; exact hderiv_rem c hc_mem.1
  have hV'1 : 0 < deriv softeningConvexPotential 1 := by
    rw [deriv_softeningConvexPotential, Real.arctan_one]; linarith [Real.pi_pos]
  exact ⟨hA, hW1, hV'1, hderiv_rem 1 zero_lt_one⟩

/-! ### 2. Sharpness Counterexample for `eq:boundL` (`main.tex:254-255`) -/

/-- **Erratum Counterexample 2 (`eq:boundL`, `main.tex:254-255`)**: At `Ω = 2` and `κ = 0`,
the `m = 1` cosine mode `q` satisfies `normX0Sq 2 q = 1` and
`normX2Sq 2 (linearWaveOpInv 2 0 q) = 21 / 9 = (1 + 2^2 + 2^4) / (2^2 - 1)^2`, strictly
exceeding the claimed bound `(1 / (2^2 - (1 + 4 * 0)))^2 * normX0Sq 2 q = 1 / 9`. -/
theorem counterexample_boundL_sharp :
    ∃ q : ZeroMeanPeriodicL2 2,
      normX0Sq 2 q = 1 ∧
      normX2Sq 2 (linearWaveOpInv 2 0 q) = 21 / 9 ∧
      (1 / ((2 : ℝ) ^ 2 - (1 + 4 * 0))) ^ 2 * normX0Sq 2 q = 1 / 9 ∧
      (1 / ((2 : ℝ) ^ 2 - (1 + 4 * 0))) ^ 2 * normX0Sq 2 q <
        normX2Sq 2 (linearWaveOpInv 2 0 q) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hκ : (0 : ℝ) ≤ 0 := le_rfl
  have hcond : (1 : ℝ) + 4 * 0 < 2 ^ 2 := by norm_num
  let a : L2Seq := lp.single 2 (0 : ℤ) (1 : ℝ)
  let m0 : FourierModeSeq := lp.single 2 (Sum.inl (1 : ℕ+)) a
  let q : ZeroMeanPeriodicL2 2 := (fourierEquivX0 h2).symm m0
  have hnorm_q : normX0Sq 2 q = 1 := by
    rw [normX0Sq_eq_norm_sq, (fourierEquivX0 h2).symm.norm_map]; dsimp [m0, a]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
  have hnorm_inv : normX2Sq 2 (linearWaveOpInv 2 0 q) = 21 / 9 := by
    let u := linearWaveOpInv 2 0 q
    have hinv : linearWaveOp 2 0 u = q := linearWaveOp_inv_left h2 hκ hcond q
    have hfa_q : ∀ i : ℕ+ ⊕ ℕ+, fourierAnalysis 2 q i = m0 i := fun i => by
      rw [← fourierEquivX0_apply h2]
      exact congrArg (fun x : FourierModeSeq => x i) ((fourierEquivX0 h2).apply_symm_apply m0)
    have hmode : ∀ (m : ℤ) (v : L2Seq), spatialModeOp 2 0 m v = (1 - 4 * (m : ℝ) ^ 2) • v :=
      fun m v => by ext n; rw [spatialModeOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hfa_u : ∀ i : ℕ+ ⊕ ℕ+,
        fourierAnalysis 2 u.val i = if i = Sum.inl (1 : ℕ+) then (-1 / 3 : ℝ) • a else 0 := by
      intro i; have hwave := fourierAnalysis_linearWaveOp (κ := 0) h2 u i
      rw [hinv, hfa_q] at hwave; dsimp only [m0] at hwave; rw [hmode, lp.single_apply] at hwave
      have hnz_m : ∀ m : ℕ+, (1 : ℝ) - 4 * ((m : ℤ) : ℝ) ^ 2 ≠ 0 := fun m => by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
        push_cast; nlinarith
      cases i with
      | inl m =>
        by_cases hm : m = 1
        · subst hm
          simp only [↓reduceIte, Pi.single_eq_same, PNat.val_ofNat, Nat.cast_one] at hwave ⊢
          have hsc : (-3 : ℝ) • fourierAnalysis 2 u.val (Sum.inl 1) = a := by
            simpa [show (1 - 4 : ℝ) = -3 by norm_num] using hwave.symm
          simpa [smul_smul] using congrArg (fun x : L2Seq => (-1 / 3 : ℝ) • x) hsc
        · have hne : (Sum.inl m : ℕ+ ⊕ ℕ+) ≠ Sum.inl 1 := fun h => hm (Sum.inl.inj h)
          rw [Pi.single_eq_of_ne hne] at hwave; simp only [hne, ↓reduceIte]
          exact (smul_eq_zero.mp hwave.symm).resolve_left (hnz_m m)
      | inr m =>
        have hne : (Sum.inr m : ℕ+ ⊕ ℕ+) ≠ Sum.inl 1 := by simp
        rw [Pi.single_eq_of_ne hne] at hwave; simp only [hne, ↓reduceIte]
        exact (smul_eq_zero.mp hwave.symm).resolve_left (hnz_m m)
    change normX2Sq 2 u = 21 / 9; rw [fourier_normX2Sq h2 u]
    have hsingle : ∀ m : ℕ+, m ≠ 1 → (1 + ((m : ℝ) * 2) ^ 2 + ((m : ℝ) * 2) ^ 4) *
        (‖fourierAnalysis 2 u.val (Sum.inl m)‖ ^ 2 +
         ‖fourierAnalysis 2 u.val (Sum.inr m)‖ ^ 2) = 0 := fun m hm => by
      have hne : (Sum.inl m : ℕ+ ⊕ ℕ+) ≠ Sum.inl 1 := fun h => hm (Sum.inl.inj h)
      rw [hfa_u (Sum.inl m), hfa_u (Sum.inr m)]; simp [hne]
    rw [tsum_eq_single (1 : ℕ+) hsingle, hfa_u (Sum.inl 1), hfa_u (Sum.inr 1)]
    simp only [↓reduceIte, reduceCtorEq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, PNat.val_ofNat, Nat.cast_one, one_mul]
    rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
  refine ⟨q, hnorm_q, hnorm_inv, by rw [hnorm_q]; norm_num, by rw [hnorm_q, hnorm_inv]; norm_num⟩

/-! ### 3. Non-Compactness of `Y^0` in `X^0` (`main.tex:330-338`) -/

/-- Single-site `m = 1` sine translate in `X^0` with amplitude `1 / √2` at lattice site `N : ℤ`,
whose joint Fourier mode at `m = 1` has modulus `1 / 2` a.e. (`eq:range`, `main.tex:332`). -/
def shiftModeX0 {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) : ZeroMeanPeriodicL2 Ω :=
  (fourierEquivX0 hΩ).symm
    (lp.single 2 (Sum.inr (1 : ℕ+)) (lp.single 2 N (1 / Real.sqrt 2 : ℝ)) : FourierModeSeq)

lemma shiftModeX0_def {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    shiftModeX0 hΩ N = (fourierEquivX0 hΩ).symm
      (lp.single 2 (Sum.inr (1 : ℕ+)) (lp.single 2 N (1 / Real.sqrt 2 : ℝ)) :
        FourierModeSeq) := by unfold shiftModeX0; rfl

lemma normX0Sq_shiftModeX0 {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    normX0Sq Ω (shiftModeX0 hΩ N) = 1 / 2 := by
  rw [normX0Sq_eq_norm_sq, shiftModeX0_def, (fourierEquivX0 hΩ).symm.norm_map,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    Real.norm_of_nonneg (by positivity), one_div_pow, Real.sq_sqrt (by norm_num)]

lemma norm_shiftModeX0_sub_sq {Ω : ℝ} (hΩ : 0 < Ω) {N N' : ℤ} (hNN' : N ≠ N') :
    ‖shiftModeX0 hΩ N - shiftModeX0 hΩ N'‖ ^ 2 = 1 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [shiftModeX0_def, shiftModeX0_def, ← map_sub, (fourierEquivX0 hΩ).symm.norm_map,
    ← lp.single_sub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have htsum : ‖(lp.single 2 N (1 / Real.sqrt 2 : ℝ) : L2Seq) -
      (lp.single 2 N' (1 / Real.sqrt 2 : ℝ) : L2Seq)‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum hp2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
      Real.norm_eq_abs, sq_abs]
    rw [tsum_eq_sum (s := ({N, N'} : Finset ℤ))]
    · rw [Finset.sum_pair hNN', Pi.single_eq_same, Pi.single_eq_of_ne hNN',
        Pi.single_eq_of_ne hNN'.symm, Pi.single_eq_same, sub_zero, zero_sub, neg_sq,
        one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [Pi.single_eq_of_ne hn.1, Pi.single_eq_of_ne hn.2]; simp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using htsum

lemma jointFourierCoeff_shiftModeX0_ae {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) (m : ℕ+) :
    ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ≤ (1 / 2 : ℝ) / (m : ℝ) ^ 2 := by
  let a : L2Seq := lp.single 2 N (1 / Real.sqrt 2 : ℝ)
  let x : FourierModeSeq := lp.single 2 (Sum.inr (1 : ℕ+)) a
  have hfa : ∀ i : ℕ+ ⊕ ℕ+, fourierAnalysis Ω (shiftModeX0 hΩ N) i = x i := fun i => by
    rw [← fourierEquivX0_apply hΩ, shiftModeX0_def]
    exact congrArg (fun z : FourierModeSeq => z i) ((fourierEquivX0 hΩ).apply_symm_apply x)
  have hsp0 : spatialFourierLp (0 : L2Seq) = 0 := by rw [spatialFourierLp_def, map_zero, map_zero]
  by_cases hm : m = 1
  · subst hm
    have h0 : fourierAnalysis Ω (shiftModeX0 hΩ N) (Sum.inl 1) = 0 := by
      rw [hfa, lp.single_apply, Pi.single_eq_of_ne (by simp)]
    have h1 : fourierAnalysis Ω (shiftModeX0 hΩ N) (Sum.inr 1) = a := by
      rw [hfa, lp.single_apply, Pi.single_eq_same]
    have htc : toComplexL2 a = ((1 / Real.sqrt 2 : ℝ) : ℂ) • lp.single 2 N (1 : ℂ) := by
      ext n; rw [toComplexL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      dsimp [a]; by_cases hn : n = N <;> simp [hn]
    have hsp1 : spatialFourierLp a =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • fourierLp (T := 2 * Real.pi) 2 N := by
      rw [spatialFourierLp_def, htc, map_smul, HilbertBasis.repr_symm_single, coe_fourierBasis]
    have hjf : jointFourierCoeff Ω (shiftModeX0 hΩ N) 1 = (1 / Real.sqrt 2 : ℝ) •
        (-(Complex.I • (((1 / Real.sqrt 2 : ℝ) : ℂ) • fourierLp (T := 2 * Real.pi) 2 N))) := by
      rw [jointFourierCoeff_def, h0, h1, hsp0, hsp1, zero_sub]
    rw [hjf]
    filter_upwards
      [Lp.coeFn_smul (1 / Real.sqrt 2 : ℝ)
        (-(Complex.I • (((1 / Real.sqrt 2 : ℝ) : ℂ) • fourierLp (T := 2 * Real.pi) 2 N))),
       Lp.coeFn_neg (Complex.I • (((1 / Real.sqrt 2 : ℝ) : ℂ) •
         fourierLp (T := 2 * Real.pi) 2 N)),
       Lp.coeFn_smul Complex.I (((1 / Real.sqrt 2 : ℝ) : ℂ) •
         fourierLp (T := 2 * Real.pi) 2 N),
       Lp.coeFn_smul ((1 / Real.sqrt 2 : ℝ) : ℂ) (fourierLp (T := 2 * Real.pi) 2 N),
       coeFn_fourierLp (T := 2 * Real.pi) 2 N] with k hk1 hk2 hk3 hk4 hk5
    rw [hk1, Pi.smul_apply, hk2, Pi.neg_apply, hk3, Pi.smul_apply, hk4, Pi.smul_apply, hk5,
      norm_smul, norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), fourier_apply, Circle.norm_coe, mul_one, ← sq,
      one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · have hl : fourierAnalysis Ω (shiftModeX0 hΩ N) (Sum.inl m) = 0 := by
      rw [hfa, lp.single_apply, Pi.single_eq_of_ne (by simp)]
    have hr : fourierAnalysis Ω (shiftModeX0 hΩ N) (Sum.inr m) = 0 := by
      have hne : (Sum.inr m : ℕ+ ⊕ ℕ+) ≠ Sum.inr 1 := fun h => hm (Sum.inr.inj h)
      rw [hfa, lp.single_apply, Pi.single_eq_of_ne hne]
    have hjf : jointFourierCoeff Ω (shiftModeX0 hΩ N) m = 0 := by
      rw [jointFourierCoeff_def, hl, hr, hsp0, smul_zero, sub_self, smul_zero]
    rw [hjf]
    filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))] with k hk
    rw [hk, Pi.zero_apply, norm_zero]; positivity

lemma jointFourierCoeff_shiftModeX0_L2 {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) (m : ℕ+) :
    2 * ∫ k : AddCircle (2 * Real.pi),
        ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ^ 2 ∂AddCircle.haarAddCircle ≤
      1 / (2 * (m : ℝ) ^ 4) := by
  have hint_lhs : Integrable (fun k : AddCircle (2 * Real.pi) =>
      ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ^ 2) AddCircle.haarAddCircle :=
    (Lp.memLp (jointFourierCoeff Ω (shiftModeX0 hΩ N) m)).norm.integrable_sq
  have hmono : ∫ k : AddCircle (2 * Real.pi),
      ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ^ 2 ∂AddCircle.haarAddCircle ≤
      ∫ _ : AddCircle (2 * Real.pi), ((1 / 2 : ℝ) / (m : ℝ) ^ 2) ^ 2 ∂AddCircle.haarAddCircle :=
    integral_mono_ae hint_lhs (integrable_const _)
      ((jointFourierCoeff_shiftModeX0_ae hΩ N m).mono fun k hk =>
        pow_le_pow_left₀ (norm_nonneg _) hk 2)
  have hconst : ∫ _ : AddCircle (2 * Real.pi), ((1 / 2 : ℝ) / (m : ℝ) ^ 2) ^ 2
      ∂AddCircle.haarAddCircle = ((1 / 2 : ℝ) / (m : ℝ) ^ 2) ^ 2 := by simp [Measure.real]
  rw [hconst] at hmono
  calc 2 * ∫ k : AddCircle (2 * Real.pi),
      ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ^ 2 ∂AddCircle.haarAddCircle
      ≤ 2 * ((1 / 2 : ℝ) / (m : ℝ) ^ 2) ^ 2 := by linarith
    _ = 1 / (2 * (m : ℝ) ^ 4) := by ring

/-- **Erratum Counterexample 3 (`eq:range`, `main.tex:330-338`)**: For every `Ω > 0`, the
spatial translates `{shiftModeX0 hΩ N}_{N ∈ ℤ}` satisfy both the pointwise a.e. Fourier decay
`‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ≤ (1 / 2) / m^2` and the `L^2` decay
`2 ∫ ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖^2 dk ≤ 1 / (2 m^4)` for every `m : ℕ+`, yet
have pairwise `X^0` distance squared `1` for all `N ≠ N'`, so no injective sequence `j ↦ φ j`
produces a Cauchy sequence in `X^0`. In particular, `Y^0` is NOT compact in `X^0`. -/
theorem counterexample_Y0_noncompact {Ω : ℝ} (hΩ : 0 < Ω) :
    (∀ N : ℤ, normX0Sq Ω (shiftModeX0 hΩ N) = 1 / 2) ∧
      (∀ N N' : ℤ, N ≠ N' → ‖shiftModeX0 hΩ N - shiftModeX0 hΩ N'‖ ^ 2 = 1) ∧
      (∀ (N : ℤ) (m : ℕ+),
        (∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
          ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ≤ (1 / 2 : ℝ) / (m : ℝ) ^ 2) ∧
        2 * ∫ k : AddCircle (2 * Real.pi),
          ‖jointFourierCoeff Ω (shiftModeX0 hΩ N) m k‖ ^ 2 ∂AddCircle.haarAddCircle ≤
            1 / (2 * (m : ℝ) ^ 4)) ∧
      (∀ φ : ℕ → ℤ, Function.Injective φ → ¬ CauchySeq (fun j => shiftModeX0 hΩ (φ j))) := by
  refine ⟨normX0Sq_shiftModeX0 hΩ, fun _ _ h => norm_shiftModeX0_sub_sq hΩ h,
    fun N m => ⟨jointFourierCoeff_shiftModeX0_ae hΩ N m,
      jointFourierCoeff_shiftModeX0_L2 hΩ N m⟩, ?_⟩
  intro φ hinj hcauchy; rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨K, hK⟩ := hcauchy 1 zero_lt_one
  have hne : φ K ≠ φ (K + 1) := fun h => by have := hinj h; omega
  have hlt := hK K le_rfl (K + 1) (Nat.le_succ K); rw [dist_eq_norm] at hlt
  have hsq1 : ‖shiftModeX0 hΩ (φ K) - shiftModeX0 hΩ (φ (K + 1))‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  rw [norm_shiftModeX0_sub_sq hΩ hne] at hsq1; linarith

private lemma jointFourierCoeff_smul {Ω : ℝ} (hΩ : 0 < Ω) (c : ℝ)
    (u : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    jointFourierCoeff Ω (c • u) m = (c : ℂ) • jointFourierCoeff Ω u m := by
  have hfa : ∀ i : ℕ+ ⊕ ℕ+, fourierAnalysis Ω (c • u) i = c • fourierAnalysis Ω u i := fun i => by
    rw [← fourierEquivX0_apply hΩ, ← fourierEquivX0_apply hΩ, map_smul, lp.coeFn_smul,
      Pi.smul_apply]
  have hsp : ∀ v : L2Seq, spatialFourierLp (c • v) = (c : ℂ) • spatialFourierLp v := fun v => by
    have htc : toComplexL2 (c • v) = (c : ℂ) • toComplexL2 v := by
      ext n; rw [toComplexL2_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, toComplexL2_apply, Complex.ofReal_mul]
    rw [spatialFourierLp_def, spatialFourierLp_def, htc, map_smul]
  rw [jointFourierCoeff_def, jointFourierCoeff_def, hfa, hfa, hsp, hsp,
    smul_comm Complex.I (c : ℂ), ← smul_sub, smul_comm (1 / Real.sqrt 2 : ℝ) (c : ℂ)]

/-- **Erratum Counterexample 3 (general `M > 0`, `eq:range`, `main.tex:330-338`)**:
For every `Ω > 0` and every decay constant `M > 0`, the rescaled translates
`seq N = (2 * M) • shiftModeX0 hΩ N` lie in `Y^0(M)` (`‖jointFourierCoeff Ω (seq N) m k‖ ≤ M/m^2`
a.e.), yet satisfy `‖seq N - seq N'‖ ^ 2 = 4 * M ^ 2` for `N ≠ N'`, so no injective sequence
`j ↦ seq (φ j)` is Cauchy in `X^0`. -/
theorem counterexample_Y0_noncompact_forall {Ω M : ℝ} (hΩ : 0 < Ω) (hM : 0 < M) :
    ∃ seq : ℤ → ZeroMeanPeriodicL2 Ω,
      (∀ (N : ℤ) (m : ℕ+),
        ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
          ‖jointFourierCoeff Ω (seq N) m k‖ ≤ M / (m : ℝ) ^ 2) ∧
      (∀ N N' : ℤ, N ≠ N' → ‖seq N - seq N'‖ ^ 2 = 4 * M ^ 2) ∧
      (∀ φ : ℕ → ℤ, Function.Injective φ → ¬ CauchySeq (fun j => seq (φ j))) := by
  let seq : ℤ → ZeroMeanPeriodicL2 Ω := fun N => (2 * M) • shiftModeX0 hΩ N
  have hdiff : ∀ N N' : ℤ, N ≠ N' → ‖seq N - seq N'‖ ^ 2 = 4 * M ^ 2 := by
    intro N N' hNN'; dsimp [seq]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow]
    change (2 * M) ^ 2 * ‖shiftModeX0 hΩ N - shiftModeX0 hΩ N'‖ ^ 2 = 4 * M ^ 2
    rw [norm_shiftModeX0_sub_sq hΩ hNN']; ring
  refine ⟨seq, fun N m => ?_, hdiff, ?_⟩
  · dsimp [seq]; rw [jointFourierCoeff_smul hΩ]
    filter_upwards [Lp.coeFn_smul ((2 * M : ℝ) : ℂ) (jointFourierCoeff Ω (shiftModeX0 hΩ N) m),
      jointFourierCoeff_shiftModeX0_ae hΩ N m] with k hk1 hk2
    rw [hk1, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ 2 * M)
    have hrhs : 2 * M * ((1 / 2 : ℝ) / (m : ℝ) ^ 2) = M / (m : ℝ) ^ 2 := by ring
    linarith
  · intro φ hinj hcauchy; rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨K, hK⟩ := hcauchy (2 * M) (by positivity)
    have hne : φ K ≠ φ (K + 1) := fun h => by have := hinj h; omega
    have hlt := hK K le_rfl (K + 1) (Nat.le_succ K); rw [dist_eq_norm] at hlt
    have hsq : ‖seq (φ K) - seq (φ (K + 1))‖ ^ 2 < (2 * M) ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rw [hdiff (φ K) (φ (K + 1)) hne] at hsq; linarith

/-! ### 4. Failure of Raw Nemitskii Operator `nemitskiiRaw` to Preserve Zero Time Mean -/

private lemma period_two_pi : period (2 * Real.pi) = 1 := div_self Real.two_pi_pos.ne'

private lemma period_two : period 2 = Real.pi := by change 2 * Real.pi / 2 = Real.pi; ring

private lemma integral_addCircle_indicator_Ioo {Ω : ℝ} (hΩ : 0 < Ω) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ period Ω) (g : AddCircle (period Ω) → ℝ) :
    ∫ t : AddCircle (period Ω),
        (((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo a b).indicator g t ∂periodMeasure Ω =
      (period Ω)⁻¹ * ∫ x in a..b, g (x : AddCircle (period Ω)) := by
  have hT : 0 < period Ω := period_pos hΩ; have : Fact (0 < period Ω) := ⟨hT⟩
  rw [periodMeasure_eq_haarAddCircle hΩ, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (period Ω) 0
      ((((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo a b).indicator g),
    zero_add, intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun x : ℝ => (((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo a b).indicator g
        (x : AddCircle (period Ω)))
      (fun x : ℝ => (Set.Ioo a b).indicator (fun y => g (y : AddCircle (period Ω))) x)
      (Set.Ioo 0 (period Ω)) := by
    intro x hx; dsimp only
    by_cases h : x ∈ Set.Ioo a b
    · have hm : (x : AddCircle (period Ω)) ∈
          ((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo a b := ⟨x, h, rfl⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]
    · have hnm : (x : AddCircle (period Ω)) ∉
          ((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo a b := by
        rintro ⟨y, hy, hyx⟩
        have hy_i : y ∈ Set.Ico 0 (0 + period Ω) := ⟨ha.trans hy.1.le, hy.2.trans_le (by linarith)⟩
        have hx_i : x ∈ Set.Ico 0 (0 + period Ω) := ⟨hx.1.le, by linarith [hx.2]⟩
        exact h ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy_i hx_i).mp hyx ▸ hy)
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem h]
  have hinter : Set.Ioo 0 (period Ω) ∩ Set.Ioo a b = Set.Ioo a b :=
    Set.inter_eq_right.mpr fun _ hx => ⟨lt_of_le_of_lt ha hx.1, hx.2.trans_le hb⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

private def oneThirdSet : Set (AddCircle (period (2 * Real.pi))) :=
  ((↑) : ℝ → AddCircle (period (2 * Real.pi))) '' Set.Ioo (0 : ℝ) (1 / 3)

private lemma integral_addCircle_oneThird_piecewise (c₁ c₂ : ℝ) :
    ∫ t : AddCircle (period (2 * Real.pi)),
        (oneThirdSet.indicator (fun _ => c₁ - c₂) t + c₂) ∂periodMeasure (2 * Real.pi) =
      (1 / 3 : ℝ) * c₁ + (2 / 3 : ℝ) * c₂ := by
  have hΩ := Real.two_pi_pos; have : Fact (0 < period (2 * Real.pi)) := ⟨period_pos hΩ⟩
  have hfin : IsFiniteMeasure (periodMeasure (2 * Real.pi)) := by
    rw [periodMeasure_eq_haarAddCircle hΩ]; infer_instance
  have hm : MeasurableSet oneThirdSet := (QuotientAddGroup.isOpenMap_coe _
    (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) (1 / 3)))).measurableSet
  have hi : Integrable (fun t => oneThirdSet.indicator (fun _ => c₁ - c₂) t)
      (periodMeasure (2 * Real.pi)) :=
    (MemLp.of_bound (Measurable.indicator measurable_const hm).aestronglyMeasurable |c₁ - c₂|
      (Filter.Eventually.of_forall fun t => by
        by_cases ht : t ∈ oneThirdSet <;> simp [ht])).integrable one_le_two
  have h1 := integral_addCircle_indicator_Ioo hΩ 0 (1 / 3) le_rfl (by norm_num)
    (by rw [period_two_pi]; norm_num) (fun _ => c₁ - c₂)
  change ∫ t, oneThirdSet.indicator (fun _ => c₁ - c₂) t ∂periodMeasure (2 * Real.pi) = _ at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, period_two_pi, inv_one,
    one_mul] at h1
  have h2 : ∫ _ : AddCircle (period (2 * Real.pi)), c₂ ∂periodMeasure (2 * Real.pi) = c₂ := by
    rw [periodMeasure_eq_haarAddCircle hΩ, integral_const]; simp
  rw [integral_add hi (integrable_const _), h1, h2]; ring

private lemma memLp_oneThird (c₁ c₂ : ℝ) :
    MemLp (fun t : AddCircle (period (2 * Real.pi)) =>
      (oneThirdSet.indicator (fun _ => c₁ - c₂) t + c₂) •
        (lp.single 2 (0 : ℤ) (1 : ℝ) : L2Seq)) 2 (periodMeasure (2 * Real.pi)) := by
  have hΩ := Real.two_pi_pos
  have hfin : IsFiniteMeasure (periodMeasure (2 * Real.pi)) := by
    rw [periodMeasure_eq_haarAddCircle hΩ]; infer_instance
  have hm : MeasurableSet oneThirdSet := (QuotientAddGroup.isOpenMap_coe _
    (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) (1 / 3)))).measurableSet
  have he0 : ‖(lp.single 2 (0 : ℤ) (1 : ℝ) : L2Seq)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  refine MemLp.of_bound (((Measurable.indicator measurable_const hm).add
    measurable_const).aestronglyMeasurable.smul_const _) (max |c₁| |c₂|)
    (Filter.Eventually.of_forall fun t => by
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs]; by_cases ht : t ∈ oneThirdSet <;> simp [ht])

private def oneThirdL2 (c₁ c₂ : ℝ) : PeriodicL2 (2 * Real.pi) := MemLp.toLp _ (memLp_oneThird c₁ c₂)

private lemma oneThirdL2_ae (c₁ c₂ : ℝ) :
    (oneThirdL2 c₁ c₂ : AddCircle (period (2 * Real.pi)) → L2Seq) =ᵐ[periodMeasure (2 * Real.pi)]
      fun t => (oneThirdSet.indicator (fun _ => c₁ - c₂) t + c₂) •
        (lp.single 2 (0 : ℤ) (1 : ℝ) : L2Seq) := MemLp.coeFn_toLp (memLp_oneThird c₁ c₂)

private lemma oneThirdL2_zeroMean : oneThirdL2 2 (-1) ∈ zeroMeanSubmodule (2 * Real.pi) := by
  rw [mem_zeroMeanSubmodule_iff Real.two_pi_pos]; intro n
  have hae : (fun t => (oneThirdL2 2 (-1) t) n) =ᵐ[periodMeasure (2 * Real.pi)]
      fun t => (oneThirdSet.indicator (fun _ => (2 : ℝ) - (-1)) t + (-1)) *
        (lp.single 2 (0 : ℤ) (1 : ℝ) : L2Seq) n := by
    filter_upwards [oneThirdL2_ae 2 (-1)] with t ht
    change (oneThirdL2 2 (-1) t) n = _; rw [ht, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_congr_ae hae]
  by_cases hn : n = 0
  · subst hn; simp only [lp.single_apply, Pi.single_eq_same, mul_one]
    rw [integral_addCircle_oneThird_piecewise 2 (-1)]; norm_num
  · simp [lp.single_apply, Pi.single_eq_of_ne hn]

/-- **Erratum Counterexample 4 (`main.tex:262-272`)**: Even when `V` satisfies Condition **A**
(`saturableConvexPotential`), the raw Nemitskii operator `nemitskiiRaw` fails to preserve zero
time average on `X^0`: at `Ω = 2 * π`, the zero-mean state taking values `2` on `(0, 1 / 3)` and
`-1` on `[1 / 3, 1)` at site `n = 0` maps outside `zeroMeanSubmodule (2 * π)`. -/
theorem counterexample_nemitskiiRaw_not_zeroMean :
    ∃ u : ZeroMeanPeriodicL2 (2 * Real.pi),
      nemitskiiRaw (2 * Real.pi) saturableConvexPotential u.1 ∉
        zeroMeanSubmodule (2 * Real.pi) := by
  refine ⟨⟨oneThirdL2 2 (-1), oneThirdL2_zeroMean⟩, fun hmem => ?_⟩
  have h0 := (mem_zeroMeanSubmodule_iff Real.two_pi_pos _).mp hmem 0
  have hae : (fun t => (nemitskiiRaw (2 * Real.pi) saturableConvexPotential
      (oneThirdL2 2 (-1)) t) 0) =ᵐ[periodMeasure (2 * Real.pi)]
      fun t => oneThirdSet.indicator (fun _ => (Real.arctan 2 - 2) - (1 - Real.arctan 1)) t +
        (1 - Real.arctan 1) := by
    rw [nemitskiiRaw_eq saturableConvexPotential_conditionA (oneThirdL2 2 (-1))]
    filter_upwards [MemLp.coeFn_toLp
        (memLp_nemitskiiRaw saturableConvexPotential_conditionA (oneThirdL2 2 (-1))),
      oneThirdL2_ae 2 (-1)] with t ht1 ht2
    have ht1' := congrArg (fun x : L2Seq => x 0) ht1; dsimp only at ht1'
    have hu0 : (oneThirdL2 2 (-1) t) 0 =
        oneThirdSet.indicator (fun _ => (2 : ℝ) - (-1)) t + (-1) := by
      rw [ht2]; simp [lp.coeFn_smul, lp.single_apply]
    rw [ht1', nemitskiiL2_apply saturableConvexPotential_conditionAWith,
      deriv_remainder_saturableConvexPotential, hu0]
    by_cases ht : t ∈ oneThirdSet
    · simp [ht]
    · simp [ht, Real.arctan_neg]; ring
  rw [integral_congr_ae hae, integral_addCircle_oneThird_piecewise, Real.arctan_one] at h0
  linarith [Real.arctan_lt_pi_div_two 2]

/-! ### 5. Non-Differentiability of `N` on `X^0` and Failure of `-W''(u)h ∈ X^0` (`eq:Frechet`) -/

private lemma ae_eq_comp_add_right_errata {Ω : ℝ} (hΩ : 0 < Ω) {β : Type*}
    {f g : AddCircle (period Ω) → β} (h : f =ᵐ[periodMeasure Ω] g) (a : AddCircle (period Ω)) :
    (fun t => f (t + a)) =ᵐ[periodMeasure Ω] fun t => g (t + a) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hμ : ae (periodMeasure Ω) = ae AddCircle.haarAddCircle :=
    congrArg ae (periodMeasure_eq_haarAddCircle hΩ)
  have hq := (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle
    a).quasiMeasurePreserving.ae_eq_comp (by simpa [Filter.EventuallyEq, hμ] using h)
  change Filter.Eventually (fun t => f (t + a) = g (t + a)) (ae (periodMeasure Ω)); rwa [hμ]

private def stepSet (Ω ε : ℝ) : Set (AddCircle (period Ω)) :=
  ((↑) : ℝ → AddCircle (period Ω)) '' Set.Ioo 0 ε

private lemma measurableSet_stepSet (Ω ε : ℝ) : MeasurableSet (stepSet Ω ε) :=
  (QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) ε))).measurableSet

private def stepScalar (Ω ε : ℝ) (t : AddCircle (period Ω)) : ℝ :=
  (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) t -
    (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) (t + ↑(period Ω / 2))

private lemma add_half_period_idem {T : ℝ} (s : AddCircle T) : s + ↑(T / 2) + ↑(T / 2) = s := by
  rw [add_assoc, ← AddCircle.coe_add, show T / 2 + T / 2 = 0 + T by ring,
    AddCircle.coe_add_period]; simp

private lemma stepSet_disjoint {Ω ε : ℝ} (hΩ : 0 < Ω) (hε1 : ε ≤ period Ω / 2)
    (t : AddCircle (period Ω)) : ¬ (t ∈ stepSet Ω ε ∧ t + ↑(period Ω / 2) ∈ stepSet Ω ε) := by
  rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
  have hT := period_pos hΩ; have : Fact (0 < period Ω) := ⟨hT⟩
  have h1 : a + period Ω / 2 ∈ Set.Ico 0 (0 + period Ω) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h2 : b ∈ Set.Ico 0 (0 + period Ω) := ⟨hb.1.le, by linarith [hb.2]⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp
    (by rw [AddCircle.coe_add]; exact hba.symm)
  linarith [ha.1, hb.2]

private lemma stepScalar_mem {Ω ε : ℝ} (hΩ : 0 < Ω) (hε1 : ε ≤ period Ω / 2)
    (t : AddCircle (period Ω)) :
    stepScalar Ω ε t = 1 ∨ stepScalar Ω ε t = -1 ∨ stepScalar Ω ε t = 0 := by
  dsimp [stepScalar]
  by_cases h1 : t ∈ stepSet Ω ε <;> by_cases h2 : t + ↑(period Ω / 2) ∈ stepSet Ω ε
  · exact False.elim (stepSet_disjoint hΩ hε1 t ⟨h1, h2⟩)
  all_goals simp [h1, h2]

private lemma stepScalar_shift (Ω ε : ℝ) (t : AddCircle (period Ω)) :
    stepScalar Ω ε (t + ↑(period Ω / 2)) = -stepScalar Ω ε t := by
  dsimp [stepScalar]; rw [add_half_period_idem]; ring

private lemma memLp_stepFun {Ω : ℝ} (hΩ : 0 < Ω) (ε : ℝ) (v : L2Seq) :
    MemLp (fun t : AddCircle (period Ω) => stepScalar Ω ε t • v) 2 (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hfin : IsFiniteMeasure (periodMeasure Ω) := by
    rw [periodMeasure_eq_haarAddCircle hΩ]; infer_instance
  have hm := Measurable.indicator (measurable_const : Measurable fun _ => (1 : ℝ))
    (measurableSet_stepSet Ω ε)
  refine MemLp.of_bound
    ((hm.sub (hm.comp (measurable_id.add_const _))).aestronglyMeasurable.smul_const v)
    ‖v‖ (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |stepScalar Ω ε t| ≤ 1 := by
    dsimp [stepScalar]; by_cases h1 : t ∈ stepSet Ω ε <;>
      by_cases h2 : t + ↑(period Ω / 2) ∈ stepSet Ω ε <;> simp [h1, h2]
  nlinarith [norm_nonneg v]

private def stepState {Ω : ℝ} (ε : ℝ) (hΩ : 0 < Ω) (v : L2Seq) : ZeroMeanPeriodicL2 Ω :=
  ⟨MemLp.toLp (fun t => stepScalar Ω ε t • v) (memLp_stepFun hΩ ε v), by
    have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
    rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ,
      integral_congr_ae (MemLp.coeFn_toLp (memLp_stepFun hΩ ε v)), integral_smul_const]
    have hshift : ∫ t, stepScalar Ω ε (t + ↑(period Ω / 2)) ∂periodMeasure Ω =
        ∫ t, stepScalar Ω ε t ∂periodMeasure Ω := by
      rw [periodMeasure_eq_haarAddCircle hΩ]; exact integral_add_right_eq_self _ _
    have hneg : ∫ t, stepScalar Ω ε (t + ↑(period Ω / 2)) ∂periodMeasure Ω =
        -∫ t, stepScalar Ω ε t ∂periodMeasure Ω := by simp_rw [stepScalar_shift, integral_neg]
    rw [show ∫ t : AddCircle (period Ω), stepScalar Ω ε t ∂periodMeasure Ω = 0 by linarith,
      zero_smul]⟩

private lemma stepState_ae {Ω : ℝ} (ε : ℝ) (hΩ : 0 < Ω) (v : L2Seq) :
    ((stepState ε hΩ v).1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω]
      fun t => stepScalar Ω ε t • v := MemLp.coeFn_toLp (memLp_stepFun hΩ ε v)

private lemma stepState_smul_halfPeriodAntisymm {Ω : ℝ} (ε : ℝ) (hΩ : 0 < Ω) (c : ℝ) (v : L2Seq) :
    IsHalfPeriodAntisymm Ω (c • (stepState ε hΩ v).1) := by
  rw [isHalfPeriodAntisymm_iff]
  have hae : (↑↑(c • (stepState ε hΩ v).1) : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω]
      fun t => stepScalar Ω ε t • (c • v) := by
    filter_upwards [Lp.coeFn_smul c (stepState ε hΩ v).1, stepState_ae ε hΩ v] with t ht1 ht2
    rw [ht1, Pi.smul_apply, ht2, smul_comm]
  filter_upwards [hae, ae_eq_comp_add_right_errata hΩ hae (↑(period Ω / 2))] with t ht1 ht2
  rw [ht2, ht1, stepScalar_shift, neg_smul]

private lemma normX0Sq_stepState {Ω : ℝ} (ε : ℝ) (hΩ : 0 < Ω) (hε0 : 0 < ε)
    (hε1 : ε ≤ period Ω / 2) (v : L2Seq) :
    normX0Sq Ω (stepState ε hΩ v) = (2 * ε / period Ω) * ‖v‖ ^ 2 := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hfin : IsFiniteMeasure (periodMeasure Ω) := by
    rw [periodMeasure_eq_haarAddCircle hΩ]; infer_instance
  rw [normX0Sq_def]
  have hae : (fun t => ‖((stepState ε hΩ v).1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2)
      =ᵐ[periodMeasure Ω] fun t => ((stepSet Ω ε).indicator (fun _ => (1 : ℝ)) t +
        (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) (t + ↑(period Ω / 2))) * ‖v‖ ^ 2 := by
    filter_upwards [stepState_ae ε hΩ v] with t ht
    rw [ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp [stepScalar]
    by_cases h1 : t ∈ stepSet Ω ε <;> by_cases h2 : t + ↑(period Ω / 2) ∈ stepSet Ω ε
    · exact False.elim (stepSet_disjoint hΩ hε1 t ⟨h1, h2⟩)
    all_goals simp [h1, h2]
  have hm := Measurable.indicator (measurable_const : Measurable fun _ => (1 : ℝ))
    (measurableSet_stepSet Ω ε)
  have hint : ∀ a : AddCircle (period Ω), Integrable
      (fun t => (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) (t + a)) (periodMeasure Ω) := fun a =>
    (MemLp.of_bound (hm.comp (measurable_id.add_const a)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by
        by_cases ht : t + a ∈ stepSet Ω ε <;> simp [ht])).integrable one_le_two
  have h1 := integral_addCircle_indicator_Ioo hΩ 0 ε le_rfl hε0.le (by linarith) (fun _ => 1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  change ∫ t, (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) t ∂periodMeasure Ω = _ at h1
  have h2 : ∫ t, (stepSet Ω ε).indicator (fun _ => (1 : ℝ)) (t + ↑(period Ω / 2))
      ∂periodMeasure Ω = (period Ω)⁻¹ * ε := by
    rw [periodMeasure_eq_haarAddCircle hΩ, integral_add_right_eq_self]
    simpa [periodMeasure_eq_haarAddCircle hΩ] using h1
  rw [integral_congr_ae hae, integral_mul_const, integral_add (by simpa using hint 0) (hint _)]
  change (_ + _) * ‖v‖ ^ 2 = _; rw [h1, h2]; ring

private lemma deriv_rem_sat_sign {x : ℝ} (hx : x = 1 ∨ x = -1 ∨ x = 0) :
    -deriv (remainderPotential saturableConvexPotential) x = -(1 - Real.arctan 1) * x := by
  rw [deriv_remainder_saturableConvexPotential]
  rcases hx with rfl | rfl | rfl
  · ring
  · rw [Real.arctan_neg]; ring
  · rw [Real.arctan_zero]; ring

/-- Zero-mean square-wave pulse in `X^0` at frequency `Ω = 2 * π` (`period = 1`) supported at
lattice site `0`, taking `+1` on `(0, ε)` and `-1` on `(1 / 2, 1 / 2 + ε)` for `0 < ε < 1 / 2`. -/
def pulseX0 (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1 / 2) : ZeroMeanPeriodicL2 (2 * Real.pi) :=
  stepState ε Real.two_pi_pos (lp.single 2 (0 : ℤ) (1 : ℝ))

private lemma pulseX0_ae (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((pulseX0 ε hε0 hε1).1 : AddCircle (period (2 * Real.pi)) → L2Seq)
      =ᵐ[periodMeasure (2 * Real.pi)]
      fun t => stepScalar (2 * Real.pi) ε t • lp.single 2 (0 : ℤ) (1 : ℝ) :=
  stepState_ae ε Real.two_pi_pos _

/-- Squared `X^0` norm of `pulseX0 ε hε0 hε1` equals `2 * ε`. -/
lemma pulseX0_norm_sq (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ‖pulseX0 ε hε0 hε1‖ ^ 2 = 2 * ε := by
  have he0 : ‖(lp.single 2 (0 : ℤ) (1 : ℝ) : L2Seq)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  rw [← normX0Sq_eq_norm_sq]; change normX0Sq (2 * Real.pi) (stepState ε Real.two_pi_pos _) = 2 * ε
  rw [normX0Sq_stepState ε Real.two_pi_pos hε0 (by rw [period_two_pi]; linarith),
    period_two_pi, he0]; ring

/-- Action of `nemitskiiRaw` on scalar multiples `c • (pulseX0 ε hε0 hε1).1`. -/
lemma nemitskiiRaw_pulseX0 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (c : ℝ) :
    nemitskiiRaw (2 * Real.pi) saturableConvexPotential (c • (pulseX0 ε hε0 hε1).1) =
      (-deriv (remainderPotential saturableConvexPotential) c) • (pulseX0 ε hε0 hε1).1 := by
  have hε1' : ε ≤ period (2 * Real.pi) / 2 := by rw [period_two_pi]; linarith
  rw [nemitskiiRaw_eq saturableConvexPotential_conditionA, Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp
      (memLp_nemitskiiRaw saturableConvexPotential_conditionA (c • (pulseX0 ε hε0 hε1).1)),
    Lp.coeFn_smul c (pulseX0 ε hε0 hε1).1,
    Lp.coeFn_smul (-deriv (remainderPotential saturableConvexPotential) c) (pulseX0 ε hε0 hε1).1,
    pulseX0_ae ε hε0 hε1] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, Pi.smul_apply, Pi.smul_apply, ht4]; ext n
  rw [nemitskiiL2_apply saturableConvexPotential_conditionAWith]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hn : n = 0
  · subst hn; simp only [Pi.single_eq_same, mul_one]
    rcases stepScalar_mem Real.two_pi_pos hε1' t with hs | hs | hs
    · rw [hs, mul_one, mul_one]
    · rw [hs, mul_neg_one, mul_neg_one, deriv_remainder_saturableConvexPotential,
        deriv_remainder_saturableConvexPotential, Real.arctan_neg]; ring
    · rw [hs, mul_zero, mul_zero, saturableConvexPotential_conditionAWith.remainder_zero_deriv,
        neg_zero]
  · simp only [Pi.single_eq_of_ne hn, mul_zero,
      saturableConvexPotential_conditionAWith.remainder_zero_deriv, neg_zero]

/-- Action of `nemitskiiOp` on scalar multiples `c • pulseX0 ε hε0 hε1`. -/
lemma nemitskiiOp_pulseX0 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (c : ℝ) :
    nemitskiiOp (2 * Real.pi) saturableConvexPotential (c • pulseX0 ε hε0 hε1) =
      (-deriv (remainderPotential saturableConvexPotential) c) • pulseX0 ε hε0 hε1 := by
  apply Subtype.ext; rw [(nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm Real.two_pi_pos
    saturableConvexPotential_conditionAWith
    (stepState_smul_halfPeriodAntisymm ε Real.two_pi_pos c _)).2,
    Submodule.coe_smul, nemitskiiRaw_pulseX0, Submodule.coe_smul]

private lemma not_hasFDerivAt_zero_of_pulse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {L : E →L[ℝ] E} (hf0 : f 0 = 0) (hderiv : HasFDerivAt f L 0)
    (C : ℝ) (hC : 0 < C)
    (hpulse : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ ψ : E, ‖ψ‖ ^ 2 = 2 * ε ∧ ‖f ((2 : ℝ) • ψ) - (2 : ℝ) • f ψ‖ = C * ‖ψ‖) : False := by
  have hbound := (hderiv.isLittleO).bound (by positivity : 0 < C / 8)
  simp only [sub_zero, hf0] at hbound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  obtain ⟨ψ, hnorm_sq, hdiff⟩ := hpulse (min (1 / 4 : ℝ) (δ ^ 2 / 16))
    (lt_min (by norm_num) (by positivity)) ((min_le_left _ _).trans_lt (by norm_num))
  have hnorm_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg _) fun h => by
    rw [← h, zero_pow (by norm_num)] at hnorm_sq
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < δ ^ 2 / 16)]
  have h2ψ_dist : dist ((2 : ℝ) • ψ) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have : (2 * ‖ψ‖) ^ 2 < δ ^ 2 := by
      rw [mul_pow, hnorm_sq]; nlinarith [min_le_right (1 / 4 : ℝ) (δ ^ 2 / 16), sq_pos_of_pos hδ]
    nlinarith [norm_nonneg ψ]
  have hψ_dist : dist ψ 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at h2ψ_dist
    rw [dist_zero_right]; linarith
  have h1 := hball h2ψ_dist; have h2 := hball hψ_dist
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
  have htri : ‖f ((2 : ℝ) • ψ) - (2 : ℝ) • f ψ‖ ≤ (C / 2) * ‖ψ‖ := by
    rw [show f ((2 : ℝ) • ψ) - (2 : ℝ) • f ψ =
      (f ((2 : ℝ) • ψ) - L ((2 : ℝ) • ψ)) - (2 : ℝ) • (f ψ - L ψ) by rw [map_smul, smul_sub]; abel]
    calc ‖(f ((2 : ℝ) • ψ) - L ((2 : ℝ) • ψ)) - (2 : ℝ) • (f ψ - L ψ)‖
        ≤ ‖f ((2 : ℝ) • ψ) - L ((2 : ℝ) • ψ)‖ + 2 * ‖f ψ - L ψ‖ := by
          simpa [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            norm_sub_le (f ((2 : ℝ) • ψ) - L ((2 : ℝ) • ψ)) ((2 : ℝ) • (f ψ - L ψ))
      _ ≤ (C / 8) * (2 * ‖ψ‖) + 2 * ((C / 8) * ‖ψ‖) := by gcongr
      _ = (C / 2) * ‖ψ‖ := by ring
  rw [hdiff] at htri; nlinarith

private lemma arctan_two_gap_abs :
    |-(2 - Real.arctan 2) - 2 * -(1 - Real.pi / 4)| = Real.pi / 2 - Real.arctan 2 := by
  rw [show -(2 - Real.arctan 2) - 2 * -(1 - Real.pi / 4) = -(Real.pi / 2 - Real.arctan 2) by ring,
    abs_neg, abs_of_pos (sub_pos.mpr (Real.arctan_lt_pi_div_two 2))]

/-- **Erratum Counterexample 5a (`eq:Frechet`, `main.tex:267-286`)**: For
`V = saturableConvexPotential`, `nemitskiiOp` is NOT Fréchet differentiable at `0` on `X^0`. -/
theorem counterexample_nemitskiiOp_not_fderivAt_zero :
    ∀ L : ZeroMeanPeriodicL2 (2 * Real.pi) →L[ℝ] ZeroMeanPeriodicL2 (2 * Real.pi),
      ¬ HasFDerivAt (nemitskiiOp (2 * Real.pi) saturableConvexPotential) L 0 := by
  intro L hL
  refine not_hasFDerivAt_zero_of_pulse
    (nemitskiiOp_zero Real.two_pi_pos saturableConvexPotential_conditionAWith)
    hL (Real.pi / 2 - Real.arctan 2) (sub_pos.mpr (Real.arctan_lt_pi_div_two 2))
    fun ε hε0 hε1 => ⟨pulseX0 ε hε0 hε1, pulseX0_norm_sq ε hε0 hε1, ?_⟩
  have h1 := nemitskiiOp_pulseX0 ε hε0 hε1 1; rw [one_smul] at h1
  rw [nemitskiiOp_pulseX0 ε hε0 hε1 2, h1, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
    deriv_remainder_saturableConvexPotential, deriv_remainder_saturableConvexPotential,
    Real.arctan_one, arctan_two_gap_abs]

/-- **Erratum Counterexample 5b (`eq:Frechet`, `main.tex:267-286`)**: For
`V = saturableConvexPotential`, `nemitskiiRaw` is NOT Fréchet differentiable at `0` on
`L^2_{per}((0, T); ℓ^2)`. -/
theorem counterexample_nemitskiiRaw_not_fderivAt_zero :
    ∀ L : PeriodicL2 (2 * Real.pi) →L[ℝ] PeriodicL2 (2 * Real.pi),
      ¬ HasFDerivAt (nemitskiiRaw (2 * Real.pi) saturableConvexPotential) L 0 := by
  intro L hL
  have h0 : nemitskiiRaw (2 * Real.pi) saturableConvexPotential 0 = 0 := by
    rw [nemitskiiRaw_eq saturableConvexPotential_conditionA 0, Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        (memLp_nemitskiiRaw saturableConvexPotential_conditionA (0 : PeriodicL2 (2 * Real.pi))),
      Lp.coeFn_zero L2Seq 2 (periodMeasure (2 * Real.pi))] with t ht1 ht2
    rw [ht1, ht2, Pi.zero_apply, nemitskiiL2_zero saturableConvexPotential_conditionAWith]
  refine not_hasFDerivAt_zero_of_pulse h0 hL (Real.pi / 2 - Real.arctan 2)
    (sub_pos.mpr (Real.arctan_lt_pi_div_two 2))
    fun ε hε0 hε1 => ⟨(pulseX0 ε hε0 hε1).1, by simpa using pulseX0_norm_sq ε hε0 hε1, ?_⟩
  have h1 := nemitskiiRaw_pulseX0 ε hε0 hε1 1; rw [one_smul] at h1
  rw [nemitskiiRaw_pulseX0 ε hε0 hε1 2, h1, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
    deriv_remainder_saturableConvexPotential, deriv_remainder_saturableConvexPotential,
    Real.arctan_one, arctan_two_gap_abs]

/-- **Erratum Counterexample 5c (`main.tex:271-272`)**: Even at smooth points, the formal
pointwise differential `h ↦ -W''(u)h` does not map `X^0` into `X^0`. For the `(2, -1)` step
`u = h ∈ X^0` on `(0, 1 / 3)` and `[1 / 3, 1)` at site `n = 0`, `df = -W''(u)h` has time average
`-1 / 5 ≠ 0` and thus lies outside `zeroMeanSubmodule (2 * π)`. -/
theorem counterexample_frechet_deriv_not_zeroMean :
    ∃ (u h : ZeroMeanPeriodicL2 (2 * Real.pi)) (df : PeriodicL2 (2 * Real.pi)),
      df =ᵐ[periodMeasure (2 * Real.pi)]
        (fun t => (-deriv (deriv (remainderPotential saturableConvexPotential)) ((u.1 t) 0) *
          (h.1 t) 0) • lp.single 2 (0 : ℤ) (1 : ℝ)) ∧
      df ∉ zeroMeanSubmodule (2 * Real.pi) := by
  let u : ZeroMeanPeriodicL2 (2 * Real.pi) := ⟨oneThirdL2 2 (-1), oneThirdL2_zeroMean⟩
  refine ⟨u, u, oneThirdL2 (-8 / 5) (1 / 2), ?_, ?_⟩
  · filter_upwards [oneThirdL2_ae (-8 / 5) (1 / 2), oneThirdL2_ae 2 (-1)] with t ht1 ht2
    have hu0 : (u.1 t) 0 = oneThirdSet.indicator (fun _ => (2 : ℝ) - (-1)) t + (-1) := by
      change (oneThirdL2 2 (-1) t) 0 = _; rw [ht2]; simp [lp.coeFn_smul, lp.single_apply]
    rw [ht1, hu0, saturableConvexPotential_conditionAWith.second_deriv_remainder_eq,
      second_deriv_saturableConvexPotential]
    congr 1; by_cases ht : t ∈ oneThirdSet <;> simp [ht] <;> norm_num
  · intro hmem; have h0 := (mem_zeroMeanSubmodule_iff Real.two_pi_pos _).mp hmem 0
    have hae : (fun t => (oneThirdL2 (-8 / 5) (1 / 2) t) 0) =ᵐ[periodMeasure (2 * Real.pi)]
        fun t => oneThirdSet.indicator (fun _ => (-8 / 5 : ℝ) - (1 / 2)) t + (1 / 2) := by
      filter_upwards [oneThirdL2_ae (-8 / 5) (1 / 2)] with t ht
      change (oneThirdL2 (-8 / 5) (1 / 2) t) 0 = _; rw [ht]; simp [lp.coeFn_smul, lp.single_apply]
    rw [integral_congr_ae hae, integral_addCircle_oneThird_piecewise] at h0; norm_num at h0

/-! ### 6. Pointwise Failure of `eq:FcN` and `S(X^0) ⊂ Y^0` (`main.tex:312-317`, `329-338`) -/

/-- Alternating-sign spatial block sequence `n ↦ (-1)^n` on `0 ≤ n < L` and `0` elsewhere in
`ℓ^2(ℤ)`. -/
def altBlockL2 (L : ℕ) : L2Seq :=
  ∑ n ∈ Finset.range L, ((-1 : ℝ) ^ n) • lp.single 2 (n : ℤ) (1 : ℝ)

lemma altBlockL2_apply (L : ℕ) (k : ℤ) :
    altBlockL2 L k = if 0 ≤ k ∧ k < (L : ℤ) then (-1 : ℝ) ^ k.toNat else 0 := by
  dsimp [altBlockL2]; simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.single_apply, Pi.single_apply]
  by_cases hk : 0 ≤ k ∧ k < (L : ℤ)
  · rw [ite_eq_left_iff.mpr fun h => absurd hk h,
      Finset.sum_eq_single k.toNat (fun n _ hn => by simp [show k ≠ (n : ℤ) by omega])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [Int.toNat_of_nonneg hk.1]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hk]
    exact Finset.sum_eq_zero fun n hn => by simp [show k ≠ (n : ℤ) by
      rw [Finset.mem_range] at hn; omega]

lemma norm_altBlockL2_sq (L : ℕ) : ‖altBlockL2 L‖ ^ 2 = (L : ℝ) := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htsum := lp.norm_rpow_eq_tsum hp2 (altBlockL2 L)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at htsum
  rw [htsum, tsum_eq_sum (s := Finset.Ico (0 : ℤ) (L : ℤ))]
  · have hsum : (∑ k ∈ Finset.Ico (0 : ℤ) (L : ℤ), (altBlockL2 L k) ^ 2) =
        ∑ _k ∈ Finset.Ico (0 : ℤ) (L : ℤ), (1 : ℝ) := Finset.sum_congr rfl fun k hk => by
      rw [altBlockL2_apply, ite_eq_left_iff.mpr fun h => absurd (Finset.mem_Ico.mp hk) h,
        ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsum, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_one]
  · intro k hk; rw [altBlockL2_apply, ite_eq_right_iff.mpr fun h =>
      absurd (Finset.mem_Ico.mpr h) hk]; norm_num

/-- Half-period square-wave state in `X^0` at frequency `Ω = 2` (`period = π`), taking `+1` on
`(0, π / 2)` and `-1` on `(π / 2, π)` with spatial profile `altBlockL2 L`. -/
def altStepState (L : ℕ) : ZeroMeanPeriodicL2 2 :=
  stepState (Real.pi / 2) (by norm_num) (altBlockL2 L)

private lemma altStepState_ae (L : ℕ) :
    ((altStepState L).1 : AddCircle (period 2) → L2Seq) =ᵐ[periodMeasure 2]
      fun t => stepScalar 2 (Real.pi / 2) t • altBlockL2 L :=
  stepState_ae (Real.pi / 2) (by norm_num) (altBlockL2 L)

/-- Squared `X^0` norm of `altStepState L` equals `L`. -/
lemma normX0Sq_altStepState (L : ℕ) : normX0Sq 2 (altStepState L) = (L : ℝ) := by
  change normX0Sq 2 (stepState (Real.pi / 2) _ (altBlockL2 L)) = (L : ℝ)
  rw [normX0Sq_stepState _ (by norm_num) (by positivity) (by rw [period_two]),
    period_two, norm_altBlockL2_sq]; field_simp [Real.pi_pos.ne']

/-- Action of `nemitskiiOp 2 saturableConvexPotential` on `altStepState L`: since every coordinate
lies in `{1, -1, 0}`, `N` reduces to scalar multiplication by `-(1 - arctan 1)`. -/
lemma nemitskiiOp_altStepState (L : ℕ) :
    nemitskiiOp 2 saturableConvexPotential (altStepState L) =
      (-(1 - Real.arctan 1)) • altStepState L := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hle : Real.pi / 2 ≤ period 2 / 2 := by rw [period_two]
  have hraw : nemitskiiRaw 2 saturableConvexPotential (altStepState L).1 =
      (-(1 - Real.arctan 1)) • (altStepState L).1 := by
    rw [nemitskiiRaw_eq saturableConvexPotential_conditionA, Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        (memLp_nemitskiiRaw saturableConvexPotential_conditionA (altStepState L).1),
      Lp.coeFn_smul (-(1 - Real.arctan 1)) (altStepState L).1, altStepState_ae L] with t ht1 ht2 ht3
    rw [ht1, ht2, Pi.smul_apply, ht3]; ext n
    rw [nemitskiiL2_apply saturableConvexPotential_conditionAWith,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine deriv_rem_sat_sign ?_
    rcases stepScalar_mem h2pos hle t with hs | hs | hs <;> rw [hs, altBlockL2_apply]
    · split_ifs
      · rcases neg_one_pow_eq_or ℝ n.toNat with h | h <;> simp [h]
      · simp
    · split_ifs
      · rcases neg_one_pow_eq_or ℝ n.toNat with h | h <;> simp [h]
      · simp
    · simp
  have hanti : IsHalfPeriodAntisymm 2 (altStepState L).1 := by
    change IsHalfPeriodAntisymm 2 (stepState (Real.pi / 2) h2pos (altBlockL2 L)).1
    simpa [one_smul] using stepState_smul_halfPeriodAntisymm (Real.pi / 2) h2pos 1 (altBlockL2 L)
  apply Subtype.ext; rw [(nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm h2pos
    saturableConvexPotential_conditionAWith hanti).2, Submodule.coe_smul, hraw]

private lemma integral_altStep_smul (g : AddCircle (period 2) → ℝ) (hg : Continuous g) (L : ℕ) :
    ∫ t : AddCircle (period 2), g t • (altStepState L).1 t ∂periodMeasure 2 =
      (Real.pi⁻¹ * ((∫ x in (0 : ℝ)..(Real.pi / 2), g (x : AddCircle (period 2))) -
        ∫ x in (Real.pi / 2)..Real.pi, g (x : AddCircle (period 2)))) • altBlockL2 L := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have : Fact (0 < period 2) := ⟨period_pos h2pos⟩
  have hfin : IsFiniteMeasure (periodMeasure 2) := by
    rw [periodMeasure_eq_haarAddCircle h2pos]; infer_instance
  have hae : (fun t => g t • (altStepState L).1 t) =ᵐ[periodMeasure 2]
      fun t => (g t * stepScalar 2 (Real.pi / 2) t) • altBlockL2 L := by
    filter_upwards [altStepState_ae L] with t ht; rw [ht, smul_smul]
  rw [integral_congr_ae hae, integral_smul_const]; congr 1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0 (Set.mem_univ _))
  let f2 : AddCircle (period 2) → ℝ :=
    (stepSet 2 (Real.pi / 2)).indicator (fun s => g (s + ↑(Real.pi / 2)))
  have hint_ind : ∀ (h : AddCircle (period 2) → ℝ) (a : AddCircle (period 2)), Continuous h →
      (∀ s, ‖h s‖ ≤ C) →
      Integrable (fun t => (stepSet 2 (Real.pi / 2)).indicator h (t + a)) (periodMeasure 2) :=
    fun h a hh hb => (MemLp.of_bound ((hh.measurable.indicator (measurableSet_stepSet 2 _)).comp
      (measurable_id.add_const a)).aestronglyMeasurable C (Filter.Eventually.of_forall fun t => by
        simp only [Function.comp_def, id_eq]
        by_cases ht : t + a ∈ stepSet 2 (Real.pi / 2)
        · rw [Set.indicator_of_mem ht]; exact hb (t + a)
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact hC0)).integrable one_le_two
  have hg_int : Integrable (fun t => (stepSet 2 (Real.pi / 2)).indicator g t) (periodMeasure 2) :=
    by simpa using hint_ind g 0 hg (fun s => hC s (Set.mem_univ _))
  have hf2_int : Integrable (fun t => f2 (t + ↑(Real.pi / 2))) (periodMeasure 2) := hint_ind _
    (↑(Real.pi / 2)) (hg.comp (continuous_id.add continuous_const)) (fun s => hC _ (Set.mem_univ _))
  have hper : period 2 / 2 = Real.pi / 2 := by rw [period_two]
  have hsplit : (fun t : AddCircle (period 2) => g t * stepScalar 2 (Real.pi / 2) t) =
      fun t => (stepSet 2 (Real.pi / 2)).indicator g t - f2 (t + ↑(Real.pi / 2)) := by
    ext t; dsimp [stepScalar, f2]
    have hinv : t + ↑(Real.pi / 2) + ↑(Real.pi / 2) = t := by
      simpa [period_two] using add_half_period_idem (T := period 2) t
    by_cases h1 : t ∈ stepSet 2 (Real.pi / 2) <;>
      by_cases h2 : t + ↑(Real.pi / 2) ∈ stepSet 2 (Real.pi / 2)
    · exact False.elim (stepSet_disjoint h2pos (by rw [period_two]) t ⟨h1, by rwa [hper]⟩)
    all_goals simp [hper, h1, h2, hinv]
  rw [hsplit, integral_sub hg_int hf2_int]
  have h1 := integral_addCircle_indicator_Ioo h2pos 0 (Real.pi / 2)
    le_rfl (by positivity) (by rw [period_two]; linarith [Real.pi_pos]) g
  change ∫ t, (stepSet 2 (Real.pi / 2)).indicator g t ∂periodMeasure 2 = _ at h1
  rw [show (period 2)⁻¹ = Real.pi⁻¹ by rw [period_two]] at h1
  have h2 : ∫ t : AddCircle (period 2), f2 (t + ↑(Real.pi / 2)) ∂periodMeasure 2 =
      Real.pi⁻¹ * ∫ x in (Real.pi / 2)..Real.pi, g (x : AddCircle (period 2)) := by
    rw [periodMeasure_eq_haarAddCircle h2pos, integral_add_right_eq_self]
    have h2' := integral_addCircle_indicator_Ioo h2pos 0 (Real.pi / 2) le_rfl (by positivity)
      (by rw [period_two]; linarith [Real.pi_pos]) (fun s => g (s + ↑(Real.pi / 2)))
    rw [periodMeasure_eq_haarAddCircle h2pos,
      show (period 2)⁻¹ = Real.pi⁻¹ by rw [period_two]] at h2'
    change ∫ t, f2 t ∂AddCircle.haarAddCircle = _ at h2'
    rw [h2']; congr 1; simp_rw [← AddCircle.coe_add]
    rw [intervalIntegral.integral_comp_add_right
      (fun x : ℝ => g (x : AddCircle (period 2))) (Real.pi / 2)]
    simp [add_halves]
  rw [h1, h2]; ring

/-- First cosine Fourier mode of `altStepState L` vanishes. -/
lemma fourierAnalysis_altStepState_inl_one (L : ℕ) :
    fourierAnalysis 2 (altStepState L) (Sum.inl 1) = 0 := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [fourierAnalysis_inl h2pos, integral_altStep_smul (cosBasis 2 1) (continuous_cosBasis 2 1)]
  have hfn : (fun x : ℝ => cosBasis 2 1 (x : AddCircle (period 2))) =
      fun x => Real.sqrt 2 * Real.cos (2 * x) := by ext x; rw [cosBasis_coe h2pos]; norm_num
  have hcos : ∀ a b : ℝ, ∫ x in a..b, Real.sqrt 2 * Real.cos (2 * x) =
      Real.sqrt 2 * Real.sin (2 * b) / 2 - Real.sqrt 2 * Real.sin (2 * a) / 2 := fun a b => by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      convert ((((Real.hasDerivAt_sin (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul 2)).const_mul (Real.sqrt 2)).div_const 2)
        using 1 <;> first | rfl | ring
    · exact Continuous.intervalIntegrable (by fun_prop) a b
  rw [hfn, hcos 0 (Real.pi / 2), hcos (Real.pi / 2) Real.pi]
  simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]

/-- First sine Fourier mode of `altStepState L` equals `(2 * √2 / π) • altBlockL2 L`. -/
lemma fourierAnalysis_altStepState_inr_one (L : ℕ) :
    fourierAnalysis 2 (altStepState L) (Sum.inr 1) =
      (2 * Real.sqrt 2 / Real.pi) • altBlockL2 L := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [fourierAnalysis_inr h2pos, integral_altStep_smul (sinBasis 2 1) (continuous_sinBasis 2 1)]
  have hfn : (fun x : ℝ => sinBasis 2 1 (x : AddCircle (period 2))) =
      fun x => Real.sqrt 2 * Real.sin (2 * x) := by ext x; rw [sinBasis_coe h2pos]; norm_num
  have hsin : ∀ a b : ℝ, ∫ x in a..b, Real.sqrt 2 * Real.sin (2 * x) =
      (-Real.sqrt 2 * Real.cos (2 * b) / 2) -
        (-Real.sqrt 2 * Real.cos (2 * a) / 2) := fun a b => by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      convert ((((Real.hasDerivAt_cos (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul 2)).const_mul (-Real.sqrt 2)).div_const 2)
        using 1 <;> first | rfl | ring
    · exact Continuous.intervalIntegrable (by fun_prop) a b
  rw [hfn, hsin 0 (Real.pi / 2), hsin (Real.pi / 2) Real.pi]
  simp only [mul_zero, Real.cos_pi, Real.cos_two_pi, Real.cos_zero,
    show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]; congr 1; ring

/-- Exact joint temporal-spatial Fourier mode at `m = 1` for
`S(altStepState L) = M^{-1}(N(altStepState L))` (`Ω = 2`, `κ = 0`). -/
lemma jointFourierCoeff_fixedPointOp_altStepState (L : ℕ) :
    jointFourierCoeff 2 (fixedPointOp 2 0 saturableConvexPotential (altStepState L)) 1 =
      (-Complex.I * (((1 - Real.arctan 1) * 2 / (3 * Real.pi) : ℝ) : ℂ)) •
        spatialFourierLp (altBlockL2 L) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hκ : (0 : ℝ) ≤ 0 := le_rfl
  have hΩ : (1 : ℝ) + 4 * 0 < 2 ^ 2 := by norm_num
  have hm : ((1 : ℕ+) : ℤ) ≠ 0 := by norm_num
  set u := linearWaveOpInv 2 0 (nemitskiiOp 2 saturableConvexPotential (altStepState L))
  have hwave := fourierAnalysis_linearWaveOp (κ := 0) h2pos u
  have hleft := linearWaveOp_inv_left h2pos hκ hΩ
    (nemitskiiOp 2 saturableConvexPotential (altStepState L))
  have hfa_smul : ∀ (c : ℝ) (w : ZeroMeanPeriodicL2 2) (i : ℕ+ ⊕ ℕ+),
      fourierAnalysis 2 (c • w) i = c • fourierAnalysis 2 w i := fun c w i => by
    rw [← fourierEquivX0_apply h2pos, ← fourierEquivX0_apply h2pos, map_smul, lp.coeFn_smul,
      Pi.smul_apply]
  have hinv_one : ∀ x : L2Seq, spatialModeInv 2 0 ((1 : ℕ+) : ℤ) x = (-1 / 3 : ℝ) • x := fun x => by
    have hop : spatialModeOp 2 0 ((1 : ℕ+) : ℤ) ((-1 / 3 : ℝ) • x) = x := by
      ext n; rw [spatialModeOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simp only [PNat.val_ofNat]; ring
    conv_lhs => rw [← hop]
    exact spatialModeInv_spatialModeOp hκ hΩ hm _
  have ha1 : fourierAnalysis 2 (fixedPointOp 2 0 saturableConvexPotential (altStepState L))
      (Sum.inl 1) = 0 := by
    have h1 := hwave (Sum.inl 1)
    rw [hleft, nemitskiiOp_altStepState, hfa_smul, fourierAnalysis_altStepState_inl_one,
      smul_zero] at h1
    rw [fixedPointOp_def]; change fourierAnalysis 2 u.val (Sum.inl 1) = 0
    rw [← spatialModeInv_spatialModeOp hκ hΩ hm (fourierAnalysis 2 u.val (Sum.inl 1)), ← h1,
      map_zero]
  have ha2 : fourierAnalysis 2 (fixedPointOp 2 0 saturableConvexPotential (altStepState L))
      (Sum.inr 1) = ((1 - Real.arctan 1) * (2 * Real.sqrt 2 / (3 * Real.pi))) • altBlockL2 L := by
    have h1 := hwave (Sum.inr 1); dsimp only at h1
    rw [hleft, nemitskiiOp_altStepState, hfa_smul, fourierAnalysis_altStepState_inr_one] at h1
    rw [fixedPointOp_def]; change fourierAnalysis 2 u.val (Sum.inr 1) = _
    rw [← spatialModeInv_spatialModeOp hκ hΩ hm (fourierAnalysis 2 u.val (Sum.inr 1)), ← h1,
      hinv_one, smul_smul, smul_smul]; congr 1; ring
  have hsp0 : spatialFourierLp (0 : L2Seq) = 0 := by rw [spatialFourierLp_def, map_zero, map_zero]
  have hsp_smul : ∀ (c : ℝ) (v : L2Seq), spatialFourierLp (c • v) = (c : ℂ) • spatialFourierLp v :=
    fun c v => by
      have htc : toComplexL2 (c • v) = (c : ℂ) • toComplexL2 v := by
        ext n; rw [toComplexL2_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, toComplexL2_apply, Complex.ofReal_mul]
      rw [spatialFourierLp_def, spatialFourierLp_def, htc, map_smul]
  have hcoe : ∀ (r : ℝ) (z : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))),
      r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  rw [jointFourierCoeff_def, ha1, ha2, hsp0, zero_sub, hsp_smul, hcoe, smul_neg, smul_smul,
    smul_smul, ← neg_smul]; congr 1
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcomplex : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (((1 - Real.arctan 1) * (2 * Real.sqrt 2 / (3 * Real.pi)) : ℝ) : ℂ) =
      (((1 - Real.arctan 1) * 2 / (3 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hsq2] :
      (1 / Real.sqrt 2 : ℝ) * ((1 - Real.arctan 1) * (2 * Real.sqrt 2 / (3 * Real.pi))) =
        (1 - Real.arctan 1) * 2 / (3 * Real.pi))
  rw [mul_right_comm, hcomplex]; ring

private lemma Lp_coeFn_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (s : Finset ℕ) (f : ℕ → Lp E 2 μ) :
    ((∑ n ∈ s, f n : Lp E 2 μ) : α → E) =ᵐ[μ] fun k => ∑ n ∈ s, (f n : α → E) k := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]
             filter_upwards [Lp.coeFn_zero E 2 μ] with k hk; rw [hk, Pi.zero_apply]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ n ∈ s, f n), ih] with k hadd hs
    rw [hadd, Pi.add_apply, hs]

private lemma spatialFourierLp_altBlockL2_eq_sum (L : ℕ) :
    spatialFourierLp (altBlockL2 L) =
      ∑ n ∈ Finset.range L, (((-1 : ℝ) ^ n : ℝ) : ℂ) • fourierLp (T := 2 * Real.pi) 2 (n : ℤ) := by
  rw [spatialFourierLp_def]
  have htc : toComplexL2 (altBlockL2 L) =
      ∑ n ∈ Finset.range L, (((-1 : ℝ) ^ n : ℝ) : ℂ) • (lp.single 2 (n : ℤ) (1 : ℂ) : L2SeqC) := by
    dsimp [altBlockL2]; rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, ← Complex.coe_smul]; congr 1; ext k
    rw [toComplexL2_apply, lp.single_apply, lp.single_apply]
    by_cases hkn : k = (n : ℤ) <;> simp [hkn]
  rw [htc, map_sum]; exact Finset.sum_congr rfl fun n _ => by
    rw [map_smul, HilbertBasis.repr_symm_single, coe_fourierBasis]

private lemma re_alt_mul_fourier_ge_half {L : ℕ} (hL : 0 < L) {n : ℕ} (hn : n < L)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi - 1 / (2 * (L : ℝ))) (Real.pi + 1 / (2 * (L : ℝ)))) :
    (1 / 2 : ℝ) ≤
      ((((-1 : ℝ) ^ n : ℝ) : ℂ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re := by
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [Real.pi_pos.ne']
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  have hcos : (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * θ) = Real.cos ((n : ℝ) * (θ - Real.pi)) := by
    rw [show (n : ℝ) * (θ - Real.pi) = (n : ℝ) * θ - (n : ℝ) * Real.pi by ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero, mul_comm]
  rw [hcos, ← Real.cos_abs ((n : ℝ) * (θ - Real.pi))]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have habs_θ : |θ - Real.pi| ≤ 1 / (2 * (L : ℝ)) :=
    abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have habs : |(n : ℝ) * (θ - Real.pi)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have h12 : (n : ℝ) * |θ - Real.pi| ≤ (L : ℝ) * (1 / (2 * (L : ℝ))) :=
      mul_le_mul (by exact_mod_cast hn.le) habs_θ (abs_nonneg _) (by positivity)
    rw [show (L : ℝ) * (1 / (2 * (L : ℝ))) = 1 / 2 by field_simp [hL_pos.ne']] at h12
    linarith [Real.pi_gt_three]
  exact Real.cos_pi_div_three.symm.trans_le
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs)

private def arcNearPi (L : ℕ) : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
    Set.Ioo (Real.pi - 1 / (2 * (L : ℝ))) (Real.pi + 1 / (2 * (L : ℝ)))

private lemma spatialFourierLp_altBlockL2_lower_ae {L : ℕ} (hL : 0 < L) :
    ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      k ∈ arcNearPi L → ((L : ℝ) / 2) ≤ ‖spatialFourierLp (altBlockL2 L) k‖ := by
  let f : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := fun n =>
    (((-1 : ℝ) ^ n : ℝ) : ℂ) • fourierLp (T := 2 * Real.pi) 2 (n : ℤ)
  have hae_nat : ∀ n : ℕ, ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      (f n : AddCircle (2 * Real.pi) → ℂ) k = (((-1 : ℝ) ^ n : ℝ) : ℂ) * fourier (n : ℤ) k := by
    intro n
    filter_upwards [Lp.coeFn_smul (((-1 : ℝ) ^ n : ℝ) : ℂ)
        (fourierLp (T := 2 * Real.pi) 2 (n : ℤ)),
      coeFn_fourierLp (T := 2 * Real.pi) 2 (n : ℤ)] with k h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp_coeFn_sum (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (Finset.range L) f, ae_all_iff.mpr hae_nat] with k hk_sum hk_terms hk_arc
  rcases hk_arc with ⟨θ, hθ, rfl⟩; rw [spatialFourierLp_altBlockL2_eq_sum]
  change ((L : ℝ) / 2) ≤ ‖((∑ n ∈ Finset.range L, f n : Lp ℂ 2 _) : _ → ℂ) _‖
  rw [hk_sum, Finset.sum_congr rfl fun n _ => hk_terms n]
  calc (L : ℝ) / 2 = ∑ _n ∈ Finset.range L, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ Finset.range L,
        ((((-1 : ℝ) ^ n : ℝ) : ℂ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re :=
        Finset.sum_le_sum fun n hn => re_alt_mul_fourier_ge_half hL (Finset.mem_range.mp hn) hθ
    _ = (∑ n ∈ Finset.range L,
        (((-1 : ℝ) ^ n : ℝ) : ℂ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))).re :=
        (Complex.re_sum _ _).symm
    _ ≤ ‖∑ n ∈ Finset.range L,
        (((-1 : ℝ) ^ n : ℝ) : ℂ) * fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))‖ :=
        Complex.re_le_norm _

private lemma not_ae_le_of_pos_on_arc {B : ℝ}
    (hB : B < ((1 - Real.arctan 1) * 2 / (3 * Real.pi)) * (3000 / 2)) :
    ¬ (∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      ‖jointFourierCoeff 2 (fixedPointOp 2 0 saturableConvexPotential (altStepState 3000)) 1 k‖ ≤
        B) := by
  intro hle
  have hU_pos : 0 < AddCircle.haarAddCircle (T := 2 * Real.pi) (arcNearPi 3000) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measure_pos AddCircle.haarAddCircle
      ⟨(Real.pi : AddCircle (2 * Real.pi)), Real.pi, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hae_coeff := jointFourierCoeff_fixedPointOp_altStepState 3000
  have hae_smul := Lp.coeFn_smul
    (-Complex.I * (((1 - Real.arctan 1) * 2 / (3 * Real.pi) : ℝ) : ℂ))
    (spatialFourierLp (altBlockL2 3000))
  have hc_pos : 0 ≤ (1 - Real.arctan 1) * 2 / (3 * Real.pi) := by
    rw [Real.arctan_one]; have hpi : 0 ≤ 1 - Real.pi / 4 := by linarith [Real.pi_lt_four]
    positivity
  have hnotin : ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle, k ∉ arcNearPi 3000 := by
    filter_upwards [hle, hae_smul,
      spatialFourierLp_altBlockL2_lower_ae (L := 3000) (by norm_num)] with k hkb hks hkl hk_mem
    have heq_k : ‖jointFourierCoeff 2
        (fixedPointOp 2 0 saturableConvexPotential (altStepState 3000)) 1 k‖ =
        ((1 - Real.arctan 1) * 2 / (3 * Real.pi)) * ‖spatialFourierLp (altBlockL2 3000) k‖ := by
      rw [hae_coeff, hks, Pi.smul_apply, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hc_pos]
    rw [heq_k] at hkb
    have hmul := mul_le_mul_of_nonneg_left (hkl hk_mem) hc_pos
    rw [Nat.cast_ofNat] at hmul; linarith
  exact hU_pos.ne' (by simpa [ae_iff] using hnotin)

/-- **Erratum Counterexample 6a (`eq:FcN`, `main.tex:312-317`)**: At `Ω = 2`, `κ = 0`, `m = 1`,
and `V = saturableConvexPotential`, the state `q = altStepState 3000` violates the claimed
pointwise Fourier bound in `eq:FcN` on a set of positive Haar measure near `k = π`. -/
theorem counterexample_FcN_pointwise_fail :
    ∃ q : ZeroMeanPeriodicL2 2,
      ¬ (∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
        ‖jointFourierCoeff 2 (fixedPointOp 2 0 saturableConvexPotential q) 1 k‖ ^ 2 ≤
          normX0Sq 2 (nemitskiiOp 2 saturableConvexPotential q) /
            ((1 : ℝ) ^ 4 * ((2 : ℝ) ^ 2 - (1 + 4 * 0)) ^ 2)) := by
  refine ⟨altStepState 3000, fun hle => ?_⟩
  have hN : normX0Sq 2 (nemitskiiOp 2 saturableConvexPotential (altStepState 3000)) =
      (1 - Real.arctan 1) ^ 2 * 3000 := by
    rw [nemitskiiOp_altStepState, normX0Sq_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, ← normX0Sq_eq_norm_sq, normX0Sq_altStepState]; ring
  set B : ℝ := (1 - Real.arctan 1) * Real.sqrt (1000 / 3)
  have hc_pos : 0 < 1 - Real.arctan 1 := by rw [Real.arctan_one]; linarith [Real.pi_lt_four]
  have hB_sq : B ^ 2 = normX0Sq 2 (nemitskiiOp 2 saturableConvexPotential (altStepState 3000)) /
      ((1 : ℝ) ^ 4 * ((2 : ℝ) ^ 2 - (1 + 4 * 0)) ^ 2) := by
    rw [hN]; dsimp [B]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hle_B : ∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      ‖jointFourierCoeff 2 (fixedPointOp 2 0 saturableConvexPotential (altStepState 3000)) 1 k‖ ≤
        B := hle.mono fun k hk => by
    rw [← hB_sq] at hk
    exact (abs_le_of_sq_le_sq' hk (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))).2
  have hlt : B < ((1 - Real.arctan 1) * 2 / (3 * Real.pi)) * (3000 / 2) := by
    rw [show ((1 - Real.arctan 1) * 2 / (3 * Real.pi)) * (3000 / 2) =
      (1 - Real.arctan 1) * (1000 / Real.pi) by ring]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    rw [Real.sqrt_lt' (by positivity), div_pow,
      div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  exact not_ae_le_of_pos_on_arc hlt hle_B

/-- **Erratum Counterexample 6b (`eq:range`, `main.tex:329-338`)**: At `Ω = 2`, `κ = 0`, `m = 1`,
`V = saturableConvexPotential`, and energy level `E = 1500` (`‖q‖_{X^0}^2 ≤ 2 E`), the state
`q = altStepState 3000` maps under `fixedPointOp` outside the claimed invariant set `Y^0`
(`‖jointFourierCoeff 2 (S q) 1 k‖ > M / 1^2` on a positive-measure neighborhood of `k = π`). -/
theorem counterexample_fixedPointOp_not_subset_Y0 :
    ∃ q : ZeroMeanPeriodicL2 2, ∃ E : ℝ, 0 < E ∧ normX0Sq 2 q ≤ 2 * E ∧
      ¬ (∀ᵐ k : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
        ‖jointFourierCoeff 2 (fixedPointOp 2 0 saturableConvexPotential q) 1 k‖ ≤
          Real.sqrt (2 * (1 + (2 : ℝ) ^ 2) * E) / ((2 : ℝ) ^ 2 - (1 + 4 * 0)) / (1 : ℝ) ^ 2) := by
  refine ⟨altStepState 3000, 1500, by norm_num, by rw [normX0Sq_altStepState]; norm_num, ?_⟩
  have hsq : Real.sqrt (2 * (1 + (2 : ℝ) ^ 2) * 1500) < 126 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlhs : Real.sqrt (2 * (1 + (2 : ℝ) ^ 2) * 1500) / ((2 : ℝ) ^ 2 - (1 + 4 * 0)) /
      (1 : ℝ) ^ 2 < 42 := by
    rw [show ((2 : ℝ) ^ 2 - (1 + 4 * 0)) = 3 by norm_num, one_pow, div_one]
    exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)
  have hrhs : 42 < ((1 - Real.arctan 1) * 2 / (3 * Real.pi)) * (3000 / 2) := by
    rw [Real.arctan_one, show ((1 - Real.pi / 4) * 2 / (3 * Real.pi)) * (3000 / 2) =
      (1 - Real.pi / 4) * 1000 / Real.pi by ring]
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
  exact not_ae_le_of_pos_on_arc (hlhs.trans hrhs)

end
end
end Papers.arxiv_2011_09738
