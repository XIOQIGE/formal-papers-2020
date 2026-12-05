module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Francesc Aràndiga, Dionisio F. Yáñez, "General adaptive rational interpolation with maximum
   order close to discontinuities", arXiv:2010.00867 (v1), https://arxiv.org/abs/2010.00867, DOI:
   https://doi.org/10.1016/j.amc.2021.126795. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2010_00867.AdaptiveRationalWeights

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Order-6 and Order-8 Specializations, Printed-Formula Counterexamples, and Numerical Benchmarks

Concrete `r = 3` (sixth-order) and `r = 4` (eighth-order) specializations of the adaptive rational
point-value interpolation scheme, explicit optimal-weight vectors and jump-indicator matrices,
complete weight-asymptotic tables, progressive midpoint accuracy bounds, counterexamples to two
printed statement discrepancies, and benchmark instantiations for F. Aràndiga and D. F. Yáñez,
*General adaptive rational interpolation with maximum order close to discontinuities*
(`arXiv:2010.00867v1`).

## Main declarations

* `Papers.arxiv_2010_00867.adaptiveRationalAlpha_r3_zero`,
  `Papers.arxiv_2010_00867.adaptiveRationalAlpha_r3_one`,
  `Papers.arxiv_2010_00867.adaptiveRationalAlpha_r3_two`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_r3_eq`,
  `Papers.arxiv_2010_00867.optimalWeightVec_r3`,
  `Papers.arxiv_2010_00867.adaptiveWeightMatrix_r3`: explicit `r = 3` weight and matrix identities.
* `Papers.arxiv_2010_00867.adaptiveRationalWeight_r3_smooth_isBigO` through
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_r3_rightAdj_t5_isBigO`,
  `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_r3_rightAdjJump_printed`: `r = 3` weight
  regimes (`t = 5` and general `t`) and `[x_j, x_{j+1}]` counterexample.
* `Papers.arxiv_2010_00867.adaptiveRationalApprox_r3_smooth_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_r3_outerJump_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_r3_adjJump_isBigO` (and `_open_isBigO` variants).
* `Papers.arxiv_2010_00867.optimalWeightVec_r4`, `Papers.arxiv_2010_00867.adaptiveWeightMatrix_r4`,
  and `Papers.arxiv_2010_00867.adaptiveRationalWeight_r4_smooth_isBigO` through
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_r4_leftOuter_open_isBigO`: `r = 4` matrix and
  table.
* `Papers.arxiv_2010_00867.adaptiveRationalApprox_r4_smooth_isBigO` through
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_r4_adjJump_open_isBigO`,
  `Papers.arxiv_2010_00867.not_adaptiveRationalApprox_r4_isBigO_pow7_of_jump_one_two`.
* `Papers.arxiv_2010_00867.empiricalOrder`, `Papers.arxiv_2010_00867.empiricalOrder_exact_power`,
  `Papers.arxiv_2010_00867.exampleFun1`, `Papers.arxiv_2010_00867.exampleFun2`, and `r = 3, 4`
  benchmarks.

## Source correspondence

* Section 3.1, Eqs. (14)–(20) and Theorem 3.1, lines 464–684: `r = 3` weights, matrix, asymptotics
  (Eqs. (17)–(19)), and `O(h^6)`–`O(h^4)` accuracy.
* Section 4.1, Corollary 4.7 and Corollary 4.8 / Eq. (32), lines 1010–1166: `r = 4` matrix, vector,
  seven-row weight table, and `O(h^8)`–`O(h^5)` progressive accuracy.
* Section 5, Eq. (33), lines 1168–1210: empirical convergence order and benchmark functions
  `f_1, f_2`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on source conventions and printed-text
discrepancies:

* Section 3.1, Eq. (19) (lines 560–568) prints `\omega_2 = 1 + O(h^t)` for `[x_j, x_{j+1}]` or
  `[x_{j-2}, x_{j-1}]`; on `[x_j, x_{j+1}]` instead `\omega_0 = 1 + O(h^t)` and
  `\omega_1, \omega_2 = O(h^t)` (line 678), verified in
  `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_r3_rightAdjJump_printed`.
* Section 4.1, Corollary 4.8 / Eq. (32) (lines 1160–1161) transpose `[x_{j+1}, x_{j+2}]` (`O(h^6)`)
  and `[x_{j+2}, x_{j+3}]` (`O(h^7)`); see
  `Papers.arxiv_2010_00867.not_adaptiveRationalApprox_r4_isBigO_pow7_of_jump_one_two`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2010_00867

section PrivateHelpers
private lemma adaptiveWeightMatrix_apply_eq (r : ℕ) (k : Fin r) (idx : Fin (2 * (r - 1))) :
    adaptiveWeightMatrix r k idx = if idx.1 < r - 1 then
      optimalWeight r (2 * r - 2 - idx.1) (r - 2 - idx.1) k.1
      else optimalWeight r (r + (idx.1 - (r - 1))) (r - 1) k.1 := by
  by_cases hlt : idx.1 < r - 1
  · rw [adaptiveWeightMatrix_apply_of_lt r k idx hlt, adaptiveWeightMatrixLeft_apply,
      ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
  · rw [adaptiveWeightMatrix_apply_of_ge r k idx (Nat.le_of_not_lt hlt),
      adaptiveWeightMatrixRight_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp hlt]
private lemma cell_congr {f : ℝ → ℝ} {x_d : ℝ} {x₀ : ℝ → ℝ} {ia₁ ib₁ ia₂ ib₂ : ℝ → ℤ}
    (ha : ∀ h, ia₁ h = ia₂ h) (hb : ∀ h, ib₁ h = ib₂ h) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (ia₁ h); let b := gridNode (x₀ h) h (ib₁ h)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (ia₂ h); let b := gridNode (x₀ h) h (ib₂ h)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b :=
  hcell.mono fun h hh ↦ by simpa only [ha h, hb h] using hh
private lemma cell_of_open {f : ℝ → ℝ} {A B x_d : ℝ} {n : ℕ} {x₀ : ℝ → ℝ} {ia ib : ℝ → ℤ}
    (hab : ∀ h, ib h = ia h + 1) (hf : HasIsolatedStencilJump f A B x_d n)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (ia h)) (gridNode (x₀ h) h (ib h))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (ia h); let b := gridNode (x₀ h) h (ib h)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
        ContinuousWithinAt f (Set.Ici b) b := by
  have hxd := (hasIsolatedStencilJump_iff.mp hf).2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hxd.1) (sub_pos.mpr hxd.2)), hopen]
    with h ⟨_, hhδ⟩ hx
  have hspan : gridNode (x₀ h) h (ib h) - gridNode (x₀ h) h (ia h) = h := by
    rw [hab h, gridNode_sub_gridNode]; push_cast; ring
  exact hf.continuousWithinAt_of_mem_Ioo (by linarith [hhδ.trans_le (min_le_left _ _), hx.2])
    (by linarith [hhδ.trans_le (min_le_right _ _), hx.1]) hx
private lemma smooth_sub_congr {A B : ℝ} {x₀ : ℝ → ℝ} {ia₁ ib₁ ia₂ ib₂ : ℝ → ℤ}
    (ha : ∀ h, ia₁ h = ia₂ h) (hb : ∀ h, ib₁ h = ib₂ h) (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (ia₁ h)) (gridNode (x₀ h) h (ib₁ h)) ⊆ Set.Icc A B) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (ia₂ h)) (gridNode (x₀ h) h (ib₂ h)) ⊆ Set.Icc A B :=
  hsub.mono fun h hh ↦ by simpa only [ha h, hb h] using hh
private lemma w_sub {f : ℝ → ℝ} {r t k a b : ℕ} {c : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hw : (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k - optimalWeight r a b k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) (hc : optimalWeight r a b k = c) :
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k - c) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
  hc ▸ hw
private lemma opt_self_one {r k : ℕ} (hk : k < r) : optimalWeight r r k k = 1 := by
  rw [optimalWeight_self]; simp [hk]
private lemma hasIsolatedStencilJump_zero_of_branches {f f_L f_R : ℝ → ℝ} {A B : ℝ} (n : ℕ)
    (hA : A < 0) (hB : 0 < B) (hfL : ContDiff ℝ n f_L) (hfR : ContDiff ℝ n f_R)
    (hne : f_L 0 ≠ f_R 0) (hL : ∀ x < 0, f x = f_L x) (hR : ∀ x > 0, f x = f_R x)
    (h0 : f 0 = f_L 0 ∨ f 0 = f_R 0) : HasIsolatedStencilJump f A B 0 n :=
  hasIsolatedStencilJump_iff.mpr ⟨hA.trans hB, ⟨hA, hB⟩, f_L, f_R, hfL.contDiffOn, hfR.contDiffOn,
    hne, fun x hx ↦ hL x hx.2, fun x hx ↦ hR x hx.1, h0⟩
private lemma symm_jump_approx_isBigO {f : ℝ → ℝ} {A B x_d : ℝ} {r l₀ : ℕ} {x₀ : ℝ → ℝ}
    {j iaL iaR : ℝ → ℤ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hL_idx : ∀ h, iaL h = j h - (l₀ : ℤ) - 1) (hR_idx : ∀ h, iaR h = j h + (l₀ : ℤ) - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀))
    (hcell : (∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (iaL h)
        let b := gridNode (x₀ h) h (j h - (l₀ : ℤ))
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (iaR h)
        let b := gridNode (x₀ h) h (j h + (l₀ : ℤ))
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
      f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] 0] fun h ↦ h ^ (r + l₀) :=
  hcell.elim (fun hL ↦ adaptiveRationalApprox_leftJump_isBigO hl₁ hlr hf (cell_congr hL_idx
      (fun _ ↦ rfl) hL)) fun hR ↦ adaptiveRationalApprox_rightJump_isBigO hl₁ hlr hf
      (cell_congr hR_idx (fun _ ↦ rfl) hR)
end PrivateHelpers

/-! ### 1. Section 3.1: Order-6 (`r = 3`) Weights and Progressive Accuracy -/

section OrderSix
/-- Explicit formula for the unnormalized sixth-order (`r = 3`) adaptive weight `\alpha_0`. -/
theorem adaptiveRationalAlpha_r3_zero (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) :
    adaptiveRationalAlpha f x₀ h j 3 t 0 = 3 / 16 + (h ^ t)⁻¹ *
      ((3 / 8) * cellJumpIndicator f x₀ h j t 2 + cellJumpIndicator f x₀ h j t 1) := by
  obtain ⟨h50, _, _, h410, _, _, _⟩ := optimalWeight_r3_values
  rw [adaptiveRationalAlpha_def, show 2 * 3 - 1 = 5 from rfl, show 3 - 1 = 2 from rfl,
    show Finset.Ico (0 + 1) 3 = {1, 2} from by decide, Finset.sum_pair (by decide),
    Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, h50, show 3 + 1 - 1 = 3 from rfl,
    show 1 - 1 = 0 from rfl, optimalWeight_self 3 0 0,
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn), show 3 + 2 - 1 = 4 from rfl,
    show 2 - 1 = 1 from rfl, h410]; push_cast; ring
/-- Explicit formula for the unnormalized sixth-order (`r = 3`) adaptive weight `\alpha_1`. -/
theorem adaptiveRationalAlpha_r3_one (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) :
    adaptiveRationalAlpha f x₀ h j 3 t 1 = 5 / 8 + (h ^ t)⁻¹ *
      ((5 / 8) * cellJumpIndicator f x₀ h j t 2 +
        (5 / 8) * cellJumpIndicator f x₀ h j t (-2)) := by
  obtain ⟨_, h51, _, _, h411, h421, _⟩ := optimalWeight_r3_values
  rw [adaptiveRationalAlpha_def, show 2 * 3 - 1 = 5 from rfl, show 3 - 1 = 2 from rfl,
    show Finset.Ico (1 + 1) 3 = {2} from by decide, Finset.sum_singleton, Finset.range_one,
    Finset.sum_singleton, h51, show 3 + 2 - 1 = 4 from rfl, show 2 - 1 = 1 from rfl, h411,
    h421]; push_cast; ring
/-- Explicit formula for the unnormalized sixth-order (`r = 3`) adaptive weight `\alpha_2`. -/
theorem adaptiveRationalAlpha_r3_two (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) :
    adaptiveRationalAlpha f x₀ h j 3 t 2 = 3 / 16 + (h ^ t)⁻¹ *
      ((3 / 8) * cellJumpIndicator f x₀ h j t (-2) + cellJumpIndicator f x₀ h j t (-1)) := by
  obtain ⟨_, _, h52, _, _, _, h422⟩ := optimalWeight_r3_values
  rw [adaptiveRationalAlpha_def, show 2 * 3 - 1 = 5 from rfl, show 3 - 1 = 2 from rfl,
    Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_range_one, h52, show 2 * 3 - 0 - 2 = 4 from rfl, h422,
    show 2 * 3 - 1 - 2 = 3 from rfl, optimalWeight_self 3 2 2,
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn), Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, show (-(3 : ℤ) + 1 + 0) = -2 from rfl,
    show (-(3 : ℤ) + 1 + 1) = -1 from rfl]; ring
/-- Normalization `\omega_k = \alpha_k / (\alpha_0 + \alpha_1 + \alpha_2)` for `r = 3`. -/
theorem adaptiveRationalWeight_r3_eq (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t k : ℕ) :
    adaptiveRationalWeight f x₀ h j 3 t k = adaptiveRationalAlpha f x₀ h j 3 t k /
      (adaptiveRationalAlpha f x₀ h j 3 t 0 + adaptiveRationalAlpha f x₀ h j 3 t 1 +
        adaptiveRationalAlpha f x₀ h j 3 t 2) := by
  rw [adaptiveRationalWeight_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
/-- Explicit centered optimal-weight vector `\mathbb{O}^3 = (3 / 16, 5 / 8, 3 / 16)` for `r = 3`. -/
theorem optimalWeightVec_r3 : optimalWeightVec 3 = ![3 / 16, 5 / 8, 3 / 16] := by
  obtain ⟨h0, h1, h2, _, _, _, _⟩ := optimalWeight_r3_values
  ext k; fin_cases k <;> simp [optimalWeightVec_apply, h0, h1, h2]
/-- Explicit `3 × 4` jump-indicator coefficient matrix `(A^3 \mid \tilde{A}^3)` for `r = 3`. -/
theorem adaptiveWeightMatrix_r3 : adaptiveWeightMatrix 3 =
    Matrix.of ![![3 / 8, 1, 0, 0], ![5 / 8, 0, 0, 5 / 8], ![0, 0, 1, 3 / 8]] := by
  obtain ⟨_, _, _, h410, h411, h421, h422⟩ := optimalWeight_r3_values
  ext k idx; fin_cases k <;> fin_cases idx <;>
    simp only [adaptiveWeightMatrix_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;>
    norm_num [optimalWeight_self, optimalWeight_eq_zero_of_gt, optimalWeight_eq_zero_of_lt,
      h410, h411, h421, h422]

section OrderSixWeights
variable {f : ℝ → ℝ} {A B x_d : ℝ} {t : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
/-- Smooth-stencil `O(h^t)` weight asymptotics for `r = 3`. -/
theorem adaptiveRationalWeight_r3_smooth_isBigO (hAB : A < B) (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] 0, Set.Icc (gridNode (x₀ h) h (j h - 3))
      (gridNode (x₀ h) h (j h + 2)) ⊆ Set.Icc A B) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0 - 3 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2 - 3 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨h0, h1, h2, _, _, _, _⟩ := optimalWeight_r3_values
  have hs := adaptiveRationalWeight_smooth_isBigO (r := 3) (t := t) (by omega) hAB hf
    (smooth_sub_congr (fun _ ↦ rfl) (fun _ ↦ by omega) hsub)
  exact ⟨w_sub (hs 0 (by omega)) h0, w_sub (hs 1 (by omega)) h1, w_sub (hs 2 (by omega)) h2⟩
/-- Specialization of `adaptiveRationalWeight_r3_smooth_isBigO` to `t = 5`. -/
theorem adaptiveRationalWeight_r3_smooth_t5_isBigO (hAB : A < B)
    (hf : ContDiffOn ℝ 1 f (Set.Icc A B)) (hsub : ∀ᶠ h in 𝓝[>] 0,
      Set.Icc (gridNode (x₀ h) h (j h - 3)) (gridNode (x₀ h) h (j h + 2)) ⊆ Set.Icc A B) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 0 - 3 / 16) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 2 - 3 / 16) =O[𝓝[>] 0] fun h ↦ h ^ 5 :=
  adaptiveRationalWeight_r3_smooth_isBigO hAB hf hsub
/-- Weight asymptotics for `r = 3` when `f` has an isolated jump in `[x_{j-3}, x_{j-2}]` (`Icc`). -/
theorem adaptiveRationalWeight_r3_leftOuter_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 3)
      let b := gridNode (x₀ h) h (j h - 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_leftJump_isBigO (r := 3) (l₀ := 2) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨hlo 0 (by omega), w_sub (hhi 1 (by omega) (by omega)) optimalWeight_r3_values.2.2.2.2.2.1,
    w_sub (hhi 2 (by omega) (by omega)) optimalWeight_r3_values.2.2.2.2.2.2⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r3_leftOuter_isBigO` (`(x_{j-3}, x_{j-2})`). -/
theorem adaptiveRationalWeight_r3_leftOuter_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 3))
      (gridNode (x₀ h) h (j h - 2))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r3_leftOuter_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Specialization of `adaptiveRationalWeight_r3_leftOuter_isBigO` to `t = 5`. -/
theorem adaptiveRationalWeight_r3_leftOuter_t5_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 3)
      let b := gridNode (x₀ h) h (j h - 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 0) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 2 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ 5 :=
  adaptiveRationalWeight_r3_leftOuter_isBigO hf hcell
/-- Weight asymptotics for `r = 3` when `f` has an isolated jump in `[x_{j+1}, x_{j+2}]` (`Icc`). -/
theorem adaptiveRationalWeight_r3_rightOuter_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h + 1)
      let b := gridNode (x₀ h) h (j h + 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_rightJump_isBigO (r := 3) (l₀ := 2) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨w_sub (hlo 0 (by omega)) optimalWeight_r3_values.2.2.2.1,
    w_sub (hlo 1 (by omega)) optimalWeight_r3_values.2.2.2.2.1, hhi 2 (by omega) (by omega)⟩
/-- Open-cell version of `adaptiveRationalWeight_r3_rightOuter_isBigO` (`(x_{j+1}, x_{j+2})`). -/
theorem adaptiveRationalWeight_r3_rightOuter_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 1))
      (gridNode (x₀ h) h (j h + 2))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r3_rightOuter_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Specialization of `adaptiveRationalWeight_r3_rightOuter_isBigO` to `t = 5`. -/
theorem adaptiveRationalWeight_r3_rightOuter_t5_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h + 1)
      let b := gridNode (x₀ h) h (j h + 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 0 - 3 / 8) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 1 - 5 / 8) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 2) =O[𝓝[>] 0] fun h ↦ h ^ 5 :=
  adaptiveRationalWeight_r3_rightOuter_isBigO hf hcell
/-- Weight asymptotics for `r = 3` when `f` has an isolated jump in `[x_{j-2}, x_{j-1}]` (`Icc`). -/
theorem adaptiveRationalWeight_r3_leftAdj_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 2)
      let b := gridNode (x₀ h) h (j h - 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_leftJump_isBigO (r := 3) (l₀ := 1) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨hlo 0 (by omega), hlo 1 (by omega),
    w_sub (hhi 2 (by omega) (by omega)) (opt_self_one (by omega))⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r3_leftAdj_isBigO` (`(x_{j-2}, x_{j-1})`). -/
theorem adaptiveRationalWeight_r3_leftAdj_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 2))
      (gridNode (x₀ h) h (j h - 1))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r3_leftAdj_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Specialization of `adaptiveRationalWeight_r3_leftAdj_isBigO` to `t = 5`. -/
theorem adaptiveRationalWeight_r3_leftAdj_t5_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 2)
      let b := gridNode (x₀ h) h (j h - 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 0) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 1) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 2 - 1) =O[𝓝[>] 0] fun h ↦ h ^ 5 :=
  adaptiveRationalWeight_r3_leftAdj_isBigO hf hcell
/-- Weight asymptotics for `r = 3` when `f` has an isolated jump in `[x_j, x_{j+1}]` (`Icc`). -/
theorem adaptiveRationalWeight_r3_rightAdj_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h); let b := gridNode (x₀ h) h (j h + 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_rightJump_isBigO (r := 3) (l₀ := 1) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨w_sub (hlo 0 (by omega)) (opt_self_one (by omega)), hhi 1 (by omega) (by omega),
    hhi 2 (by omega) (by omega)⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r3_rightAdj_isBigO` (`(x_j, x_{j+1})`). -/
theorem adaptiveRationalWeight_r3_rightAdj_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h))
      (gridNode (x₀ h) h (j h + 1))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 0 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r3_rightAdj_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Specialization of `adaptiveRationalWeight_r3_rightAdj_isBigO` to `t = 5`. -/
theorem adaptiveRationalWeight_r3_rightAdj_t5_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h); let b := gridNode (x₀ h) h (j h + 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 0 - 1) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 1) =O[𝓝[>] 0] fun h ↦ h ^ 5) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 3 5 2) =O[𝓝[>] 0] fun h ↦ h ^ 5 :=
  adaptiveRationalWeight_r3_rightAdj_isBigO hf hcell
end OrderSixWeights

/-- Refutes applying `\omega_2 = 1 + O(h^5)` to `[x_j, x_{j+1}]`: for `f(x) = if x ≤ 0 then 0 else
1` with `x₀(h) = -(1 / 2) * h` and `j = 0` (`0 ∈ (x_0, x_1)`), `\omega_2 - 1` tends to `-1` and is
not `O(h^5)`. -/
theorem not_adaptiveRationalWeight_r3_rightAdjJump_printed :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
    let x₀ : ℝ → ℝ := fun h ↦ -(1 / 2 : ℝ) * h
    HasIsolatedStencilJump f (-1 / 2) (1 / 2) 0 6 ∧
      (∀ᶠ h in 𝓝[>] 0, (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h 0) (gridNode (x₀ h) h (0 + 1))) ∧
      Filter.Tendsto (fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 3 5 2 - 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) ∧
      ¬((fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 3 5 2 - 1) =O[𝓝[>] 0] fun h ↦ h ^ 5) := by
  dsimp only; set f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
  set x₀ : ℝ → ℝ := fun h ↦ -(1 / 2 : ℝ) * h
  have hf : HasIsolatedStencilJump f (-1 / 2) (1 / 2) 0 6 :=
    hasIsolatedStencilJump_zero_of_branches 6 (by norm_num) (by norm_num) contDiff_const
      contDiff_const (by norm_num) (fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx.le hn)
      (fun x hx ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hx))
      (Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn))
  have hopen : ∀ᶠ h in 𝓝[>] 0,
      (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h 0) (gridNode (x₀ h) h (0 + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh; rw [Set.mem_Ioi] at hh
    simp only [gridNode_apply, x₀]; push_cast; exact ⟨by linarith, by linarith⟩
  have hω2 := (adaptiveRationalWeight_r3_rightAdj_open_isBigO (t := 5) (j := fun _ ↦ 0)
    (hf.of_le (by omega)) hopen).2.2
  have hpow_lim : Filter.Tendsto (fun h : ℝ ↦ h ^ 5) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by positivity : 5 ≠ 0)] using
      ((continuous_pow 5).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto (fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 3 5 2 - 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
    simpa only [zero_sub] using (hω2.trans_tendsto hpow_lim).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨hf, hopen, htend, fun hbigO ↦ ?_⟩
  have heq := tendsto_nhds_unique htend (hbigO.trans_tendsto hpow_lim); norm_num at heq

section OrderSixAccuracy
variable {f : ℝ → ℝ} {A B x_d : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
/-- Sixth-order smooth-zone accuracy for `r = 3, t = 5` when `[x_{j-3}, x_{j+2}] ⊆ [A, B]`. -/
theorem adaptiveRationalApprox_r3_smooth_isBigO (hAB : A < B) (hf : ContDiffOn ℝ 6 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] 0, Set.Icc (gridNode (x₀ h) h (j h - 3))
      (gridNode (x₀ h) h (j h + 2)) ⊆ Set.Icc A B) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 3 5 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 6 := adaptiveRationalApprox_smooth_isBigO (r := 3) (by omega) hAB hf
  (smooth_sub_congr (fun _ ↦ rfl) (fun _ ↦ by omega) hsub)
/-- Fifth-order accuracy (`r = 3, t = 5`, `Icc`) on `[x_{j-3}, x_{j-2}]` or `[x_{j+1}, x_{j+2}]`. -/
theorem adaptiveRationalApprox_r3_outerJump_isBigO (hf : HasIsolatedStencilJump f A B x_d 5)
    (hcell : (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h - 3)
        let b := gridNode (x₀ h) h (j h - 2)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h + 1); let b := gridNode (x₀ h) h (j h + 2)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 3 5 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 5 := symm_jump_approx_isBigO (r := 3) (l₀ := 2) (by omega) (by omega)
  (fun _ ↦ by omega) (fun _ ↦ by omega) hf hcell
/-- Open-cell fifth-order accuracy (`r = 3`) on `(x_{j-3}, x_{j-2})` or `(x_{j+1}, x_{j+2})`. -/
theorem adaptiveRationalApprox_r3_outerJump_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 5)
    (hopen : (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 3))
        (gridNode (x₀ h) h (j h - 2))) ∨
      (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 1))
        (gridNode (x₀ h) h (j h + 2)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 3 5 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 5 := adaptiveRationalApprox_r3_outerJump_isBigO hf
  (hopen.imp (cell_of_open (fun _ ↦ by omega) hf) (cell_of_open (fun _ ↦ by omega) hf))
/-- Fourth-order accuracy (`r = 3, t = 5`, `Icc`) on `[x_{j-2}, x_{j-1}]` or `[x_j, x_{j+1}]`. -/
theorem adaptiveRationalApprox_r3_adjJump_isBigO (hf : HasIsolatedStencilJump f A B x_d 4)
    (hcell : (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h - 2)
        let b := gridNode (x₀ h) h (j h - 1)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h); let b := gridNode (x₀ h) h (j h + 1)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 3 5 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 4 := symm_jump_approx_isBigO (r := 3) (l₀ := 1) (by omega) (by omega)
  (fun _ ↦ by omega) (fun _ ↦ by omega) hf (hcell.imp (cell_congr (fun _ ↦ rfl) (fun _ ↦ by omega))
    id)
/-- Open-cell fourth-order accuracy (`r = 3`) on `(x_{j-2}, x_{j-1})` or `(x_j, x_{j+1})`. -/
theorem adaptiveRationalApprox_r3_adjJump_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 4)
    (hopen : (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 2))
        (gridNode (x₀ h) h (j h - 1))) ∨
      (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h)) (gridNode (x₀ h) h (j h + 1)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 3 5 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 4 := adaptiveRationalApprox_r3_adjJump_isBigO hf
  (hopen.imp (cell_of_open (fun _ ↦ by omega) hf) (cell_of_open (fun _ ↦ by omega) hf))
end OrderSixAccuracy
end OrderSix

/-! ### 2. Section 4.1: Order-8 (`r = 4`) Matrix, Weight Table, and Progressive Accuracy -/

section OrderEight
/-- Explicit centered optimal-weight vector `\mathbb{O}^4 = (1 / 16, 7 / 16, 7 / 16, 1 / 16)`. -/
theorem optimalWeightVec_r4 : optimalWeightVec 4 = ![1 / 16, 7 / 16, 7 / 16, 1 / 16] := by
  obtain ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _⟩ := optimalWeight_r4_values
  ext k; fin_cases k <;> simp [optimalWeightVec_apply, h0, h1, h2, h3]
/-- Explicit `4 × 6` jump-indicator coefficient matrix `(A^4 \mid \tilde{A}^4)` for `r = 4`. -/
theorem adaptiveWeightMatrix_r4 : adaptiveWeightMatrix 4 =
    Matrix.of ![![3 / 24, 3 / 10, 1, 0, 0, 0], ![14 / 24, 7 / 10, 0, 0, 0, 7 / 24],
      ![7 / 24, 0, 0, 0, 7 / 10, 14 / 24], ![0, 0, 0, 1, 3 / 10, 3 / 24]] := by
  obtain ⟨_, _, _, _, h510, h511, h532, h533, h620, h621, h622, h631, h632, h633⟩ :=
    optimalWeight_r4_values
  ext k idx; fin_cases k <;> fin_cases idx <;>
    simp only [adaptiveWeightMatrix_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;>
    norm_num [optimalWeight_self, optimalWeight_eq_zero_of_gt, optimalWeight_eq_zero_of_lt,
      h510, h511, h532, h533, h620, h621, h622, h631, h632, h633]

section OrderEightWeights
variable {f : ℝ → ℝ} {A B x_d : ℝ} {t : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
/-- Row 1 (`\Omega = \emptyset`) of the `r = 4` weight-asymptotic table. -/
theorem adaptiveRationalWeight_r4_smooth_isBigO (hAB : A < B) (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] 0, Set.Icc (gridNode (x₀ h) h (j h - 4))
      (gridNode (x₀ h) h (j h + 3)) ⊆ Set.Icc A B) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 1 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 7 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 7 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 1 / 16) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _⟩ := optimalWeight_r4_values
  have hs := adaptiveRationalWeight_smooth_isBigO (r := 4) (t := t) (by omega) hAB hf
    (smooth_sub_congr (fun _ ↦ rfl) (fun _ ↦ by omega) hsub)
  exact ⟨w_sub (hs 0 (by omega)) h0, w_sub (hs 1 (by omega)) h1, w_sub (hs 2 (by omega)) h2,
    w_sub (hs 3 (by omega)) h3⟩
/-- Row 2 (`\Omega = [x_{j+2}, x_{j+3}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_rightOuter_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h + 2)
      let b := gridNode (x₀ h) h (j h + 3)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 3 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 14 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 7 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨_, _, _, _, _, _, _, _, h620, h621, h622, _, _, _⟩ := optimalWeight_r4_values
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_rightJump_isBigO (r := 4) (l₀ := 3) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨w_sub (hlo 0 (by omega)) h620, w_sub (hlo 1 (by omega)) h621,
    w_sub (hlo 2 (by omega)) h622, hhi 3 (by omega) (by omega)⟩
/-- Open-cell version of `adaptiveRationalWeight_r4_rightOuter_isBigO` (`(x_{j+2}, x_{j+3})`). -/
theorem adaptiveRationalWeight_r4_rightOuter_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 2))
      (gridNode (x₀ h) h (j h + 3))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 3 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 14 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 7 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_rightOuter_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Row 3 (`\Omega = [x_{j+1}, x_{j+2}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_rightMid_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h + 1)
      let b := gridNode (x₀ h) h (j h + 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 3 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 7 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨_, _, _, _, h510, h511, _, _, _, _, _, _, _, _⟩ := optimalWeight_r4_values
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_rightJump_isBigO (r := 4) (l₀ := 2) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨w_sub (hlo 0 (by omega)) h510, w_sub (hlo 1 (by omega)) h511,
    hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r4_rightMid_isBigO` (`(x_{j+1}, x_{j+2})`). -/
theorem adaptiveRationalWeight_r4_rightMid_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 1))
      (gridNode (x₀ h) h (j h + 2))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 3 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 7 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_rightMid_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Row 4 (`\Omega = [x_j, x_{j+1}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_rightAdj_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h); let b := gridNode (x₀ h) h (j h + 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_rightJump_isBigO (r := 4) (l₀ := 1) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨w_sub (hlo 0 (by omega)) (opt_self_one (by omega)), hhi 1 (by omega) (by omega),
    hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r4_rightAdj_isBigO` (`(x_j, x_{j+1})`). -/
theorem adaptiveRationalWeight_r4_rightAdj_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h))
      (gridNode (x₀ h) h (j h + 1))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_rightAdj_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Row 5 (`\Omega = [x_{j-2}, x_{j-1}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_leftAdj_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 2)
      let b := gridNode (x₀ h) h (j h - 1)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_leftJump_isBigO (r := 4) (l₀ := 1) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega),
    w_sub (hhi 3 (by omega) (by omega)) (opt_self_one (by omega))⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r4_leftAdj_isBigO` (`(x_{j-2}, x_{j-1})`). -/
theorem adaptiveRationalWeight_r4_leftAdj_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 2))
      (gridNode (x₀ h) h (j h - 1))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 1) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_leftAdj_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Row 6 (`\Omega = [x_{j-3}, x_{j-2}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_leftMid_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 3)
      let b := gridNode (x₀ h) h (j h - 2)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 7 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 3 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨_, _, _, _, _, _, h532, h533, _, _, _, _, _, _⟩ := optimalWeight_r4_values
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_leftJump_isBigO (r := 4) (l₀ := 2) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨hlo 0 (by omega), hlo 1 (by omega), w_sub (hhi 2 (by omega) (by omega)) h532,
    w_sub (hhi 3 (by omega) (by omega)) h533⟩
/-- Open-cell counterpart of `adaptiveRationalWeight_r4_leftMid_isBigO` (`(x_{j-3}, x_{j-2})`). -/
theorem adaptiveRationalWeight_r4_leftMid_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 3))
      (gridNode (x₀ h) h (j h - 2))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 7 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 3 / 10) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_leftMid_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
/-- Row 7 (`\Omega = [x_{j-4}, x_{j-3}]`) of the `r = 4` weight-asymptotic table (`Icc`). -/
theorem adaptiveRationalWeight_r4_leftOuter_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ), let a := gridNode (x₀ h) h (j h - 4)
      let b := gridNode (x₀ h) h (j h - 3)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 7 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 14 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 3 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h631, h632, h633⟩ := optimalWeight_r4_values
  obtain ⟨hlo, hhi⟩ := adaptiveRationalWeight_leftJump_isBigO (r := 4) (l₀ := 3) (by omega)
    (by omega) hf (cell_congr (fun _ ↦ by omega) (fun _ ↦ rfl) hcell)
  exact ⟨hlo 0 (by omega), w_sub (hhi 1 (by omega) (by omega)) h631,
    w_sub (hhi 2 (by omega) (by omega)) h632, w_sub (hhi 3 (by omega) (by omega)) h633⟩
/-- Open-cell version of `adaptiveRationalWeight_r4_leftOuter_isBigO` (`(x_{j-4}, x_{j-3})`). -/
theorem adaptiveRationalWeight_r4_leftOuter_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 1)
    (hopen : ∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 4))
      (gridNode (x₀ h) h (j h - 3))) :
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 0) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 1 - 7 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    ((fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 2 - 14 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t) ∧
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) 4 t 3 - 3 / 24) =O[𝓝[>] 0] fun h ↦ h ^ t :=
  adaptiveRationalWeight_r4_leftOuter_isBigO hf (cell_of_open (fun _ ↦ by omega) hf hopen)
end OrderEightWeights

section OrderEightAccuracy
variable {f : ℝ → ℝ} {A B x_d : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
/-- Eighth-order smooth-zone accuracy for `r = 4, t = 7` when `[x_{j-4}, x_{j+3}] ⊆ [A, B]`. -/
theorem adaptiveRationalApprox_r4_smooth_isBigO (hAB : A < B) (hf : ContDiffOn ℝ 8 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] 0, Set.Icc (gridNode (x₀ h) h (j h - 4))
      (gridNode (x₀ h) h (j h + 3)) ⊆ Set.Icc A B) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 8 := adaptiveRationalApprox_smooth_isBigO (r := 4) (by omega) hAB hf
  (smooth_sub_congr (fun _ ↦ rfl) (fun _ ↦ by omega) hsub)
/-- Seventh-order `Icc` accuracy (`r = 4`) on `[x_{j-4}, x_{j-3}]` or `[x_{j+2}, x_{j+3}]`. -/
theorem adaptiveRationalApprox_r4_outerJump_isBigO (hf : HasIsolatedStencilJump f A B x_d 7)
    (hcell : (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h - 4)
        let b := gridNode (x₀ h) h (j h - 3)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h + 2); let b := gridNode (x₀ h) h (j h + 3)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 7 := symm_jump_approx_isBigO (r := 4) (l₀ := 3) (by omega) (by omega)
  (fun _ ↦ by omega) (fun _ ↦ by omega) hf hcell
/-- Open-cell seventh-order accuracy (`r = 4`) on `(x_{j-4}, x_{j-3})` or `(x_{j+2}, x_{j+3})`. -/
theorem adaptiveRationalApprox_r4_outerJump_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 7)
    (hopen : (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 4))
        (gridNode (x₀ h) h (j h - 3))) ∨
      (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 2))
        (gridNode (x₀ h) h (j h + 3)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 7 := adaptiveRationalApprox_r4_outerJump_isBigO hf
  (hopen.imp (cell_of_open (fun _ ↦ by omega) hf) (cell_of_open (fun _ ↦ by omega) hf))
/-- Sixth-order accuracy (`r = 4, t = 7`, `Icc`) on `[x_{j-3}, x_{j-2}]` or `[x_{j+1}, x_{j+2}]`. -/
theorem adaptiveRationalApprox_r4_midJump_isBigO (hf : HasIsolatedStencilJump f A B x_d 6)
    (hcell : (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h - 3)
        let b := gridNode (x₀ h) h (j h - 2)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h + 1); let b := gridNode (x₀ h) h (j h + 2)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 6 := symm_jump_approx_isBigO (r := 4) (l₀ := 2) (by omega) (by omega)
  (fun _ ↦ by omega) (fun _ ↦ by omega) hf hcell
/-- Open-cell sixth-order accuracy (`r = 4`) on `(x_{j-3}, x_{j-2})` or `(x_{j+1}, x_{j+2})`. -/
theorem adaptiveRationalApprox_r4_midJump_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 6)
    (hopen : (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 3))
        (gridNode (x₀ h) h (j h - 2))) ∨
      (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + 1))
        (gridNode (x₀ h) h (j h + 2)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 6 := adaptiveRationalApprox_r4_midJump_isBigO hf
  (hopen.imp (cell_of_open (fun _ ↦ by omega) hf) (cell_of_open (fun _ ↦ by omega) hf))
/-- Fifth-order accuracy (`r = 4, t = 7`, `Icc`) on `[x_{j-2}, x_{j-1}]` or `[x_j, x_{j+1}]`. -/
theorem adaptiveRationalApprox_r4_adjJump_isBigO (hf : HasIsolatedStencilJump f A B x_d 5)
    (hcell : (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h - 2)
        let b := gridNode (x₀ h) h (j h - 1)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b) ∨
      (∀ᶠ h in 𝓝[>] 0, let a := gridNode (x₀ h) h (j h); let b := gridNode (x₀ h) h (j h + 1)
        x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
          ContinuousWithinAt f (Set.Ici b) b)) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 5 := symm_jump_approx_isBigO (r := 4) (l₀ := 1) (by omega) (by omega)
  (fun _ ↦ by omega) (fun _ ↦ by omega) hf (hcell.imp (cell_congr (fun _ ↦ rfl) (fun _ ↦ by omega))
    id)
/-- Open-cell fifth-order accuracy (`r = 4`) on `(x_{j-2}, x_{j-1})` or `(x_j, x_{j+1})`. -/
theorem adaptiveRationalApprox_r4_adjJump_open_isBigO (hf : HasIsolatedStencilJump f A B x_d 5)
    (hopen : (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - 2))
        (gridNode (x₀ h) h (j h - 1))) ∨
      (∀ᶠ h in 𝓝[>] 0, x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h)) (gridNode (x₀ h) h (j h + 1)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) 4 7 - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] 0] fun h ↦ h ^ 5 := adaptiveRationalApprox_r4_adjJump_isBigO hf
  (hopen.imp (cell_of_open (fun _ ↦ by omega) hf) (cell_of_open (fun _ ↦ by omega) hf))
end OrderEightAccuracy

private lemma stencilPoly_pow6_eval_midpoint_sub {x₀ h : ℝ} (hh : 0 < h) :
    (stencilPoly (fun x ↦ x ^ 6) x₀ h 0 5 1).eval (gridMidpoint x₀ h 0) -
      (gridMidpoint x₀ h 0) ^ 6 = -(315 / 64 : ℝ) * h ^ 6 := by
  set S : Finset ℤ := Finset.Icc (-4 : ℤ) 1
  have hS : stencilIndex 0 5 1 = S := by rw [stencilIndex_def]; rfl
  set Q : Polynomial ℝ := ∏ m ∈ S, (Polynomial.X - Polynomial.C (gridNode x₀ h m))
  set P : Polynomial ℝ := Polynomial.X ^ 6 - Q
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic S _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.degree = 6 := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic S _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have hsum : ∑ _m ∈ S, (1 : ℕ) = 6 := by decide
    simp only [Polynomial.natDegree_X_sub_C, hsum]; rfl
  have hX_monic : (Polynomial.X ^ 6 : Polynomial ℝ).Monic := Polynomial.monic_X_pow 6
  have hX_deg : (Polynomial.X ^ 6 : Polynomial ℝ).degree = 6 := Polynomial.degree_X_pow 6
  have hP_deg : P.degree < ((5 + 1 : ℕ) : WithBot ℕ) := by
    have hlt := Polynomial.degree_sub_lt_left (hX_deg.trans hQ_deg.symm) hX_monic.ne_zero
      (hX_monic.leadingCoeff.trans hQ_monic.leadingCoeff.symm); rwa [hX_deg] at hlt
  have hval_eq :
      stencilPoly (fun x ↦ x ^ 6) x₀ h 0 5 1 = stencilPoly (fun x ↦ P.eval x) x₀ h 0 5 1 := by
    rw [stencilPoly_def, stencilPoly_def, hS]
    refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
    have hQm : Q.eval (gridNode x₀ h m) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hm (by simp)
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hQm, sub_zero]
  rw [hval_eq, stencilPoly_eq_of_degree_lt hh.ne' hP_deg]
  have hprod : Q.eval (gridMidpoint x₀ h 0) = (315 / 64 : ℝ) * h ^ 6 := by
    rw [Polynomial.eval_prod,
      show S = insert (-4) (insert (-3) (insert (-2) (insert (-1) (insert 0 {1})))) from by decide]
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]; simp only [Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, gridMidpoint_apply, gridNode_apply]; push_cast; ring
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hprod]; ring

/-- Refutes the printed `O(h^7)` accuracy claim on `[x_{j+1}, x_{j+2}]` for `r = 4, t = 7`:
for `g(x) = if x ≤ 0 then x ^ 6 else x ^ 6 + 1`, `x₀(h) = -(3 / 2) * h`, and `j = 0`, `g` has an
isolated `C^8` jump at `0 ∈ (x_1, x_2)`, the six-point sub-stencil error is `-(315 / 64) * h ^ 6`,
`\hat{g}_{-1/2} - p_1^5(x_{-1/2}) = O(h^7)`, and `\hat{g}_{-1/2} - g(x_{-1/2})` is not `O(h^7)`. -/
theorem not_adaptiveRationalApprox_r4_isBigO_pow7_of_jump_one_two :
    let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then x ^ 6 else x ^ 6 + 1
    let x₀ : ℝ → ℝ := fun h ↦ -(3 / 2 : ℝ) * h
    HasIsolatedStencilJump g (-2) 2 0 8 ∧
      (∀ᶠ h in 𝓝[>] 0, (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h (0 + 1)) (gridNode (x₀ h) h (0 + 2))) ∧
      (∀ h > 0, (stencilPoly (fun x ↦ x ^ 6) (x₀ h) h 0 5 1).eval (gridMidpoint (x₀ h) h 0) -
          (gridMidpoint (x₀ h) h 0) ^ 6 = -(315 / 64 : ℝ) * h ^ 6) ∧
      ((fun h ↦ adaptiveRationalApprox g (x₀ h) h 0 4 7 -
          (stencilPoly g (x₀ h) h 0 5 1).eval (gridMidpoint (x₀ h) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 7) ∧
      ¬((fun h ↦ adaptiveRationalApprox g (x₀ h) h 0 4 7 - g (gridMidpoint (x₀ h) h 0))
          =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7) := by
  set g : ℝ → ℝ := fun x ↦ if x ≤ 0 then x ^ 6 else x ^ 6 + 1
  set x₀ : ℝ → ℝ := fun h ↦ -(3 / 2 : ℝ) * h
  have hg : HasIsolatedStencilJump g (-2) 2 0 8 :=
    hasIsolatedStencilJump_zero_of_branches 8 (by norm_num) (by norm_num) (contDiff_id.pow 6)
      ((contDiff_id.pow 6).add contDiff_const) (by norm_num)
      (fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx.le hn)
      (fun x hx ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hx))
      (Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn))
  have hopen : ∀ᶠ h in 𝓝[>] 0, (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h (0 + 1))
      (gridNode (x₀ h) h (0 + 2)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh; rw [Set.mem_Ioi] at hh
    simp only [gridNode_apply, x₀]; push_cast; exact ⟨by linarith, by linarith⟩
  have hω_pair := adaptiveRationalWeight_rightJump_open_maxOrder_isBigO (r := 4) (l₀ := 2)
    (j := fun _ ↦ 0) (by omega) (by omega) (hg.of_le (by omega)) hopen
  have hω : ∀ k < 4, (fun h ↦ adaptiveRationalWeight g (x₀ h) h 0 4 7 k - optimalWeight 4 5 1 k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7 := fun k hk ↦
    (le_or_gt k 1).elim (hω_pair.1 k) fun hgt ↦ (hω_pair.2 k hgt hk).congr_left fun _ ↦ by
      rw [optimalWeight_eq_zero_of_gt hgt, sub_zero]
  have hg_le : ∀ x : ℝ, |x| ≤ 2 → |g x| ≤ 65 := fun x hx ↦ by
    have hpow : x ^ 6 ≤ 64 := (le_abs_self _).trans ((abs_pow x 6).le.trans
      ((pow_le_pow_left₀ (abs_nonneg x) hx 6).trans_eq (by norm_num)))
    have hnn : 0 ≤ x ^ 6 := Even.pow_nonneg ⟨3, rfl⟩ x
    dsimp only [g]; split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  have hp_O1 : ∀ k < 4, (fun h ↦ (stencilPoly g (x₀ h) h 0 4 k).eval (gridMidpoint (x₀ h) h 0) -
      g (gridMidpoint (x₀ h) h 0)) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := fun k hk ↦ by
    refine Asymptotics.IsBigO.of_bound ((stencilMidpointLebesgue 4 k + 1) * 65) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with h ⟨hh, hh4⟩
    have hpoly := abs_stencilPoly_eval_midpoint_le (f := g) (x₀ := x₀ h) (j := 0) (a := 4) (b := k)
      hh.ne' fun s hs ↦ hg_le _ (abs_le.mpr (by
        rw [mem_stencilIndex] at hs
        have hs1 : (-6 : ℝ) ≤ s := by exact_mod_cast (show (-6 : ℤ) ≤ s by omega)
        have hs2 : (s : ℝ) ≤ 3 := by exact_mod_cast (show s ≤ (3 : ℤ) by omega)
        simp only [gridNode_apply, x₀]; exact ⟨by nlinarith, by nlinarith⟩))
    have hmid := hg_le (gridMidpoint (x₀ h) h 0)
      (abs_le.mpr (by simp only [gridMidpoint_apply, x₀]; exact ⟨by linarith, by linarith⟩))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    linarith [abs_sub ((stencilPoly g (x₀ h) h 0 4 k).eval (gridMidpoint (x₀ h) h 0))
      (g (gridMidpoint (x₀ h) h 0))]
  have hdiff_O7 : (fun h ↦ adaptiveRationalApprox g (x₀ h) h 0 4 7 -
      (stencilPoly g (x₀ h) h 0 5 1).eval (gridMidpoint (x₀ h) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 7 := by
    have hsum := (Asymptotics.IsBigO.sum (s := Finset.range 4) fun k hk ↦
      ((hω k (Finset.mem_range.mp hk)).mul (hp_O1 k (Finset.mem_range.mp hk))).congr_right
        fun _ ↦ mul_one _).congr_left fun h ↦ Finset.sum_apply h (Finset.range 4) _
    refine hsum.congr' ?_ Filter.EventuallyEq.rfl; filter_upwards [self_mem_nhdsWithin] with h hh
    have hsum_ω := sum_adaptiveRationalWeight (f := g) (x₀ := x₀ h) (j := 0) (r := 4) (t := 7)
      (by omega) hh
    rw [adaptiveRationalApprox_def, wenoApprox_def, stencilPoly_eval_midpoint_eq_sum_optimalWeight
      g (x₀ h) h 0 (r := 4) (a := 5) (b := 1) (by omega) (by omega) (by omega) (by omega) hh.ne']
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_ω,
      sum_optimalWeight_range (r := 4) (a := 5) (b := 1) (by omega) (by omega) (by omega)
        (by omega)]; ring
  refine ⟨hg, hopen, fun h hh ↦ stencilPoly_pow6_eval_midpoint_sub hh, hdiff_O7, fun hbigO ↦ ?_⟩
  have hbigO' : (fun h ↦ adaptiveRationalApprox g (x₀ h) h 0 4 7 - g (gridMidpoint (x₀ h) h 0))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7 := hbigO
  have hmain_O7 : (fun h ↦ -(315 / 64 : ℝ) * h ^ 6) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7 := by
    refine (hbigO'.sub hdiff_O7).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh; rw [Set.mem_Ioi] at hh
    have hcongr : stencilPoly g (x₀ h) h 0 5 1 = stencilPoly (fun x ↦ x ^ 6) (x₀ h) h 0 5 1 :=
      stencilPoly_congr hh.le fun y hy ↦ ite_eq_left_iff.mpr fun hn ↦
        absurd (hy.2.trans (by simp [gridNode_apply, x₀]; linarith)) hn
    have hg_mid : g (gridMidpoint (x₀ h) h 0) = (gridMidpoint (x₀ h) h 0) ^ 6 :=
      ite_eq_left_iff.mpr fun hn ↦ absurd (by simp [gridMidpoint_apply, x₀]; linarith) hn
    rw [sub_sub_sub_cancel_left, hcongr, hg_mid, stencilPoly_pow6_eval_midpoint_sub hh]
  obtain ⟨c, hc⟩ := hmain_O7.bound; set M : ℝ := max c 1
  have hM : 0 < M := lt_max_of_lt_right zero_lt_one
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hM), hc] with h ⟨hh, hhM⟩ hch
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      show |(-(315 / 64) : ℝ)| = 315 / 64 by norm_num, abs_of_pos (pow_pos hh 6),
      abs_of_pos (pow_pos hh 7), show h ^ 7 = h * h ^ 6 from by ring] at hch
    have hcM : c * h ≤ M * h := mul_le_mul_of_nonneg_right (le_max_left c 1) hh.le
    have hMh : M * h < 1 := (mul_lt_mul_of_pos_left hhM hM).trans_eq (mul_div_cancel₀ 1 hM.ne')
    nlinarith [pow_pos hh 6]
  exact (hev.exists).choose_spec
end OrderEight

/-! ### 3. Section 5: Numerical Experiments and Benchmark Non-Vacuity -/

section NumericalExperiments
/-- Empirical dyadic convergence order `\log_2 (e_{\mathrm{coarse}} / e_{\mathrm{fine}})`. -/
@[expose]
noncomputable def empiricalOrder (eCoarse eFine : ℝ) : ℝ := Real.logb 2 (eCoarse / eFine)
theorem empiricalOrder_def : empiricalOrder = fun c f ↦ Real.logb 2 (c / f) := rfl
@[simp, grind =] theorem empiricalOrder_apply (eCoarse eFine : ℝ) :
    empiricalOrder eCoarse eFine = Real.logb 2 (eCoarse / eFine) := rfl
/-- Exact recovery of `p` by `empiricalOrder` for `C * h ^ p` (`0 < C`, `0 < h`). -/
theorem empiricalOrder_exact_power {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (p : ℝ) :
    empiricalOrder (C * h ^ p) (C * (h / 2) ^ p) = p := by
  have hhp := Real.rpow_pos_of_pos hh p; have h2p := Real.rpow_pos_of_pos zero_lt_two p
  rw [empiricalOrder_apply, Real.div_rpow hh.le zero_le_two p]
  have hratio : C * h ^ p / (C * (h ^ p / (2 : ℝ) ^ p)) = (2 : ℝ) ^ p := by
    field_simp [hC.ne', hhp.ne', h2p.ne']
  rw [hratio, Real.logb_rpow zero_lt_two (by norm_num)]

/-- Piecewise exponential benchmark function `f_1(x) = e^x` (`x ≤ 0`) and `1 + e^x` (`0 < x`). -/
@[expose]
noncomputable def exampleFun1 (x : ℝ) : ℝ := if x ≤ 0 then Real.exp x else 1 + Real.exp x
theorem exampleFun1_def (x : ℝ) : exampleFun1 x = if x ≤ 0 then Real.exp x else 1 + Real.exp x :=
  rfl
@[simp, grind =] theorem exampleFun1_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    exampleFun1 x = Real.exp x := ite_eq_left_iff.mpr fun hn ↦ absurd hx hn
@[simp, grind =] theorem exampleFun1_of_pos {x : ℝ} (hx : 0 < x) :
    exampleFun1 x = 1 + Real.exp x := ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hx)
/-- `exampleFun1` has an isolated `C^n` jump at `0` on any `[A, B]` with `A < 0 < B`. -/
theorem hasIsolatedStencilJump_exampleFun1 {A B : ℝ} (hA : A < 0) (hB : 0 < B) (n : ℕ) :
    HasIsolatedStencilJump exampleFun1 A B 0 n :=
  hasIsolatedStencilJump_zero_of_branches n hA hB Real.contDiff_exp
    (contDiff_const.add Real.contDiff_exp) (by norm_num [Real.exp_zero])
    (fun _ hx ↦ exampleFun1_of_le_zero hx.le) (fun _ hx ↦ exampleFun1_of_pos hx)
    (Or.inl (exampleFun1_of_le_zero le_rfl))
/-- `exampleFun1` satisfies `HasIsolatedStencilJump` on `[-1/2, 1/2]` for every `n`. -/
theorem hasIsolatedStencilJump_exampleFun1_half (n : ℕ) :
    HasIsolatedStencilJump exampleFun1 (-1 / 2) (1 / 2) 0 n :=
  hasIsolatedStencilJump_exampleFun1 (by norm_num) (by norm_num) n
/-- `exampleFun1` satisfies `HasIsolatedStencilJump` on `[-2, 2]` for every `n`. -/
theorem hasIsolatedStencilJump_exampleFun1_two (n : ℕ) :
    HasIsolatedStencilJump exampleFun1 (-2) 2 0 n :=
  hasIsolatedStencilJump_exampleFun1 (by norm_num) (by norm_num) n

/-- Piecewise degree-9 polynomial benchmark function `f_2` with a unit jump at `0`. -/
@[expose]
noncomputable def exampleFun2 (x : ℝ) : ℝ :=
  if x < 0 then -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x
  else -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x + 1
theorem exampleFun2_def (x : ℝ) : exampleFun2 x =
    if x < 0 then -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x
    else -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x + 1 := rfl
@[simp, grind =] theorem exampleFun2_of_lt_zero {x : ℝ} (hx : x < 0) :
    exampleFun2 x = -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hx hn
@[simp, grind =] theorem exampleFun2_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exampleFun2 x = -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x + 1 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hx)
private lemma contDiff_examplePoly {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ -x ^ 9 + x ^ 8 - 4 * x ^ 7 + x ^ 4 + 5 * x ^ 2 + 3 * x) :=
  (((((contDiff_id.pow 9).neg.add (contDiff_id.pow 8)).sub (contDiff_const.mul
    (contDiff_id.pow 7))).add (contDiff_id.pow 4)).add (contDiff_const.mul
      (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)
/-- `exampleFun2` has an isolated `C^n` jump at `0` on any `[A, B]` with `A < 0 < B`. -/
theorem hasIsolatedStencilJump_exampleFun2 {A B : ℝ} (hA : A < 0) (hB : 0 < B) (n : ℕ) :
    HasIsolatedStencilJump exampleFun2 A B 0 n :=
  hasIsolatedStencilJump_zero_of_branches n hA hB contDiff_examplePoly
    (contDiff_examplePoly.add contDiff_const) (by norm_num)
    (fun _ hx ↦ exampleFun2_of_lt_zero hx) (fun _ hx ↦ exampleFun2_of_nonneg hx.le)
    (Or.inr (exampleFun2_of_nonneg le_rfl))
/-- `exampleFun2` satisfies `HasIsolatedStencilJump` on `[-1/2, 1/2]` for every `n`. -/
theorem hasIsolatedStencilJump_exampleFun2_half (n : ℕ) :
    HasIsolatedStencilJump exampleFun2 (-1 / 2) (1 / 2) 0 n :=
  hasIsolatedStencilJump_exampleFun2 (by norm_num) (by norm_num) n
/-- `exampleFun2` satisfies `HasIsolatedStencilJump` on `[-2, 2]` for every `n`. -/
theorem hasIsolatedStencilJump_exampleFun2_two (n : ℕ) :
    HasIsolatedStencilJump exampleFun2 (-2) 2 0 n :=
  hasIsolatedStencilJump_exampleFun2 (by norm_num) (by norm_num) n

section BenchmarkAccuracy
private lemma smooth_stencil_neg_quarter (r : ℕ) (hr : r ≤ 4) : ∀ᶠ h in 𝓝[>] 0,
    Set.Icc (gridNode (-1 / 4) h (0 - (r : ℤ))) (gridNode (-1 / 4) h (0 + (r : ℤ) - 1)) ⊆
      Set.Icc (-3 / 8 : ℝ) (-1 / 8) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 32)] with h ⟨_, hh32⟩
  have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  rintro x ⟨hxL, hxR⟩; simp only [gridNode_apply] at hxL hxR; push_cast at hxL hxR
  exact ⟨by nlinarith, by nlinarith⟩
private lemma exampleFun1_grid_cell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode 0 h 0
    let b := gridNode 0 h 1; (0 : ℝ) ∈ Set.Icc a b ∧ ContinuousWithinAt exampleFun1 (Set.Iic a) a ∧
      ContinuousWithinAt exampleFun1 (Set.Ici b) b := by
  filter_upwards [self_mem_nhdsWithin] with h hh; rw [Set.mem_Ioi] at hh
  simp only [gridNode_apply, zero_add, Int.cast_zero, zero_mul, Int.cast_one, one_mul]
  exact ⟨⟨le_rfl, hh.le⟩, (Real.continuous_exp.continuousWithinAt).congr
    (fun _ hx ↦ exampleFun1_of_le_zero hx) (exampleFun1_of_le_zero le_rfl),
    ((continuous_const.add Real.continuous_exp).continuousWithinAt).congr
      (fun _ (hx : h ≤ _) ↦ exampleFun1_of_pos (hh.trans_le hx)) (exampleFun1_of_pos hh)⟩
private lemma exampleFun2_grid_cell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode 0 h (-1)
    let b := gridNode 0 h 0; (0 : ℝ) ∈ Set.Icc a b ∧ ContinuousWithinAt exampleFun2 (Set.Iic a) a ∧
      ContinuousWithinAt exampleFun2 (Set.Ici b) b := by
  filter_upwards [self_mem_nhdsWithin] with h hh; rw [Set.mem_Ioi] at hh
  simp only [gridNode_apply, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Int.cast_zero, zero_mul]
  exact ⟨⟨by linarith, le_rfl⟩, (contDiff_examplePoly (n := 0).continuous.continuousWithinAt).congr
    (fun _ (hx : _ ≤ -h) ↦ exampleFun2_of_lt_zero (by linarith))
      (exampleFun2_of_lt_zero (by linarith)),
    ((contDiff_examplePoly (n := 0).continuous.add continuous_const).continuousWithinAt).congr
      (fun _ hx ↦ exampleFun2_of_nonneg hx) (exampleFun2_of_nonneg le_rfl)⟩
private lemma open_jump_zero_isBigO {f : ℝ → ℝ} {A B : ℝ} {r l₀ : ℕ}
    (hf : HasIsolatedStencilJump f A B 0 (r + l₀)) (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1) :
    ((fun h ↦ adaptiveRationalApprox f (-(1 / 2) * h) h (1 - (l₀ : ℤ)) r (2 * r - 1) -
        f (gridMidpoint (-(1 / 2) * h) h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (r + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox f (-(1 / 2) * h) h ((l₀ : ℤ) + 1) r (2 * r - 1) -
        f (gridMidpoint (-(1 / 2) * h) h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (r + l₀) :=
  ⟨adaptiveRationalApprox_rightJump_open_isBigO hl₁ hlr hf (Filter.eventually_of_mem
      self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by simp [gridNode_apply]; constructor <;> linarith),
    adaptiveRationalApprox_leftJump_open_isBigO hl₁ hlr hf (Filter.eventually_of_mem
      self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by simp [gridNode_apply]; constructor <;> linarith)⟩
private lemma smooth_pair_neg_quarter {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 8 f (Set.Icc (-3 / 8 : ℝ) (-1 / 8))) :
    ((fun h ↦ adaptiveRationalApprox f (-1 / 4) h 0 3 5 - f (gridMidpoint (-1 / 4) h 0))
      =O[𝓝[>] 0] fun h ↦ h ^ 6) ∧ (fun h ↦ adaptiveRationalApprox f (-1 / 4) h 0 4 7 -
      f (gridMidpoint (-1 / 4) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 8 :=
  ⟨adaptiveRationalApprox_smooth_isBigO (r := 3) (by omega) (by norm_num) (hf.of_le (by norm_num))
      (smooth_stencil_neg_quarter 3 (by omega)), adaptiveRationalApprox_smooth_isBigO (r := 4)
      (by omega) (by norm_num) hf (smooth_stencil_neg_quarter 4 le_rfl)⟩
private lemma grid_jump_pair {f : ℝ → ℝ} {A B : ℝ} {r l₀ : ℕ} {m : ℤ}
    (hf : HasIsolatedStencilJump f A B 0 (r + l₀)) (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hcell : ∀ᶠ h in 𝓝[>] 0, let a := gridNode 0 h m; let b := gridNode 0 h (m + 1)
      (0 : ℝ) ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
        ContinuousWithinAt f (Set.Ici b) b) :
    ((fun h ↦ adaptiveRationalApprox f 0 h (m + 1 - (l₀ : ℤ)) r (2 * r - 1) -
        f (gridMidpoint 0 h (m + 1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (r + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox f 0 h (m + 1 + (l₀ : ℤ)) r (2 * r - 1) -
        f (gridMidpoint 0 h (m + 1 + (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (r + l₀) :=
  ⟨adaptiveRationalApprox_rightJump_isBigO hl₁ hlr hf (cell_congr (fun _ ↦ by omega)
      (fun _ ↦ by omega) hcell), adaptiveRationalApprox_leftJump_isBigO hl₁ hlr hf
      (cell_congr (fun _ ↦ by omega) (fun _ ↦ by omega) hcell)⟩

/-- Smooth-zone `O(h^6)` and `O(h^8)` accuracy (`r = 3, 4`) on `exampleFun1` around `-1 / 4`. -/
theorem adaptiveRationalApprox_exampleFun1_smooth_isBigO :
    ((fun h ↦ adaptiveRationalApprox exampleFun1 (-1 / 4) h 0 3 5 -
        exampleFun1 (gridMidpoint (-1 / 4) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 6) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun1 (-1 / 4) h 0 4 7 -
        exampleFun1 (gridMidpoint (-1 / 4) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 8 :=
  smooth_pair_neg_quarter (Real.contDiff_exp.contDiffOn.congr fun _ hx ↦
    exampleFun1_of_le_zero (hx.2.trans (by norm_num)))
/-- Grid-aligned (`x₀ = 0`, `0 ∈ [0, h]`) `O(h^{3 + l₀})` accuracy on `exampleFun1` (`r = 3`). -/
theorem adaptiveRationalApprox_exampleFun1_r3_grid_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 2) :
    ((fun h ↦ adaptiveRationalApprox exampleFun1 0 h (1 - (l₀ : ℤ)) 3 5 -
        exampleFun1 (gridMidpoint 0 h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun1 0 h ((l₀ : ℤ) + 1) 3 5 -
        exampleFun1 (gridMidpoint 0 h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀) := by
  simpa only [zero_add, add_comm (1 : ℤ)] using grid_jump_pair (r := 3) (m := 0)
    (hasIsolatedStencilJump_exampleFun1_half _) hl₁ hlr exampleFun1_grid_cell
/-- Grid-aligned (`x₀ = 0`, `0 ∈ [0, h]`) `O(h^{4 + l₀})` accuracy on `exampleFun1` (`r = 4`). -/
theorem adaptiveRationalApprox_exampleFun1_r4_grid_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 3) :
    ((fun h ↦ adaptiveRationalApprox exampleFun1 0 h (1 - (l₀ : ℤ)) 4 7 -
        exampleFun1 (gridMidpoint 0 h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun1 0 h ((l₀ : ℤ) + 1) 4 7 -
        exampleFun1 (gridMidpoint 0 h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀) := by
  simpa only [zero_add, add_comm (1 : ℤ)] using grid_jump_pair (r := 4) (m := 0)
    (hasIsolatedStencilJump_exampleFun1_two _) hl₁ hlr exampleFun1_grid_cell
/-- Open-cell (`x₀(h) = -(1 / 2) * h`) `O(h^{3 + l₀})` accuracy on `exampleFun1` (`r = 3`). -/
theorem adaptiveRationalApprox_exampleFun1_r3_open_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 2) :
    ((fun h ↦ adaptiveRationalApprox exampleFun1 (-(1 / 2) * h) h (1 - (l₀ : ℤ)) 3 5 -
      exampleFun1 (gridMidpoint (-(1 / 2) * h) h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun1 (-(1 / 2) * h) h ((l₀ : ℤ) + 1) 3 5 -
      exampleFun1 (gridMidpoint (-(1 / 2) * h) h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀) :=
  open_jump_zero_isBigO (hasIsolatedStencilJump_exampleFun1_half _) hl₁ hlr
/-- Open-cell (`x₀(h) = -(1 / 2) * h`) `O(h^{4 + l₀})` accuracy on `exampleFun1` (`r = 4`). -/
theorem adaptiveRationalApprox_exampleFun1_r4_open_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 3) :
    ((fun h ↦ adaptiveRationalApprox exampleFun1 (-(1 / 2) * h) h (1 - (l₀ : ℤ)) 4 7 -
      exampleFun1 (gridMidpoint (-(1 / 2) * h) h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun1 (-(1 / 2) * h) h ((l₀ : ℤ) + 1) 4 7 -
      exampleFun1 (gridMidpoint (-(1 / 2) * h) h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀) :=
  open_jump_zero_isBigO (hasIsolatedStencilJump_exampleFun1_two _) hl₁ hlr

/-- Smooth-zone `O(h^6)` and `O(h^8)` accuracy (`r = 3, 4`) on `exampleFun2` around `-1 / 4`. -/
theorem adaptiveRationalApprox_exampleFun2_smooth_isBigO :
    ((fun h ↦ adaptiveRationalApprox exampleFun2 (-1 / 4) h 0 3 5 -
        exampleFun2 (gridMidpoint (-1 / 4) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 6) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun2 (-1 / 4) h 0 4 7 -
        exampleFun2 (gridMidpoint (-1 / 4) h 0)) =O[𝓝[>] 0] fun h ↦ h ^ 8 :=
  smooth_pair_neg_quarter (contDiff_examplePoly.contDiffOn.congr fun _ hx ↦
    exampleFun2_of_lt_zero (hx.2.trans_lt (by norm_num)))
/-- Grid-aligned (`x₀ = 0`, `0 ∈ [-h, 0]`) `O(h^{3 + l₀})` accuracy on `exampleFun2` (`r = 3`). -/
theorem adaptiveRationalApprox_exampleFun2_r3_grid_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 2) :
    ((fun h ↦ adaptiveRationalApprox exampleFun2 0 h (-(l₀ : ℤ)) 3 5 -
        exampleFun2 (gridMidpoint 0 h (-(l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun2 0 h (l₀ : ℤ) 3 5 -
        exampleFun2 (gridMidpoint 0 h (l₀ : ℤ))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀) := by
  simpa using grid_jump_pair (r := 3) (m := -1) (hasIsolatedStencilJump_exampleFun2_half _) hl₁ hlr
    exampleFun2_grid_cell
/-- Grid-aligned (`x₀ = 0`, `0 ∈ [-h, 0]`) `O(h^{4 + l₀})` accuracy on `exampleFun2` (`r = 4`). -/
theorem adaptiveRationalApprox_exampleFun2_r4_grid_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 3) :
    ((fun h ↦ adaptiveRationalApprox exampleFun2 0 h (-(l₀ : ℤ)) 4 7 -
        exampleFun2 (gridMidpoint 0 h (-(l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun2 0 h (l₀ : ℤ) 4 7 -
        exampleFun2 (gridMidpoint 0 h (l₀ : ℤ))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀) := by
  simpa using grid_jump_pair (r := 4) (m := -1) (hasIsolatedStencilJump_exampleFun2_two _) hl₁ hlr
    exampleFun2_grid_cell
/-- Open-cell (`x₀(h) = -(1 / 2) * h`) `O(h^{3 + l₀})` accuracy on `exampleFun2` (`r = 3`). -/
theorem adaptiveRationalApprox_exampleFun2_r3_open_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 2) :
    ((fun h ↦ adaptiveRationalApprox exampleFun2 (-(1 / 2) * h) h (1 - (l₀ : ℤ)) 3 5 -
      exampleFun2 (gridMidpoint (-(1 / 2) * h) h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun2 (-(1 / 2) * h) h ((l₀ : ℤ) + 1) 3 5 -
      exampleFun2 (gridMidpoint (-(1 / 2) * h) h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (3 + l₀) :=
  open_jump_zero_isBigO (hasIsolatedStencilJump_exampleFun2_half _) hl₁ hlr
/-- Open-cell (`x₀(h) = -(1 / 2) * h`) `O(h^{4 + l₀})` accuracy on `exampleFun2` (`r = 4`). -/
theorem adaptiveRationalApprox_exampleFun2_r4_open_isBigO {l₀ : ℕ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ 3) :
    ((fun h ↦ adaptiveRationalApprox exampleFun2 (-(1 / 2) * h) h (1 - (l₀ : ℤ)) 4 7 -
      exampleFun2 (gridMidpoint (-(1 / 2) * h) h (1 - (l₀ : ℤ)))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀)) ∧
    (fun h ↦ adaptiveRationalApprox exampleFun2 (-(1 / 2) * h) h ((l₀ : ℤ) + 1) 4 7 -
      exampleFun2 (gridMidpoint (-(1 / 2) * h) h ((l₀ : ℤ) + 1))) =O[𝓝[>] 0] fun h ↦ h ^ (4 + l₀) :=
  open_jump_zero_isBigO (hasIsolatedStencilJump_exampleFun2_two _) hl₁ hlr
end BenchmarkAccuracy
end NumericalExperiments
end Papers.arxiv_2010_00867
