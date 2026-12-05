module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.JacobiTrudiLGV
public import Papers.arxiv_2003_09215.CauchyGraph
public import Papers.arxiv_2003_09215.FactorialSchur
public import Papers.arxiv_2003_09215.DualCauchyLGV
public import Papers.arxiv_2003_09215.NewtonInterpolation

import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2003.09215v1`)

Machine-checked counterexamples on genuine carriers for each mathematical discrepancy in the
compiled source `SchurPolynomialsThroughLGVLemma.tex`
(`arXiv:2003.09215v1`), documented in `README.md#formalization-notes`.

## Main declarations

1. `erratum_jacobiTrudi_index_counterexample` (lines 41, 80, and 101): `h_{\lambda_i + i - j}` vs
   `h_{\lambda_i - i + j}` on `TauCeti.hsymmInt` and `TauCeti.diagramSchurPoly`.
2. `erratum_mainLemma_diagram_label_counterexample` (lines 123–126): inductive diagram arc label
   `x_m - x_{m+n-1}` vs `mainWeight x (m - 1, n) (m, n)` at `m = 3`, `n = 2`.
3. `erratum_step1_region_bound_counterexample` (line 191): weight-coincidence region `i + j \ge n`
   vs `i + j \ge n + 1` comparing `mainWeight` and `jacobiTrudiWeight` at `n = 2`, `(1, 1)`.
4. `erratum_cauchy_upper_weight_counterexample` (line 233): upper horizontal edge weight
   `y_{2n-j} - y_{i+2n-j}` vs `cauchyWeight` at `n = 2`, `j = 3` and `j = 4`.
5. `erratum_factorialSchur_index_counterexample` (line 265): tableau shift index
   `T(i, j) + i - j` vs `T(i, j) + j - i` on `TauCeti.BoundedSSYT` and `factorialSchurPoly`.
6. `erratum_dualCauchy_sign_and_setup_counterexample` (lines 280–296): omitted `(-1)^{mn}` sign
   factor on `det(dualCauchyStarMatrix)` (`m = n = 1`), bottom-right entry typo `(-y_n)^{m+n-1}`
   (`m = n = 2`), and source/target collision and empty upper grid at `n = 2`, `m = 1`.
7. `erratum_newton_endpoint_and_diamond_counterexample` (lines 309–317, 326, and 334):
   (a) target `(n, n)` and `a_i = (i, 1)` vs `(n + 1, n)` and `a_k = (k + 1, 1)`;
   (b) `\diamondsuit` numerator `x_2^2 - x_3^n` vs `Finset.dividedDiffEval`;
   (c) line 326 divided-difference domain failures at `i = 0` and `i + j \ge n + 3`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

section SourceErrataCounterexamples

/-- **Erratum 1 (lines 41, 80, and 101, )**: for `n = 2`, partition
`\lambda = (1, 0)`, and `x = (1, 1)` over `ℤ`, evaluating `TauCeti.hsymmInt` gives
`\det(h_{\lambda_i + i - j}) = 0`, whereas `\det(h_{\lambda_i - i + j}) = 2 = S_\lambda(1, 1)` via
`TauCeti.diagramSchurPoly`. -/
theorem erratum_jacobiTrudi_index_counterexample :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    let x : Fin 2 → ℤ := ![1, 1]
    let H : ℤ → ℤ := fun k ↦ MvPolynomial.aeval x (TauCeti.hsymmInt (Fin 2) ℤ k)
    (Matrix.of fun i j : Fin 2 ↦ H ((μ.rowLen i : ℤ) + (i : ℤ) - (j : ℤ))).det = 0 ∧
      (Matrix.of fun i j : Fin 2 ↦ H ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det = 2 ∧
      MvPolynomial.aeval x (TauCeti.diagramSchurPoly 2 ℤ μ) = 2 := by
  intro μ x H
  have hr0 : μ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hrl : μ.rowLens = [1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  have hcol_eq : μ.colLen 0 = 1 := by
    have hlen := congrArg List.length hrl
    rw [μ.length_rowLens] at hlen
    exact hlen
  have hr1 : μ.rowLen 1 = 0 := by
    by_contra hne
    have hmem : (1, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    have hlt := μ.mem_iff_lt_colLen.mp hmem
    omega
  have hneg : H (-1) = 0 := by
    dsimp [H]; rw [TauCeti.hsymmInt_of_neg (by decide), map_zero]
  have h0 : H 0 = 1 := by
    dsimp [H]; rw [TauCeti.hsymmInt_zero, map_one]
  have h1 : H 1 = 2 := by
    dsimp [H]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.hsymmInt_natCast]
    simp only [TauCeti.eval_hsymm_fin_two]
    norm_num [Finset.sum_range_succ, x]
  have h2 : H 2 = 3 := by
    dsimp [H]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, TauCeti.hsymmInt_natCast]
    simp only [TauCeti.eval_hsymm_fin_two]
    norm_num [Finset.sum_range_succ, x]
  have hcells : μ.cells = {(0, 0)} := by
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h ↦ ?_, fun ⟨hr, hc⟩ ↦ ?_⟩
    · have hrc : r < 1 := by
        have hlt := μ.mem_iff_lt_colLen.mp h
        have hle := μ.colLen_anti 0 c (Nat.zero_le _)
        omega
      have hr_zero : r = 0 := by omega
      subst hr_zero
      have hlt := μ.mem_iff_lt_rowLen.mp h
      omega
    · subst hr; subst hc; rw [μ.mem_iff_lt_rowLen]; omega
  have hschur : MvPolynomial.aeval x (TauCeti.diagramSchurPoly 2 ℤ μ) = 2 := by
    rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol_eq.le]
    have hcard : μ.card = 1 := by
      change μ.cells.card = 1
      rw [hcells, Finset.card_singleton]
    rw [hcard]
    simp only [MvPolynomial.aeval_eq_eval, TauCeti.eval_hsymm_fin_two]
    norm_num [Finset.sum_range_succ, x]
  refine ⟨?_, ?_, hschur⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1]
    change H (1 + 0 - 0) * H (0 + 1 - 1) - H (1 + 0 - 1) * H (0 + 1 - 0) = 0
    norm_num [h0, h1]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1]
    change H (1 - 0 + 0) * H (0 - 1 + 1) - H (1 - 0 + 1) * H (0 - 1 + 0) = 2
    norm_num [hneg, h0, h1, h2]

/-- **Erratum 2 (lines 123–126, Main Lemma diagram)**: for `m = 3`, `n = 2` (`1 < m ∧ 1 < n`), and
`x = (2, 1, 0, …)`, the horizontal arc `(2, 2) → (3, 2)` carries
`mainWeight x (2, 2) (3, 2) = x_2 - x_4 = 1`, whereas the printed arc label `x_m - x_{m+n-1}` gives
`x_3 - x_4 = 0`, causing the inductive sum `e(a, b') * (x_3 - x_4) + e(a, b'')` to evaluate to
`2 ≠ 4 = e(a, b)`. -/
theorem erratum_mainLemma_diagram_label_counterexample :
    let m : ℤ := 3
    let n : ℤ := 2
    let x : ℤ → ℤ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0
    1 < m ∧ 1 < n ∧
      mainWeight x (2, 2) (3, 2) = 1 ∧
      x m - x (m + n - 1) = 0 ∧
      latticePathWeightSum (mainWeight x) (1, 1) (3, 2) = 4 ∧
      latticePathWeightSum (mainWeight x) (1, 1) (2, 2) * (x m - x (m + n - 1)) +
        latticePathWeightSum (mainWeight x) (1, 1) (3, 1) = 2 := by
  intro m n x
  have hw : mainWeight x (2, 2) (3, 2) = 1 := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, mainWeight_right]
    dsimp [x]
  have hl : x m - x (m + n - 1) = 0 := by
    dsimp [m, n, x]
  have h1 : latticePathWeightSum (mainWeight x) (1, 1) (3, 2) = 4 := by
    rw [latticePathWeightSum_mainWeight_one_one x (by decide) (by decide),
      show Finset.Icc ((2 : ℤ) + 1) (3 + 2 - 1) = {3, 4} by decide, Finset.prod_pair (by decide)]
    dsimp [x]
  have h2 : latticePathWeightSum (mainWeight x) (1, 1) (2, 2) = 2 := by
    rw [latticePathWeightSum_mainWeight_one_one x (by decide) (by decide),
      show Finset.Icc ((2 : ℤ) + 1) (2 + 2 - 1) = {3} by decide, Finset.prod_singleton]
    dsimp [x]
  have h3 : latticePathWeightSum (mainWeight x) (1, 1) (3, 1) = 2 := by
    rw [latticePathWeightSum_mainWeight_one_one x (by decide) (by decide),
      show Finset.Icc ((1 : ℤ) + 1) (3 + 1 - 1) = {2, 3} by decide, Finset.prod_pair (by decide)]
    dsimp [x]
  refine ⟨by omega, by omega, hw, hl, h1, ?_⟩
  rw [h2, h3, hl]; norm_num

/-- **Erratum 3 (line 191, Section 3 Step 1)**: for `n = 2` and `x = (0, 1)` with `x_k = 0` for
`k ≥ 3`, the vertex `(1, 1)` satisfies `1 + 1 = 2 ≥ n`, yet on `(1, 1) → (2, 1)` we have
`mainWeight x (1, 1) (2, 1) = x_1 - x_2 = -1 ≠ 0 = jacobiTrudiWeight x (1, 1) (2, 1)`. -/
theorem erratum_step1_region_bound_counterexample :
    let x : ℤ → ℤ := fun k ↦ if k = 2 then 1 else 0
    (1 : ℤ) + 1 ≥ 2 ∧
      (∀ k : ℤ, 3 ≤ k → x k = 0) ∧
      mainWeight x (1, 1) (2, 1) = -1 ∧
      jacobiTrudiWeight x (1, 1) (2, 1) = 0 ∧
      mainWeight x (1, 1) (2, 1) ≠ jacobiTrudiWeight x (1, 1) (2, 1) := by
  intro x
  have hx : ∀ k : ℤ, 3 ≤ k → x k = 0 := fun k hk ↦ by
    dsimp [x]; rw [ite_eq_right_iff.mpr (by omega)]
  have hw : mainWeight x (1, 1) (2, 1) = -1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, mainWeight_right]
    dsimp [x]
  have hjt : jacobiTrudiWeight x (1, 1) (2, 1) = 0 := by
    rw [jacobiTrudiWeight_def]; dsimp [x]
  exact ⟨by omega, hx, hw, hjt, by omega⟩

/-- **Erratum 4 (line 233, Section 4 Cauchy graph)**: for `n = 2`, `x = (1, 1, 0, …)`, and
`y = (1, 3, 0, …)`, on `cauchyWeight 2 x y`:
* at `(i, j) = (1, 3)` (`n + 1 ≤ 3 ≤ 2n`), the printed weight `y_{2n - j} - y_{i + 2n - j}` gives
  `y_1 - y_2 = -2`, whereas `cauchyWeight 2 x y (2, 3) (1, 3) = y_2 - y_3 = 3`;
* at `(i, j) = (1, 4)` (`j = 2n`), the printed weight accesses `y_0`, giving `y_0 - y_1 = -1`,
  whereas `cauchyWeight 2 x y (2, 4) (1, 4) = y_1 - y_2 = -2`. -/
theorem erratum_cauchy_upper_weight_counterexample :
    let x : ℤ → ℤ := fun k ↦ if k = 1 ∨ k = 2 then 1 else 0
    let y : ℤ → ℤ := fun k ↦ if k = 1 then 1 else if k = 2 then 3 else 0
    (∀ k : ℤ, 3 ≤ k → x k = 0 ∧ y k = 0) ∧
      y (2 * 2 - 3) - y (1 + 2 * 2 - 3) = -2 ∧
      cauchyWeight 2 x y (2, 3) (1, 3) = 3 ∧
      y (2 * 2 - 4) - y (1 + 2 * 2 - 4) = -1 ∧
      cauchyWeight 2 x y (2, 4) (1, 4) = -2 ∧
      cauchyCutoffPathWeightSum 2 1 x y
        (cauchyCutoffSource 2 1 0) (cauchyCutoffTarget 2 1 0) = 2 := by
  intro x y
  have htail : ∀ k : ℤ, 3 ≤ k → x k = 0 ∧ y k = 0 := fun k hk ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [x]; rw [ite_eq_right_iff.mpr (by omega)]
    · dsimp [y]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hc3 : cauchyWeight 2 x y (2, 3) (1, 3) = 3 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, cauchyWeight_left]
    dsimp [y]
  have hc4 : cauchyWeight 2 x y (2, 4) (1, 4) = -2 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, cauchyWeight_left]
    dsimp [y]
  have hsum :
      cauchyCutoffPathWeightSum 2 1 x y
        (cauchyCutoffSource 2 1 0) (cauchyCutoffTarget 2 1 0) = 2 := by
    rw [cauchyCutoffPathWeightSum_eq_sum_pow 2 1 x y
      (fun k hk ↦ (htail k hk).1) (fun k hk ↦ (htail k hk).2) 0 0]
    dsimp [x, y]
    norm_num [Finset.sum_range_succ]
  refine ⟨htail, by dsimp [y], hc3, by dsimp [y], hc4, hsum⟩

/-- **Erratum 5 (line 265, Section 5 Factorial Schur)**: for `n = 2`, `\mu = (1, 1)` (cells
`(0, 0)` and `(1, 0)`), `v = (5, 7)`, and `a(k) = k`, `TauCeti.BoundedSSYT 2 \mu` has a unique
inhabitant (`T(0, 0) = 0, T(1, 0) = 1` in `0`-indexed letters). Evaluating the printed tableau
formula with `a(T(i, j) + 1 + i - j)` yields `16`, whereas `factorialSchurPoly \mu v a_0` (using
`T(i, j) + j - i`) equals `24`, matching the bialternant quotient formula
`\det[(v_i | a)_1^{\mu_j + 2 - 1 - j}] / \det(v_i^{2 - 1 - j})`. -/
theorem erratum_factorialSchur_index_counterexample :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    let v : Fin 2 → ℚ := ![5, 7]
    let a : ℤ → ℚ := fun k ↦ (k : ℚ)
    let a₀ : ℕ → ℚ := fun r ↦ a ((r : ℤ) + 1)
    (∑ T : TauCeti.BoundedSSYT 2 μ,
        ∏ c ∈ μ.cells.attach,
          (v ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 ((YoungDiagram.mem_cells c.1).mp c.2)⟩ -
            a ((T.1 c.1.1 c.1.2 : ℤ) + 1 + (c.1.1 : ℤ) - (c.1.2 : ℤ)))) = 16 ∧
      factorialSchurPoly μ v a₀ = 24 ∧
      factorialSchurPoly μ v a₀ =
        (Matrix.of fun i j : Fin 2 ↦
            fallingFactorialShift₁ (v i) a (μ.rowLen j + (2 - 1 - (j : ℕ)))).det /
          (Matrix.of fun i j : Fin 2 ↦ v i ^ (2 - 1 - (j : ℕ))).det := by
  intro μ v a a₀
  have hr0 : μ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
  have hrl : μ.rowLens = [1, 1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  have hcol : μ.colLen 0 = 2 := by
    have hlen : μ.colLen 0 = μ.rowLens.length := (μ.length_rowLens).symm
    rw [hlen, hrl]; rfl
  have hmem_iff : ∀ r c : ℕ, (r, c) ∈ μ ↔ (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) := fun r c ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hrc : r < 2 := by
        have hlt := μ.mem_iff_lt_colLen.mp h
        have hc : μ.colLen c ≤ μ.colLen 0 := μ.colLen_anti 0 c (Nat.zero_le _)
        omega
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
        have hlt := μ.mem_iff_lt_rowLen.mp h <;> [rw [hr0] at hlt; rw [hr1] at hlt] <;> omega
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [μ.mem_iff_lt_rowLen] <;>
        [rw [hr0]; rw [hr1]] <;> omega
  have h00 : (0, 0) ∈ μ := (hmem_iff 0 0).mpr (.inl ⟨rfl, rfl⟩)
  have h10 : (1, 0) ∈ μ := (hmem_iff 1 0).mpr (.inr ⟨rfl, rfl⟩)
  have hattach : μ.cells.attach =
      {⟨(0, 0), (YoungDiagram.mem_cells _).mpr h00⟩,
       ⟨(1, 0), (YoungDiagram.mem_cells _).mpr h10⟩} := by
    ext ⟨⟨r, c⟩, h⟩
    simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, Prod.mk.injEq]
    exact (hmem_iff r c).mp ((YoungDiagram.mem_cells _).mp h)
  let T₀ : TauCeti.BoundedSSYT 2 μ :=
    ⟨SemistandardYoungTableau.highestWeight μ, fun r c h ↦ by
      rw [SemistandardYoungTableau.highestWeight_apply,
        ite_eq_left_iff.mpr fun nh ↦ absurd h nh]
      rcases (hmem_iff r c).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩
  have huniq : ∀ T : TauCeti.BoundedSSYT 2 μ, T = T₀ := fun T ↦ by
    have hlt : T.1 0 0 < T.1 1 0 := T.1.col_strict (by omega) h10
    have hb : T.1 1 0 < 2 := T.2 1 0 h10
    have ht0 : T.1 0 0 = 0 := by omega
    have ht1 : T.1 1 0 = 1 := by omega
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro r c
    change T.1 r c = SemistandardYoungTableau.highestWeight μ r c
    rw [SemistandardYoungTableau.highestWeight_apply]
    by_cases h : (r, c) ∈ μ
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh]
      rcases (hmem_iff r c).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht0
      · exact ht1
    · rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h]; exact T.1.zeros h
  have hv_inj : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (change (5 : ℚ) = 7 at h; norm_num at h) | (change (7 : ℚ) = 5 at h; norm_num at h)
  have hdiv := factorialSchurPoly_eq_det_div_vandermonde v hv_inj a μ hcol.le
  dsimp only at hdiv
  have hT₀_00 : T₀.1 0 0 = 0 := by
    change SemistandardYoungTableau.highestWeight μ 0 0 = 0
    rw [SemistandardYoungTableau.highestWeight_apply, ite_eq_left_iff.mpr fun nh ↦ absurd h00 nh]
  have hT₀_10 : T₀.1 1 0 = 1 := by
    change SemistandardYoungTableau.highestWeight μ 1 0 = 1
    rw [SemistandardYoungTableau.highestWeight_apply, ite_eq_left_iff.mpr fun nh ↦ absurd h10 nh]
  refine ⟨?_, ?_, hdiv⟩
  · rw [Fintype.sum_eq_single T₀ (fun T hT ↦ absurd (huniq T) hT),
      hattach, Finset.prod_pair (by simp)]
    simp only [hT₀_00, hT₀_10, Fin.zero_eta, Fin.mk_one]
    dsimp [v, a]
    norm_num
  · rw [factorialSchurPoly_def, Fintype.sum_eq_single T₀ (fun T hT ↦ absurd (huniq T) hT),
      hattach, Finset.prod_pair (by simp)]
    simp only [hT₀_00, hT₀_10, Fin.zero_eta, Fin.mk_one]
    dsimp [v, a₀, a]
    norm_num

/-- **Erratum 6 (lines 280–296, Section 5 Dual Cauchy)**:
1. Sign factor: for `m = n = 1`, `x₁ = ![1]`, `y₁ = ![1]`, `(dualCauchyStarMatrix x₁ y₁).det = -2`,
   whereas `(-1)^(1 * 1) * (dualCauchyStarMatrix x₁ y₁).det = 2 = ∑_{μ ⊆ 1×1} s_μ(x₁) s_{μ'}(y₁)`.
2. Bottom-right entry typo (line 293): for `n = m = 2`, `x₂ = ![1, 2]`, `y₂ = ![3, 5]`,
   `dualCauchyStarMatrix x₂ y₂ (.inr 1) (.inr 0) = (-3)^3 = -27`, whereas the printed formula
   `(-y_n)^{m+n-1}` evaluates to `(-5)^3 = -125`.
3. Graph setup collision and empty upper region (lines 280–287): at `n = 2`, `m = 1`, the printed
   source list puts `(1, n) = (1, 2)` and `(m + n, n) = (3, 2)` on the target row `(1, 2), (2, 2),
   (3, 2)` with upper strip `Finset.Icc (3 : ℤ) 2 = ∅`, whereas in `dualCauchyDigraph 2 1`,
   `dcSource 2 1 (.inr 0) = (3, 4)` has second coordinate `4 ≠ 3 = (dcTarget 2 1 (.inl 0)).2`. -/
theorem erratum_dualCauchy_sign_and_setup_counterexample :
    let x₁ : Fin 1 → ℤ := ![1]
    let y₁ : Fin 1 → ℤ := ![1]
    let x₂ : Fin 2 → ℤ := ![1, 2]
    let y₂ : Fin 2 → ℤ := ![3, 5]
    (dualCauchyStarMatrix x₁ y₁).det = -2 ∧
      (-1 : ℤ) ^ (1 * 1) * (dualCauchyStarMatrix x₁ y₁).det = 2 ∧
      (∑ μ ∈ boundedYoungDiagrams 1 1,
        MvPolynomial.aeval x₁ (TauCeti.diagramSchurPoly 1 ℤ μ) *
          MvPolynomial.aeval y₁ (TauCeti.diagramSchurPoly 1 ℤ μ.transpose)) = 2 ∧
      dualCauchyStarMatrix x₂ y₂ (.inr 1) (.inr 0) = -27 ∧
      (-y₂ 1) ^ (2 + 2 - 1) = -125 ∧
      Finset.Icc (3 : ℤ) (2 + 1 - 1) = ∅ ∧
      (dcSource 2 1 (.inr 0)).2 ≠ (dcTarget 2 1 (.inl 0)).2 := by
  intro x₁ y₁ x₂ y₂
  have hdet1 : (dualCauchyStarMatrix x₁ y₁).det = -2 := by
    rw [← Matrix.det_reindex_self finSumFinEquiv (dualCauchyStarMatrix x₁ y₁), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    change (dualCauchyStarMatrix x₁ y₁ (.inl 0) (.inl 0)) *
        (dualCauchyStarMatrix x₁ y₁ (.inr 0) (.inr 0)) -
      (dualCauchyStarMatrix x₁ y₁ (.inl 0) (.inr 0)) *
        (dualCauchyStarMatrix x₁ y₁ (.inr 0) (.inl 0)) = -2
    simp only [dualCauchyStarMatrix_def, Matrix.of_apply]
    dsimp [x₁, y₁, finSumFinEquiv]
  have hsum1 :
      (∑ μ ∈ boundedYoungDiagrams 1 1,
        MvPolynomial.aeval x₁ (TauCeti.diagramSchurPoly 1 ℤ μ) *
          MvPolynomial.aeval y₁ (TauCeti.diagramSchurPoly 1 ℤ μ.transpose)) = 2 := by
    rw [← dualCauchy_prod_one_add_eq_sum_youngDiagram x₁ y₁, Fin.prod_univ_one, Fin.prod_univ_one]
    dsimp [x₁, y₁]
  have hbot : dualCauchyStarMatrix x₂ y₂ (.inr 1) (.inr 0) = -27 := by
    simp only [dualCauchyStarMatrix_def, Matrix.of_apply]
    have hidx : (finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin 2 ⊕ Fin 2) : ℕ) = 3 := by
      simp [finSumFinEquiv]
    rw [hidx]
    dsimp [y₂]
  have hbot_bad : (-y₂ 1) ^ (2 + 2 - 1) = -125 := by
    dsimp [y₂]
  have hcoord : (dcSource 2 1 (.inr 0)).2 ≠ (dcTarget 2 1 (.inl 0)).2 := by
    rw [dcSource_inr, dcTarget_def]; norm_num
  refine ⟨hdet1, by rw [hdet1]; norm_num, hsum1, hbot, hbot_bad, by decide, hcoord⟩

/-- **Erratum 7 (lines 309–317, 326, and 334, Section 5 Newton interpolation)**:
* Lines 309 and 317: at `n = 1`, `x₁ = (2, 0, 0, …)`, `e((1, 0), (1, 1)) = 1 ≠ 2 = x₀^1`, whereas
  `e((1, 0), (2, 1)) = 2 = x₀^1`.
* Line 334: `((2 : ℚ)^2 - 1^3) / (2 - 1) = 3 ≠ 7 = Finset.dividedDiffEval (Icc 2 3) x (·^3)`.
* Line 326 (`0 ≤ i, j ≤ n`): at `i = 0` (`n = 2`, `j = 1`), `e((0, 1), (3, 2)) = 0` (by
  `latticePathWeightSum_mainWeight_zero_fst`), whereas `dividedDiffEval (Icc 1 1) x₂ (·^2) = 1`; and
  at `n = 3`, `(i, j) = (3, 3)` (`i + j ≥ n + 3`), distinct nodes `x₀, x₁, x₂, x₃` (`x_k = 0` for
  `k ≥ 4`) fail `Set.InjOn` on `Icc 3 5` (`x₃ 4 = x₃ 5 = 0`), while `e((3, 3), (4, 3)) = 5 =
  Finset.completeHomog (Icc 3 5) x₃ 1`. -/
theorem erratum_newton_endpoint_and_diamond_counterexample :
    let x₁ : ℤ → ℚ := fun k ↦ if k = 0 then 2 else 0
    let x₂ : ℤ → ℚ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    let x₃ : ℤ → ℚ := fun k ↦ if k = 0 then 9 else if k = 1 then 1 else if k = 2 then 2
      else if k = 3 then 5 else 0
    latticePathWeightSum (mainWeight x₁) (1, 0) (1, 1) = 1 ∧
      latticePathWeightSum (mainWeight x₁) (1, 0) (2, 1) = 2 ∧
      ((2 : ℚ) ^ 2 - (1 : ℚ) ^ 3) / (2 - 1) = 3 ∧
      Finset.dividedDiffEval (Finset.Icc (2 : ℤ) 3)
        (fun k ↦ if k = 2 then (2 : ℚ) else 1) (fun t ↦ t ^ 3) = 7 ∧
      latticePathWeightSum (mainWeight x₂) (0, 1) (3, 2) = 0 ∧
      Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 1) x₂ (fun t ↦ t ^ 2) = 1 ∧
      Set.InjOn x₃ (Finset.Icc (0 : ℤ) 3 : Set ℤ) ∧
      ¬ Set.InjOn x₃ (Finset.Icc (3 : ℤ) 5 : Set ℤ) ∧
      latticePathWeightSum (mainWeight x₃) (3, 3) (4, 3) =
        Finset.completeHomog (Finset.Icc (3 : ℤ) 5) x₃ 1 := by
  intro x₁ x₂ x₃
  have ha : latticePathWeightSum (mainWeight x₁) (1, 0) (1, 1) = 1 := by
    rw [latticePathWeightSum_mainWeight_one_zero x₁ (by omega) (by omega)]
    simp
  have hb : latticePathWeightSum (mainWeight x₁) (1, 0) (2, 1) = 2 := by
    rw [latticePathWeightSum_mainWeight_one_zero x₁ (by omega) (by omega),
      show Finset.Icc ((1 : ℤ) + 1) (2 + 1 - 1) = {2} by decide, Finset.prod_singleton]
    dsimp [x₁]; norm_num
  have hdd_diam :
      Finset.dividedDiffEval (Finset.Icc (2 : ℤ) 3)
        (fun k ↦ if k = 2 then (2 : ℚ) else 1) (fun t ↦ t ^ 3) = 7 := by
    rw [Finset.dividedDiffEval_def, show Finset.Icc (2 : ℤ) 3 = {2, 3} by decide,
      Finset.sum_pair (by decide), show ({2, 3} : Finset ℤ).erase 2 = {3} by decide,
      show ({2, 3} : Finset ℤ).erase 3 = {2} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    norm_num
  have hi0 : latticePathWeightSum (mainWeight x₂) (0, 1) (3, 2) = 0 :=
    latticePathWeightSum_mainWeight_zero_fst x₂ 1 (by decide)
  have hi0_dd : Finset.dividedDiffEval (Finset.Icc (1 : ℤ) 1) x₂ (fun t ↦ t ^ 2) = 1 := by
    rw [show Finset.Icc (1 : ℤ) 1 = {1} by decide, Finset.dividedDiffEval_singleton]
    dsimp [x₂]; norm_num
  have hinj3 : Set.InjOn x₃ (Finset.Icc (0 : ℤ) 3 : Set ℤ) := fun a ha' b hb' hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha' hb'
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      first | rfl | (dsimp [x₃] at hab; norm_num at hab)
  have hnot3 : ¬ Set.InjOn x₃ (Finset.Icc (3 : ℤ) 5 : Set ℤ) := fun h ↦ by
    have h4 : (4 : ℤ) ∈ (Finset.Icc (3 : ℤ) 5 : Set ℤ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h5 : (5 : ℤ) ∈ (Finset.Icc (3 : ℤ) 5 : Set ℤ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h45 := h h4 h5 (by dsimp [x₃])
    norm_num at h45
  have hconfl : latticePathWeightSum (mainWeight x₃) (3, 3) (4, 3) =
      Finset.completeHomog (Finset.Icc (3 : ℤ) 5) x₃ 1 := by
    have hx3 : ∀ k : ℤ, (3 : ℤ) + 1 ≤ k → x₃ k = 0 := fun k hk ↦ by
      dsimp [x₃]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hch := latticePathWeightSum_mainWeight_eq_completeHomog x₃ 3 hx3 1 3 (by omega) le_rfl
    simpa [Nat.cast_one] using hch
  exact ⟨ha, hb, by norm_num, hdd_diam, hi0, hi0_dd, hinj3, hnot3, hconfl⟩

end SourceErrataCounterexamples

end Papers.arxiv_2003_09215
