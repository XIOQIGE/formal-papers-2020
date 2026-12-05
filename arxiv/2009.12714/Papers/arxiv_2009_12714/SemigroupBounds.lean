module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.Defs
public import Papers.arxiv_2009_12714.DiscreteSmoothing
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Basic
import all Papers.arxiv_2009_12714.Defs

/-!
# Semigroup Operator Bounds, Yosida Order-Condition Transfer, and Duhamel Taylor Expansion

Analytic $C_0$-semigroup infrastructure for Vu Thai Luan, *"Efficient exponential Runge--Kutta
methods of high order: construction and implementation"* (`arXiv:2009.12714v1`, BIT Numer. Math.
61 (2021), DOI `10.1007/s10543-020-00834-z`):

1. **Shifted $\varphi$-weight factorization & Abel summation** (`(3.8)`–`(3.9)`):
   `evalPhiWeight_shift_mem_domain`, `smul_generator_evalPhiWeight_shift`,
   `realOperator_evalPhiWeight_eq_generator_realOperator`,
   `sum_Icc_realOperator_evalPhiWeight_eq`, `norm_sum_realOperator_evalPhiWeight_abel_le`, and
   `exists_abel_bound_of_isAnalyticSemigroup`.
2. **Yosida strong-convergence transfer (`Cond1`–`Cond16`)**:
   `tendsto_phiSeries_yosidaApproximation`, `tendsto_evalPhiWeight_yosidaApproximation`,
   generic transfer theorems, and semigroup realizations
   `evalPhiWeight_psi_eq_zero_of_cond1`–`..._cond8`, `semigroup_cond3`–`semigroup_cond16`.
3. **Mild-solution Duhamel Taylor expansion**: `duhamel_mild_taylor_sub_le`.
-/

public section

open Filter MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups
open scoped BigOperators Topology

namespace Papers.arxiv_2009_12714

universe u

section ShiftedFactorization

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem evalPhiWeight_shift_list_mem_domain (S : StronglyContinuousSemigroup X)
    {h : ℝ} (hh : 0 < h) (v : X) :
    ∀ l : List (ℝ × ℕ × ℝ), (∀ t ∈ l, 0 ≤ t.2.2) →
      (l.map fun t ↦ (t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)).sum v ∈
        S.domain := by
  intro l hl
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_apply]; exact S.domain.zero_mem
  | cons t ts ih =>
    have hts : ∀ s ∈ ts, 0 ≤ s.2.2 := fun s hs ↦ hl s (by simp [hs])
    simp only [List.map_cons, List.sum_cons, add_apply, smul_apply]
    rcases eq_or_lt_of_le (hl t (by simp)) with h0 | hpos
    · rw [← h0, mul_zero, zero_smul, zero_add]; exact ih hts
    · exact S.domain.add_mem
        (S.domain.smul_mem _ (S.phiOperator_succ_mem_domain t.2.1 (mul_pos hpos hh) v)) (ih hts)

/-- For any `PhiWeight` with nonnegative argument scales and step size `h > 0`, the shifted
semigroup operator `evalPhiWeight w.shift S h` maps every vector `v : X` into `S.domain`. -/
theorem evalPhiWeight_shift_mem_domain (w : PhiWeight) (hw : w.HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 < h) (v : X) :
    evalPhiWeight w.shift S h v ∈ S.domain := by
  rw [evalPhiWeight_def, PhiWeight.shift_terms, List.map_map]
  simpa [Function.comp_def] using evalPhiWeight_shift_list_mem_domain S hh v w.terms hw

private theorem smul_generator_evalPhiWeight_shift_list (S : StronglyContinuousSemigroup X)
    {h : ℝ} (hh : 0 < h) (v : X) :
    ∀ (l : List (ℝ × ℕ × ℝ)) (hl : ∀ t ∈ l, 0 ≤ t.2.2),
      h • S.generator ⟨(l.map fun t ↦
          (t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)).sum v,
          S.generator_domain.symm ▸ evalPhiWeight_shift_list_mem_domain S hh v l hl⟩ =
        (l.map fun t ↦ t.1 • S.phiOperator t.2.1 (t.2.2 * h)).sum v -
          (l.map fun t ↦ t.1 * (t.2.1.factorial : ℝ)⁻¹).sum • v := by
  intro l hl
  induction l with
  | nil =>
    have hz : (⟨(([] : List (ℝ × ℕ × ℝ)).map fun t ↦
        (t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)).sum v,
        S.generator_domain.symm ▸ evalPhiWeight_shift_list_mem_domain S hh v [] hl⟩ :
          S.generator.domain) = 0 := Subtype.ext (by simp)
    rw [hz, S.generator.map_zero, smul_zero]; simp
  | cons t ts ih =>
    have hts : ∀ s ∈ ts, 0 ≤ s.2.2 := fun s hs ↦ hl s (by simp [hs])
    have hhead_mem : ((t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)) v ∈ S.domain := by
      rw [smul_apply]
      rcases eq_or_lt_of_le (hl t (by simp)) with h0 | hpos
      · rw [← h0, mul_zero, zero_smul]; exact S.domain.zero_mem
      · exact S.domain.smul_mem _ (S.phiOperator_succ_mem_domain t.2.1 (mul_pos hpos hh) v)
    let xhead : S.generator.domain := ⟨_, S.generator_domain.symm ▸ hhead_mem⟩
    let xtail : S.generator.domain :=
      ⟨_, S.generator_domain.symm ▸ evalPhiWeight_shift_list_mem_domain S hh v ts hts⟩
    have hsplit : (⟨((t :: ts).map fun t ↦
        (t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)).sum v,
        S.generator_domain.symm ▸ evalPhiWeight_shift_list_mem_domain S hh v (t :: ts) hl⟩ :
          S.generator.domain) = xhead + xtail := Subtype.ext (by
      simp only [List.map_cons, List.sum_cons, add_apply, Submodule.coe_add, xhead, xtail])
    have hhead_eq : h • S.generator xhead =
        t.1 • S.phiOperator t.2.1 (t.2.2 * h) v - (t.1 * (t.2.1.factorial : ℝ)⁻¹) • v := by
      rcases eq_or_lt_of_le (hl t (by simp)) with h0 | hpos
      · have hx0 : xhead = 0 := Subtype.ext (by simp [xhead, ← h0])
        rw [hx0, S.generator.map_zero, smul_zero, ← h0, zero_mul, S.phiOperator_zero_step]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, sub_self]
      · let y : S.generator.domain := ⟨S.phiOperator (t.2.1 + 1) (t.2.2 * h) v,
          S.generator_domain.symm ▸ S.phiOperator_succ_mem_domain t.2.1 (mul_pos hpos hh) v⟩
        have hxy : xhead = (t.1 * t.2.2) • y := Subtype.ext (by simp [xhead, y])
        rw [hxy, S.generator.map_smul, smul_smul,
          show h * (t.1 * t.2.2) = t.1 * (t.2.2 * h) by ring, ← smul_smul,
          S.smul_generator_phiOperator_succ t.2.1 (mul_pos hpos hh) v, smul_sub, smul_smul]
    rw [hsplit, S.generator.map_add, smul_add, hhead_eq, ih hts]
    simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, add_smul]; abel

/-- Unbounded generator factorization for shifted $\varphi$-weights:
$h A(w^{\mathrm{shift}}(h; S) v) = w(h; S) v - w(0) v$ for $h > 0$ and every $v \in X$. -/
theorem smul_generator_evalPhiWeight_shift (w : PhiWeight) (hw : w.HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 < h) (v : X) :
    h • S.generator ⟨evalPhiWeight w.shift S h v,
        S.generator_domain.symm ▸ evalPhiWeight_shift_mem_domain w hw S hh v⟩ =
      evalPhiWeight w S h v - w.scalarZero • v := by
  have hsub : (⟨evalPhiWeight w.shift S h v,
      S.generator_domain.symm ▸ evalPhiWeight_shift_mem_domain w hw S hh v⟩ :
        S.generator.domain) =
      ⟨(w.terms.map fun t ↦ (t.1 * t.2.2) • S.phiOperator (t.2.1 + 1) (t.2.2 * h)).sum v,
        S.generator_domain.symm ▸ evalPhiWeight_shift_list_mem_domain S hh v w.terms hw⟩ :=
    Subtype.ext (by simp [evalPhiWeight_def, PhiWeight.shift_terms, Function.comp_def])
  rw [hsub, smul_generator_evalPhiWeight_shift_list S hh v w.terms hw, evalPhiWeight_def,
    PhiWeight.scalarZero_def]

/-- Commutation form of the shifted-weight generator factorization: when $w(0) = 0$ and $h > 0$,
$S(t) w(h; S) v = h A(S(t) w^{\mathrm{shift}}(h; S) v)$ for all $t \in \mathbb{R}$ and $v$. -/
theorem realOperator_evalPhiWeight_eq_generator_realOperator (w : PhiWeight)
    (hw : w.HasNonnegScales) (hw0 : w.scalarZero = 0)
    (S : StronglyContinuousSemigroup X) {h t : ℝ} (hh : 0 < h) (v : X) :
    ∃ hmem : S.realOperator t (evalPhiWeight w.shift S h v) ∈ S.domain,
      S.realOperator t (evalPhiWeight w S h v) =
        h • S.generator ⟨S.realOperator t (evalPhiWeight w.shift S h v),
          S.generator_domain.symm ▸ hmem⟩ := by
  have hshift := evalPhiWeight_shift_mem_domain w hw S hh v
  refine ⟨S.realOperator_mem_domain hshift, ?_⟩
  rw [S.realOperator_generator_map (s := t) ⟨evalPhiWeight w.shift S h v, hshift⟩,
    ← _root_.map_smul, smul_generator_evalPhiWeight_shift w hw S hh v, hw0, zero_smul, sub_zero]

omit [CompleteSpace X] in
private theorem abel_sum_Icc (B : ℕ → X →L[ℝ] X) (hB0 : B 0 = 0) (z : ℕ → X) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (B j - B (j - 1)) (z (m - j)) =
      B m (z 0) + ∑ j ∈ Finset.Icc 1 (m - 1), B j (z (m - j) - z (m - j - 1)) := by
  cases m with
  | zero => simp [hB0]
  | succ k =>
    simp only [sub_apply, Finset.sum_sub_distrib, Nat.add_sub_cancel]
    have h1 : ∑ j ∈ Finset.Icc 1 (k + 1), B j (z (k + 1 - j)) =
        (∑ j ∈ Finset.Icc 1 k, B j (z (k + 1 - j))) + B (k + 1) (z 0) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self]
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), B (j - 1) (z (k + 1 - j)) =
        ∑ j ∈ Finset.Icc 1 k, B j (z (k - j)) := by
      have hbij : ∑ j ∈ Finset.Icc 1 (k + 1), B (j - 1) (z (k + 1 - j)) =
          ∑ i ∈ Finset.Icc 0 k, B i (z (k - i)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb _ ↦ ?_)
          (fun b hb ↦ ⟨b + 1, ?_, by omega⟩) (fun j hj ↦ ?_) <;>
          simp only [Finset.mem_Icc] at * <;> try omega
        rw [show k + 1 - j = k - (j - 1) by omega]
      rw [hbij, ← Finset.add_sum_erase (Finset.Icc 0 k) (fun i ↦ B i (z (k - i)))
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩), hB0, zero_apply, zero_add]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [h1, h2, show ∀ A C D : X, (A + D) - C = D + (A - C) by intro _ _ _; abel,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_sub, show k + 1 - j - 1 = k - j by omega]

/-- Exact Abel summation identity `(3.8)`–`(3.9)` for `∑ j ∈ Finset.Icc 1 (n - 1)` against a
discrete parabolic smoothing sequence `B`. -/
theorem sum_Icc_realOperator_evalPhiWeight_eq
    (S : StronglyContinuousSemigroup X) {T₀ : ℝ} (B : ℕ → ℝ → X →L[ℝ] X)
    (hB0 : ∀ h : ℝ, B 0 h = 0)
    (hB_step : ∀ (j : ℕ) (h : ℝ) (x : X), 1 ≤ j → 0 < h → (j : ℝ) * h ≤ T₀ →
      ∃ hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain,
        h • S.generator ⟨S.realOperator ((j : ℝ) * h) x, S.generator_domain.symm ▸ hmem⟩ =
          (B j h - B (j - 1) h) x)
    (w : PhiWeight) (hw : w.HasNonnegScales) (hw0 : w.scalarZero = 0)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) * h ≤ T₀) (y : ℕ → X) :
    ∑ j ∈ Finset.Icc 1 (n - 1),
        S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j))) =
      B (n - 1) h (evalPhiWeight w.shift S h (y 0)) +
        ∑ j ∈ Finset.Icc 1 (n - 2),
          B j h (evalPhiWeight w.shift S h (y (n - 1 - j) - y (n - 2 - j))) := by
  have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
      S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j))) =
        (B j h - B (j - 1) h) (evalPhiWeight w.shift S h (y (n - 1 - j))) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hjT : (j : ℝ) * h ≤ T₀ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hnT
    obtain ⟨hmem1, heq1⟩ := realOperator_evalPhiWeight_eq_generator_realOperator
      w hw hw0 S (t := (j : ℝ) * h) hh (y (n - 1 - j))
    obtain ⟨hmem2, heq2⟩ := hB_step j h (evalPhiWeight w.shift S h (y (n - 1 - j))) hj.1 hh hjT
    have hdom : (⟨S.realOperator ((j : ℝ) * h) (evalPhiWeight w.shift S h (y (n - 1 - j))),
        S.generator_domain.symm ▸ hmem1⟩ : S.generator.domain) =
        ⟨_, S.generator_domain.symm ▸ hmem2⟩ := Subtype.ext rfl
    rw [heq1, hdom, heq2]
  rw [Finset.sum_congr rfl hterm, abel_sum_Icc (fun j ↦ B j h) (hB0 h)
    (fun k ↦ evalPhiWeight w.shift S h (y k)) (n - 1), show n - 1 - 1 = n - 2 by omega]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show n - 1 - j - 1 = n - 2 - j by omega, ← map_sub (evalPhiWeight w.shift S h)]

/-- Uniform Abel summation norm bound `(3.9)` for
`∑ j ∈ Finset.range n, S(j h) w(h; S) y(n - 1 - j)` under a discrete parabolic smoothing
sequence `B`. -/
theorem norm_sum_realOperator_evalPhiWeight_abel_le
    (S : StronglyContinuousSemigroup X) {T₀ C_smooth : ℝ} (B : ℕ → ℝ → X →L[ℝ] X)
    (hB_norm : ∀ (k : ℕ) (h : ℝ), 0 < h → (k : ℝ) * h ≤ T₀ → ‖B k h‖ ≤ C_smooth)
    (hB0 : ∀ h : ℝ, B 0 h = 0)
    (hB_step : ∀ (j : ℕ) (h : ℝ) (x : X), 1 ≤ j → 0 < h → (j : ℝ) * h ≤ T₀ →
      ∃ hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain,
        h • S.generator ⟨S.realOperator ((j : ℝ) * h) x, S.generator_domain.symm ▸ hmem⟩ =
          (B j h - B (j - 1) h) x)
    (w : PhiWeight) (hw : w.HasNonnegScales) (hw0 : w.scalarZero = 0)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) * h ≤ T₀)
    {y : ℕ → X} {Y₀ Y₁ : ℝ} (hY₁ : 0 ≤ Y₁) (hy₀ : ∀ k < n, ‖y k‖ ≤ Y₀)
    (hy₁ : ∀ k, k + 1 < n - 1 → ‖y (k + 1) - y k‖ ≤ Y₁ * h) :
    ‖∑ j ∈ Finset.range n,
        S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j)))‖ ≤
      ‖evalPhiWeight w S h‖ * Y₀ + C_smooth * ‖evalPhiWeight w.shift S h‖ * (Y₀ + T₀ * Y₁) := by
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hh) hnT
  have hC_nn : 0 ≤ C_smooth := (norm_nonneg (B 0 h)).trans
    (by simpa using hB_norm 0 h hh (by simpa using hT₀_pos.le))
  have hsplit : ∑ j ∈ Finset.range n,
      S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j))) =
      evalPhiWeight w S h (y (n - 1)) + ∑ j ∈ Finset.Icc 1 (n - 1),
        S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j))) := by
    rw [← Finset.add_sum_erase (Finset.range n) _ (Finset.mem_range.mpr hn)]
    simp only [Nat.cast_zero, zero_mul, S.realOperator_zero_apply, Nat.sub_zero]
    exact congrArg _ (Finset.sum_congr
      (by ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl)
  rw [hsplit, sum_Icc_realOperator_evalPhiWeight_eq S B hB0 hB_step w hw hw0 hh hn hnT y]
  have hhead : ‖evalPhiWeight w S h (y (n - 1))‖ ≤ ‖evalPhiWeight w S h‖ * Y₀ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hy₀ (n - 1) (by omega)) (norm_nonneg _))
  have hBk : ∀ (k : ℕ) (hk : (k : ℝ) * h ≤ T₀) (z : X) {b : ℝ} (hbz : ‖z‖ ≤ b),
      ‖B k h (evalPhiWeight w.shift S h z)‖ ≤ C_smooth * ‖evalPhiWeight w.shift S h‖ * b :=
    fun k hk z b hbz ↦ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hB_norm k h hh hk) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hbz (norm_nonneg _))) (norm_nonneg _) hC_nn)).trans_eq
      (by ring)
  have hm0 := hBk (n - 1) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans
    hnT) (y 0) (hy₀ 0 hn)
  have htail_each : ∀ j ∈ Finset.Icc 1 (n - 2),
      ‖B j h (evalPhiWeight w.shift S h (y (n - 1 - j) - y (n - 2 - j)))‖ ≤
        C_smooth * ‖evalPhiWeight w.shift S h‖ * (Y₁ * h) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hjT : (j : ℝ) * h ≤ T₀ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hnT
    have hk : (n - 2 - j) + 1 = n - 1 - j := by omega
    exact hBk j hjT _ (by simpa only [hk] using hy₁ (n - 2 - j) (by omega))
  have htail : ‖∑ j ∈ Finset.Icc 1 (n - 2),
      B j h (evalPhiWeight w.shift S h (y (n - 1 - j) - y (n - 2 - j)))‖ ≤
      C_smooth * ‖evalPhiWeight w.shift S h‖ * (T₀ * Y₁) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum htail_each).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n - 2 + 1 - 1 = n - 2 by omega]
    have hcard_le : ((n - 2 : ℕ) : ℝ) * h ≤ T₀ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hnT
    calc ((n - 2 : ℕ) : ℝ) * (C_smooth * ‖evalPhiWeight w.shift S h‖ * (Y₁ * h))
        = C_smooth * ‖evalPhiWeight w.shift S h‖ * ((((n - 2 : ℕ) : ℝ) * h) * Y₁) := by ring
      _ ≤ C_smooth * ‖evalPhiWeight w.shift S h‖ * (T₀ * Y₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hY₁)
            (mul_nonneg hC_nn (norm_nonneg _))
  calc ‖evalPhiWeight w S h (y (n - 1)) + (B (n - 1) h (evalPhiWeight w.shift S h (y 0)) +
        ∑ j ∈ Finset.Icc 1 (n - 2),
          B j h (evalPhiWeight w.shift S h (y (n - 1 - j) - y (n - 2 - j))))‖
      ≤ ‖evalPhiWeight w S h (y (n - 1))‖ +
          (‖B (n - 1) h (evalPhiWeight w.shift S h (y 0))‖ + ‖∑ j ∈ Finset.Icc 1 (n - 2),
            B j h (evalPhiWeight w.shift S h (y (n - 1 - j) - y (n - 2 - j)))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖evalPhiWeight w S h‖ * Y₀ + (C_smooth * ‖evalPhiWeight w.shift S h‖ * Y₀ +
          C_smooth * ‖evalPhiWeight w.shift S h‖ * (T₀ * Y₁)) :=
        add_le_add hhead (add_le_add hm0 htail)
    _ = ‖evalPhiWeight w S h‖ * Y₀ + C_smooth * ‖evalPhiWeight w.shift S h‖ * (Y₀ + T₀ * Y₁) := by
        ring

end ShiftedFactorization

section ComplexAnalytic

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Existence of a discrete parabolic Abel summation constant `C_smooth > 0` for any
complex-linear analytic $C_0$-semigroup `S` on `[0, T₀]`. -/
theorem exists_abel_bound_of_isAnalyticSemigroup
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ha : S.IsAnalyticSemigroup hS) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C_smooth > 0, ∀ (w : PhiWeight), w.HasNonnegScales → w.scalarZero = 0 →
      ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * h ≤ T₀ →
      ∀ {y : ℕ → X} {Y₀ Y₁ : ℝ}, 0 ≤ Y₁ → (∀ k < n, ‖y k‖ ≤ Y₀) →
      (∀ k, k + 1 < n - 1 → ‖y (k + 1) - y k‖ ≤ Y₁ * h) →
      ‖∑ j ∈ Finset.range n,
          S.realOperator ((j : ℝ) * h) (evalPhiWeight w S h (y (n - 1 - j)))‖ ≤
        ‖evalPhiWeight w S h‖ * Y₀ + C_smooth * ‖evalPhiWeight w.shift S h‖ * (Y₀ + T₀ * Y₁) := by
  obtain ⟨C, B, hC, hB_norm, hB0, hB_step⟩ :=
    exists_discrete_parabolic_smoothing_seq_real S hS ha hT₀
  exact ⟨C, hC, fun w hw hw0 h hh n hn hnT y Y₀ Y₁ hY₁ hy₀ hy₁ ↦
    norm_sum_realOperator_evalPhiWeight_abel_le S B hB_norm hB0 hB_step w hw hw0 hh hn hnT
      hY₁ hy₀ hy₁⟩

end ComplexAnalytic

section YosidaTransfer

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] [NormedSpace ℝ X] in
private theorem tendsto_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X} {a : ι → X}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun mu ↦ ∑ i ∈ s, f i mu) Filter.atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniform eventual operator-norm bound and strong convergence of `phiSeries k (t • A_mu)` to
`S.phiOperator k t` as `mu → +∞` for `t ≥ 0`. -/
theorem tendsto_phiSeries_yosidaApproximation (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ C > 0, ∀ᶠ mu : ℝ in Filter.atTop,
      ‖phiSeries k (t • LinearPMap.yosidaApproximation S.generator mu)‖ ≤ C) ∧
    ∀ v : X, Filter.Tendsto
      (fun mu : ℝ ↦ phiSeries k (t • LinearPMap.yosidaApproximation S.generator mu) v)
      Filter.atTop (𝓝 (S.phiOperator k t v)) := by
  constructor
  · have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
    refine ⟨M * Real.exp (2 * max ω 0 * t) / (k.factorial : ℝ), by positivity, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (2 * max ω 0 + 1)] with mu hmu
    have hbd := norm_phiSeries_smul_le_of_norm_exp_le hM_pos.le ht
      (fun s hs ↦ TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_generator_le_of_ge hb hmu
        hs.1) k
    rwa [max_eq_left (by positivity : 0 ≤ 2 * max ω 0)] at hbd
  · intro v; cases k with
    | zero =>
      simp only [phiSeries_zero, S.phiOperator_zero]
      exact (S.tendstoUniformlyOn_exp_yosidaApproximation_generator v t).tendsto_at
        (Set.right_mem_Icc.mpr ht)
    | succ j =>
      simp_rw [phiSeries_succ_apply_eq_integral, S.phiOperator_succ_apply]
      rw [Metric.tendsto_nhds]; intro ε hε
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (S.tendstoUniformlyOn_exp_yosidaApproximation_generator v t) (ε / 2) (half_pos hε)
      filter_upwards [hunif] with mu hmu
      have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) •
          NormedSpace.exp ((1 - θ) • (t • LinearPMap.yosidaApproximation S.generator mu)) v)
          volume 0 1 := Continuous.intervalIntegrable
        (((continuous_pow j).div_const _).smul ((ContinuousLinearMap.apply ℝ X v).continuous.comp
          ((differentiable_exp_smul_const ℝ
            (t • LinearPMap.yosidaApproximation S.generator mu)).continuous.comp
            (continuous_const.sub continuous_id)))) 0 1
      rw [dist_eq_norm,
        ← intervalIntegral.integral_sub hint1 (S.intervalIntegrable_phiIntegrand j t v)]
      have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
          ‖(θ ^ j / (j.factorial : ℝ)) •
            NormedSpace.exp ((1 - θ) • (t • LinearPMap.yosidaApproximation S.generator mu)) v -
            (θ ^ j / (j.factorial : ℝ)) • S.realOperator ((1 - θ) * t) v‖ ≤ ε / 2 := by
        rw [Set.uIoc_of_le zero_le_one]; rintro θ ⟨hθ0, hθ1⟩
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
        have hd := hmu ((1 - θ) * t)
          ⟨mul_nonneg (sub_nonneg.mpr hθ1) ht, mul_le_of_le_one_left ht (by linarith)⟩
        rw [dist_eq_norm, norm_sub_rev] at hd
        have hcoeff : θ ^ j / (j.factorial : ℝ) ≤ 1 := div_le_one_of_le₀
          ((pow_le_one₀ hθ0.le hθ1).trans (Nat.one_le_cast.mpr j.factorial_pos))
          (Nat.cast_nonneg _)
        exact (mul_le_mul hcoeff hd.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [sub_zero, abs_one, mul_one] at hint_norm; linarith

private theorem tendsto_evalPhiWeight_list_yosidaApproximation
    (S : StronglyContinuousSemigroup X) {ω M : ℝ} (hb : S.HasGrowthBound ω M) {h : ℝ}
    (hh : 0 ≤ h) :
    ∀ (l : List (ℝ × ℕ × ℝ)), (∀ t ∈ l, 0 ≤ t.2.2) →
      (∃ C > 0, ∀ᶠ mu : ℝ in Filter.atTop, ‖(l.map fun t ↦ t.1 • phiSeries t.2.1
          ((t.2.2 * h) • LinearPMap.yosidaApproximation S.generator mu)).sum‖ ≤ C) ∧
      ∀ v : X, Filter.Tendsto (fun mu : ℝ ↦ (l.map fun t ↦ t.1 • phiSeries t.2.1
          ((t.2.2 * h) • LinearPMap.yosidaApproximation S.generator mu)).sum v)
        Filter.atTop (𝓝 ((l.map fun t ↦ t.1 • S.phiOperator t.2.1 (t.2.2 * h)).sum v)) := by
  intro l hl
  induction l with
  | nil =>
    refine ⟨⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by simp⟩, fun _ ↦ ?_⟩
    simp only [List.map_nil, List.sum_nil, zero_apply]; exact tendsto_const_nhds
  | cons t ts ih =>
    obtain ⟨⟨C₁, _, hB₁⟩, hT₁⟩ :=
      tendsto_phiSeries_yosidaApproximation S hb t.2.1 (mul_nonneg (hl t (by simp)) hh)
    obtain ⟨⟨C₂, _, hB₂⟩, hT₂⟩ := ih fun s hs ↦ hl s (by simp [hs])
    refine ⟨⟨|t.1| * C₁ + C₂ + 1, by positivity, ?_⟩, fun v ↦ ?_⟩
    · filter_upwards [hB₁, hB₂] with mu hmu1 hmu2
      simp only [List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_left hmu1 (abs_nonneg t.1)])
    · simp only [List.map_cons, List.sum_cons, add_apply, smul_apply]
      exact ((hT₁ v).const_smul t.1).add (hT₂ v)

/-- Uniform eventual operator-norm bound and strong convergence of `w.eval (h • A_mu)` to
`evalPhiWeight w S h` as `mu → +∞` for any `w` with nonnegative scales and `h ≥ 0`. -/
theorem tendsto_evalPhiWeight_yosidaApproximation (w : PhiWeight) (hw : w.HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) :
    (∃ C > 0, ∀ᶠ mu : ℝ in Filter.atTop,
      ‖w.eval (h • LinearPMap.yosidaApproximation S.generator mu)‖ ≤ C) ∧
    ∀ v : X, Filter.Tendsto
      (fun mu : ℝ ↦ w.eval (h • LinearPMap.yosidaApproximation S.generator mu) v)
      Filter.atTop (𝓝 (evalPhiWeight w S h v)) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  simp_rw [PhiWeight.eval_def, evalPhiWeight_def, smul_smul]
  exact tendsto_evalPhiWeight_list_yosidaApproximation S hb hh w.terms hw

omit [CompleteSpace X] in
private theorem tendsto_clm_apply {F : ℝ → X →L[ℝ] X} {F₀ : X →L[ℝ] X}
    (hF : (∃ C > 0, ∀ᶠ mu : ℝ in Filter.atTop, ‖F mu‖ ≤ C) ∧
      ∀ v : X, Filter.Tendsto (fun mu ↦ F mu v) Filter.atTop (𝓝 (F₀ v)))
    {g : ℝ → X} {z : X} (hg : Filter.Tendsto g Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun mu ↦ F mu (g mu)) Filter.atTop (𝓝 (F₀ z)) :=
  ContinuousLinearMap.tendsto_apply_of_eventually_norm_le hF.1.choose_spec.2 (hF.2 z) hg

omit [CompleteSpace X] in
private theorem tendsto_clm_mul_comp {F : ℝ → X →L[ℝ] X} {F₀ : X →L[ℝ] X}
    (hF : (∃ C > 0, ∀ᶠ mu : ℝ in Filter.atTop, ‖F mu‖ ≤ C) ∧
      ∀ v : X, Filter.Tendsto (fun mu ↦ F mu v) Filter.atTop (𝓝 (F₀ v)))
    (J : X →L[ℝ] X) {G : ℝ → X →L[ℝ] X} {G₀ : X →L[ℝ] X} (v : X)
    (hG : Filter.Tendsto (fun mu ↦ G mu v) Filter.atTop (𝓝 (G₀ v))) :
    Filter.Tendsto (fun mu ↦ (F mu * J * G mu) v) Filter.atTop
      (𝓝 ((F₀.comp (J.comp G₀)) v)) := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact tendsto_clm_apply hF (J.continuous.continuousAt.tendsto.comp hG)

/-- Yosida strong-convergence transfer for single-weight conditions (`Cond1`, `Cond2`, `Cond4`,
`Cond8`). -/
theorem evalPhiWeight_eq_zero_of_forall_eval_eq_zero (w : PhiWeight) (hw : w.HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h)
    (h_alg : ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      w.eval Z = 0) :
    evalPhiWeight w S h = 0 := by
  ext v; rw [zero_apply]
  exact tendsto_nhds_unique ((tendsto_evalPhiWeight_yosidaApproximation w hw S hh).2 v |>.congr
    fun mu ↦ by rw [h_alg (𝔸 := X →L[ℝ] X) _, zero_apply]) tendsto_const_nhds

/-- Yosida strong-convergence transfer for single-nested products (`Cond3`, `Cond5`, `Cond7`,
`Cond9`, `Cond13`, `Cond16`). -/
theorem sum_smul_evalPhiWeight_comp_eq_zero {s : ℕ} (α : Fin s → ℝ) (u₁ u₂ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales) (hu₂ : ∀ i : Fin s, (u₂ i).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X)
    (h_alg : ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
      ∑ i : Fin s, α i • ((u₁ i).eval Z * K * (u₂ i).eval Z) = 0) :
    ∑ i : Fin s, α i • ((evalPhiWeight (u₁ i) S h).comp
      (J.comp (evalPhiWeight (u₂ i) S h))) = 0 := by
  ext v
  let F : ℝ → X := fun mu ↦ (∑ i : Fin s,
    α i • ((u₁ i).eval (h • LinearPMap.yosidaApproximation S.generator mu) * J *
      (u₂ i).eval (h • LinearPMap.yosidaApproximation S.generator mu))) v
  have ht : Filter.Tendsto F Filter.atTop (𝓝 ((∑ i : Fin s, α i •
      ((evalPhiWeight (u₁ i) S h).comp (J.comp (evalPhiWeight (u₂ i) S h)))) v)) := by
    dsimp only [F]; simp only [sum_apply, smul_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ Filter.Tendsto.const_smul ?_ (α i)
    exact tendsto_clm_mul_comp (tendsto_evalPhiWeight_yosidaApproximation (u₁ i) (hu₁ i) S hh) J v
      ((tendsto_evalPhiWeight_yosidaApproximation (u₂ i) (hu₂ i) S hh).2 v)
  rw [zero_apply]
  exact tendsto_nhds_unique
    (ht.congr fun mu ↦ by dsimp only [F]; rw [h_alg (𝔸 := X →L[ℝ] X) _ J, zero_apply])
    tendsto_const_nhds

/-- Yosida strong-convergence transfer for two-nested sums (`Cond6`, `Cond10`, `Cond12`,
`Cond14`). -/
theorem sum_smul_evalPhiWeight_comp2_eq_zero {s : ℕ} (α β : Fin s → ℝ)
    (u₁ : Fin s → PhiWeight) (u₂ : Fin s → Fin s → PhiWeight) (u₃ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales)
    (hu₂ : ∀ i j : Fin s, (u₂ i j).HasNonnegScales)
    (hu₃ : ∀ j : Fin s, (u₃ j).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J K : X →L[ℝ] X)
    (h_alg : ∀ Z : X →L[ℝ] X,
      ∑ i : Fin s, α i • ((u₁ i).eval Z * J * ∑ j : Fin s,
        if (j : ℕ) < (i : ℕ) then β j • ((u₂ i j).eval Z * K * (u₃ j).eval Z) else 0) = 0) :
    ∑ i : Fin s, α i • ((evalPhiWeight (u₁ i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        β j • ((evalPhiWeight (u₂ i j) S h).comp (K.comp (evalPhiWeight (u₃ j) S h)))
      else 0))) = 0 := by
  ext v
  let F : ℝ → X := fun mu ↦ (∑ i : Fin s, α i •
    ((u₁ i).eval (h • LinearPMap.yosidaApproximation S.generator mu) * J *
      ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        β j • ((u₂ i j).eval (h • LinearPMap.yosidaApproximation S.generator mu) * K *
          (u₃ j).eval (h • LinearPMap.yosidaApproximation S.generator mu)) else 0)) v
  have ht : Filter.Tendsto F Filter.atTop (𝓝 ((∑ i : Fin s, α i • ((evalPhiWeight (u₁ i) S h).comp
      (J.comp (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        β j • ((evalPhiWeight (u₂ i j) S h).comp (K.comp (evalPhiWeight (u₃ j) S h)))
      else 0)))) v)) := by
    dsimp only [F]; simp only [sum_apply, smul_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ Filter.Tendsto.const_smul ?_ (α i)
    refine tendsto_clm_mul_comp
      (tendsto_evalPhiWeight_yosidaApproximation (u₁ i) (hu₁ i) S hh) J v ?_
    simp only [sum_apply]; refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    split_ifs with hlt
    · simp only [smul_apply]
      exact (tendsto_clm_mul_comp
        (tendsto_evalPhiWeight_yosidaApproximation (u₂ i j) (hu₂ i j) S hh) K v
        ((tendsto_evalPhiWeight_yosidaApproximation (u₃ j) (hu₃ j) S hh).2 v)).const_smul (β j)
    · exact tendsto_const_nhds
  rw [zero_apply]
  exact tendsto_nhds_unique (ht.congr fun mu ↦ by dsimp only [F]; rw [h_alg _, zero_apply])
    tendsto_const_nhds

/-- Yosida strong-convergence transfer for three-nested sums (`Cond11`). -/
theorem sum_evalPhiWeight_comp3_eq_zero {s : ℕ}
    (u₁ : Fin s → PhiWeight) (u₂ : Fin s → Fin s → PhiWeight) (u₃ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales)
    (hu₂ : ∀ i j : Fin s, (u₂ i j).HasNonnegScales)
    (hu₃ : ∀ k : Fin s, (u₃ k).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X)
    (h_alg : ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
      ∑ i : Fin s, (u₁ i).eval Z * K * (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (u₂ i j).eval Z * K * (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
          (u₂ j k).eval Z * K * (u₃ k).eval Z else 0) else 0) = 0) :
    ∑ i : Fin s, (evalPhiWeight (u₁ i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        (evalPhiWeight (u₂ i j) S h).comp (J.comp (∑ k : Fin s,
          if (k : ℕ) < (j : ℕ) then
            (evalPhiWeight (u₂ j k) S h).comp (J.comp (evalPhiWeight (u₃ k) S h))
          else 0))
      else 0)) = 0 := by
  ext v
  let F : ℝ → X := fun mu ↦ (∑ i : Fin s,
    (u₁ i).eval (h • LinearPMap.yosidaApproximation S.generator mu) * J *
      ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (u₂ i j).eval (h • LinearPMap.yosidaApproximation S.generator mu) * J *
          ∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
            (u₂ j k).eval (h • LinearPMap.yosidaApproximation S.generator mu) * J *
              (u₃ k).eval (h • LinearPMap.yosidaApproximation S.generator mu) else 0 else 0) v
  have ht : Filter.Tendsto F Filter.atTop (𝓝 ((∑ i : Fin s, (evalPhiWeight (u₁ i) S h).comp
      (J.comp (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (evalPhiWeight (u₂ i j) S h).comp
        (J.comp (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
          (evalPhiWeight (u₂ j k) S h).comp (J.comp (evalPhiWeight (u₃ k) S h))
        else 0)) else 0))) v)) := by
    dsimp only [F]; simp only [sum_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_clm_mul_comp
      (tendsto_evalPhiWeight_yosidaApproximation (u₁ i) (hu₁ i) S hh) J v ?_
    simp only [sum_apply]; refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    split_ifs with hji
    · refine tendsto_clm_mul_comp
        (tendsto_evalPhiWeight_yosidaApproximation (u₂ i j) (hu₂ i j) S hh) J v ?_
      simp only [sum_apply]; refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      split_ifs with hkj
      · exact tendsto_clm_mul_comp
          (tendsto_evalPhiWeight_yosidaApproximation (u₂ j k) (hu₂ j k) S hh) J v
          ((tendsto_evalPhiWeight_yosidaApproximation (u₃ k) (hu₃ k) S hh).2 v)
      · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  rw [zero_apply]
  exact tendsto_nhds_unique
    (ht.congr fun mu ↦ by dsimp only [F]; rw [h_alg (𝔸 := X →L[ℝ] X) _ J, zero_apply])
    tendsto_const_nhds

/-- Yosida strong-convergence transfer for bilinear conditions (`Cond15`). -/
theorem sum_evalPhiWeight_bilinear_apply_eq_zero {s : ℕ} (u₁ u₂ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales) (hu₂ : ∀ i : Fin s, (u₂ i).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h)
    (B : X →L[ℝ] X →L[ℝ] X) (v : X)
    (h_alg : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Z : E →L[ℝ] E) (B' : E →L[ℝ] E →L[ℝ] E) (w : E),
      ∑ i : Fin s, (u₁ i).eval Z (B' ((u₂ i).eval Z w) ((u₂ i).eval Z w)) = 0) :
    ∑ i : Fin s, evalPhiWeight (u₁ i) S h
      (B (evalPhiWeight (u₂ i) S h v) (evalPhiWeight (u₂ i) S h v)) = 0 := by
  let F : ℝ → X := fun mu ↦ ∑ i : Fin s,
    (u₁ i).eval (h • LinearPMap.yosidaApproximation S.generator mu)
      (B ((u₂ i).eval (h • LinearPMap.yosidaApproximation S.generator mu) v)
        ((u₂ i).eval (h • LinearPMap.yosidaApproximation S.generator mu) v))
  have ht : Filter.Tendsto F Filter.atTop (𝓝 (∑ i : Fin s, evalPhiWeight (u₁ i) S h
      (B (evalPhiWeight (u₂ i) S h v) (evalPhiWeight (u₂ i) S h v)))) := by
    dsimp only [F]; refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have h2 := (tendsto_evalPhiWeight_yosidaApproximation (u₂ i) (hu₂ i) S hh).2 v
    exact tendsto_clm_apply (tendsto_evalPhiWeight_yosidaApproximation (u₁ i) (hu₁ i) S hh)
      ((B.isBoundedBilinearMap.continuous.tendsto _).comp (h2.prodMk_nhds h2))
  exact tendsto_nhds_unique (ht.congr fun mu ↦ h_alg _ B v) tendsto_const_nhds

section TableauSpecializations

private theorem sum_evalPhiWeight_comp_eq_zero {s : ℕ} (u₁ u₂ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales) (hu₂ : ∀ i : Fin s, (u₂ i).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X)
    (h_alg : ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
      ∑ i : Fin s, (u₁ i).eval Z * K * (u₂ i).eval Z = 0) :
    ∑ i : Fin s, (evalPhiWeight (u₁ i) S h).comp (J.comp (evalPhiWeight (u₂ i) S h)) = 0 := by
  simpa only [one_smul] using sum_smul_evalPhiWeight_comp_eq_zero (fun _ ↦ (1 : ℝ)) u₁ u₂ hu₁ hu₂
    S hh J (fun Z K ↦ by simp only [one_smul]; exact h_alg Z K)

private theorem sum_evalPhiWeight_comp2_eq_zero {s : ℕ} (u₁ : Fin s → PhiWeight)
    (u₂ : Fin s → Fin s → PhiWeight) (u₃ : Fin s → PhiWeight)
    (hu₁ : ∀ i : Fin s, (u₁ i).HasNonnegScales)
    (hu₂ : ∀ i j : Fin s, (u₂ i j).HasNonnegScales) (hu₃ : ∀ j : Fin s, (u₃ j).HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X)
    (h_alg : ∀ Z : X →L[ℝ] X, ∑ i : Fin s, (u₁ i).eval Z * J * (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then (u₂ i j).eval Z * J * (u₃ j).eval Z else 0) = 0) :
    ∑ i : Fin s, (evalPhiWeight (u₁ i) S h).comp (J.comp (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
      (evalPhiWeight (u₂ i j) S h).comp (J.comp (evalPhiWeight (u₃ j) S h)) else 0)) = 0 := by
  simpa only [one_smul] using sum_smul_evalPhiWeight_comp2_eq_zero (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (1 : ℝ)) u₁ u₂ u₃ hu₁ hu₂ hu₃ S hh J J
    (fun Z ↦ by simp only [one_smul]; exact h_alg Z)

/-- Semigroup realization of Table 3.1 Condition 1 (`ψ₂(h; S) = 0`). -/
theorem evalPhiWeight_psi_eq_zero_of_cond1 {s : ℕ} (T : ExpRKTableau s)
    (hT_sc : T.HasNonnegScales) (hcond : ExpRKTableau.Cond1.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) :
    evalPhiWeight (T.psi 2) S h = 0 :=
  evalPhiWeight_eq_zero_of_forall_eval_eq_zero (T.psi 2) (T.hasNonnegScales_psi hT_sc 2)
    S hh (fun Z ↦ hcond Z)

/-- Semigroup realization of Table 3.1 Condition 2 (`ψ₃(h; S) = 0`). -/
theorem evalPhiWeight_psi_eq_zero_of_cond2 {s : ℕ} (T : ExpRKTableau s)
    (hT_sc : T.HasNonnegScales) (hcond : ExpRKTableau.Cond2.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) :
    evalPhiWeight (T.psi 3) S h = 0 :=
  evalPhiWeight_eq_zero_of_forall_eval_eq_zero (T.psi 3) (T.hasNonnegScales_psi hT_sc 3)
    S hh (fun Z ↦ hcond Z)

/-- Semigroup realization of Table 3.1 Condition 4 (`ψ₄(h; S) = 0`). -/
theorem evalPhiWeight_psi_eq_zero_of_cond4 {s : ℕ} (T : ExpRKTableau s)
    (hT_sc : T.HasNonnegScales) (hcond : ExpRKTableau.Cond4.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) :
    evalPhiWeight (T.psi 4) S h = 0 :=
  evalPhiWeight_eq_zero_of_forall_eval_eq_zero (T.psi 4) (T.hasNonnegScales_psi hT_sc 4)
    S hh (fun Z ↦ hcond Z)

/-- Semigroup realization of Table 3.1 Condition 8 (`ψ₅(h; S) = 0`). -/
theorem evalPhiWeight_psi_eq_zero_of_cond8 {s : ℕ} (T : ExpRKTableau s)
    (hT_sc : T.HasNonnegScales) (hcond : ExpRKTableau.Cond8.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) :
    evalPhiWeight (T.psi 5) S h = 0 :=
  evalPhiWeight_eq_zero_of_forall_eval_eq_zero (T.psi 5) (T.hasNonnegScales_psi hT_sc 5)
    S hh (fun Z ↦ hcond Z)

/-- Semigroup realization of Table 3.1 Condition 3 (`∑ bᵢ(h; S) J ψ₂,ᵢ(h; S) = 0`). -/
theorem semigroup_cond3 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond3.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (evalPhiWeight (T.psiStage 2 i) S h)) =
      0 :=
  sum_evalPhiWeight_comp_eq_zero T.b (T.psiStage 2) hT_sc.2
    (fun i ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc i)) S hh J (fun Z K ↦ hcond Z K)

/-- Semigroup realization of Table 3.1 Condition 5 (`∑ bᵢ(h; S) J ψ₃,ᵢ(h; S) = 0`). -/
theorem semigroup_cond5 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond5.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (evalPhiWeight (T.psiStage 3 i) S h)) =
      0 :=
  sum_evalPhiWeight_comp_eq_zero T.b (T.psiStage 3) hT_sc.2
    (fun i ↦ T.hasNonnegScales_psiStage hT_sc 3 (hc i)) S hh J (fun Z K ↦ hcond Z K)

/-- Semigroup realization of Table 3.1 Condition 6. -/
theorem semigroup_cond6 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond6.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        (evalPhiWeight (T.a i j) S h).comp (J.comp (evalPhiWeight (T.psiStage 2 j) S h))
      else 0)) = 0 :=
  sum_evalPhiWeight_comp2_eq_zero T.b T.a (T.psiStage 2) hT_sc.2 hT_sc.1
    (fun j ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc j)) S hh J (fun Z ↦ hcond Z J)

/-- Semigroup realization of Table 3.1 Condition 7 (`∑ cᵢ bᵢ(h; S) K ψ₂,ᵢ(h; S) = 0`). -/
theorem semigroup_cond7 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond7.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (K : X →L[ℝ] X) :
    ∑ i : Fin s, (T.c i) •
      ((evalPhiWeight (T.b i) S h).comp (K.comp (evalPhiWeight (T.psiStage 2 i) S h))) = 0 :=
  sum_smul_evalPhiWeight_comp_eq_zero T.c T.b (T.psiStage 2)
    hT_sc.2 (fun i ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc i)) S hh K (fun Z L ↦ hcond Z L)

/-- Semigroup realization of Table 3.1 Condition 9 (`∑ bᵢ(h; S) J ψ₄,ᵢ(h; S) = 0`). -/
theorem semigroup_cond9 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond9.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (evalPhiWeight (T.psiStage 4 i) S h)) =
      0 :=
  sum_evalPhiWeight_comp_eq_zero T.b (T.psiStage 4) hT_sc.2
    (fun i ↦ T.hasNonnegScales_psiStage hT_sc 4 (hc i)) S hh J (fun Z K ↦ hcond Z K)

/-- Semigroup realization of Table 3.1 Condition 10. -/
theorem semigroup_cond10 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond10.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        (evalPhiWeight (T.a i j) S h).comp (J.comp (evalPhiWeight (T.psiStage 3 j) S h))
      else 0)) = 0 :=
  sum_evalPhiWeight_comp2_eq_zero T.b T.a (T.psiStage 3) hT_sc.2 hT_sc.1
    (fun j ↦ T.hasNonnegScales_psiStage hT_sc 3 (hc j)) S hh J (fun Z ↦ hcond Z J)

/-- Semigroup realization of Table 3.1 Condition 11. -/
theorem semigroup_cond11 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond11.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        (evalPhiWeight (T.a i j) S h).comp (J.comp (∑ k : Fin s,
          if (k : ℕ) < (j : ℕ) then
            (evalPhiWeight (T.a j k) S h).comp (J.comp (evalPhiWeight (T.psiStage 2 k) S h))
          else 0))
      else 0)) = 0 :=
  sum_evalPhiWeight_comp3_eq_zero T.b T.a (T.psiStage 2)
    hT_sc.2 hT_sc.1 (fun k ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc k))
    S hh J (fun Z K ↦ hcond Z K)

/-- Semigroup realization of Table 3.1 Condition 12. -/
theorem semigroup_cond12 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond12.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J K : X →L[ℝ] X) :
    ∑ i : Fin s, (evalPhiWeight (T.b i) S h).comp (J.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then (T.c j) •
        ((evalPhiWeight (T.a i j) S h).comp (K.comp (evalPhiWeight (T.psiStage 2 j) S h)))
      else 0)) = 0 := by
  simpa only [one_smul] using sum_smul_evalPhiWeight_comp2_eq_zero (fun _ ↦ (1 : ℝ)) T.c
    T.b T.a (T.psiStage 2) hT_sc.2 hT_sc.1 (fun j ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc j))
    S hh J K (fun Z ↦ by simp only [one_smul]; exact hcond Z J K)

/-- Semigroup realization of Table 3.1 Condition 13 (`∑ cᵢ bᵢ(h; S) K ψ₃,ᵢ(h; S) = 0`). -/
theorem semigroup_cond13 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond13.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (K : X →L[ℝ] X) :
    ∑ i : Fin s, (T.c i) •
      ((evalPhiWeight (T.b i) S h).comp (K.comp (evalPhiWeight (T.psiStage 3 i) S h))) = 0 :=
  sum_smul_evalPhiWeight_comp_eq_zero T.c T.b (T.psiStage 3)
    hT_sc.2 (fun i ↦ T.hasNonnegScales_psiStage hT_sc 3 (hc i)) S hh K (fun Z L ↦ hcond Z L)

/-- Semigroup realization of Table 3.1 Condition 14. -/
theorem semigroup_cond14 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond14.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (J K : X →L[ℝ] X) :
    ∑ i : Fin s, (T.c i) • ((evalPhiWeight (T.b i) S h).comp (K.comp (∑ j : Fin s,
      if (j : ℕ) < (i : ℕ) then
        (evalPhiWeight (T.a i j) S h).comp (J.comp (evalPhiWeight (T.psiStage 2 j) S h))
      else 0))) = 0 := by
  simpa only [one_smul] using sum_smul_evalPhiWeight_comp2_eq_zero T.c (fun _ ↦ (1 : ℝ))
    T.b T.a (T.psiStage 2) hT_sc.2 hT_sc.1 (fun j ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc j))
    S hh K J (fun Z ↦ by simp only [one_smul]; exact hcond Z J K)

/-- Semigroup realization of Table 3.1 Condition 15. -/
theorem semigroup_cond15 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond15.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h)
    (B : X →L[ℝ] X →L[ℝ] X) (v : X) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h
      (B (evalPhiWeight (T.psiStage 2 i) S h v) (evalPhiWeight (T.psiStage 2 i) S h v)) = 0 :=
  sum_evalPhiWeight_bilinear_apply_eq_zero T.b (T.psiStage 2)
    hT_sc.2 (fun i ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc i)) S hh B v hcond

/-- Semigroup realization of Table 3.1 Condition 16 (`∑ cᵢ² bᵢ(h; S) L ψ₂,ᵢ(h; S) = 0`). -/
theorem semigroup_cond16 {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (hcond : ExpRKTableau.Cond16.{u} T)
    (S : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h) (L : X →L[ℝ] X) :
    ∑ i : Fin s, (T.c i ^ 2) •
      ((evalPhiWeight (T.b i) S h).comp (L.comp (evalPhiWeight (T.psiStage 2 i) S h))) = 0 :=
  sum_smul_evalPhiWeight_comp_eq_zero (fun i ↦ T.c i ^ 2) T.b (T.psiStage 2)
    hT_sc.2 (fun i ↦ T.hasNonnegScales_psiStage hT_sc 2 (hc i)) S hh L (fun Z M ↦ hcond Z M)

end TableauSpecializations

end YosidaTransfer

section DuhamelTaylor

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Mild-solution Duhamel Taylor expansion: for any mild solution `u` of `u' = A u + g(t, u)`
having a Taylor derivative chain `γ 0, …, γ (m + 1)` for `s ↦ g(tₙ + s, u(tₙ + s))` on
`[0, τ]`,
$$\|u(t_n + \tau) - S(\tau) u(t_n) - \sum_{j=0}^m \tau^{j+1} \varphi_{j+1}(\tau A) \gamma_j(0)\|
  \le \frac{M_S e^{\max(\omega, 0)\tau} M_{\mathrm{bound}}}{(m+2)!} \tau^{m+2}.$$ -/
theorem duhamel_mild_taylor_sub_le (S : StronglyContinuousSemigroup X) {ω M_S : ℝ}
    (hb : S.HasGrowthBound ω M_S) {g : ℝ → X → X} {u₀ : X} {T₀ : ℝ} {u : ℝ → X}
    (hu : S.IsMildSolution g u₀ T₀ u)
    (hf_cont : ContinuousOn (fun s ↦ g s (u s)) (Set.Icc 0 T₀))
    {tₙ τ : ℝ} (htₙ : 0 ≤ tₙ) (hτ : 0 ≤ τ) (htτ : tₙ + τ ≤ T₀)
    {γ : ℕ → ℝ → X} {m : ℕ} {Mbound : ℝ}
    (hγ0 : ∀ s ∈ Set.Icc 0 τ, γ 0 s = g (tₙ + s) (u (tₙ + s)))
    (hderiv : ∀ j < m + 1, ∀ s ∈ Set.Icc 0 τ, HasDerivAt (γ j) (γ (j + 1) s) s)
    (hcont : ContinuousOn (γ (m + 1)) (Set.Icc 0 τ))
    (hM : ∀ s ∈ Set.Icc 0 τ, ‖γ (m + 1) s‖ ≤ Mbound) :
    ‖u (tₙ + τ) - (S.realOperator τ (u tₙ) +
        ∑ j ∈ Finset.range (m + 1), (τ ^ (j + 1)) • S.phiOperator (j + 1) τ (γ j 0))‖ ≤
      M_S * Real.exp (max ω 0 * τ) * Mbound / ((m + 2).factorial : ℝ) * τ ^ (m + 2) := by
  have hM0 : 0 ≤ M_S := zero_le_one.trans hb.one_le
  have hMb : 0 ≤ Mbound := (norm_nonneg (γ (m + 1) 0)).trans (hM 0 (Set.left_mem_Icc.mpr hτ))
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · have happly := hu.apply_add_eq hf_cont htₙ hτ_pos htτ
    let P : ℝ → X := fun s ↦ ∑ j ∈ Finset.range (m + 1), (s ^ j / (j.factorial : ℝ)) • γ j 0
    let R : ℝ → X := fun s ↦ γ 0 s - P s
    have hint_g : IntervalIntegrable (fun θ : ℝ ↦
        S.realOperator ((1 - θ) * τ) (g (tₙ + θ * τ) (u (tₙ + θ * τ)))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      exact S.continuousOn_realOperator_apply
        ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
        (hf_cont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
          fun θ hθ ↦ ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩)
    have hint_j : ∀ j ∈ Finset.range (m + 1), IntervalIntegrable (fun θ : ℝ ↦
        (τ ^ j) • ((θ ^ j / (j.factorial : ℝ)) • S.realOperator ((1 - θ) * τ) (γ j 0)))
        volume 0 1 := fun j _ ↦ (S.intervalIntegrable_phiIntegrand j τ (γ j 0)).smul (τ ^ j)
    have hP_eq : (fun θ : ℝ ↦ S.realOperator ((1 - θ) * τ) (P (θ * τ))) = fun θ : ℝ ↦
        ∑ j ∈ Finset.range (m + 1),
          (τ ^ j) • ((θ ^ j / (j.factorial : ℝ)) • S.realOperator ((1 - θ) * τ) (γ j 0)) := by
      funext θ; dsimp only [P]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.map_smul, mul_pow, mul_div_right_comm, mul_smul, smul_comm]
    have hint_P : IntervalIntegrable (fun θ : ℝ ↦ S.realOperator ((1 - θ) * τ) (P (θ * τ)))
        volume 0 1 := by
      rw [hP_eq, show (fun θ ↦ ∑ j ∈ Finset.range (m + 1), (τ ^ j) •
          ((θ ^ j / (j.factorial : ℝ)) • S.realOperator ((1 - θ) * τ) (γ j 0))) =
          ∑ j ∈ Finset.range (m + 1), fun θ ↦ (τ ^ j) • ((θ ^ j / (j.factorial : ℝ)) •
            S.realOperator ((1 - θ) * τ) (γ j 0)) by ext θ; simp only [Finset.sum_apply]]
      exact IntervalIntegrable.sum (Finset.range (m + 1)) hint_j
    have hR_eq : Set.EqOn (fun θ : ℝ ↦ S.realOperator ((1 - θ) * τ) (R (θ * τ)))
        (fun θ : ℝ ↦ S.realOperator ((1 - θ) * τ) (g (tₙ + θ * τ) (u (tₙ + θ * τ))) -
          S.realOperator ((1 - θ) * τ) (P (θ * τ))) (Set.Icc 0 1) := fun θ hθ ↦ by
      have hθτ : θ * τ ∈ Set.Icc 0 τ :=
        ⟨mul_nonneg hθ.1 hτ_pos.le, mul_le_of_le_one_left hτ_pos.le hθ.2⟩
      dsimp only [R]; rw [← hγ0 (θ * τ) hθτ, map_sub]
    have hP_int : τ • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * τ) (P (θ * τ)) =
        ∑ j ∈ Finset.range (m + 1), (τ ^ (j + 1)) • S.phiOperator (j + 1) τ (γ j 0) := by
      rw [hP_eq, intervalIntegral.integral_finsetSum hint_j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_smul, ← S.phiOperator_succ_apply, smul_smul, pow_succ']
    have hdiff : u (tₙ + τ) - (S.realOperator τ (u tₙ) +
          ∑ j ∈ Finset.range (m + 1), (τ ^ (j + 1)) • S.phiOperator (j + 1) τ (γ j 0)) =
        τ • ∫ θ in (0 : ℝ)..1, S.realOperator ((1 - θ) * τ) (R (θ * τ)) := by
      rw [happly, ← hP_int, add_sub_add_left_eq_sub, ← smul_sub,
        ← intervalIntegral.integral_sub hint_g hint_P]
      congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hθ; exact (hR_eq hθ).symm
    rw [hdiff, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    let K : ℝ := M_S * Real.exp (max ω 0 * τ) * Mbound * τ ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hK_nn : 0 ≤ K := by positivity
    have hgi : IntervalIntegrable (fun θ : ℝ ↦ K * θ ^ (m + 1)) volume 0 1 :=
      ((continuous_pow (m + 1)).const_mul K).intervalIntegrable 0 1
    have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        ‖S.realOperator ((1 - θ) * τ) (R (θ * τ))‖ ≤ K * θ ^ (m + 1) := by
      rintro θ ⟨hθ0, hθ1⟩
      have hθτ_nn : 0 ≤ θ * τ := mul_nonneg hθ0.le hτ_pos.le
      have hsub : Set.uIcc (0 : ℝ) (θ * τ) ⊆ Set.Icc 0 τ := by
        rw [Set.uIcc_of_le hθτ_nn]
        exact Set.Icc_subset_Icc_right (mul_le_of_le_one_left hτ_pos.le hθ1)
      have hR_le : ‖R (θ * τ)‖ ≤ Mbound * (θ * τ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have hty := ODE.norm_sub_taylorSum_le_of_hasDerivAt
          (fun j hj s hs ↦ hderiv j hj s (hsub hs)) (hcont.mono hsub)
          (fun s hs ↦ hM s (hsub hs))
        rwa [abs_of_nonneg hθτ_nn] at hty
      have hS_le : ‖S.realOperator ((1 - θ) * τ)‖ ≤ M_S * Real.exp (max ω 0 * τ) :=
        hb.norm_le_mul_exp_max_zero_mul_of_le (mul_nonneg (sub_nonneg.mpr hθ1) hτ_pos.le)
          (mul_le_of_le_one_left hτ_pos.le (by linarith))
      calc ‖S.realOperator ((1 - θ) * τ) (R (θ * τ))‖
          ≤ ‖S.realOperator ((1 - θ) * τ)‖ * ‖R (θ * τ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_S * Real.exp (max ω 0 * τ)) *
              (Mbound * (θ * τ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
            mul_le_mul hS_le hR_le (norm_nonneg _) (by positivity)
        _ = K * θ ^ (m + 1) := by dsimp only [K]; rw [mul_pow]; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hle) hgi
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (m + 1)),
      sub_zero, one_pow] at hint_le
    refine (mul_le_mul_of_nonneg_left hint_le hτ_pos.le).trans_eq ?_
    dsimp only [K]
    have hf1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show m + 2 = m + 1 + 1 by rfl, Nat.factorial_succ (m + 1), pow_succ' τ (m + 1)]
    push_cast
    field_simp

end DuhamelTaylor

end Papers.arxiv_2009_12714
