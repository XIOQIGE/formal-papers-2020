module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.Defs
public import Papers.arxiv_2011_09573.InputClasses
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rademacher Complexity of VC-Subgraph Classes

This module defines `IsVCSubgraphDimLe` and `rademacherAverage` (`RNN_PAC_arxiv_corr.tex:411-419`),
proves the VC-subgraph empirical Rademacher complexity bound (`lemma_Rademacher`, `lm:Rademacher`)
from Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`) on Mathlib and
`TauCeti.Probability.Distributions.Rademacher.Basic` using only standard Lean axioms, provides a
non-degenerate witness (`exists_vcSubgraph_rademacher_witness`), and re-exports `InputClasses`.
-/

public section

namespace Papers.arxiv_2011_09573

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-! ### VC-Subgraph Dimension and Empirical Rademacher Average -/

/-- A class $\mathcal{G}$ of functions $\alpha \to \mathbb{R}$ has VC-subgraph
dimension at most $d$ if no $(d + 1)$-element subset of $\alpha \times \mathbb{R}$
is shattered by the closed subgraphs $\{(x, r) : r \le g(x)\}$ with $g \in \mathcal{G}$. -/
def IsVCSubgraphDimLe {α : Type*} (G : Set (α → ℝ)) (d : ℕ) : Prop :=
  ∀ S : Finset (α × ℝ), S.card = d + 1 →
    ¬ (∀ T ⊆ S, ∃ g ∈ G, ∀ p ∈ S, p.2 ≤ g p.1 ↔ p ∈ T)

/-- Definitional unfolding of `IsVCSubgraphDimLe`. -/
lemma isVCSubgraphDimLe_def {α : Type*} (G : Set (α → ℝ)) (d : ℕ) :
    IsVCSubgraphDimLe G d =
      (∀ S : Finset (α × ℝ), S.card = d + 1 →
        ¬ (∀ T ⊆ S, ∃ g ∈ G, ∀ p ∈ S, p.2 ≤ g p.1 ↔ p ∈ T)) := by
  rfl

/-- The empirical Rademacher average
$R_N(\mathcal{G}; \boldsymbol{x}) := \frac{1}{N} \mathbf{E}[\sup_{g \in \mathcal{G}}
|\sum_{i=1}^N \varepsilon_i g(x_i)|]$ with respect to i.i.d. Rademacher signs. -/
noncomputable def rademacherAverage {α : Type*} {N : ℕ} (G : Set (α → ℝ))
    (x : Fin N → α) : ℝ :=
  (N : ℝ)⁻¹ * ∫ ε : Fin N → ℝ, sSup ((fun g ↦ |∑ i : Fin N, ε i * g (x i)|) '' G)
    ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional unfolding of `rademacherAverage`. -/
lemma rademacherAverage_def {α : Type*} {N : ℕ} (G : Set (α → ℝ))
    (x : Fin N → α) :
    rademacherAverage G x =
      (N : ℝ)⁻¹ * ∫ ε : Fin N → ℝ, sSup ((fun g ↦ |∑ i : Fin N, ε i * g (x i)|) '' G)
        ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) := by
  rfl

/-! ### Step 1: Integration Against i.i.d. Product Rademacher Measures -/

/-- Product of `rademacherMeasure` with a finite measure as pushforwards at `-1` and `1`. -/
private lemma rademacherMeasure_prod_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] :
    TauCeti.Probability.rademacherMeasure.prod ν =
      (1 / 2 : ℝ≥0) • ν.map (Prod.mk (-1 : ℝ)) + (1 / 2 : ℝ≥0) • ν.map (Prod.mk (1 : ℝ)) := by
  rw [TauCeti.Probability.rademacherMeasure_eq, Measure.add_prod,
    Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod]

/-- Every real function on `Fin N → ℝ` is integrable against `Measure.pi rademacherMeasure`. -/
private theorem integrable_of_pi_rademacherMeasure :
    ∀ {N : ℕ} (f : (Fin N → ℝ) → ℝ),
      Integrable f (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
  | 0, f => by
      have hf : f = fun _ ↦ f Fin.elim0 := funext fun ε ↦ congrArg f (Subsingleton.elim _ _)
      rw [hf]; exact integrable_const _
  | N + 1, f => by
      let μN : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      have mp : MeasurePreserving e
          (Measure.pi fun _ : Fin (N + 1) ↦ TauCeti.Probability.rademacherMeasure)
          (TauCeti.Probability.rademacherMeasure.prod μN) :=
        MeasureTheory.measurePreserving_piFinSuccAbove _ 0
      let g : ℝ × (Fin N → ℝ) → ℝ := fun p ↦ f (e.symm p)
      have hint_pair (a : ℝ) : Integrable g (μN.map (Prod.mk a)) := by
        have hsub : Integrable (g ∘ Prod.mk a) μN :=
          integrable_of_pi_rademacherMeasure (fun w ↦ f (e.symm (a, w)))
        have hemb := measurableEmbedding_prodMk_left (β := Fin N → ℝ) a
        exact (integrable_map_measure
          (hemb.aestronglyMeasurable_map_iff.mpr hsub.aestronglyMeasurable)
          hemb.measurable.aemeasurable).mpr hsub
      have hg_prod : Integrable g (TauCeti.Probability.rademacherMeasure.prod μN) := by
        rw [rademacherMeasure_prod_eq μN]
        exact integrable_add_measure.mpr
          ⟨(integrable_smul_measure (by simp) (by simp)).mpr (hint_pair (-1)),
           (integrable_smul_measure (by simp) (by simp)).mpr (hint_pair 1)⟩
      rw [← (funext fun ε ↦ by simp [g] : g ∘ e = f)]
      exact mp.integrable_comp_of_integrable hg_prod

/-- Splitting a sum over `Fin (N + 1) → Bool` by the zeroth coordinate. -/
private lemma sum_fin_succ_bool {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ) :
    (∑ s : Fin (N + 1) → Bool, F (fun i ↦ if s i then 1 else -1)) =
      (∑ s : Fin N → Bool, F (Fin.cons (-1) (fun i ↦ if s i then 1 else -1))) +
      (∑ s : Fin N → Bool, F (Fin.cons 1 (fun i ↦ if s i then 1 else -1))) := by
  let eb : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun s ↦ (s 0, Fin.tail s),
      left_inv := fun ⟨a, w⟩ ↦ by ext <;> simp, right_inv := Fin.cons_self_tail }
  rw [← Equiv.sum_comp eb, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ congrArg F (funext fun i ↦ ?_)
  · exact Fin.cases (by simp [eb]) (fun j ↦ by simp [eb]) i
  · exact Fin.cases (by simp [eb]) (fun j ↦ by simp [eb]) i

/-- The integral against the `N`-fold product of `rademacherMeasure` is the Boolean average. -/
private theorem integral_pi_rademacherMeasure :
    ∀ {N : ℕ} (f : (Fin N → ℝ) → ℝ),
      ∫ ε : Fin N → ℝ, f ε ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) =
        (1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool, f (fun i ↦ if s i then 1 else -1)
  | 0, f => by
      have hf : f = fun _ ↦ f Fin.elim0 := funext fun ε ↦ congrArg f (Subsingleton.elim _ _)
      conv_lhs => rw [hf]
      have hsub : ∀ s : Fin 0 → Bool, (fun i ↦ if s i then (1 : ℝ) else -1) = Fin.elim0 :=
        fun _ ↦ Subsingleton.elim _ _
      simp [integral_const, hsub]
  | N + 1, f => by
      let μN : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      have mp : MeasurePreserving e
          (Measure.pi fun _ : Fin (N + 1) ↦ TauCeti.Probability.rademacherMeasure)
          (TauCeti.Probability.rademacherMeasure.prod μN) :=
        MeasureTheory.measurePreserving_piFinSuccAbove _ 0
      let g : ℝ × (Fin N → ℝ) → ℝ := fun p ↦ f (e.symm p)
      have hg_int : Integrable g (TauCeti.Probability.rademacherMeasure.prod μN) := by
        have h := integrable_of_pi_rademacherMeasure f
        rw [← (funext fun ε ↦ by simp [g] : g ∘ e = f)] at h
        exact (mp.integrable_comp_emb e.measurableEmbedding).mp h
      have h_eq : ∫ ε : Fin (N + 1) → ℝ, f ε
            ∂(Measure.pi fun _ : Fin (N + 1) ↦ TauCeti.Probability.rademacherMeasure) =
          ∫ p : ℝ × (Fin N → ℝ), g p ∂(TauCeti.Probability.rademacherMeasure.prod μN) := by
        rw [← mp.integral_comp' g]; congr 1; ext ε; simp [g]
      rw [h_eq, MeasureTheory.integral_prod g hg_int]
      have hcongr (a : ℝ) : (∫ w : Fin N → ℝ, g (a, w) ∂μN) = (1 / 2 : ℝ) ^ N *
          ∑ s : Fin N → Bool, f (Fin.cons a (fun i ↦ if s i then 1 else -1)) := by
        have h1 : (fun w : Fin N → ℝ ↦ g (a, w)) = fun w ↦ f (Fin.cons a w) := funext fun w ↦ by
          dsimp [g, e]
          congr 1
          ext i
          refine Fin.cases (by simp) (fun j ↦ ?_) i
          simp [MeasurableEquiv.piFinSuccAbove]
        rw [h1]; exact integral_pi_rademacherMeasure (fun w ↦ f (Fin.cons a w))
      simp_rw [hcongr]
      rw [TauCeti.Probability.integral_rademacherMeasure, sum_fin_succ_bool]
      simp only [smul_eq_mul]; ring

/-! ### Step 2: Massart's Finite-Class Lemma -/

/-- Massart's finite-class lemma on the Boolean hypercube. -/
private theorem rademacher_sup_le_massart {N : ℕ} (W : Finset (Fin N → ℝ)) (hW : W.Nonempty)
    {R : ℝ} (hR : 0 < R) (hbound : ∀ w ∈ W, ∑ i : Fin N, (w i) ^ 2 ≤ R ^ 2) :
    (1 / 2 : ℝ) ^ N *
        ∑ s : Fin N → Bool, W.sup' hW (fun w ↦ ∑ i : Fin N, (if s i then (1 : ℝ) else -1) * w i) ≤
      R * Real.sqrt (2 * Real.log (W.card : ℝ)) := by
  let ε : (Fin N → Bool) → Fin N → ℝ := fun s i ↦ if s i then 1 else -1
  change (1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool, W.sup' hW (fun w ↦ ∑ i : Fin N, ε s i * w i) ≤ _
  by_cases hcard : W.card = 1
  · obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hzero (i : Fin N) : (∑ s : Fin N → Bool, ε s i) = 0 := by
      let φ : (Fin N → Bool) → (Fin N → Bool) := fun s ↦ Function.update s i (!s i)
      have hinv : Function.Involutive φ := fun s ↦ by
        ext j; by_cases hj : j = i <;> simp [φ, hj]
      have hsum : (∑ s : Fin N → Bool, ε (φ s) i) = ∑ s : Fin N → Bool, ε s i :=
        Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl
      have hneg : (∑ s : Fin N → Bool, ε (φ s) i) = -∑ s : Fin N → Bool, ε s i := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [ε]; rw [show φ s i = !s i from Function.update_self i (!s i) s]
        cases s i <;> norm_num
      linarith
    have hsum_zero : (∑ s : Fin N → Bool,
        ({w₀} : Finset (Fin N → ℝ)).sup' hW (fun w ↦ ∑ i : Fin N, ε s i * w i)) = 0 := by
      simp only [Finset.sup'_singleton]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hzero i, zero_mul]
    rw [hsum_zero]; simp [Real.log_one]
  · have hW1 : 1 < W.card := Nat.lt_of_le_of_ne hW.card_pos (Ne.symm hcard)
    have hlog_pos : 0 < Real.log (W.card : ℝ) := Real.log_pos (by exact_mod_cast hW1)
    set M : ℝ := (1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool, W.sup' hW (fun w ↦ ∑ i, ε s i * w i)
    set t : ℝ := Real.sqrt (2 * Real.log (W.card : ℝ)) / R
    have ht_pos : 0 < t := by positivity
    have hweights : (∑ _s : Fin N → Bool, (1 / 2 : ℝ) ^ N) = 1 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hjensen : Real.exp (t * M) ≤
        (1 / 2 : ℝ) ^ N * ∑ s : Fin N →
          Bool, Real.exp (t * W.sup' hW (fun w ↦ ∑ i, ε s i * w i)) := by
      have hle := convexOn_exp.map_sum_le
        (t := (Finset.univ : Finset (Fin N → Bool))) (w := fun _ ↦ (1 / 2 : ℝ) ^ N)
        (p := fun s ↦ t * W.sup' hW (fun w ↦ ∑ i, ε s i * w i))
        (fun _ _ ↦ by positivity) hweights (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hle
      simpa [M, mul_left_comm] using hle
    have hsup_exp (s : Fin N → Bool) :
        Real.exp (t * W.sup' hW (fun w ↦ ∑ i, ε s i * w i)) ≤
          ∑ w ∈ W, Real.exp (∑ i : Fin N, t * w i * ε s i) := by
      obtain ⟨w₀, hw₀, hweq⟩ := Finset.exists_mem_eq_sup' hW (fun w ↦ ∑ i, ε s i * w i)
      rw [hweq, Finset.mul_sum]
      rw [show (∑ i, t * (ε s i * w₀ i)) = ∑ i, t * w₀ i * ε s i from
        Finset.sum_congr rfl fun i _ ↦ by ring]
      exact Finset.single_le_sum (f := fun w ↦ Real.exp (∑ i, t * w i * ε s i))
        (fun _ _ ↦ Real.exp_nonneg _) hw₀
    have hexp_sum :
        (∑ s : Fin N → Bool, Real.exp (t * W.sup' hW (fun w ↦ ∑ i, ε s i * w i))) ≤
          (W.card : ℝ) * (2 ^ N * Real.exp (t ^ 2 * R ^ 2 / 2)) := by
      calc
        ∑ s : Fin N → Bool, Real.exp (t * W.sup' hW (fun w ↦ ∑ i, ε s i * w i))
            ≤ ∑ s : Fin N → Bool, ∑ w ∈ W, Real.exp (∑ i, t * w i * ε s i) :=
              Finset.sum_le_sum fun s _ ↦ hsup_exp s
        _ = ∑ w ∈ W, ∏ i : Fin N,
              ∑ b : Bool, Real.exp (t * w i * (if b then (1 : ℝ) else -1)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hep : (∑ s : Fin N → Bool, Real.exp (∑ i, t * w i * ε s i)) =
                ∑ s : Fin N → Bool, ∏ i, Real.exp (t * w i * ε s i) :=
              Finset.sum_congr rfl fun s _ ↦ Real.exp_sum _ _
            rw [hep]; exact (Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦
              Real.exp (t * w i * (if b then (1 : ℝ) else -1))).symm
        _ ≤ ∑ _w ∈ W, 2 ^ N * Real.exp (t ^ 2 * R ^ 2 / 2) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hprod :
                (∏ i : Fin N, ∑ b : Bool, Real.exp (t * w i * (if b then (1 : ℝ) else -1))) ≤
                  ∏ i : Fin N, (2 * Real.exp ((t * w i) ^ 2 / 2)) := by
              gcongr with i
              have hcosh : (∑ b : Bool, Real.exp (t * w i * (if b then (1 : ℝ) else -1))) =
                  2 * Real.cosh (t * w i) := by
                rw [Fintype.sum_bool, Real.cosh_eq]; simp [mul_neg]; ring
              rw [hcosh]
              exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (t * w i)) (by norm_num)
            have hprod_eq : (∏ i : Fin N, (2 * Real.exp ((t * w i) ^ 2 / 2))) =
                2 ^ N * Real.exp (t ^ 2 * (∑ i : Fin N, (w i) ^ 2) / 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
              congr 2; rw [← Finset.sum_div, Finset.mul_sum]
              exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ by ring)
            exact (hprod.trans_eq hprod_eq).trans (by gcongr; exact hbound w hw)
        _ = (W.card : ℝ) * (2 ^ N * Real.exp (t ^ 2 * R ^ 2 / 2)) := by simp [nsmul_eq_mul]
    have hpow : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
    have hlog_bound : Real.exp (t * M) ≤ Real.exp (Real.log (W.card : ℝ) + t ^ 2 * R ^ 2 / 2) := by
      have h1 : (1 / 2 : ℝ) ^ N * ((W.card : ℝ) * (2 ^ N * Real.exp (t ^ 2 * R ^ 2 / 2))) =
          Real.exp (Real.log (W.card : ℝ) + t ^ 2 * R ^ 2 / 2) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        calc
          (1 / 2 : ℝ) ^ N * ((W.card : ℝ) * (2 ^ N * Real.exp (t ^ 2 * R ^ 2 / 2)))
              = (W.card : ℝ) * ((1 / 2 : ℝ) ^ N * 2 ^ N) * Real.exp (t ^ 2 * R ^ 2 / 2) := by ring
          _ = (W.card : ℝ) * Real.exp (t ^ 2 * R ^ 2 / 2) := by rw [hpow, mul_one]
      exact (hjensen.trans (by gcongr)).trans_eq h1
    have htM : t * M ≤ Real.log (W.card : ℝ) + t ^ 2 * R ^ 2 / 2 := Real.exp_le_exp.mp hlog_bound
    have ht_sq : t ^ 2 * R ^ 2 / 2 = Real.log (W.card : ℝ) := by
      dsimp [t]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hdiv : M ≤ (2 * Real.log (W.card : ℝ)) / t := (le_div_iff₀' ht_pos).mpr (by linarith)
    refine hdiv.trans_eq ?_
    dsimp [t]; rw [div_div_eq_mul_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by positivity))]
    calc
      (2 * Real.log (W.card : ℝ)) * R
          = R * (Real.sqrt (2 * Real.log (W.card : ℝ)) * Real.sqrt (2 * Real.log (W.card : ℝ)))
            := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
      _ = R * Real.sqrt (2 * Real.log (W.card : ℝ)) * Real.sqrt (2 * Real.log (W.card : ℝ)) := by
        ring

/-! ### Step 3: Sauer–Shelah Quantization and Main Theorem -/

/-- Upper bound `∑ j ∈ Iic d, m.choose j ≤ (m + 1) ^ d`. -/
private theorem sum_choose_le_succ_pow (m d : ℕ) :
    ∑ j ∈ Finset.Iic d, m.choose j ≤ (m + 1) ^ d := by
  rw [show Finset.Iic d = Finset.range (d + 1) by ext j; simp]
  have h1 : ∑ j ∈ Finset.range (d + 1), m.choose j ≤
      ∑ j ∈ Finset.range (d + 1), d.choose j * m ^ j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact (by simpa using Nat.choose_le_pow m j : m.choose j ≤ 1 * m ^ j).trans
      (Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  have hbin : (m + 1) ^ d = ∑ j ∈ Finset.range (d + 1), d.choose j * m ^ j := by
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  exact h1.trans_eq hbin.symm

/-- Elementary lower bound `1 / 2 ≤ Real.log 2` obtained from `Real.add_one_le_exp`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]; exact hexp

/-- Quantized approximation bound on a uniform `N`-grid over `[0, B]`. -/
private theorem quantization_error_le {α : Type*} {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 < B)
    (x : Fin N → α) (g : α → ℝ)
    (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) B) (i : Fin N) :
    let qg : ℝ := (((Finset.range N).filter
      (fun m : ℕ ↦ ((m : ℝ) + 1) * B / (N : ℝ) ≤ g (x i))).card : ℝ) * B / (N : ℝ)
    |g (x i) - qg| ≤ B / (N : ℝ) := by
  classical
  intro qg
  set S : Finset ℕ :=
    (Finset.range N).filter (fun m : ℕ ↦ ((m : ℝ) + 1) * B / (N : ℝ) ≤ g (x i))
  set k : ℕ := S.card
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_of_le_of_lt hab hb.1,
      (by gcongr : ((a : ℝ) + 1) * B / N ≤ ((b : ℝ) + 1) * B / N).trans hb.2⟩
  have hk_le : k ≤ N :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
  have hlow : qg ≤ g (x i) := by
    change (k : ℝ) * B / (N : ℝ) ≤ g (x i)
    by_cases hk0 : k = 0
    · simp [hk0, (hg (x i)).1]
    · have hk_mem : k - 1 ∈ S := by
        by_contra hnot
        have hsub : S ⊆ Finset.range (k - 1) := fun m hm ↦ Finset.mem_range.mpr <| by
          by_contra hm_ge; exact hnot (hdown (not_lt.mp hm_ge) hm)
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range (k - 1)); omega
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      simpa [hcast] using (Finset.mem_filter.mp hk_mem).2
  have hhigh : g (x i) ≤ qg + B / (N : ℝ) := by
    change g (x i) ≤ (k : ℝ) * B / (N : ℝ) + B / (N : ℝ)
    by_cases hkN : k = N
    · have hB_eq : (N : ℝ) * B / (N : ℝ) = B := by field_simp [hN_pos.ne']
      have hle : B ≤ (N : ℝ) * B / (N : ℝ) + B / (N : ℝ) := by
        linarith [show (0 : ℝ) ≤ B / (N : ℝ) by positivity]
      simpa [hkN] using (hg (x i)).2.trans hle
    · have hk_not : k ∉ S := fun hmem ↦ by
        have hsub : Finset.range (k + 1) ⊆ S := fun m hm ↦
          hdown (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmem
        have hle := (Finset.card_le_card hsub).trans_eq' (Finset.card_range (k + 1))
        change k + 1 ≤ k at hle; omega
      rw [Finset.mem_filter, Finset.mem_range, not_and] at hk_not
      have hlt := lt_of_not_ge (hk_not (lt_of_le_of_ne hk_le hkN))
      have hadd : ((k : ℝ) + 1) * B / (N : ℝ) = (k : ℝ) * B / (N : ℝ) + B / (N : ℝ) := by ring
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 4.4** (`lm:Rademacher`, `RNN_PAC_arxiv_corr.tex:417-426`): for any class $\mathcal{G}$
of functions $\alpha \to [0, B]$ with VC-subgraph dimension at most $d \ge 1$
and any $N \ge \max(2, d)$, the empirical Rademacher average satisfies
$R_N(\mathcal{G}; \boldsymbol{x}) \le c B \sqrt{\frac{d \log N}{N}}$ for a universal constant
$c > 0$. (The boundary cases $d = 0$ and $N = 1$ fail literally; see
`rademacherAverage_vcDim_zero_counterexample` and `rademacherAverage_sample_one_counterexample`.) -/
theorem lemma_Rademacher :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type*} {d N : ℕ}, 1 ≤ d → 2 ≤ N → d ≤ N →
        ∀ {B : ℝ}, 0 ≤ B →
        ∀ (G : Set (α → ℝ)),
        (∀ g ∈ G, ∀ y, g y ∈ Set.Icc (0 : ℝ) B) →
        IsVCSubgraphDimLe G d →
        ∀ (x : Fin N → α),
        rademacherAverage G x ≤ c * B * Real.sqrt ((d : ℝ) * Real.log N / (N : ℝ)) := by
  classical
  refine ⟨5, by norm_num, ?_⟩
  intro α d N hd hN2 _hdN B hB G hG_range hG_vc x
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hG_empty : G = ∅
  · subst hG_empty; rw [rademacherAverage_def]
    simp only [Set.image_empty, Real.sSup_empty, integral_zero, mul_zero]; positivity
  · have hG_ne : G.Nonempty := Set.nonempty_iff_ne_empty.mpr hG_empty
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · rw [rademacherAverage_def]
      have hzero (δ : Fin N → ℝ) : sSup ((fun g ↦ |∑ i : Fin N, δ i * g (x i)|) '' G) = 0 := by
        have hg0 : ∀ g ∈ G, ∀ i, g (x i) = 0 := fun g hg i ↦
          le_antisymm (hG_range g hg (x i)).2 (hG_range g hg (x i)).1
        apply le_antisymm (Real.sSup_le (by rintro _ ⟨g, hg, rfl⟩; simp [hg0 g hg]) le_rfl)
        obtain ⟨g₀, hg₀⟩ := hG_ne
        have hbdd : BddAbove ((fun g ↦ |∑ i : Fin N, δ i * g (x i)|) '' G) :=
          ⟨0, by rintro _ ⟨g, hg, rfl⟩; simp [hg0 g hg]⟩
        simpa [hg0 g₀ hg₀] using le_csSup hbdd ⟨g₀, hg₀, rfl⟩
      simp [hzero]
    · set P : Finset (α × ℝ) :=
        ((Finset.univ : Finset (Fin N)) ×ˢ Finset.range N).image
          (fun im ↦ (x im.1, ((im.2 : ℝ) + 1) * B / (N : ℝ)))
      set 𝒜 : Finset (Finset (α × ℝ)) :=
        P.powerset.filter (fun T ↦ ∃ g ∈ G, P.filter (fun p ↦ p.2 ≤ g p.1) = T)
      have h𝒜_vc : 𝒜.vcDim ≤ d := by
        rw [Finset.vcDim]; refine Finset.sup_le fun S hS ↦ ?_
        rw [Finset.mem_shatterer] at hS; by_contra hgt
        obtain ⟨S', hS'_sub, hS'_card⟩ :=
          Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt : d + 1 ≤ S.card)
        have hS'_shat : 𝒜.Shatters S' := fun T hT ↦ by
          obtain ⟨A, hA, hSA⟩ := hS (hT.trans hS'_sub)
          refine ⟨A, hA, ?_⟩
          calc
            S' ∩ A = (S' ∩ S) ∩ A := by rw [Finset.inter_eq_left.mpr hS'_sub]
            _ = S' ∩ (S ∩ A) := Finset.inter_assoc _ _ _
            _ = S' ∩ T := by rw [hSA]
            _ = T := Finset.inter_eq_right.mpr hT
        have hS'_P : S' ⊆ P := by
          obtain ⟨A₀, hA₀, hA₀_eq⟩ := hS'_shat (Finset.Subset.refl S')
          exact (Finset.subset_inter_iff.mp hA₀_eq.symm.subset).2.trans
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₀).1)
        apply hG_vc S' hS'_card
        intro T hTS'
        obtain ⟨A, hA, hSA⟩ := hS'_shat hTS'
        obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hA).2
        refine ⟨g, hg, fun p hp ↦ ?_⟩
        have hiff : p ∈ T ↔ p ∈ S' ∩ P.filter (fun q ↦ q.2 ≤ g q.1) := by rw [hSA]
        simp only [Finset.mem_inter, Finset.mem_filter, hp, hS'_P hp, true_and] at hiff
        exact hiff.symm
      have h𝒜_card : 𝒜.card ≤ N ^ (3 * d) := by
        have hP_card : P.card ≤ N ^ 2 := Finset.card_image_le.trans_eq (by simp [sq])
        have h_shat_sub : 𝒜.shatterer ⊆ (Finset.Iic d).biUnion (fun j ↦ P.powersetCard j) := by
          intro S hS
          rw [Finset.mem_biUnion]
          have hS_shat : 𝒜.Shatters S := Finset.mem_shatterer.mp hS
          have hS_P : S ⊆ P := by
            obtain ⟨A₀, hA₀, hA₀_eq⟩ := hS_shat (Finset.Subset.refl S)
            exact (Finset.subset_inter_iff.mp hA₀_eq.symm.subset).2.trans
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₀).1)
          have hS_card : S.card ≤ d :=
            (Finset.le_sup (f := Finset.card) hS).trans h𝒜_vc
          exact ⟨S.card, Finset.mem_Iic.mpr hS_card, Finset.mem_powersetCard.mpr ⟨hS_P, rfl⟩⟩
        have h1 : 𝒜.card ≤ ∑ j ∈ Finset.Iic d, P.card.choose j := by
          calc
            𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
            _ ≤ ((Finset.Iic d).biUnion (fun j ↦ P.powersetCard j)).card :=
              Finset.card_le_card h_shat_sub
            _ ≤ ∑ j ∈ Finset.Iic d, (P.powersetCard j).card := Finset.card_biUnion_le
            _ = ∑ j ∈ Finset.Iic d, P.card.choose j := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.card_powersetCard j P
        have hP3 : P.card + 1 ≤ N ^ 3 := by
          have hN2_sq : 1 ≤ N ^ 2 := by nlinarith
          calc
            P.card + 1 ≤ N ^ 2 + N ^ 2 := Nat.add_le_add hP_card hN2_sq
            _ = 2 * N ^ 2 := by ring
            _ ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hN2
            _ = N ^ 3 := by ring
        calc
          𝒜.card ≤ ∑ j ∈ Finset.Iic d, P.card.choose j := h1
          _ ≤ (P.card + 1) ^ d := sum_choose_le_succ_pow P.card d
          _ ≤ (N ^ 3) ^ d := Nat.pow_le_pow_left hP3 d
          _ = N ^ (3 * d) := by rw [← pow_mul]
      let q : Finset (α × ℝ) → Fin N → ℝ := fun T i ↦
        (((Finset.range N).filter
          (fun m : ℕ ↦ (x i, ((m : ℝ) + 1) * B / (N : ℝ)) ∈ T)).card : ℝ) * B / (N : ℝ)
      let W_pm : Finset (Fin N → ℝ) := (𝒜.image q) ∪ (𝒜.image (fun T ↦ -q T))
      have ⟨g₀, hg₀⟩ := hG_ne
      let T_of (g : α → ℝ) : Finset (α × ℝ) :=
        P.filter (fun p ↦ p.2 ≤ g p.1)
      have hT_mem {g : α → ℝ} (hg : g ∈ G) : T_of g ∈ 𝒜 := by
        rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.filter_subset _ _, g, hg, rfl⟩
      have hW_ne : W_pm.Nonempty :=
        ⟨q (T_of g₀), Finset.mem_union_left _ (Finset.mem_image_of_mem q (hT_mem hg₀))⟩
      have hW_card : W_pm.card ≤ N ^ (4 * d) := by
        have h2d : 2 ≤ N ^ d := hN2.trans_eq (pow_one N).symm |>.trans
          (Nat.pow_le_pow_right hN_pos_nat hd)
        calc
          W_pm.card ≤ (𝒜.image q).card + (𝒜.image (fun T ↦ -q T)).card := Finset.card_union_le _ _
          _ ≤ 𝒜.card + 𝒜.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * 𝒜.card := by ring
          _ ≤ N ^ d * N ^ (3 * d) := Nat.mul_le_mul h2d h𝒜_card
          _ = N ^ (4 * d) := by rw [← pow_add]; congr 1; omega
      have hW_norm : ∀ w ∈ W_pm, ∑ i : Fin N, (w i) ^ 2 ≤ (Real.sqrt N * B) ^ 2 := by
        intro w hw
        have hq_le (T : Finset (α × ℝ)) (i : Fin N) : 0 ≤ q T i ∧ q T i ≤ B := by
          refine ⟨by positivity, ?_⟩
          have hclR : (((Finset.range N).filter
              (fun m : ℕ ↦ (x i, ((m : ℝ) + 1) * B / (N : ℝ)) ∈ T)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (Finset.card_range N)
          calc
            q T i ≤ (N : ℝ) * B / (N : ℝ) := by dsimp [q]; gcongr
            _ = B := by field_simp [hN_pos.ne']
        have hw_sq (i : Fin N) : (w i) ^ 2 ≤ B ^ 2 := by
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hw1
            have ⟨h0, hB1⟩ := hq_le T i; nlinarith
          · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hw2
            have ⟨h0, hB1⟩ := hq_le T i; simp only [Pi.neg_apply, neg_sq]; nlinarith
        calc
          ∑ i : Fin N, (w i) ^ 2 ≤ ∑ _i : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hw_sq i
          _ = (Real.sqrt N * B) ^ 2 := by simp [mul_pow, Real.sq_sqrt hN_pos.le]
      have hq_err (g : α → ℝ) (hg : g ∈ G) (i : Fin N) :
          |g (x i) - q (T_of g) i| ≤ B / (N : ℝ) := by
        have hfilter_eq : (Finset.range N).filter
            (fun m : ℕ ↦ (x i, ((m : ℝ) + 1) * B / (N : ℝ)) ∈ T_of g) =
            (Finset.range N).filter (fun m : ℕ ↦ ((m : ℝ) + 1) * B / (N : ℝ) ≤ g (x i)) := by
          refine Finset.filter_congr fun m hm ↦ ?_
          have hmP : (x i, ((m : ℝ) + 1) * B / (N : ℝ)) ∈ P :=
            Finset.mem_image.mpr ⟨(i, m), Finset.mem_product.mpr ⟨Finset.mem_univ i, hm⟩, rfl⟩
          simp [T_of, hmP]
        have hq_eq : q (T_of g) i = (((Finset.range N).filter
            (fun m : ℕ ↦ ((m : ℝ) + 1) * B / (N : ℝ) ≤ g (x i))).card : ℝ) * B / (N : ℝ) := by
          dsimp [q]; rw [hfilter_eq]
        rw [hq_eq]; exact quantization_error_le hN_pos_nat hB_pos x g (hG_range g hg) i
      let ε : (Fin N → Bool) → Fin N → ℝ := fun s i ↦ if s i then 1 else -1
      have hpt (s : Fin N → Bool) :
          sSup ((fun g ↦ |∑ i : Fin N, ε s i * g (x i)|) '' G) ≤
            B + W_pm.sup' hW_ne (fun w ↦ ∑ i : Fin N, ε s i * w i) := by
        refine csSup_le (Set.Nonempty.image _ hG_ne) ?_
        rintro _ ⟨g, hg, rfl⟩
        have herr_sum : (∑ i : Fin N, |ε s i * (g (x i) - q (T_of g) i)|) ≤ B := by
          have h1 (i : Fin N) : |ε s i * (g (x i) - q (T_of g) i)| ≤ B / (N : ℝ) := by
            rw [abs_mul]; have heps : |ε s i| = 1 := by dsimp [ε]; cases s i <;> norm_num
            rw [heps, one_mul]; exact hq_err g hg i
          calc
            ∑ i : Fin N, |ε s i * (g (x i) - q (T_of g) i)|
                ≤ ∑ _i : Fin N, B / (N : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
            _ = B := by simp; field_simp [hN_pos.ne']
        have hpos_case : (∑ i, ε s i * g (x i)) ≤
            B + W_pm.sup' hW_ne (fun w ↦ ∑ i, ε s i * w i) := by
          have hdecomp : (∑ i, ε s i * g (x i)) =
              (∑ i, ε s i * q (T_of g) i) + (∑ i, ε s i * (g (x i) - q (T_of g) i)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hmem : q (T_of g) ∈ W_pm :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem q (hT_mem hg))
          have hsup := Finset.le_sup' (fun w ↦ ∑ i, ε s i * w i) hmem
          have herr : (∑ i, ε s i * (g (x i) - q (T_of g) i)) ≤ B :=
            (Finset.sum_le_sum fun i _ ↦ le_abs_self _).trans herr_sum
          linarith
        have hneg_case : -(∑ i, ε s i * g (x i)) ≤
            B + W_pm.sup' hW_ne (fun w ↦ ∑ i, ε s i * w i) := by
          have hdecomp : -(∑ i, ε s i * g (x i)) =
              (∑ i, ε s i * (-q (T_of g)) i) - (∑ i, ε s i * (g (x i) - q (T_of g) i)) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
          have hmem : -q (T_of g) ∈ W_pm :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem (fun T ↦ -q T) (hT_mem hg))
          have hsup := Finset.le_sup' (fun w ↦ ∑ i, ε s i * w i) hmem
          have herr : -(∑ i, ε s i * (g (x i) - q (T_of g) i)) ≤ B :=
            (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans herr_sum)
          linarith
        exact abs_le.mpr ⟨by linarith, hpos_case⟩
      have hmassart := rademacher_sup_le_massart W_pm hW_ne (by positivity : 0 < Real.sqrt N * B)
        hW_norm
      have hlog_W : Real.log (W_pm.card : ℝ) ≤ 4 * (d : ℝ) * Real.log (N : ℝ) := by
        have hW_cast : (W_pm.card : ℝ) ≤ (N : ℝ) ^ (4 * d) := by exact_mod_cast hW_card
        calc
          Real.log (W_pm.card : ℝ) ≤ Real.log ((N : ℝ) ^ (4 * d)) :=
            Real.log_le_log (by exact_mod_cast hW_ne.card_pos) hW_cast
          _ = 4 * (d : ℝ) * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
      have hconst_sum : (1 / 2 : ℝ) ^ N * ∑ _s : Fin N → Bool, B = B := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hrad_bound : rademacherAverage G x ≤
          B / (N : ℝ) + B * Real.sqrt (8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
        rw [rademacherAverage_def, integral_pi_rademacherMeasure]
        have hsum_le :
            (1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool, sSup ((fun g ↦ |∑ i, ε s i * g (x i)|) '' G) ≤
              B + Real.sqrt N * B * Real.sqrt (2 * (4 * (d : ℝ) * Real.log (N : ℝ))) := by
          calc
            (1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool, sSup ((fun g ↦ |∑ i, ε s i * g (x i)|) '' G)
                ≤ (1 / 2 : ℝ) ^ N * ∑ s : Fin N →
                  Bool, (B + W_pm.sup' hW_ne (fun w ↦ ∑ i, ε s i * w i)) := by
                  gcongr with s; exact hpt s
            _ = (1 / 2 : ℝ) ^ N * ∑ _s : Fin N → Bool, B +
                  (1 / 2 : ℝ) ^ N * ∑ s : Fin N →
                    Bool, W_pm.sup' hW_ne (fun w ↦ ∑ i, ε s i * w i) := by
                  rw [Finset.sum_add_distrib, mul_add]
            _ ≤ B + Real.sqrt N * B * Real.sqrt (2 * Real.log (W_pm.card : ℝ)) := by
                  rw [hconst_sum]; gcongr
            _ ≤ B + Real.sqrt N * B * Real.sqrt (2 * (4 * (d : ℝ) * Real.log (N : ℝ))) := by gcongr
        have hsqrt_div :
            (N : ℝ)⁻¹ * Real.sqrt N * Real.sqrt (2 * (4 * (d : ℝ) * Real.log (N : ℝ))) =
              Real.sqrt (8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
          have hinv_sqrt : (N : ℝ)⁻¹ * Real.sqrt N = Real.sqrt ((N : ℝ)⁻¹) := by
            rw [Real.sqrt_inv, inv_eq_one_div (Real.sqrt N),
              eq_div_iff (Real.sqrt_ne_zero'.mpr hN_pos)]
            rw [mul_assoc, Real.mul_self_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
          rw [hinv_sqrt, ← Real.sqrt_mul (by positivity)]; congr 1; ring
        calc
          (N : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ N * ∑ s : Fin N → Bool,
              sSup ((fun g ↦ |∑ i, ε s i * g (x i)|) '' G))
              ≤ (N : ℝ)⁻¹ * (B +
                Real.sqrt N * B * Real.sqrt (2 * (4 * (d : ℝ) * Real.log (N : ℝ)))) := by
                gcongr
          _ = B / (N : ℝ) + B * Real.sqrt (8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
                rw [← hsqrt_div]; ring
      have hterm1 : (N : ℝ)⁻¹ ≤ Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
        have hNdlog : 1 ≤ (N : ℝ) * (d : ℝ) * Real.log (N : ℝ) := by
          have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
            half_le_log_two.trans (Real.log_le_log (by norm_num) hN2R)
          calc
            (1 : ℝ) = 2 * 1 * (1 / 2) := by norm_num
            _ ≤ (N : ℝ) * (d : ℝ) * Real.log (N : ℝ) := by gcongr
        have hsq : ((N : ℝ)⁻¹) ^ 2 ≤ (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
          rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
        exact Real.le_sqrt_of_sq_le hsq
      have hterm2 : Real.sqrt (8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) ≤
          3 * Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
        have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
        rw [show 8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) =
            8 * ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
        gcongr
      calc
        rademacherAverage G x
            ≤ B * (N : ℝ)⁻¹ + B * Real.sqrt (8 * (d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
              simpa [div_eq_mul_inv] using hrad_bound
        _ ≤ B * Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) +
              B * (3 * Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ))) := by gcongr
        _ = 4 * B * Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by ring
        _ ≤ 5 * B * Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
              have hsqrt_nn : 0 ≤ Real.sqrt ((d : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by positivity
              nlinarith [mul_nonneg hB_pos.le hsqrt_nn]

/-- Non-degenerate joint witness showing that a bounded constant function class satisfies
`IsVCSubgraphDimLe constSet 1`, uniform range `[0, 1]`, and strictly positive empirical Rademacher
average. -/
theorem exists_vcSubgraph_rademacher_witness :
    ∃ (G : Set (ℝ → ℝ)) (x : Fin 2 → ℝ),
      IsVCSubgraphDimLe G 1 ∧
      (∀ g ∈ G, ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < rademacherAverage G x := by
  let constSet : Set (ℝ → ℝ) := {g | ∃ a ∈ Set.Icc (0 : ℝ) 1, g = fun _ ↦ a}
  let x : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨constSet, x, ?_, ?_, ?_⟩
  · rw [isVCSubgraphDimLe_def]
    intro S hS hshat
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    rcases le_total p.2 q.2 with hpq_le | hqp_le
    · obtain ⟨g, ⟨a, _, rfl⟩, hiff⟩ := hshat {q} (Finset.singleton_subset_iff.mpr hq)
      exact mt (hiff p hp).mp (by simp [hpq])
        (hpq_le.trans ((hiff q hq).mpr (Finset.mem_singleton_self q)))
    · obtain ⟨g, ⟨a, _, rfl⟩, hiff⟩ := hshat {p} (Finset.singleton_subset_iff.mpr hp)
      exact mt (hiff q hq).mp (by simp [hpq.symm])
        (hqp_le.trans ((hiff p hp).mpr (Finset.mem_singleton_self p)))
  · rintro g ⟨a, ha, rfl⟩ _
    exact ha
  · rw [rademacherAverage_def, integral_pi_rademacherMeasure]
    let ε : (Fin 2 → Bool) → Fin 2 → ℝ := fun s i ↦ if s i then 1 else -1
    have hg0 : (fun _ : ℝ ↦ (0 : ℝ)) ∈ constSet := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hg1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ constSet := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hbdd (s : Fin 2 → Bool) :
        BddAbove ((fun g ↦ |∑ i : Fin 2, ε s i * g (x i)|) '' constSet) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨g, ⟨a, ha, rfl⟩, rfl⟩
      calc
        |∑ i : Fin 2, ε s i * a| ≤ ∑ i : Fin 2, |ε s i * a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_nonneg ha.1]
              have heps : |ε s i| = 1 := by dsimp [ε]; cases s i <;> norm_num
              simpa [heps] using ha.2
        _ = 2 := by simp
    have hnonneg (s : Fin 2 → Bool) :
        0 ≤ sSup ((fun g ↦ |∑ i : Fin 2, ε s i * g (x i)|) '' constSet) := by
      simpa using le_csSup (hbdd s) ⟨fun _ ↦ 0, hg0, rfl⟩
    let s₀ : Fin 2 → Bool := fun _ ↦ true
    have hs0 : 2 ≤ sSup ((fun g ↦ |∑ i : Fin 2, ε s₀ i * g (x i)|) '' constSet) := by
      have h2 : |∑ i : Fin 2, ε s₀ i * (1 : ℝ)| = 2 := by simp [ε, s₀]
      exact h2.symm.trans_le (le_csSup (hbdd s₀) ⟨fun _ ↦ 1, hg1, rfl⟩)
    have hsum_pos :
        0 < ∑ s : Fin 2 → Bool, sSup ((fun g ↦ |∑ i : Fin 2, ε s i * g (x i)|) '' constSet) :=
      lt_of_lt_of_le (by norm_num)
        (hs0.trans (Finset.single_le_sum (fun s _ ↦ hnonneg s) (Finset.mem_univ s₀)))
    positivity

/-- Boundary counterexample showing why `1 ≤ d` is necessary in `lemma_Rademacher`
(`RNN_PAC_arxiv_corr.tex:417-426`): for the singleton constant class $G = \{1\}$,
$\mathrm{vc}(G) = 0$ and $N = 2 \ge 0$, yet $R_2(G; x) = 1/2 > 0 = c B \sqrt{0 \cdot \log 2 / 2}$.
-/
theorem rademacherAverage_vcDim_zero_counterexample :
    ∃ (G : Set (ℝ → ℝ)) (x : Fin 2 → ℝ),
      IsVCSubgraphDimLe G 0 ∧
      (∀ g ∈ G, ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ c : ℝ, c * 1 * Real.sqrt ((0 : ℝ) * Real.log 2 / 2) < rademacherAverage G x := by
  let G : Set (ℝ → ℝ) := {fun _ ↦ (1 : ℝ)}
  let x : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨G, x, ?_, ?_, ?_⟩
  · rw [isVCSubgraphDimLe_def]
    intro S hS hshat
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hS
    subst hp
    obtain ⟨g₁, hg₁, hiff₁⟩ := hshat ∅ (Finset.empty_subset _)
    obtain ⟨g₂, hg₂, hiff₂⟩ := hshat {p} Finset.Subset.rfl
    have heq : g₁ = g₂ := (Set.mem_singleton_iff.mp hg₁).trans (Set.mem_singleton_iff.mp hg₂).symm
    subst heq
    have h1 : ¬ p.2 ≤ g₁ p.1 := by simpa using (hiff₁ p (Finset.mem_singleton_self p)).mp
    have h2 : p.2 ≤ g₁ p.1 :=
      (hiff₂ p (Finset.mem_singleton_self p)).mpr (Finset.mem_singleton_self p)
    exact h1 h2
  · rintro g rfl _; exact ⟨zero_le_one, le_rfl⟩
  · intro c
    rw [rademacherAverage_def, integral_pi_rademacherMeasure]
    have himg (s : Fin 2 → Bool) :
        ((fun g : ℝ → ℝ ↦ |∑ i : Fin 2, (if s i then (1 : ℝ) else -1) * g (x i)|) '' G) =
          {|∑ i : Fin 2, (if s i then (1 : ℝ) else -1)|} := by
      ext r; simp [G]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun s ↦ (s 0, s 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun s ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum :
        (∑ s : Fin 2 → Bool, |∑ i : Fin 2, (if s i then (1 : ℝ) else -1)|) = 4 := by
      rw [Fintype.sum_equiv e _ (fun p ↦ |(if p.1 then (1 : ℝ) else -1) +
          (if p.2 then (1 : ℝ) else -1)|)
        (fun s ↦ by simp [e, Fin.sum_univ_two])]
      rw [Fintype.sum_prod_type]
      simp
      norm_num
    simp_rw [himg, csSup_singleton, hsum]
    norm_num

/-- Boundary counterexample showing why `2 ≤ N` is necessary in `lemma_Rademacher`
(`RNN_PAC_arxiv_corr.tex:417-426`): for $G = \{0, 1\}$, $\mathrm{vc}(G) \le 1$ and $N = 1 \ge 1$,
yet $R_1(G; x) = 1 > 0 = c B \sqrt{1 \cdot \log 1 / 1}$. -/
theorem rademacherAverage_sample_one_counterexample :
    ∃ (G : Set (ℝ → ℝ)) (x : Fin 1 → ℝ),
      IsVCSubgraphDimLe G 1 ∧
      (∀ g ∈ G, ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ c : ℝ, c * 1 * Real.sqrt ((1 : ℝ) * Real.log 1 / 1) < rademacherAverage G x := by
  let G : Set (ℝ → ℝ) := {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)}
  let x : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨G, x, ?_, ?_, ?_⟩
  · rw [isVCSubgraphDimLe_def]
    intro S hS hshat
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    rcases le_total p.2 q.2 with hpq_le | hqp_le
    · obtain ⟨g, hg, hiff⟩ := hshat {q} (Finset.singleton_subset_iff.mpr hq)
      have hconst : g p.1 = g q.1 := by
        rcases Set.mem_insert_iff.mp hg with rfl | hg1
        · rfl
        · rw [Set.mem_singleton_iff.mp hg1]
      have hq_le : q.2 ≤ g q.1 := (hiff q hq).mpr (Finset.mem_singleton_self q)
      have hp_not : ¬ p.2 ≤ g p.1 := by simpa [hpq] using (hiff p hp).mp
      exact hp_not (hpq_le.trans (hq_le.trans_eq hconst.symm))
    · obtain ⟨g, hg, hiff⟩ := hshat {p} (Finset.singleton_subset_iff.mpr hp)
      have hconst : g q.1 = g p.1 := by
        rcases Set.mem_insert_iff.mp hg with rfl | hg1
        · rfl
        · rw [Set.mem_singleton_iff.mp hg1]
      have hp_le : p.2 ≤ g p.1 := (hiff p hp).mpr (Finset.mem_singleton_self p)
      have hq_not : ¬ q.2 ≤ g q.1 := by simpa [hpq.symm] using (hiff q hq).mp
      exact hq_not (hqp_le.trans (hp_le.trans_eq hconst.symm))
  · rintro g (rfl | hg1) _
    · exact ⟨le_rfl, zero_le_one⟩
    · rw [Set.mem_singleton_iff.mp hg1]; exact ⟨zero_le_one, le_rfl⟩
  · intro c
    rw [rademacherAverage_def, integral_pi_rademacherMeasure]
    have himg (s : Fin 1 → Bool) :
        sSup ((fun g : ℝ → ℝ ↦ |∑ i : Fin 1, (if s i then (1 : ℝ) else -1) * g (x i)|) '' G) =
          1 := by
      have hset : ((fun g : ℝ → ℝ ↦
          |∑ i : Fin 1, (if s i then (1 : ℝ) else -1) * g (x i)|) '' G) = {0, 1} := by
        ext r; simp only [G, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨g, rfl | rfl, rfl⟩
          · left; simp
          · right; by_cases hs : s 0 = true <;> simp [hs]
        · rintro (rfl | rfl)
          · exact ⟨fun _ ↦ 0, Or.inl rfl, by simp⟩
          · exact ⟨fun _ ↦ 1, Or.inr rfl, by by_cases hs : s 0 = true <;> simp [hs]⟩
      rw [hset]
      exact le_antisymm (csSup_le (by simp) (by rintro _ (rfl | rfl) <;> norm_num))
        (le_csSup ⟨1, by rintro _ (rfl | rfl) <;> norm_num⟩ (by simp))
    simp_rw [himg]
    norm_num [Real.log_one]

end Papers.arxiv_2011_09573

end
