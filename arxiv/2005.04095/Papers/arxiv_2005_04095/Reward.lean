module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Dinh Thanh, Huynh Thi Thanh Binh, Do
   Dinh Dac, Nguyen Binh Long, Le Minh Hai Phong, "A Heuristic Based on Randomized Greedy
   Algorithms for the Clustered Shortest-Path Tree Problem", arXiv:2005.04095,
   https://arxiv.org/abs/2005.04095, DOI: https://doi.org/10.1109/CEC.2019.8790070. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2005_04095.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# RGA Edge Evaluation Function, Selection Distribution, and Greediness Analysis

This module formalizes Subsection 4.2 ("Algorithmic skeleton of proposed RGA",
`main.tex`, lines 226–245 and Algorithm 1 lines 348–356), the
percentage-improvement evaluation metric `PI(A, B)` (Section 5.2, `main.tex:402–407`), and the
greediness parameter analysis for `γ` (Section 4.2 `main.tex:244` vs. Section 5.3.1
`main.tex:420–424` and Table 1).

## Main definitions

- `Papers.arxiv_2005_04095.interClusterEdges`: candidate edges `E' = {(u, v) | u ∈ V_c, v ∈ V_i}`
  connecting current cluster `V_c` to an unvisited cluster `V_i` (`main.tex:232, 356`).
- `Papers.arxiv_2005_04095.rgaWeightRange`: admissible integer range
  `[|V_i|, ∑_{j ∈ Q} |V_j|]` for the random multiplier `h` (`main.tex:231, 348`).
- `Papers.arxiv_2005_04095.rgaScore`: edge evaluation function
  `f(u, v) = h * (d[root[c], u] + w[u, v]) + costSPT(v)` (`main.tex:236, 353`).
- `Papers.arxiv_2005_04095.rgaProb` and `rgaPMF`: edge selection probability
  `p(u, v) = f(u, v)^γ / ∑_{(u', v') ∈ E'} f(u', v')^γ` (`main.tex:242, 356`) as a `PMF`.
- `Papers.arxiv_2005_04095.percentageImprovement`: `PI(A, B) = (C_B - C_A) / C_B * 100`
  (`main.tex:405`).

## Main results

- `Papers.arxiv_2005_04095.sum_rgaProb_eq_one` and `rgaPMF_zero_eq_uniform`: `rgaProb` defines a
  valid probability distribution on `E'` that reduces to `Cslib.Probability.PMF.uniformOfFinset` at
  `γ = 0`.
- `Papers.arxiv_2005_04095.rgaProb_antitone_of_neg` and `rgaProb_strictMono_of_pos`: exact
  monotonicity characterization showing that minimizing scores receive higher probability iff
  `γ < 0`, while `γ > 0` strictly favors larger scores.
- `Papers.arxiv_2005_04095.rgaProb_pos_gamma_disfavors_min`: concrete witness documenting the
  sign convention discrepancy between `main.tex:244` (`γ ≤ 0`) and `main.tex:421–423` / Table 1
  (`γ ∈ {1, …, 50}`).
- `Papers.arxiv_2005_04095.rgaProb_anti_gamma_on_min`: on any score minimizer, selection
  probability increases monotonically as `γ` decreases.
- `Papers.arxiv_2005_04095.tendsto_rgaProb_atBot_min` and `tendsto_rgaProb_atBot_not_min`:
  deterministic greedy limit as `γ → -∞`, concentrating uniformly on the argmin set.
-/

public section

namespace Papers.arxiv_2005_04095

open SimpleGraph Filter Topology

section InterClusterAndScore

variable {V ι : Type*}

/-- The finite set `E' = {(u, v) | u ∈ V_c, v ∈ V_i, G.Adj u v}` of directed candidate edges from
the current cluster `V_c` to an unvisited cluster `V_i` (`main.tex:232, 356`). -/
def interClusterEdges [Fintype V] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ClusterPartition V ι) (c i : ι) : Finset (V × V) :=
  ((P.clusterFinset c) ×ˢ (P.clusterFinset i)).filter (fun e ↦ G.Adj e.1 e.2)

theorem mem_interClusterEdges_iff [Fintype V] [DecidableEq ι] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : ClusterPartition V ι} {c i : ι} {e : V × V} :
    e ∈ interClusterEdges G P c i ↔
      P.clusterOf e.1 = c ∧ P.clusterOf e.2 = i ∧ G.Adj e.1 e.2 := by
  simp [interClusterEdges, and_assoc]

/-- The admissible integer range `[|V_i|, ∑_{j ∈ Q} |V_j|]` for the random multiplier `h`
(`main.tex:231, 348`). -/
def rgaWeightRange [Fintype V] [DecidableEq ι] (P : ClusterPartition V ι) (Q : Finset ι)
    (i : ι) : Finset ℕ :=
  Finset.Icc (P.clusterFinset i).card (∑ j ∈ Q, (P.clusterFinset j).card)

theorem mem_rgaWeightRange_iff [Fintype V] [DecidableEq ι] {P : ClusterPartition V ι}
    {Q : Finset ι} {i : ι} {h : ℕ} :
    h ∈ rgaWeightRange P Q i ↔
      (P.clusterFinset i).card ≤ h ∧ h ≤ ∑ j ∈ Q, (P.clusterFinset j).card := by
  simp [rgaWeightRange]

theorem rgaWeightRange_nonempty [Fintype V] [DecidableEq ι] {P : ClusterPartition V ι}
    {Q : Finset ι} {i : ι} (hi : i ∈ Q) :
    (rgaWeightRange P Q i).Nonempty := by
  refine ⟨(P.clusterFinset i).card, mem_rgaWeightRange_iff.mpr ⟨le_rfl, ?_⟩⟩
  exact Finset.single_le_sum (f := fun j ↦ (P.clusterFinset j).card) (fun _ _ ↦ Nat.zero_le _) hi

theorem pos_of_mem_rgaWeightRange [Fintype V] [DecidableEq ι] {P : ClusterPartition V ι}
    {Q : Finset ι} {i : ι} {h : ℕ} (hh : h ∈ rgaWeightRange P Q i) :
    0 < h :=
  lt_of_lt_of_le (P.card_clusterFinset_pos i) (mem_rgaWeightRange_iff.mp hh).1

/-- When `Q = {i}` is a singleton (the final cluster step, and the only step for `k = 2`), the
random multiplier `h` is uniquely forced to equal `|V_i|`. -/
@[simp]
theorem rgaWeightRange_singleton [Fintype V] [DecidableEq ι] (P : ClusterPartition V ι) (i : ι) :
    rgaWeightRange P {i} i = {(P.clusterFinset i).card} := by
  ext h
  simp [mem_rgaWeightRange_iff, le_antisymm_iff, and_comm]

/-- The RGA edge evaluation function
`f(u, v) = h * (d[root[c], u] + w[u, v]) + costSPT(v)` (`main.tex:236, 353`). -/
noncomputable def rgaScore [Fintype V] [DecidableEq ι] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (dCur : V → ℝ) (h : ℝ) (e : V × V) : ℝ :=
  h * (dCur e.1 + w s(e.1, e.2)) + costSPT G w P e.2

theorem rgaScore_eq [Fintype V] [DecidableEq ι] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (dCur : V → ℝ) (h : ℝ) (u v : V) :
    rgaScore G w P dCur h (u, v) = h * (dCur u + w s(u, v)) + costSPT G w P v := by
  rfl

theorem rgaScore_nonneg [Fintype V] [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (P : ClusterPartition V ι) {dCur : V → ℝ} {h : ℝ} {e : V × V}
    (hh : 0 ≤ h) (hd : 0 ≤ dCur e.1) (hadj : G.Adj e.1 e.2) :
    0 ≤ rgaScore G w P dCur h e := by
  rw [rgaScore_eq]
  have hw0 : 0 ≤ w s(e.1, e.2) := hw hadj
  have hc0 : 0 ≤ costSPT G w P e.2 := costSPT_nonneg hw P e.2
  nlinarith

theorem rgaScore_pos [Fintype V] [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (P : ClusterPartition V ι) {dCur : V → ℝ} {h : ℝ} {e : V × V}
    (hh : 0 < h) (hd : 0 ≤ dCur e.1) (hwpos : 0 < w s(e.1, e.2)) :
    0 < rgaScore G w P dCur h e := by
  rw [rgaScore_eq]
  have hc0 : 0 ≤ costSPT G w P e.2 := costSPT_nonneg hw P e.2
  nlinarith

end InterClusterAndScore

section RGAProbability

variable {α : Type*}

/-- RGA edge selection probability `p(e) = f(e)^γ / ∑_{e' ∈ E'} f(e')^γ` for `e ∈ E'` and `0`
otherwise (`main.tex:242, 356`). -/
noncomputable def rgaProb (E' : Finset α) (f : α → ℝ) (γ : ℝ) (e : α) : ℝ := by
  classical
  exact if e ∈ E' then (f e) ^ γ / ∑ e' ∈ E', (f e') ^ γ else 0

theorem rgaProb_of_mem {E' : Finset α} {f : α → ℝ} {γ : ℝ} {e : α} (he : e ∈ E') :
    rgaProb E' f γ e = (f e) ^ γ / ∑ e' ∈ E', (f e') ^ γ := by
  classical
  simp [rgaProb, he]

theorem rgaProb_of_notMem {E' : Finset α} {f : α → ℝ} {γ : ℝ} {e : α} (he : e ∉ E') :
    rgaProb E' f γ e = 0 := by
  classical
  simp [rgaProb, he]

private theorem sum_rpow_pos {E' : Finset α} (hE' : E'.Nonempty) {f : α → ℝ}
    (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) :
    0 < ∑ e' ∈ E', (f e') ^ γ :=
  Finset.sum_pos (fun e he ↦ Real.rpow_pos_of_pos (hf e he) γ) hE'

theorem rgaProb_pos {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ)
    {e : α} (he : e ∈ E') :
    0 < rgaProb E' f γ e := by
  rw [rgaProb_of_mem he]
  exact div_pos (Real.rpow_pos_of_pos (hf e he) γ) (sum_rpow_pos ⟨e, he⟩ hf γ)

theorem rgaProb_nonneg {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) (e : α) :
    0 ≤ rgaProb E' f γ e := by
  by_cases he : e ∈ E'
  · exact (rgaProb_pos hf γ he).le
  · rw [rgaProb_of_notMem he]

theorem rgaProb_le_one {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) (e : α) :
    rgaProb E' f γ e ≤ 1 := by
  by_cases he : e ∈ E'
  · rw [rgaProb_of_mem he]
    have hden : 0 < ∑ e' ∈ E', (f e') ^ γ := sum_rpow_pos ⟨e, he⟩ hf γ
    rw [div_le_one hden]
    exact Finset.single_le_sum (fun x hx ↦ (Real.rpow_pos_of_pos (hf x hx) γ).le) he
  · rw [rgaProb_of_notMem he]
    norm_num

/-- The RGA selection probabilities sum to `1` over `E'` whenever `E'` is nonempty and `f > 0`
on `E'` (`main.tex:242`). -/
theorem sum_rgaProb_eq_one {E' : Finset α} (hE' : E'.Nonempty) {f : α → ℝ}
    (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) :
    ∑ e ∈ E', rgaProb E' f γ e = 1 := by
  have hcongr : ∑ e ∈ E', rgaProb E' f γ e =
      ∑ e ∈ E', (f e) ^ γ / ∑ e' ∈ E', (f e') ^ γ :=
    Finset.sum_congr rfl fun e he ↦ rgaProb_of_mem he
  rw [hcongr, ← Finset.sum_div]
  exact div_self (sum_rpow_pos hE' hf γ).ne'

/-- The RGA edge selection distribution packaged as a Mathlib `PMF α` (`main.tex:240–245`). -/
noncomputable def rgaPMF (E' : Finset α) (hE' : E'.Nonempty) (f : α → ℝ)
    (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) : PMF α :=
  PMF.ofFinset (fun e ↦ ENNReal.ofReal (rgaProb E' f γ e)) E'
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ rgaProb_nonneg hf γ e),
        sum_rgaProb_eq_one hE' hf γ, ENNReal.ofReal_one])
    (fun e he ↦ by rw [rgaProb_of_notMem he, ENNReal.ofReal_zero])

@[simp]
theorem rgaPMF_apply (E' : Finset α) (hE' : E'.Nonempty) (f : α → ℝ)
    (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) (e : α) :
    rgaPMF E' hE' f hf γ e = ENNReal.ofReal (rgaProb E' f γ e) :=
  PMF.ofFinset_apply _ _ e

/-- The support of `rgaPMF` is exactly `E'`. -/
theorem mem_support_rgaPMF_iff (E' : Finset α) (hE' : E'.Nonempty) (f : α → ℝ)
    (hf : ∀ e ∈ E', 0 < f e) (γ : ℝ) (e : α) :
    e ∈ (rgaPMF E' hE' f hf γ).support ↔ e ∈ E' := by
  rw [rgaPMF, PMF.mem_support_ofFinset_iff]
  refine ⟨And.left, fun he ↦ ⟨he, ?_⟩⟩
  exact (ENNReal.ofReal_pos.mpr (rgaProb_pos hf γ he)).ne'

/-- At `γ = 0`, `rgaPMF` reduces to the uniform distribution `Cslib.Probability.PMF.uniformOfFinset`
on `E'`. -/
theorem rgaPMF_zero_eq_uniform (E' : Finset α) (hE' : E'.Nonempty) (f : α → ℝ)
    (hf : ∀ e ∈ E', 0 < f e) :
    rgaPMF E' hE' f hf 0 = Cslib.Probability.PMF.uniformOfFinset E' hE' := by
  ext e
  rw [rgaPMF_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases he : e ∈ E'
  · simp only [he, ↓reduceIte]
    rw [rgaProb_of_mem he]
    simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, one_div]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hE')),
      ENNReal.ofReal_natCast]
  · simp [he, rgaProb_of_notMem he]

/-- For negative greediness parameter `γ < 0` (`main.tex:244`), smaller scores strictly correspond
to larger selection probabilities. -/
theorem rgaProb_strictAnti_of_neg {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {γ : ℝ} (hγ : γ < 0) {e₁ e₂ : α} (he₁ : e₁ ∈ E') (he₂ : e₂ ∈ E') :
    f e₁ < f e₂ ↔ rgaProb E' f γ e₂ < rgaProb E' f γ e₁ := by
  rw [rgaProb_of_mem he₁, rgaProb_of_mem he₂]
  have hden : 0 < ∑ e' ∈ E', (f e') ^ γ := sum_rpow_pos ⟨e₁, he₁⟩ hf γ
  rw [div_lt_div_iff_of_pos_right hden]
  have h1 : 0 < f e₁ := hf e₁ he₁
  have h2 : 0 < f e₂ := hf e₂ he₂
  constructor
  · intro hlt
    exact Real.rpow_lt_rpow_of_neg h1 hlt hγ
  · intro hpow
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hpow
      exact lt_irrefl _ hpow
    · exact lt_asymm hpow (Real.rpow_lt_rpow_of_neg h2 hlt hγ)

/-- Non-strict antitone version for `γ < 0`. -/
theorem rgaProb_antitone_of_neg {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {γ : ℝ} (hγ : γ < 0) {e₁ e₂ : α} (he₁ : e₁ ∈ E') (he₂ : e₂ ∈ E') :
    f e₁ ≤ f e₂ ↔ rgaProb E' f γ e₂ ≤ rgaProb E' f γ e₁ := by
  rw [← not_lt, ← not_lt]
  exact not_congr (rgaProb_strictAnti_of_neg hf hγ he₂ he₁)

/-- For positive `γ > 0`, the literal formula `f(e)^γ / ∑ f(e')^γ` strictly favors *larger*
scores rather than smaller scores (`main.tex:244` vs. `main.tex:421–423`, Table 1). -/
theorem rgaProb_strictMono_of_pos {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {γ : ℝ} (hγ : 0 < γ) {e₁ e₂ : α} (he₁ : e₁ ∈ E') (he₂ : e₂ ∈ E') :
    f e₁ < f e₂ ↔ rgaProb E' f γ e₁ < rgaProb E' f γ e₂ := by
  rw [rgaProb_of_mem he₁, rgaProb_of_mem he₂]
  have hden : 0 < ∑ e' ∈ E', (f e') ^ γ := sum_rpow_pos ⟨e₁, he₁⟩ hf γ
  rw [div_lt_div_iff_of_pos_right hden]
  have h1 : 0 < f e₁ := hf e₁ he₁
  have h2 : 0 < f e₂ := hf e₂ he₂
  constructor
  · intro hlt
    exact Real.rpow_lt_rpow h1.le hlt hγ
  · intro hpow
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hpow
      exact lt_irrefl _ hpow
    · exact lt_asymm hpow (Real.rpow_lt_rpow h2.le hlt hγ)

/-- Explicit witness for the `γ`-sign formalization note (`main.tex:244` vs. `main.tex:421–423`,
Table 1): on two candidate edges with scores `1 < 2`, substituting positive `γ = 50` into the
literal formula assigns strictly *lower* probability to the cheaper edge, whereas `γ = -50`
assigns strictly *higher* probability to the cheaper edge. -/
theorem rgaProb_pos_gamma_disfavors_min :
    let E' : Finset (Fin 2) := Finset.univ
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    f 0 < f 1 ∧
      rgaProb E' f 50 0 < rgaProb E' f 50 1 ∧
      rgaProb E' f (-50) 1 < rgaProb E' f (-50) 0 := by
  intro E' f
  have hf : ∀ e ∈ E', 0 < f e := fun e _ ↦ by
    fin_cases e <;> norm_num [f]
  have hlt : f 0 < f 1 := by norm_num [f]
  exact ⟨hlt,
    (rgaProb_strictMono_of_pos hf (by norm_num) (Finset.mem_univ 0) (Finset.mem_univ 1)).mp hlt,
    (rgaProb_strictAnti_of_neg hf (by norm_num) (Finset.mem_univ 0) (Finset.mem_univ 1)).mp hlt⟩

/-- Rewriting `rgaProb` by normalizing relative to a positive reference value `m > 0`. -/
private theorem rgaProb_div_ref {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {m : ℝ} (hm : 0 < m) (γ : ℝ) {e : α} (he : e ∈ E') :
    rgaProb E' f γ e = (f e / m) ^ γ / ∑ e' ∈ E', (f e' / m) ^ γ := by
  rw [rgaProb_of_mem he]
  have hmγ : (m ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hm γ).ne'
  have hnum : (f e / m) ^ γ = (f e) ^ γ / m ^ γ :=
    Real.div_rpow (hf e he).le hm.le γ
  have hden : ∑ e' ∈ E', (f e' / m) ^ γ = (∑ e' ∈ E', (f e') ^ γ) / m ^ γ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e' he' ↦ ?_
    exact Real.div_rpow (hf e' he').le hm.le γ
  rw [hnum, hden, div_div_div_cancel_right₀ hmγ]

/-- On any score minimizer `e₀ ∈ E'`, selection probability increases monotonically as `γ`
decreases (making the algorithm greedier). -/
theorem rgaProb_anti_gamma_on_min {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {e₀ : α} (he₀ : e₀ ∈ E') (hmin : ∀ e ∈ E', f e₀ ≤ f e) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    rgaProb E' f γ₂ e₀ ≤ rgaProb E' f γ₁ e₀ := by
  have hm : 0 < f e₀ := hf e₀ he₀
  rw [rgaProb_div_ref hf hm γ₁ he₀, rgaProb_div_ref hf hm γ₂ he₀, div_self hm.ne',
    Real.one_rpow, Real.one_rpow]
  have hsum_le : ∑ e' ∈ E', (f e' / f e₀) ^ γ₁ ≤ ∑ e' ∈ E', (f e' / f e₀) ^ γ₂ := by
    refine Finset.sum_le_sum fun e' he' ↦ ?_
    have hge1 : 1 ≤ f e' / f e₀ := (one_le_div hm).mpr (hmin e' he')
    exact Real.rpow_le_rpow_of_exponent_le hge1 hγ
  have hpos1 : 0 < ∑ e' ∈ E', (f e' / f e₀) ^ γ₁ :=
    Finset.sum_pos (fun e' he' ↦ Real.rpow_pos_of_pos (div_pos (hf e' he') hm) γ₁) ⟨e₀, he₀⟩
  exact one_div_le_one_div_of_le hpos1 hsum_le

/-- Helper: for any `c > 1`, `c ^ γ → 0` as `γ → -∞`. -/
private theorem tendsto_rpow_atBot_of_one_lt {c : ℝ} (hc : 1 < c) :
    Tendsto (fun γ : ℝ ↦ c ^ γ) atBot (𝓝 0) := by
  have hlog : 0 < Real.log c := Real.log_pos hc
  have hmul : Tendsto (fun γ : ℝ ↦ Real.log c * γ) atBot atBot :=
    Tendsto.const_mul_atBot hlog tendsto_id
  have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (Real.log c * γ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  refine hexp.congr fun γ ↦ ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hc)]

private theorem natCard_eq_filter_card {E' : Finset α} {f : α → ℝ} (m : ℝ)
    [DecidablePred fun e' ↦ f e' = m] :
    Nat.card {e' : α // e' ∈ E' ∧ f e' = m} = (E'.filter (fun e' ↦ f e' = m)).card := by
  let eqv : {e' : α // e' ∈ E' ∧ f e' = m} ≃
      {e' : α // e' ∈ E'.filter (fun e' ↦ f e' = m)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Helper: the normalized partition function `∑_{e' ∈ E'} (f e' / m)^γ` converges to the number
of minimizers as `γ → -∞`. -/
private theorem tendsto_sum_div_min_atBot {E' : Finset α} {f : α → ℝ}
    {m : ℝ} (hm : 0 < m) (hmin : ∀ e ∈ E', m ≤ f e) :
    Tendsto (fun γ : ℝ ↦ ∑ e' ∈ E', (f e' / m) ^ γ) atBot
      (𝓝 (Nat.card {e' : α // e' ∈ E' ∧ f e' = m} : ℝ)) := by
  classical
  let ind : α → ℝ := fun e' ↦ if f e' = m then 1 else 0
  have hsum_ind : (∑ e' ∈ E', ind e') = (Nat.card {e' : α // e' ∈ E' ∧ f e' = m} : ℝ) := by
    rw [natCard_eq_filter_card]
    simp [ind, Finset.sum_boole]
  rw [← hsum_ind]
  have hterm : ∀ e' ∈ E', Tendsto (fun γ : ℝ ↦ (f e' / m) ^ γ) atBot (𝓝 (ind e')) := by
    intro e' he'
    by_cases hfe' : f e' = m
    · simp only [ind, hfe', ↓reduceIte, div_self hm.ne', Real.one_rpow]
      exact tendsto_const_nhds
    · simp only [ind, hfe', ↓reduceIte]
      have hgt : 1 < f e' / m := (one_lt_div hm).mpr (lt_of_le_of_ne (hmin e' he') (Ne.symm hfe'))
      exact tendsto_rpow_atBot_of_one_lt hgt
  clear hsum_ind hmin
  induction E' using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hterm a (Finset.mem_insert_self a s)).add
      (ih fun e' he' ↦ hterm e' (Finset.mem_insert_of_mem he'))

/-- Deterministic greedy limit on minimizers: as `γ → -∞`, `rgaProb` converges to `1 / |argmin|`
on every score minimizer `e ∈ E'` (and to `1` when the minimizer is unique). -/
theorem tendsto_rgaProb_atBot_min {E' : Finset α} {f : α → ℝ}
    (hf : ∀ e ∈ E', 0 < f e) {e : α} (he : e ∈ E') (hmin : ∀ e' ∈ E', f e ≤ f e') :
    Tendsto (fun γ : ℝ ↦ rgaProb E' f γ e) atBot
      (𝓝 (1 / (Nat.card {e' : α // e' ∈ E' ∧ f e' = f e} : ℝ))) := by
  classical
  have hm : 0 < f e := hf e he
  have hcard_pos : 0 < Nat.card {e' : α // e' ∈ E' ∧ f e' = f e} := by
    rw [natCard_eq_filter_card]
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hden := tendsto_sum_div_min_atBot hm hmin
  have hdiv := Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden
    (Nat.cast_ne_zero.mpr hcard_pos.ne')
  refine hdiv.congr fun γ ↦ ?_
  change 1 / ∑ e' ∈ E', (f e' / f e) ^ γ = rgaProb E' f γ e
  rw [rgaProb_div_ref hf hm γ he, div_self hm.ne', Real.one_rpow]

/-- Deterministic greedy limit on non-minimizers: as `γ → -∞`, `rgaProb` vanishes on every
strictly suboptimal edge `e ∈ E'`. -/
theorem tendsto_rgaProb_atBot_not_min {E' : Finset α} {f : α → ℝ} (hf : ∀ e ∈ E', 0 < f e)
    {e₀ e : α} (he₀ : e₀ ∈ E') (he : e ∈ E') (hmin : ∀ e' ∈ E', f e₀ ≤ f e')
    (hstrict : f e₀ < f e) :
    Tendsto (fun γ : ℝ ↦ rgaProb E' f γ e) atBot (𝓝 0) := by
  classical
  have hm : 0 < f e₀ := hf e₀ he₀
  have hcard_pos : 0 < Nat.card {e' : α // e' ∈ E' ∧ f e' = f e₀} := by
    rw [natCard_eq_filter_card]
    exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
  have hnum : Tendsto (fun γ : ℝ ↦ (f e / f e₀) ^ γ) atBot (𝓝 0) :=
    tendsto_rpow_atBot_of_one_lt ((one_lt_div hm).mpr hstrict)
  have hden := tendsto_sum_div_min_atBot hm hmin
  have hdiv := hnum.div hden (Nat.cast_ne_zero.mpr hcard_pos.ne')
  rw [zero_div] at hdiv
  exact hdiv.congr fun γ ↦ (rgaProb_div_ref hf hm γ he).symm

end RGAProbability

section PercentageImprovement

/-- Relative percentage improvement `PI(A, B) = (C_B - C_A) / C_B * 100` (`main.tex:405`). -/
noncomputable def percentageImprovement (cA cB : ℝ) : ℝ :=
  (cB - cA) / cB * 100

theorem percentageImprovement_eq (cA cB : ℝ) :
    percentageImprovement cA cB = (cB - cA) / cB * 100 := by
  rfl

/-- Algorithm A strictly improves on Algorithm B (`PI(A, B) > 0`) iff `C_A < C_B` when `C_B > 0`
(`main.tex:405–407`). -/
theorem percentageImprovement_pos_iff {cA cB : ℝ} (hcB : 0 < cB) :
    0 < percentageImprovement cA cB ↔ cA < cB := by
  rw [percentageImprovement_eq]
  constructor
  · intro h
    have hdiv : 0 < (cB - cA) / cB := by linarith
    have hsub : 0 < cB - cA := (div_pos_iff_of_pos_right hcB).mp hdiv
    linarith
  · intro h
    have hdiv : 0 < (cB - cA) / cB := div_pos (by linarith) hcB
    linarith

theorem percentageImprovement_le_hundred {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 < cB) :
    percentageImprovement cA cB ≤ 100 := by
  rw [percentageImprovement_eq]
  have hle : (cB - cA) / cB ≤ 1 := (div_le_one hcB).mpr (by linarith)
  linarith

theorem percentageImprovement_anti_left {cA₁ cA₂ cB : ℝ} (hcB : 0 < cB) (h : cA₁ ≤ cA₂) :
    percentageImprovement cA₂ cB ≤ percentageImprovement cA₁ cB := by
  rw [percentageImprovement_eq, percentageImprovement_eq]
  have hdiv : (cB - cA₂) / cB ≤ (cB - cA₁) / cB :=
    div_le_div_of_nonneg_right (by linarith) hcB.le
  linarith

end PercentageImprovement

end Papers.arxiv_2005_04095
