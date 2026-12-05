module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchi Chawla, Kira Goldner, Anna R.
   Karlin, J. Benjamin Miller, "Non-Adaptive Matroid Prophet Inequalities", arXiv:2011.09406,
   https://arxiv.org/abs/2011.09406. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2011_09406.BernoulliCoupling
public import Papers.arxiv_2011_09406.GraphicProphet
public import Papers.arxiv_2011_09406.UniformProphet

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formalization-Note Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module proves:

1. **Formalization Note 1 (`literal_expectation_threshold_counterexample`)**: a concrete 1-edge
   (`K₂`) counterexample showing that setting thresholds literally to the conditional expectation
   `T_i = t_i = E[X_i | X_i ≥ F_i⁻¹(1 - p_i)]` (as written in `main.tex:650` and Algorithm 1
   Step 4 at `main.tex:872`) violates both the coupling identity `Pr[X_i ≥ t_i] = p_i` and the
   `1/32`-approximation guarantee `32 · ALG ≥ OPT`, whereas the quantile threshold
   `F_i⁻¹(1 - p_i)` achieves `ALG = OPT = 1`.
2. **Formalization Note 2 (`selfLoop_blockingProb_eq_one`)**: a concrete 1-vertex, 1-self-loop
   multigraph showing that Corollary 1 (`\label{cor:inBlockage}`, `main.tex:815-824`) requires
   excluding self-loops (`o.tail i ≠ o.head i`), since a self-loop is a matroid loop with
   `blockingProb = 1 > 1/2` even when `p = 0` and every vertex has `inMass = 0 ≤ 1/2`.
3. **Intended-domain non-vacuity witnesses**:
   * `nonvacuity_graphic_matroid_k3`: unconditional non-degenerate witness on the 3-cycle `K₃`
     with non-constant independent edge weights witnessing Theorem 1
     (`simpleGraph_prophet_inequality` and `graphic_matroid_prophet_inequality`) with `2 ≤ OPT`
     and `0 < ALG`.
   * `nonvacuity_orientation_and_cut_k3`: unconditional non-degenerate witness on `K₃` with
     strictly positive fractional probabilities `p_e = 1/6` witnessing Lemma 2, Corollary 1,
     Claim 1, and `exists_cut_ge_one_eighth` simultaneously.
   * `nonvacuity_kUniform_two_three`: unconditional non-degenerate witness on the 2-uniform
     matroid over `Fin 3` witnessing Section 3's `kUniform_half_opt_prophet_inequality` with
     `2 ≤ OPT` and `0 < ALG`.
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Pointwise

section MeasureHelpers

/-- Integral of a single-coordinate function under a finite product of probability measures equals
the integral under that coordinate's marginal measure. -/
private lemma integral_pi_eval {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] {ν : ι → Measure α} [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) {f : α → ℝ} (hf : Measurable f) :
    ∫ ω : ι → α, f (ω i) ∂(Measure.pi ν) = ∫ y : α, f y ∂(ν i) := by
  classical
  have hmap : (Measure.pi ν).map (Function.eval i) = ν i := by
    rw [Measure.pi_map_eval]
    simp [measure_univ]
  have h := integral_map (measurable_pi_apply i).aemeasurable
    (by rw [hmap]; exact hf.aestronglyMeasurable)
  rw [hmap] at h
  exact h.symm

/-- Real measure of a single-coordinate event under a finite product of probability measures equals
the marginal probability. -/
private lemma measureReal_pi_eval {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] {ν : ι → Measure α} [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) {s : Set α} (hs : MeasurableSet s) :
    (Measure.pi ν).real {ω : ι → α | ω i ∈ s} = (ν i).real s := by
  classical
  have hmap : (Measure.pi ν).map (Function.eval i) = ν i := by
    rw [Measure.pi_map_eval]
    simp [measure_univ]
  have heq : (Measure.pi ν) {ω : ι → α | ω i ∈ s} = (ν i) s := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply i) hs]
    rfl
  simp only [Measure.real, heq]

/-- Two-point probability measure `a • δ(x₀) + b • δ(x₁)` when `a + b = 1`. -/
private lemma isProbabilityMeasure_twoPoint {α : Type*} [MeasurableSpace α]
    {a b : ENNReal} (hab : a + b = 1) (x₀ x₁ : α) :
    IsProbabilityMeasure (a • Measure.dirac x₀ + b • Measure.dirac x₁) :=
  ⟨by simp [hab]⟩

/-- Integral against a two-point measure `a • δ(x₀) + b • δ(x₁)`. -/
private lemma integral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x₀ x₁ : α) {f : α → ℝ}
    (hf : Measurable f) :
    ∫ y, f y ∂(a • Measure.dirac x₀ + b • Measure.dirac x₁) =
      a.toReal * f x₀ + b.toReal * f x₁ := by
  have h1 : Integrable f (a • Measure.dirac x₀) :=
    (integrable_dirac (a := x₀) (f := f) (by simp)).smul_measure ha
  have h2 : Integrable f (b • Measure.dirac x₁) :=
    (integrable_dirac (a := x₁) (f := f) (by simp)).smul_measure hb
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' f x₀ hf.stronglyMeasurable, integral_dirac' f x₁ hf.stronglyMeasurable]
  simp [smul_eq_mul]

end MeasureHelpers

section FormalizationNote1

/-- Formalization Note 1 (`main.tex:650`, `main.tex:872`): on the single-edge graph `K₂` with
weight `X_{e₀} = 99/100` w.p. `99/100` and `199/100` w.p. `1/100`, we have `OPT = 1`, `p_{e₀} = 1`,
and `t_{e₀} = E[X_{e₀}] = 1`. Setting the threshold literally to `T_{e₀} = t_{e₀} = 1` gives
acceptance probability `1/100 ≠ p_{e₀}` and `ALG = 199/10000`, so `32 · ALG < OPT`, whereas the
quantile threshold `99/100` gives acceptance probability `1 = p_{e₀}` and `ALG = OPT = 1`. -/
theorem literal_expectation_threshold_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Sym2 (Fin 2) → Ω → ℝ) (e₀ : Sym2 (Fin 2)),
      (∀ e, Measurable (X e)) ∧
      (∀ e ω, 0 ≤ X e ω) ∧
      (∀ e, Integrable (X e) μ) ∧
      iIndepFun X μ ∧
      e₀ ∈ (Graph.ofSimpleGraph G).edgeSet ∧
      opt (Graph.ofSimpleGraph G).cycleMatroid μ X = 1 ∧
      (∫ ω, X e₀ ω ∂μ) = 1 ∧
      μ.real {ω | (ThresholdRule.ge 1).accepts (X e₀ ω)} = 1 / 100 ∧
      (∀ order : List (Sym2 (Fin 2)), e₀ ∈ order →
        alg (Graph.ofSimpleGraph G).cycleMatroid μ X
          (fun e ↦ if e = e₀ then .ge 1 else .never) order = 199 / 10000 ∧
        32 * alg (Graph.ofSimpleGraph G).cycleMatroid μ X
          (fun e ↦ if e = e₀ then .ge 1 else .never) order <
          opt (Graph.ofSimpleGraph G).cycleMatroid μ X ∧
        alg (Graph.ofSimpleGraph G).cycleMatroid μ X
          (fun e ↦ if e = e₀ then .ge (99 / 100) else .never) order =
          opt (Graph.ofSimpleGraph G).cycleMatroid μ X) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let K₂ : Graph (Fin 2) (Sym2 (Fin 2)) := Graph.ofSimpleGraph G
  let e₀ : Sym2 (Fin 2) := s((0 : Fin 2), (1 : Fin 2))
  let a : ENNReal := 99 / 100
  let b : ENNReal := 1 / 100
  have hab : a + b = 1 := by
    simp only [a, b, ← ENNReal.add_div]
    rw [show (99 : ENNReal) + 1 = 100 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have ha_top : a ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hb_top : b ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have ha_real : a.toReal = 99 / 100 := by
    simp [a, ENNReal.toReal_div]
  have hb_real : b.toReal = 1 / 100 := by
    simp [b]
  let ν : Sym2 (Fin 2) → Measure (Fin 2) := fun e ↦
    if e = e₀ then a • Measure.dirac 0 + b • Measure.dirac 1 else Measure.dirac 0
  have : ∀ e, IsProbabilityMeasure (ν e) := fun e ↦ by
    by_cases h : e = e₀
    · simp only [ν, h, ↓reduceIte]
      exact isProbabilityMeasure_twoPoint hab 0 1
    · simp only [ν, h, ↓reduceIte]
      infer_instance
  let μ : Measure (Sym2 (Fin 2) → Fin 2) := Measure.pi ν
  let f : Sym2 (Fin 2) → Fin 2 → ℝ := fun e y ↦
    if e = e₀ then (if y = 0 then (99 / 100 : ℝ) else 199 / 100) else 0
  let X : Sym2 (Fin 2) → (Sym2 (Fin 2) → Fin 2) → ℝ := fun e ω ↦ f e (ω e)
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦
    (measurable_of_countable (f e)).comp (measurable_pi_apply e)
  have hX_nonneg : ∀ e ω, 0 ≤ X e ω := fun e ω ↦ by
    simp only [X, f]
    split_ifs <;> norm_num
  have hX_int : ∀ e, Integrable (X e) μ := fun e ↦ Integrable.of_finite
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi fun e ↦ (measurable_of_countable (f e)).aemeasurable
  have he₀_link : K₂.IsLink e₀ 0 1 := by
    simp [K₂, G, e₀, Graph.ofSimpleGraph]
  have he₀_mem : e₀ ∈ K₂.edgeSet := he₀_link.edge_mem
  have hedge_eq : ∀ e : Sym2 (Fin 2), e ∈ K₂.edgeSet ↔ e = e₀ := by
    intro e
    rcases e with ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp [K₂, G, e₀, Graph.ofSimpleGraph, Sym2.eq_swap]
  have he₀_indep : K₂.cycleMatroid.Indep ({e₀} : Set (Sym2 (Fin 2))) := by
    have hnot : e₀ ∉ K₂.cycleMatroid.closure ∅ :=
      notMem_cycleMatroid_closure_of_no_inc K₂ he₀_link (by decide) (by simp) (by simp)
    have hE : e₀ ∈ K₂.cycleMatroid.E := by rw [K₂.cycleMatroid_ground]; exact he₀_mem
    have hempty : K₂.cycleMatroid.Indep ∅ := K₂.cycleMatroid.empty_indep
    rw [show ({e₀} : Set (Sym2 (Fin 2))) = insert e₀ ∅ by ext; simp]
    exact (hempty.insert_indep_iff_of_notMem (by simp : e₀ ∉ (∅ : Set _))).mpr ⟨hE, hnot⟩
  have hoptVal : ∀ ω, optVal K₂.cycleMatroid (fun e ↦ X e ω) = X e₀ ω := by
    intro ω
    apply le_antisymm
    · obtain ⟨I, hI, hIeq⟩ := exists_indep_sum_eq_optVal K₂.cycleMatroid (fun e ↦ X e ω)
      rw [← hIeq]
      have hsub : I ⊆ {e₀} := by
        intro e heI
        have heE : e ∈ K₂.edgeSet := by
          rw [← K₂.cycleMatroid_ground]
          exact hI.subset_ground heI
        exact Finset.mem_singleton.mpr ((hedge_eq e).mp heE)
      calc ∑ e ∈ I, X e ω ≤ ∑ e ∈ ({e₀} : Finset _), X e ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hX_nonneg e ω
        _ = X e₀ ω := Finset.sum_singleton _ _
    · have hsing := sum_le_optVal (x := fun e ↦ X e ω) (I := {e₀})
        (by rw [Finset.coe_singleton]; exact he₀_indep)
      simpa using hsing
  have hEXe₀ : ∫ ω, X e₀ ω ∂μ = 1 := by
    have h1 := integral_pi_eval (ν := ν) e₀ (measurable_of_countable (f e₀))
    change ∫ ω, f e₀ (ω e₀) ∂μ = 1
    rw [h1]
    simp only [ν, ↓reduceIte]
    rw [integral_twoPoint ha_top hb_top 0 1 (measurable_of_countable (f e₀)), ha_real, hb_real]
    simp only [f, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
  have hopt_eq : opt K₂.cycleMatroid μ X = 1 := by
    rw [opt_eq_integral]
    have heq : (fun ω ↦ optVal K₂.cycleMatroid (fun e ↦ X e ω)) = X e₀ := funext hoptVal
    rw [heq, hEXe₀]
  have hacc_lit : μ.real {ω | (ThresholdRule.ge 1).accepts (X e₀ ω)} = 1 / 100 := by
    have hset : {ω : Sym2 (Fin 2) → Fin 2 | (ThresholdRule.ge 1).accepts (X e₀ ω)} =
        {ω | ω e₀ ∈ ({(1 : Fin 2)} : Set (Fin 2))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ThresholdRule.accepts_ge, X, f,
        ↓reduceIte]
      have h01 : ω e₀ = 0 ∨ ω e₀ = 1 := by omega
      rcases h01 with h | h <;> simp [h] <;> norm_num
    rw [hset, measureReal_pi_eval e₀ (measurableSet_singleton _)]
    simp only [ν, ↓reduceIte, Measure.real, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hb_real]
  refine ⟨G, Sym2 (Fin 2) → Fin 2, inferInstance, μ, inferInstance, X, e₀,
    hX_meas, hX_nonneg, hX_int, hX_indep, he₀_mem, hopt_eq, hEXe₀, hacc_lit, ?_⟩
  intro order he₀_ord
  let τ_lit : Sym2 (Fin 2) → ThresholdRule := fun e ↦ if e = e₀ then .ge 1 else .never
  let τ_q : Sym2 (Fin 2) → ThresholdRule := fun e ↦ if e = e₀ then .ge (99 / 100) else .never
  have halgVal_lit : ∀ ω, algVal K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) =
      if ω e₀ = 1 then (199 / 100 : ℝ) else 0 := by
    intro ω
    rw [algVal_eq_sum]
    have hsub : greedyThresholdSelect K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) ⊆ {e₀} := by
      intro e he
      have hacc := greedyThresholdSelect_accepts K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) he
      by_contra hne
      have hne' : e ≠ e₀ := fun h ↦ hne (Finset.mem_singleton.mpr h)
      simp [τ_lit, hne'] at hacc
    have h01 : ω e₀ = 0 ∨ ω e₀ = 1 := by omega
    rcases h01 with hω | hω
    · have hnot : e₀ ∉ greedyThresholdSelect K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) := by
        intro hmem
        have hacc := greedyThresholdSelect_accepts K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) hmem
        simp only [τ_lit, ↓reduceIte, ThresholdRule.accepts_ge, X, f, hω] at hacc
        norm_num at hacc
      have hemp : greedyThresholdSelect K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        have heq := Finset.mem_singleton.mp (hsub he)
        exact hnot (heq ▸ he)
      simp [hemp, hω]
    · have hmem : e₀ ∈ greedyThresholdSelect K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) := by
        refine mem_greedyThresholdSelect_of_indep_insert K₂.cycleMatroid τ_lit he₀_ord ?_ ?_
        · simp only [τ_lit, ↓reduceIte, ThresholdRule.accepts_ge, X, f, hω]
          norm_num
        · exact he₀_indep.subset (Set.insert_subset (Set.mem_singleton e₀)
            (by simpa using Finset.coe_subset.mpr hsub))
      have heq : greedyThresholdSelect K₂.cycleMatroid τ_lit order (fun e ↦ X e ω) = {e₀} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      simp [heq, X, f, hω]
  have halg_lit : alg K₂.cycleMatroid μ X τ_lit order = 199 / 10000 := by
    rw [alg_eq_integral]
    have hfun : (fun ω ↦ algVal K₂.cycleMatroid τ_lit order (fun e ↦ X e ω)) =
        fun ω ↦ (fun y : Fin 2 ↦ if y = 1 then (199 / 100 : ℝ) else 0) (ω e₀) :=
      funext halgVal_lit
    rw [hfun]
    have h1 := integral_pi_eval (ν := ν) e₀
      (f := fun y : Fin 2 ↦ if y = 1 then (199 / 100 : ℝ) else 0) (measurable_of_countable _)
    change ∫ ω, (fun y : Fin 2 ↦ if y = 1 then (199 / 100 : ℝ) else 0) (ω e₀) ∂(Measure.pi ν) = _
    rw [h1]
    simp only [ν, ↓reduceIte]
    rw [integral_twoPoint ha_top hb_top 0 1 (measurable_of_countable _), ha_real, hb_real]
    norm_num
  have halgVal_q : ∀ ω, algVal K₂.cycleMatroid τ_q order (fun e ↦ X e ω) = X e₀ ω := by
    intro ω
    rw [algVal_eq_sum]
    have hsub : greedyThresholdSelect K₂.cycleMatroid τ_q order (fun e ↦ X e ω) ⊆ {e₀} := by
      intro e he
      have hacc := greedyThresholdSelect_accepts K₂.cycleMatroid τ_q order (fun e ↦ X e ω) he
      by_contra hne
      have hne' : e ≠ e₀ := fun h ↦ hne (Finset.mem_singleton.mpr h)
      simp [τ_q, hne'] at hacc
    have hmem : e₀ ∈ greedyThresholdSelect K₂.cycleMatroid τ_q order (fun e ↦ X e ω) := by
      refine mem_greedyThresholdSelect_of_indep_insert K₂.cycleMatroid τ_q he₀_ord ?_ ?_
      · simp only [τ_q, ↓reduceIte, ThresholdRule.accepts_ge, X, f]
        have h01 : ω e₀ = 0 ∨ ω e₀ = 1 := by omega
        rcases h01 with hω | hω <;> simp [hω]; norm_num
      · exact he₀_indep.subset (Set.insert_subset (Set.mem_singleton e₀)
          (by simpa using Finset.coe_subset.mpr hsub))
    have heq : greedyThresholdSelect K₂.cycleMatroid τ_q order (fun e ↦ X e ω) = {e₀} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    simp [heq]
  have halg_q : alg K₂.cycleMatroid μ X τ_q order = opt K₂.cycleMatroid μ X := by
    rw [alg_eq_integral, hopt_eq]
    have hfun : (fun ω ↦ algVal K₂.cycleMatroid τ_q order (fun e ↦ X e ω)) = X e₀ :=
      funext halgVal_q
    rw [hfun, hEXe₀]
  refine ⟨halg_lit, ?_, halg_q⟩
  rw [halg_lit, hopt_eq]
  norm_num

end FormalizationNote1

section FormalizationNote2

/-- The 1-vertex, 1-self-loop multigraph. -/
private def singleLoopGraph : Graph Unit Unit where
  vertexSet := Set.univ
  IsLink _ _ _ := True
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ _ ↦ trivial⟩
  eq_or_eq_of_isLink_of_isLink _ x _ v _ _ _ := Or.inl (Subsingleton.elim x v)
  edge_mem_iff_exists_isLink _ := ⟨fun _ ↦ ⟨(), (), trivial⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Formalization Note 2 (`main.tex:815-824`): on the 1-vertex, 1-self-loop multigraph with
`p ≡ 0 ∈ (1/4) • 𝒫_G`, every orientation `o` has `inMass = 0 ≤ 1/2` at every vertex, yet the
self-loop `()` is a matroid loop and satisfies `blockingProb = 1 > 1/2`. Thus Corollary 1
strictly requires the non-loop condition `o.tail i ≠ o.head i`. -/
theorem selfLoop_blockingProb_eq_one :
    ∃ (G : Graph Unit Unit) (p : Unit → ℝ) (he : () ∈ G.edgeSet),
      p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid ∧
      ∃ o : G.Orientation,
        (∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2) ∧
        blockingProb G.cycleMatroid p (Finset.univ \ outEdges G o (o.head ⟨(), he⟩)) () = 1 ∧
        (1 / 2 : ℝ) <
          blockingProb G.cycleMatroid p (Finset.univ \ outEdges G o (o.head ⟨(), he⟩)) () := by
  let G := singleLoopGraph
  let p : Unit → ℝ := fun _ ↦ 0
  have he : () ∈ G.edgeSet := trivial
  have hp_poly : p ∈ matroidPolytope G.cycleMatroid := by
    rw [mem_matroidPolytope_iff]
    exact ⟨fun _ ↦ le_rfl, fun S ↦ by simp [p]⟩
  have hp_smul : p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid :=
    ⟨p, hp_poly, by ext x; simp [p]⟩
  obtain ⟨o, ho⟩ := exists_orientation_inMass_le_half G hp_smul
  have hisLoop : G.cycleMatroid.IsLoop () := by
    rw [G.cycleMatroid_isLoop_iff_exists_isLoopAt]
    exact ⟨(), trivial⟩
  have hcl : () ∈ G.cycleMatroid.closure ∅ := hisLoop.mem_closure ∅
  have hblk : blockingProb G.cycleMatroid p (Finset.univ \ outEdges G o (o.head ⟨(), he⟩)) () =
      1 := by
    rw [blockingProb_eq_sum]
    have herase : (Finset.univ \ outEdges G o (o.head ⟨(), he⟩)).erase () = ∅ := by
      ext u
      rcases u with ⟨⟩
      simp
    rw [herase, Finset.powerset_empty, Finset.sum_singleton]
    simp [hcl, bernoulliSubsetWeight_eq_prod]
  refine ⟨G, p, he, hp_smul, o, ho, hblk, by linarith⟩

end FormalizationNote2

section NonVacuityWitnesses

/-- Any two edges of the complete graph `K₃` form an independent set in `K₃.cycleMatroid`. -/
private lemma k3_pair_indep {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).cycleMatroid.Indep
      ({s(a, b), s(b, c)} : Set (Sym2 (Fin 3))) := by
  let K₃ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hl1 : K₃.IsLink s(a, b) a b := by
    simpa [K₃, Graph.ofSimpleGraph] using hab
  have hl2 : K₃.IsLink s(b, c) b c := by
    simpa [K₃, Graph.ofSimpleGraph] using hbc
  have h1_notcl : s(a, b) ∉ K₃.cycleMatroid.closure ∅ :=
    notMem_cycleMatroid_closure_of_no_inc K₃ hl1 hab (by simp) (by simp)
  have h1_indep : K₃.cycleMatroid.Indep ({s(a, b)} : Set (Sym2 (Fin 3))) := by
    have hE : s(a, b) ∈ K₃.cycleMatroid.E := by rw [K₃.cycleMatroid_ground]; exact hl1.edge_mem
    rw [show ({s(a, b)} : Set (Sym2 (Fin 3))) = insert s(a, b) ∅ by ext; simp]
    exact (K₃.cycleMatroid.empty_indep.insert_indep_iff_of_notMem
      (by simp : s(a, b) ∉ (∅ : Set _))).mpr ⟨hE, h1_notcl⟩
  have hne : s(b, c) ≠ s(a, b) := by
    intro h
    have hc_mem : c ∈ s(a, b) := h ▸ Sym2.mem_mk_right b c
    rcases Sym2.mem_iff.mp hc_mem with rfl | rfl
    · exact hac rfl
    · exact hbc rfl
  have hno_inc : ∀ e ∈ ({s(a, b)} : Set (Sym2 (Fin 3))), ¬ K₃.Inc e c := by
    intro e he hinc
    rw [Set.mem_singleton_iff] at he
    subst he
    obtain ⟨w, hcw⟩ := hinc
    rcases Graph.IsLink.left_eq_or_eq hcw hl1 with rfl | rfl
    · exact hac rfl
    · exact hbc rfl
  have h2_notcl : s(b, c) ∉ K₃.cycleMatroid.closure ({s(a, b)} : Set (Sym2 (Fin 3))) :=
    notMem_cycleMatroid_closure_of_no_inc K₃ hl2 hbc (by simpa using hne) hno_inc
  have h2_E : s(b, c) ∈ K₃.cycleMatroid.E := by rw [K₃.cycleMatroid_ground]; exact hl2.edge_mem
  have hins : K₃.cycleMatroid.Indep ({s(b, c), s(a, b)} : Set (Sym2 (Fin 3))) :=
    (h1_indep.insert_indep_iff_of_notMem (by simpa using hne)).mpr ⟨h2_E, h2_notcl⟩
  rw [Set.pair_comm]
  exact hins

/-- Unconditional non-degenerate intended-domain witness for Theorem 1
(`simpleGraph_prophet_inequality` and `graphic_matroid_prophet_inequality`) on the triangle graph
`K₃ = (⊤ : SimpleGraph (Fin 3))` with non-constant independent fair-coin edge weights in `{1, 2}`:
satisfies all hypotheses, has `2 ≤ OPT`, and yields a deterministic non-adaptive threshold vector
`τ` with `0 < ALG` and `OPT ≤ 32 · ALG` for every arrival order. -/
theorem nonvacuity_graphic_matroid_k3 :
    ∃ (G : SimpleGraph (Fin 3)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Sym2 (Fin 3) → Ω → ℝ),
      (∀ e, Measurable (X e)) ∧
      (∀ e ω, 0 ≤ X e ω) ∧
      (∀ e, Integrable (X e) μ) ∧
      iIndepFun X μ ∧
      2 ≤ opt (Graph.ofSimpleGraph G).cycleMatroid μ X ∧
      ∃ τ : Sym2 (Fin 3) → ThresholdRule,
        ∀ {order : List (Sym2 (Fin 3))}, order.Nodup → (∀ e, e ∈ order) →
          0 < alg (Graph.ofSimpleGraph G).cycleMatroid μ X τ order ∧
          opt (Graph.ofSimpleGraph G).cycleMatroid μ X ≤
            32 * alg (Graph.ofSimpleGraph G).cycleMatroid μ X τ order := by
  let G : SimpleGraph (Fin 3) := ⊤
  let K₃ : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph G
  let half : ENNReal := 1 / 2
  have hhalf : half + half = 1 := by
    simp only [half, ← ENNReal.add_div]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let coin : Measure Bool := half • Measure.dirac false + half • Measure.dirac true
  have : IsProbabilityMeasure coin := isProbabilityMeasure_twoPoint hhalf false true
  let μ : Measure (Sym2 (Fin 3) → Bool) := Measure.pi (fun _ ↦ coin)
  let f : Sym2 (Fin 3) → Bool → ℝ := fun e b ↦
    if ¬ e.IsDiag then (if b then (2 : ℝ) else 1) else 0
  let X : Sym2 (Fin 3) → (Sym2 (Fin 3) → Bool) → ℝ := fun e ω ↦ f e (ω e)
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦
    (measurable_of_countable (f e)).comp (measurable_pi_apply e)
  have hX_nonneg : ∀ e ω, 0 ≤ X e ω := fun e ω ↦ by
    simp only [X, f]
    split_ifs <;> norm_num
  have hX_int : ∀ e, Integrable (X e) μ := fun e ↦ Integrable.of_finite
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi fun e ↦ (measurable_of_countable (f e)).aemeasurable
  let T₁ : Finset (Sym2 (Fin 3)) := {s((0 : Fin 3), 1), s((1 : Fin 3), 2)}
  have hT₁_indep : K₃.cycleMatroid.Indep (T₁ : Set (Sym2 (Fin 3))) := by
    rw [show (T₁ : Set (Sym2 (Fin 3))) = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} by
      simp [T₁]]
    exact k3_pair_indep (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 2)
  have hopt_ge : 2 ≤ opt K₃.cycleMatroid μ X := by
    rw [opt_eq_integral]
    have hpw : ∀ ω, (2 : ℝ) ≤ optVal K₃.cycleMatroid (fun e ↦ X e ω) := by
      intro ω
      have hd1 : ¬ s((0 : Fin 3), 1).IsDiag := by decide
      have hd2 : ¬ s((1 : Fin 3), 2).IsDiag := by decide
      have h1 : (1 : ℝ) ≤ X s((0 : Fin 3), 1) ω := by
        simp only [X, f, hd1, not_false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
      have h2 : (1 : ℝ) ≤ X s((1 : Fin 3), 2) ω := by
        simp only [X, f, hd2, not_false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
      have hne : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
      have hsum : (2 : ℝ) ≤ ∑ e ∈ T₁, X e ω := by
        simp only [T₁, Finset.sum_pair hne]
        linarith
      exact hsum.trans (sum_le_optVal hT₁_indep)
    calc (2 : ℝ) = ∫ _ω, (2 : ℝ) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, optVal K₃.cycleMatroid (fun e ↦ X e ω) ∂μ :=
          integral_mono (integrable_const _)
            (integrable_optVal K₃.cycleMatroid hX_meas hX_nonneg hX_int) hpw
  obtain ⟨τ, hτ⟩ := simpleGraph_prophet_inequality G hX_meas hX_nonneg hX_int hX_indep
  refine ⟨G, Sym2 (Fin 3) → Bool, inferInstance, μ, inferInstance, X,
    hX_meas, hX_nonneg, hX_int, hX_indep, hopt_ge, τ, fun hnodup hmem ↦ ?_⟩
  have h32 := hτ hnodup hmem
  exact ⟨by linarith, h32⟩

/-- Unconditional non-degenerate intended-domain witness for Lemma 2, Corollary 1, Claim 1, and
`exists_cut_ge_one_eighth` on `K₃` with strictly positive scaled fractional probabilities
`p_e = 1/6` on all three cycle edges (`∑_{e ∈ E(K₃)} p_e t_e = 1/2 > 0`). -/
theorem nonvacuity_orientation_and_cut_k3 :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (p t : Sym2 (Fin 3) → ℝ),
      p ∈ (1 / 4 : ℝ) • matroidPolytope G.cycleMatroid ∧
      (∀ e, 0 ≤ t e) ∧
      ∑ e ∈ graphEdgeFinset G, p e * t e = 1 / 2 ∧
      ∃ o : G.Orientation,
        (∀ v : G.vertexSet, inMass G o p v ≤ 1 / 2) ∧
        (∀ i : G.edgeSet, o.tail i ≠ o.head i ∧
          blockingProb G.cycleMatroid p (Finset.univ \ outEdges G o (o.head i)) i.1 ≤ 1 / 2) ∧
        ∃ A : Finset (Fin 3),
          (1 / 16 : ℝ) ≤
            ∑ e ∈ cutEdges G o A,
              p e * t e * (1 - blockingProb G.cycleMatroid p (cutEdges G o A) e) := by
  let K₃ : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  let e01 : Sym2 (Fin 3) := s((0 : Fin 3), 1)
  let e02 : Sym2 (Fin 3) := s((0 : Fin 3), 2)
  let e12 : Sym2 (Fin 3) := s((1 : Fin 3), 2)
  let T₁ : Set (Sym2 (Fin 3)) := {e01, e12}
  let T₂ : Set (Sym2 (Fin 3)) := {e01, e02}
  let T₃ : Set (Sym2 (Fin 3)) := {e02, e12}
  have hT₁ : K₃.cycleMatroid.Indep T₁ :=
    k3_pair_indep (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 2)
  have hT₂ : K₃.cycleMatroid.Indep T₂ := by
    have h := k3_pair_indep (by decide : (1 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)
    have heq : ({s((1 : Fin 3), 0), s((0 : Fin 3), 2)} : Set (Sym2 (Fin 3))) = T₂ := by
      simp [T₂, e01, e02, Sym2.eq_swap]
    rw [heq] at h
    exact h
  have hT₃ : K₃.cycleMatroid.Indep T₃ := by
    have h := k3_pair_indep (by decide : (0 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1)
    have heq : ({s((0 : Fin 3), 2), s((2 : Fin 3), 1)} : Set (Sym2 (Fin 3))) = T₃ := by
      simp [T₃, e02, e12, Sym2.eq_swap]
    rw [heq] at h
    exact h
  have hm₁ : Set.indicator T₁ (1 : Sym2 (Fin 3) → ℝ) ∈ matroidPolytope K₃.cycleMatroid :=
    indicator_mem_matroidPolytope hT₁
  have hm₂ : Set.indicator T₂ (1 : Sym2 (Fin 3) → ℝ) ∈ matroidPolytope K₃.cycleMatroid :=
    indicator_mem_matroidPolytope hT₂
  have hm₃ : Set.indicator T₃ (1 : Sym2 (Fin 3) → ℝ) ∈ matroidPolytope K₃.cycleMatroid :=
    indicator_mem_matroidPolytope hT₃
  have h23 : ((1 / 2 : ℝ) • Set.indicator T₂ (1 : Sym2 (Fin 3) → ℝ) +
      (1 / 2 : ℝ) • Set.indicator T₃ (1 : Sym2 (Fin 3) → ℝ)) ∈ matroidPolytope K₃.cycleMatroid :=
    convex_matroidPolytope K₃.cycleMatroid hm₂ hm₃ (by norm_num) (by norm_num) (by norm_num)
  let p₀ : Sym2 (Fin 3) → ℝ :=
    (1 / 3 : ℝ) • Set.indicator T₁ (1 : Sym2 (Fin 3) → ℝ) +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Set.indicator T₂ (1 : Sym2 (Fin 3) → ℝ) +
        (1 / 2 : ℝ) • Set.indicator T₃ (1 : Sym2 (Fin 3) → ℝ))
  have hp₀_mem : p₀ ∈ matroidPolytope K₃.cycleMatroid :=
    convex_matroidPolytope K₃.cycleMatroid hm₁ h23 (by norm_num) (by norm_num) (by norm_num)
  let p : Sym2 (Fin 3) → ℝ := (1 / 4 : ℝ) • p₀
  have hp_smul : p ∈ (1 / 4 : ℝ) • matroidPolytope K₃.cycleMatroid := ⟨p₀, hp₀_mem, rfl⟩
  let t : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  have hp_val : ∀ e : Sym2 (Fin 3),
      p e = if e ∈ ({e01, e02, e12} : Finset _) then 1 / 6 else 0 := by
    intro e
    rcases e with ⟨u, v⟩
    fin_cases u <;> fin_cases v <;>
      simp [p, p₀, T₁, T₂, T₃, e01, e02, e12, Set.indicator, Sym2.eq_swap] <;> norm_num
  have hgraphEdges : graphEdgeFinset K₃ = {e01, e02, e12} := by
    ext e
    rw [mem_graphEdgeFinset_iff]
    rcases e with ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp [K₃, e01, e02, e12, Graph.ofSimpleGraph, Sym2.eq_swap]
  have hsum : ∑ e ∈ graphEdgeFinset K₃, p e * t e = 1 / 2 := by
    rw [hgraphEdges]
    have h1 : e01 ≠ e02 := by decide
    have h2 : e01 ≠ e12 := by decide
    have h3 : e02 ≠ e12 := by decide
    simp only [t, mul_one, hp_val]
    rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
      Finset.sum_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    norm_num
  obtain ⟨o, ho⟩ := exists_orientation_inMass_le_half K₃ hp_smul
  have ⟨hp0, hp_le, _⟩ := mem_smul_matroidPolytope_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hp_smul
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ (hp_le e).trans (by norm_num)
  have hcor : ∀ i : K₃.edgeSet, o.tail i ≠ o.head i ∧
      blockingProb K₃.cycleMatroid p (Finset.univ \ outEdges K₃ o (o.head i)) i.1 ≤ 1 / 2 := by
    intro i
    have hne : o.tail i ≠ o.head i := by
      intro heq
      have hlink : K₃.IsLink i.1 (o.tail i).1 (o.head i).1 := o.isLink i
      rw [heq] at hlink
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (o.head i).1 (o.head i).1 :=
        (Graph.ofSimpleGraph_adj_iff (o.head i).1 (o.head i).1).mp (Graph.IsLink.adj hlink)
      exact hadj rfl
    exact ⟨hne, blockingProb_sdiff_outEdges_le_half K₃ hp0 hp1 o ho i hne Finset.univ⟩
  obtain ⟨A, hA⟩ := exists_cut_ge_one_eighth K₃ hp_smul (fun _ ↦ zero_le_one) o ho
  rw [hsum] at hA
  refine ⟨K₃, p, t, hp_smul, fun _ ↦ zero_le_one, hsum, o, ho, hcor, A, by linarith⟩

/-- Unconditional non-degenerate intended-domain witness for Section 3's `k`-uniform prophet
inequality (`kUniform_half_opt_prophet_inequality`) on `Matroid.unifOn Set.univ 2` over `Fin 3`
with non-constant independent weights in `{1, 2}`: has `2 ≤ OPT`, `0 < ALG`, and `OPT ≤ 2 · ALG`. -/
theorem nonvacuity_kUniform_two_three :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 3 → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, 0 ≤ X i ω) ∧
      (∀ i, Integrable (X i) μ) ∧
      iIndepFun X μ ∧
      2 ≤ opt (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X ∧
      ∀ {order : List (Fin 3)}, order.Nodup → (∀ i : Fin 3, i ∈ order) →
        let T := opt (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X / (2 * ((2 : ℕ) : ℝ))
        0 < alg (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X (fun _ ↦ .ge T) order ∧
        opt (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X ≤
          2 * alg (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X (fun _ ↦ .ge T) order := by
  let half : ENNReal := 1 / 2
  have hhalf : half + half = 1 := by
    simp only [half, ← ENNReal.add_div]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let coin : Measure Bool := half • Measure.dirac false + half • Measure.dirac true
  have : IsProbabilityMeasure coin := isProbabilityMeasure_twoPoint hhalf false true
  let μ : Measure (Fin 3 → Bool) := Measure.pi (fun _ ↦ coin)
  let f : Fin 3 → Bool → ℝ := fun _ b ↦ if b then (2 : ℝ) else 1
  let X : Fin 3 → (Fin 3 → Bool) → ℝ := fun i ω ↦ f i (ω i)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_of_countable (f i)).comp (measurable_pi_apply i)
  have hX_nonneg : ∀ i ω, 0 ≤ X i ω := fun i ω ↦ by
    simp only [X, f]
    split_ifs <;> norm_num
  have hX_int : ∀ i, Integrable (X i) μ := fun i ↦ Integrable.of_finite
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi fun i ↦ (measurable_of_countable (f i)).aemeasurable
  let I₂ : Finset (Fin 3) := {0, 1}
  have hI₂_indep : (Matroid.unifOn (Set.univ : Set (Fin 3)) 2).Indep (I₂ : Set (Fin 3)) := by
    rw [Matroid.unifOn_indep_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hopt_ge : 2 ≤ opt (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) μ X := by
    rw [opt_eq_integral]
    have hpw : ∀ ω,
        (2 : ℝ) ≤ optVal (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) (fun i ↦ X i ω) := by
      intro ω
      have h0 : (1 : ℝ) ≤ X 0 ω := by simp only [X, f]; split_ifs <;> norm_num
      have h1 : (1 : ℝ) ≤ X 1 ω := by simp only [X, f]; split_ifs <;> norm_num
      have hsum : (2 : ℝ) ≤ ∑ i ∈ I₂, X i ω := by
        simp only [I₂, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        linarith
      exact hsum.trans (sum_le_optVal hI₂_indep)
    calc (2 : ℝ) = ∫ _ω, (2 : ℝ) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, optVal (Matroid.unifOn (Set.univ : Set (Fin 3)) 2) (fun i ↦ X i ω) ∂μ :=
          integral_mono (integrable_const _)
            (integrable_optVal _ hX_meas hX_nonneg hX_int) hpw
  refine ⟨Fin 3 → Bool, inferInstance, μ, inferInstance, X,
    hX_meas, hX_nonneg, hX_int, hX_indep, hopt_ge, fun {order} hnodup hmem ↦ ?_⟩
  have h2 := kUniform_half_opt_prophet_inequality (k := 2) (by decide) hX_meas hX_nonneg hX_int
    hX_indep hnodup hmem
  exact ⟨by linarith, h2⟩

end NonVacuityWitnesses

end Papers.arxiv_2011_09406
