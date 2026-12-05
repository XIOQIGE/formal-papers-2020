module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.Balancing
import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shrinkage to a Single Literal and Conditioned Fixing (`arXiv:2012.02210v3`, Sections 4.1–4.2)

This module proves Subsections 4.1 and 4.2 of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Lemma 4.1 (`lemma_shrinkage_to_single_literal`)**:
  $\Pr[L(f|_{\boldsymbol{\pi}}) = 1] \le q \cdot \sqrt{L(f)}$.
* **Definition 4.9 (`IsProjectionFilter`)** and **Proposition 4.10
  (`prop_conditioning_on_a_filter`)**: conditioning a $(q_0, q_1)$-fixing projection on a filter
  preserves $(q_0, q_1)$-fixing.
* **Proposition 4.8 (`prop_conditioned_on_I_isFixing`)**: conditioning on $\mathcal{I}(I^+, I^-, j)$
  preserves $(q_0, q_1)$-fixing after substituting $y_j \gets \sigma$.
* **Lemma 4.4 (`lemma_shrinkage_with_conditioning`, `lemma_shrinkage_with_conditioning_mul`)**:
  $\Pr[L(f_2|_{\boldsymbol{\pi}_{y_j \gets \sigma}}) = 1 \mid f_1|_{\boldsymbol{\pi}} = y_j^\tau]
  \le q \cdot \sqrt{L(f_2)}$.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication
open Finset
open scoped BigOperators ENNReal

/-! ## Conditional probability helper on finite-support `PMF`s -/

/-- Conditional probability $\Pr_{\mu}[A \mid B]$, equal to `0` when $\Pr_{\mu}[B] = 0$. -/
@[expose] noncomputable def condProbPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A B : Set Ω) : ℝ :=
  @ite ℝ (probPMF μ B = 0) (Classical.propDecidable _) 0 (probPMF μ (A ∩ B) / probPMF μ B)

theorem condProbPMF_of_eq_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A B : Set Ω)
    (h : probPMF μ B = 0) : condProbPMF μ A B = 0 := by
  simp [condProbPMF, h]

theorem condProbPMF_of_ne_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A B : Set Ω)
    (h : probPMF μ B ≠ 0) : condProbPMF μ A B = probPMF μ (A ∩ B) / probPMF μ B := by
  simp [condProbPMF, h]

theorem condProbPMF_eq_ite {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A B : Set Ω)
    [Decidable (probPMF μ B = 0)] :
    condProbPMF μ A B = if probPMF μ B = 0 then 0 else probPMF μ (A ∩ B) / probPMF μ B := by
  by_cases h : probPMF μ B = 0 <;> simp [condProbPMF, h]

theorem condProbPMF_le_of_mul_le {Ω : Type*} [Fintype Ω] {μ : PMF Ω} {A B : Set Ω} {c : ℝ}
    (hc : 0 ≤ c) (h : probPMF μ (A ∩ B) ≤ c * probPMF μ B) :
    condProbPMF μ A B ≤ c := by
  unfold condProbPMF
  split_ifs with h0
  · exact hc
  · have hpos : 0 < probPMF μ B := lt_of_le_of_ne (probPMF_nonneg μ B) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mpr h

/-! ## Subsection 4.1: Proof of Lemma 4.1 (`lemma:shrinkage-to-single-literal`) -/

/-- **Lemma 4.1** (`lemma:shrinkage-to-single-literal`, `v019a007.tex:1101-1107`, `1304-1415`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ and every $q$-fixing random projection
$\boldsymbol{\pi}$, $\Pr[L(f|_{\boldsymbol{\pi}}) = 1] \le q \cdot \sqrt{L(f)}$. -/
theorem lemma_shrinkage_to_single_literal {n m : ℕ} (f : BoolFun n) {q : ℝ}
    {μ : PMF (Projection n m)} (hμ : IsFixingProjection q μ) :
    probPMF μ {π | formulaComplexity (projFun f π) = 1} ≤
      q * Real.sqrt (formulaComplexity f) := by
  classical
  have hq0 : 0 ≤ q := hμ.nonneg
  by_cases hf : IsConstant f
  · have hemp : {π : Projection n m | formulaComplexity (projFun f π) = 1} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      obtain ⟨b, hb⟩ := hf
      have hconst : IsConstant (projFun f π) := ⟨b, fun y => hb _⟩
      rw [formulaComplexity_eq_zero_iff.mpr hconst]
      decide
    rw [hemp, probPMF_empty]
    positivity
  · have : NeZero n := neZero_of_not_isConstant hf
    obtain ⟨q₀, q₁, hpair, rfl⟩ := hμ
    obtain ⟨hq₀_nn, hq₁_nn, hfix⟩ := hpair
    obtain ⟨p, hp_solves, hp_leaves⟩ := (thm_KW_connection hf).2.1
    let A : Set (Projection n m) := {π | ∀ y, projFun f π y = true}
    let B : Set (Projection n m) := {π | ∀ y, projFun f π y = false}
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun π hA hB => by
      have := (hA (fun _ => false)).symm.trans (hB (fun _ => false))
      exact Bool.noConfusion this
    let A_leaf : Fin p.leafCount → Set (Projection n m) :=
      fun ℓ => {π ∈ A | π.substAllZero ∈ p.leafAlice ℓ}
    let B_leaf : Fin p.leafCount → Set (Projection n m) :=
      fun ℓ => {π ∈ B | π.substAllZero ∈ p.leafBob ℓ}
    let E_sign (τ : Bool) : Set (Projection n m) :=
      {π | ∃ j : Fin m, projFun f π = fun y => litEval (y j) τ}
    have hE_union : {π : Projection n m | formulaComplexity (projFun f π) = 1} ⊆
        E_sign false ∪ E_sign true := by
      intro π hπ
      obtain ⟨j, τ, hj⟩ := formulaComplexity_eq_one_iff.mp hπ
      cases τ
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr ⟨j, hj⟩
    have hbound_sign : ∀ τ : Bool,
        probPMF μ (E_sign τ) ≤
          Real.sqrt (q₀ * q₁) *
            ∑ ℓ : Fin p.leafCount, Real.sqrt (probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)) := by
      intro τ
      let jOf : ∀ π ∈ E_sign τ, Fin m := fun π hπ => Classical.choose hπ
      have hjOf_spec : ∀ (π : Projection n m) (hπ : π ∈ E_sign τ),
          projFun f π = fun y => litEval (y (jOf π hπ)) τ :=
        fun π hπ => Classical.choose_spec hπ
      let π1 (π : Projection n m) (hπ : π ∈ E_sign τ) : Projection n m :=
        π.substVar (jOf π hπ) (!τ)
      let π0 (π : Projection n m) (hπ : π ∈ E_sign τ) : Projection n m :=
        π.substVar (jOf π hπ) τ
      have hπ1_A : ∀ π (hπ : π ∈ E_sign τ), π1 π hπ ∈ A := by
        intro π hπ y
        change projFun f (π.substVar (jOf π hπ) (!τ)) y = true
        rw [projFun_substVar, hjOf_spec π hπ]
        cases τ <;> simp
      have hπ0_B : ∀ π (hπ : π ∈ E_sign τ), π0 π hπ ∈ B := by
        intro π hπ y
        change projFun f (π.substVar (jOf π hπ) τ) y = false
        rw [projFun_substVar, hjOf_spec π hπ]
        cases τ <;> simp
      let leafOf (π : Projection n m) : Option (Fin p.leafCount) :=
        if hπ : π ∈ E_sign τ then
          some (p.leaf (π1 π hπ).substAllZero (π0 π hπ).substAllZero)
        else none
      have hpart : probPMF μ (E_sign τ) =
          ∑ ℓ : Fin p.leafCount, probPMF μ {π | leafOf π = some ℓ} := by
        rw [probPMF_eq_sum]
        simp_rw [probPMF_eq_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases hπ : π ∈ E_sign τ
        · let ℓ₀ := p.leaf (π1 π hπ).substAllZero (π0 π hπ).substAllZero
          rw [ite_eq_left hπ, Finset.sum_eq_single ℓ₀]
          · simp [leafOf, hπ, ℓ₀]
          · intro ℓ _ hne
            simp [leafOf, hπ, ℓ₀, Ne.symm hne]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        · simp [leafOf, hπ]
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      let xi : Fin n := p.leafOutput ℓ
      have hleaf_props : ∀ π, leafOf π = some ℓ →
          ∃ hπ : π ∈ E_sign τ,
            (π xi).var? = some (jOf π hπ) ∧ π1 π hπ ∈ A_leaf ℓ ∧ π0 π hπ ∈ B_leaf ℓ := by
        intro π hleaf
        by_cases hπ : π ∈ E_sign τ
        · simp only [leafOf, hπ, ↓reduceDIte, Option.some.injEq] at hleaf
          have hmem := Protocol.leaf_eq_iff.mp hleaf
          have hA1 : f (π1 π hπ).substAllZero = true := hπ1_A π hπ (fun _ => false)
          have hB0 : f (π0 π hπ).substAllZero = false := hπ0_B π hπ (fun _ => false)
          have hdiff : DiffersAt (π1 π hπ).substAllZero (π0 π hπ).substAllZero xi := by
            have hdiff' := hp_solves _ hA1 _ hB0
            rwa [Protocol.run_eq_leafOutput hmem.1 hmem.2] at hdiff'
          have hvar : (π xi).var? = some (jOf π hπ) := by
            by_contra hne
            apply hdiff
            simp only [Projection.substAllZero_eq, Projection.eval_apply, Projection.substVar_apply,
              π1, π0]
            rcases hπxi : π xi with b | ⟨u, neg⟩
            · rfl
            · have huj : u ≠ jOf π hπ := fun h => hne (by simp [hπxi, h])
              simp [ProjVal.substVar_lit_of_ne huj]
          exact ⟨hπ, hvar, ⟨hπ1_A π hπ, hmem.1⟩, ⟨hπ0_B π hπ, hmem.2⟩⟩
        · simp [leafOf, hπ] at hleaf
      have hle_A : probPMF μ {π | leafOf π = some ℓ} ≤
          (if !τ then q₁ else q₀) * probPMF μ (A_leaf ℓ) := by
        have hsub : {π | leafOf π = some ℓ} ⊆
            ⋃ πA ∈ Finset.univ.filter (· ∈ A_leaf ℓ),
              {π | ∃ j : Fin m, (π xi).var? = some j ∧ π.substVar j (!τ) = πA} := by
          intro π hπ_leaf
          obtain ⟨hπ, hvar, hAℓ, -⟩ := hleaf_props π hπ_leaf
          exact Set.mem_iUnion₂.mpr ⟨π1 π hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAℓ⟩,
            jOf π hπ, hvar, rfl⟩
        calc probPMF μ {π | leafOf π = some ℓ}
            ≤ ∑ πA ∈ Finset.univ.filter (· ∈ A_leaf ℓ),
                probPMF μ {π | ∃ j : Fin m, (π xi).var? = some j ∧ π.substVar j (!τ) = πA} :=
              (probPMF_mono μ hsub).trans (probPMF_biUnion_le μ _ _)
          _ ≤ ∑ πA ∈ Finset.univ.filter (· ∈ A_leaf ℓ),
                (if !τ then q₁ else q₀) * (μ πA).toReal :=
              Finset.sum_le_sum fun πA _ => hfix πA (!τ) xi
          _ = (if !τ then q₁ else q₀) * probPMF μ (A_leaf ℓ) := by
              rw [← Finset.mul_sum, probPMF_eq_sum]
              congr 1
              rw [Finset.sum_filter]
      have hle_B : probPMF μ {π | leafOf π = some ℓ} ≤
          (if τ then q₁ else q₀) * probPMF μ (B_leaf ℓ) := by
        have hsub : {π | leafOf π = some ℓ} ⊆
            ⋃ πB ∈ Finset.univ.filter (· ∈ B_leaf ℓ),
              {π | ∃ j : Fin m, (π xi).var? = some j ∧ π.substVar j τ = πB} := by
          intro π hπ_leaf
          obtain ⟨hπ, hvar, -, hBℓ⟩ := hleaf_props π hπ_leaf
          exact Set.mem_iUnion₂.mpr ⟨π0 π hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBℓ⟩,
            jOf π hπ, hvar, rfl⟩
        calc probPMF μ {π | leafOf π = some ℓ}
            ≤ ∑ πB ∈ Finset.univ.filter (· ∈ B_leaf ℓ),
                probPMF μ {π | ∃ j : Fin m, (π xi).var? = some j ∧ π.substVar j τ = πB} :=
              (probPMF_mono μ hsub).trans (probPMF_biUnion_le μ _ _)
          _ ≤ ∑ πB ∈ Finset.univ.filter (· ∈ B_leaf ℓ),
                (if τ then q₁ else q₀) * (μ πB).toReal :=
              Finset.sum_le_sum fun πB _ => hfix πB τ xi
          _ = (if τ then q₁ else q₀) * probPMF μ (B_leaf ℓ) := by
              rw [← Finset.mul_sum, probPMF_eq_sum]
              congr 1
              rw [Finset.sum_filter]
      have hp_nn : 0 ≤ probPMF μ {π | leafOf π = some ℓ} := probPMF_nonneg _ _
      have hq_prod : (if !τ then q₁ else q₀) * (if τ then q₁ else q₀) = q₀ * q₁ := by
        cases τ <;> simp [mul_comm]
      have hsq : (probPMF μ {π | leafOf π = some ℓ}) ^ 2 ≤
          (q₀ * q₁) * (probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)) := by
        have h1_nn : 0 ≤ (if !τ then q₁ else q₀) * probPMF μ (A_leaf ℓ) :=
          hp_nn.trans hle_A
        calc (probPMF μ {π | leafOf π = some ℓ}) ^ 2
            = probPMF μ {π | leafOf π = some ℓ} * probPMF μ {π | leafOf π = some ℓ} := sq _
          _ ≤ ((if !τ then q₁ else q₀) * probPMF μ (A_leaf ℓ)) *
                ((if τ then q₁ else q₀) * probPMF μ (B_leaf ℓ)) :=
              mul_le_mul hle_A hle_B hp_nn h1_nn
          _ = ((if !τ then q₁ else q₀) * (if τ then q₁ else q₀)) *
                (probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)) := by ring
          _ = (q₀ * q₁) * (probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)) := by rw [hq_prod]
      rw [← Real.sqrt_mul (mul_nonneg hq₀_nn hq₁_nn), ← Real.sqrt_sq hp_nn]
      exact Real.sqrt_le_sqrt hsq
    have hcs := fact_special_cauchy_schwarz (Finset.univ : Finset (Fin p.leafCount))
      (x := fun ℓ => probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ))
      (fun ℓ _ => mul_nonneg (probPMF_nonneg _ _) (probPMF_nonneg _ _))
    simp only [Finset.card_univ, Fintype.card_fin, hp_leaves] at hcs
    have hrect_sum : ∑ ℓ : Fin p.leafCount, probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ) =
        probPMF μ A * probPMF μ B := by
      simp only [probPMF_eq_sum]
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun πA _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun πB _ => ?_
      let ℓ₀ := p.leaf πA.substAllZero πB.substAllZero
      rw [Finset.sum_eq_single ℓ₀]
      · have hmem := Protocol.leaf_eq_iff.mp (rfl : p.leaf πA.substAllZero πB.substAllZero = ℓ₀)
        have hAiff : πA ∈ A_leaf ℓ₀ ↔ πA ∈ A := ⟨fun h => h.1, fun h => ⟨h, hmem.1⟩⟩
        have hBiff : πB ∈ B_leaf ℓ₀ ↔ πB ∈ B := ⟨fun h => h.1, fun h => ⟨h, hmem.2⟩⟩
        simp [hAiff, hBiff]
      · intro ℓ _ hne
        have hnot : ¬ (πA.substAllZero ∈ p.leafAlice ℓ ∧ πB.substAllZero ∈ p.leafBob ℓ) := by
          intro hboth
          exact hne (Protocol.leaf_eq_iff.mpr hboth).symm
        by_cases h1 : πA ∈ A_leaf ℓ
        · have h2 : πB ∉ B_leaf ℓ := fun hb => hnot ⟨h1.2, hb.2⟩
          simp [h1, h2]
        · simp [h1]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hprod_quarter : probPMF μ A * probPMF μ B ≤ 1 / 4 := by
      have hsum_le1 : probPMF μ A + probPMF μ B ≤ 1 := by
        calc probPMF μ A + probPMF μ B
            = probPMF μ (A ∪ B) := by
              rw [probPMF_eq_sum, probPMF_eq_sum, probPMF_eq_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun π _ => ?_
              by_cases hA : π ∈ A
              · have hB : π ∉ B := Set.disjoint_left.mp hAB_disj hA
                simp [hA, hB]
              · simp [hA]
          _ ≤ 1 := probPMF_le_one μ (A ∪ B)
      nlinarith [sq_nonneg (probPMF μ A - probPMF μ B), probPMF_nonneg μ A, probPMF_nonneg μ B]
    have hsqrt_half : Real.sqrt (∑ ℓ : Fin p.leafCount,
        probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)) ≤ 1 / 2 := by
      have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrect_sum, ← hsqrt_quarter]
      exact Real.sqrt_le_sqrt hprod_quarter
    calc probPMF μ {π | formulaComplexity (projFun f π) = 1}
        ≤ probPMF μ (E_sign false ∪ E_sign true) := probPMF_mono μ hE_union
      _ ≤ probPMF μ (E_sign false) + probPMF μ (E_sign true) := probPMF_union_le μ _ _
      _ ≤ 2 * (Real.sqrt (q₀ * q₁) *
            ∑ ℓ : Fin p.leafCount, Real.sqrt (probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ))) := by
          linarith [hbound_sign false, hbound_sign true]
      _ ≤ 2 * (Real.sqrt (q₀ * q₁) *
            (Real.sqrt (formulaComplexity f) *
              Real.sqrt (∑ ℓ : Fin p.leafCount, probPMF μ (A_leaf ℓ) * probPMF μ (B_leaf ℓ)))) := by
          gcongr
      _ ≤ 2 * (Real.sqrt (q₀ * q₁) * (Real.sqrt (formulaComplexity f) * (1 / 2))) := by
          gcongr
      _ = Real.sqrt (q₀ * q₁) * Real.sqrt (formulaComplexity f) := by ring

/-! ## Subsection 4.2: Filters, Conditioning on $\mathcal{I}$, and Lemma 4.4 -/

/-- Conditional `PMF` over a `Fintype` given an event $E$ with `probPMF μ E > 0`. -/
noncomputable def condOnEventPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω)
    (hE : 0 < probPMF μ E) : PMF Ω := by
  classical
  refine PMF.ofFintype
    (fun ω => if ω ∈ E then ENNReal.ofReal ((μ ω).toReal / probPMF μ E) else 0) ?_
  have hsum_real : ∑ ω : Ω, (if ω ∈ E then (μ ω).toReal / probPMF μ E else 0) = 1 := by
    have : ∑ ω : Ω, (if ω ∈ E then (μ ω).toReal / probPMF μ E else 0) =
        (∑ ω : Ω, if ω ∈ E then (μ ω).toReal else 0) / probPMF μ E := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [this, ← probPMF_eq_sum, div_self hE.ne']
  have hnn : ∀ ω ∈ (Finset.univ : Finset Ω),
      0 ≤ (if ω ∈ E then (μ ω).toReal / probPMF μ E else (0 : ℝ)) := fun ω _ => by
    split_ifs <;> positivity
  have heq : ∑ ω : Ω, (if ω ∈ E then ENNReal.ofReal ((μ ω).toReal / probPMF μ E) else 0) =
      ENNReal.ofReal (∑ ω : Ω, if ω ∈ E then (μ ω).toReal / probPMF μ E else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  rw [heq, hsum_real, ENNReal.ofReal_one]

theorem condOnEventPMF_toReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω)
    (hE : 0 < probPMF μ E) (ω : Ω) [Decidable (ω ∈ E)] :
    (condOnEventPMF μ E hE ω).toReal = if ω ∈ E then (μ ω).toReal / probPMF μ E else 0 := by
  simp only [condOnEventPMF, PMF.ofFintype_apply]
  by_cases h : ω ∈ E
  · simp only [h, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by positivity)
  · simp [h]

theorem probPMF_condOnEventPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω)
    (hE : 0 < probPMF μ E) (S : Set Ω) :
    probPMF (condOnEventPMF μ E hE) S = probPMF μ (S ∩ E) / probPMF μ E := by
  classical
  simp only [probPMF_eq_sum, condOnEventPMF_toReal, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hS : ω ∈ S <;> by_cases hmE : ω ∈ E <;> simp [hS, hmE]

/-- **Definition 4.9** (`v019a007.tex:1493-1498`): a set of projections $\mathcal{E}$ is a *filter*
when it is closed under variable substitutions $\pi \mapsto \pi_{y_j \gets \tau}$. -/
def IsProjectionFilter {n m : ℕ} (E : Set (Projection n m)) : Prop :=
  ∀ π ∈ E, ∀ (j : Fin m) (τ : Bool), π.substVar j τ ∈ E

/-- **Proposition 4.10** (`prop:conditioning-on-a-filter`, `v019a007.tex:1502-1528`): conditioning
a $(q_0, q_1)$-fixing projection on a filter of positive probability preserves $(q_0,
  q_1)$-fixing. -/
theorem prop_conditioning_on_a_filter {n m : ℕ} {q₀ q₁ : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsPairFixingProjection q₀ q₁ μ) {E : Set (Projection n m)}
    (hfilt : IsProjectionFilter E) (hE : 0 < probPMF μ E) :
    IsPairFixingProjection q₀ q₁ (condOnEventPMF μ E hE) := by
  classical
  refine ⟨hμ.1, hμ.2.1, fun π σ i => ?_⟩
  rw [probPMF_condOnEventPMF, condOnEventPMF_toReal]
  by_cases hπE : π ∈ E
  · simp only [hπE, ↓reduceIte]
    have hsub : ({π' | ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = π} ∩ E) ⊆
        {π' | ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = π} := Set.inter_subset_left
    calc probPMF μ ({π' | ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = π} ∩ E) / probPMF μ E
        ≤ probPMF μ {π' | ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = π} / probPMF μ E :=
          div_le_div_of_nonneg_right (probPMF_mono μ hsub) hE.le
      _ ≤ ((if σ then q₁ else q₀) * (μ π).toReal) / probPMF μ E :=
          div_le_div_of_nonneg_right (hμ.2.2 π σ i) hE.le
      _ = (if σ then q₁ else q₀) * ((μ π).toReal / probPMF μ E) := mul_div_assoc _ _ _
  · simp only [hπE, ↓reduceIte, mul_zero]
    have hemp : ({π' : Projection n m | ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = π} ∩ E) =
        ∅ := by
      ext π'
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨j, -, hsub⟩ hπ'E
      exact hπE (hsub ▸ hfilt π' hπ'E j σ)
    rw [hemp, probPMF_empty, zero_div]

/-- Event $\mathcal{I}(I^+, I^-, j)$ (`v019a007.tex:1441`, `1453-1455`): $\pi^{-1}(y_j) = I^+$ and
$\pi^{-1}(\overline{y}_j) = I^-$. -/
def preimageLitEvent {n m : ℕ} (Ipos Ineg : Finset (Fin n)) (j : Fin m) :
    Set (Projection n m) :=
  {π | (∀ i, π i = .lit j false ↔ i ∈ Ipos) ∧ (∀ i, π i = .lit j true ↔ i ∈ Ineg)}

/-- Restore literal $y_j$ on $I^+$ and $\overline{y}_j$ on $I^-$ (`v019a007.tex:1441-1448`). -/
def restoreLitJ {n m : ℕ} (Ipos Ineg : Finset (Fin n)) (j : Fin m)
    (π' : Projection n m) : Projection n m :=
  fun i =>
    if i ∈ Ipos then .lit j false
    else if i ∈ Ineg then .lit j true
    else π' i

theorem restoreLitJ_substVar_of_mem {n m : ℕ} {Ipos Ineg : Finset (Fin n)} {j : Fin m}
    {π : Projection n m} (hπ : π ∈ preimageLitEvent Ipos Ineg j) (σ : Bool) :
    restoreLitJ Ipos Ineg j (π.substVar j σ) = π := by
  funext i
  simp only [restoreLitJ, Projection.substVar_apply]
  by_cases hip : i ∈ Ipos
  · simp [hip, (hπ.1 i).mpr hip]
  · by_cases hin : i ∈ Ineg
    · simp [hip, hin, (hπ.2 i).mpr hin]
    · simp only [hip, hin, ↓reduceIte]
      rcases hπi : π i with b | ⟨k, neg⟩
      · rfl
      · have hkj : k ≠ j := by
          rintro rfl
          cases neg
          · exact hip ((hπ.1 i).mp hπi)
          · exact hin ((hπ.2 i).mp hπi)
        exact ProjVal.substVar_lit_of_ne hkj neg σ

/-- **Proposition 4.8** (`v019a007.tex:1464-1488`): conditioned on the event
$\mathcal{I}(I^+, I^-, j)$, the substituted projection $\boldsymbol{\pi}_{y_j \gets \sigma}$ is a
$(q_0, q_1)$-fixing projection. -/
theorem prop_conditioned_on_I_isFixing {n m : ℕ} {q₀ q₁ : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsPairFixingProjection q₀ q₁ μ) (Ipos Ineg : Finset (Fin n)) (j : Fin m) (σ : Bool)
    (hI : 0 < probPMF μ (preimageLitEvent Ipos Ineg j)) :
    IsPairFixingProjection q₀ q₁
      ((condOnEventPMF μ (preimageLitEvent Ipos Ineg j) hI).map (fun π => π.substVar j σ)) := by
  classical
  let EI := preimageLitEvent Ipos Ineg j
  let ν := (condOnEventPMF μ EI hI).map (fun π => π.substVar j σ)
  have hν_toReal : ∀ π' : Projection n m,
      (ν π').toReal =
        probPMF μ {π | π ∈ EI ∧ π.substVar j σ = π'} / probPMF μ EI := by
    intro π'
    change ((condOnEventPMF μ EI hI).map (fun π => π.substVar j σ) π').toReal = _
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top],
      probPMF_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hsub : π.substVar j σ = π'
    · rw [ite_eq_left hsub.symm, condOnEventPMF_toReal]
      by_cases hm : π ∈ EI <;> simp [hm, hsub]
    · have hne' : π' ≠ π.substVar j σ := fun h => hsub h.symm
      simp [hne', hsub]
  refine ⟨hμ.1, hμ.2.1, fun π' β i => ?_⟩
  have hlhs : probPMF ν {π'' | ∃ k, (π'' i).var? = some k ∧ π''.substVar k β = π'} =
      probPMF μ {π | π ∈ EI ∧ ∃ k, ((π.substVar j σ) i).var? = some k ∧
        (π.substVar j σ).substVar k β = π'} / probPMF μ EI := by
    rw [probPMF_eq_sum]
    simp_rw [hν_toReal]
    have hdiv_pull : (∑ π'' : Projection n m,
        if π'' ∈ {π'' : Projection n m | ∃ k, (π'' i).var? = some k ∧ π''.substVar k β = π'} then
          probPMF μ {π | π ∈ EI ∧ π.substVar j σ = π''} / probPMF μ EI else 0) =
        (∑ π'' : Projection n m,
          if π'' ∈ {π'' : Projection n m | ∃ k, (π'' i).var? = some k ∧ π''.substVar k β = π'} then
            probPMF μ {π | π ∈ EI ∧ π.substVar j σ = π''} else 0) / probPMF μ EI := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hdiv_pull]
    congr 1
    simp only [probPMF_eq_sum]
    trans ∑ π'' : Projection n m, ∑ π : Projection n m,
        if (∃ k, (π'' i).var? = some k ∧ π''.substVar k β = π') ∧
           (π ∈ EI ∧ π.substVar j σ = π'') then (μ π).toReal else 0
    · refine Finset.sum_congr rfl fun π'' _ => ?_
      by_cases hex : ∃ k, (π'' i).var? = some k ∧ π''.substVar k β = π'
      · simp only [Set.mem_ofPred_eq, hex, ↓reduceIte, true_and]
      · simp [hex]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_eq_single (π.substVar j σ)]
      · by_cases hm : π ∈ EI <;> simp [hm]
      · intro π'' _ hne
        simp [hne.symm]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
  rw [hlhs, hν_toReal]
  by_cases hex₀ : ∃ π₀ ∈ EI, π₀.substVar j σ = π'
  · obtain ⟨π₀, hπ₀EI, rfl⟩ := hex₀
    have hinj_EI : ∀ π ∈ EI, π.substVar j σ = π₀.substVar j σ → π = π₀ := by
      intro π hπ heq
      rw [← restoreLitJ_substVar_of_mem hπ σ, heq, restoreLitJ_substVar_of_mem hπ₀EI σ]
    have hrhs_eq : probPMF μ {π | π ∈ EI ∧ π.substVar j σ = π₀.substVar j σ} =
        (μ π₀).toReal := by
      rw [probPMF_eq_sum, Finset.sum_eq_single π₀]
      · simp [hπ₀EI]
      · intro π _ hne
        have : ¬ (π ∈ EI ∧ π.substVar j σ = π₀.substVar j σ) :=
          fun ⟨h1, h2⟩ => hne (hinj_EI π h1 h2)
        simp [this]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hrhs_eq]
    have hsub : {π : Projection n m | π ∈ EI ∧ ∃ k, ((π.substVar j σ) i).var? = some k ∧
        (π.substVar j σ).substVar k β = π₀.substVar j σ} ⊆
        {π | ∃ k, (π i).var? = some k ∧ π.substVar k β = π₀} := by
      rintro π ⟨hπEI, k, hvar, hsubk⟩
      have hkj : k ≠ j := by
        rintro rfl
        rcases hπi : π i with b | ⟨u, neg⟩
        · simp [Projection.substVar_apply, hπi] at hvar
        · by_cases huj : u = k
          · subst huj
            simp [Projection.substVar_apply, hπi] at hvar
          · simp [Projection.substVar_apply, ProjVal.substVar_lit, hπi, huj] at hvar
      have hvar_orig : (π i).var? = some k := by
        rcases hπi : π i with b | ⟨u, neg⟩
        · simp [Projection.substVar_apply, hπi] at hvar
        · by_cases huj : u = j
          · subst huj
            simp [Projection.substVar_apply, hπi] at hvar
          · simpa [Projection.substVar_apply, ProjVal.substVar_lit, hπi, huj] using hvar
      have hmem_EI' : π.substVar k β ∈ EI := by
        refine ⟨fun u => ?_, fun u => ?_⟩
        · rw [← hπEI.1 u]
          rcases hπu : π u with b | ⟨v, neg⟩
          · simp [Projection.substVar_apply, hπu]
          · by_cases hvk : v = k
            · subst hvk
              simp [Projection.substVar_apply, hπu, hkj]
            · simp [Projection.substVar_apply, ProjVal.substVar_lit, hπu, hvk]
        · rw [← hπEI.2 u]
          rcases hπu : π u with b | ⟨v, neg⟩
          · simp [Projection.substVar_apply, hπu]
          · by_cases hvk : v = k
            · subst hvk
              simp [Projection.substVar_apply, hπu, hkj]
            · simp [Projection.substVar_apply, ProjVal.substVar_lit, hπu, hvk]
      rw [Projection.substVar_comm π hkj.symm σ β] at hsubk
      exact ⟨k, hvar_orig, hinj_EI _ hmem_EI' hsubk⟩
    calc probPMF μ {π | π ∈ EI ∧ ∃ k, ((π.substVar j σ) i).var? = some k ∧
            (π.substVar j σ).substVar k β = π₀.substVar j σ} / probPMF μ EI
        ≤ probPMF μ {π | ∃ k, (π i).var? = some k ∧ π.substVar k β = π₀} / probPMF μ EI :=
          div_le_div_of_nonneg_right (probPMF_mono μ hsub) hI.le
      _ ≤ ((if β then q₁ else q₀) * (μ π₀).toReal) / probPMF μ EI :=
          div_le_div_of_nonneg_right (hμ.2.2 π₀ β i) hI.le
      _ = (if β then q₁ else q₀) * ((μ π₀).toReal / probPMF μ EI) := mul_div_assoc _ _ _
  · push Not at hex₀
    have hrhs0 : probPMF μ {π | π ∈ EI ∧ π.substVar j σ = π'} = 0 := by
      rw [probPMF_eq_sum]
      refine Finset.sum_eq_zero fun π _ => ?_
      have : ¬ (π ∈ EI ∧ π.substVar j σ = π') := fun ⟨h1, h2⟩ => hex₀ π h1 h2
      simp [this]
    have hlhs0 : probPMF μ {π | π ∈ EI ∧ ∃ k, ((π.substVar j σ) i).var? = some k ∧
        (π.substVar j σ).substVar k β = π'} = 0 := by
      rw [probPMF_eq_sum]
      refine Finset.sum_eq_zero fun π _ => ?_
      have : ¬ (π ∈ EI ∧ ∃ k, ((π.substVar j σ) i).var? = some k ∧
          (π.substVar j σ).substVar k β = π') := by
        rintro ⟨hπEI, k, hvar, hsubk⟩
        have hkj : k ≠ j := by
          rintro rfl
          rcases hπi : π i with b | ⟨u, neg⟩
          · simp [Projection.substVar_apply, hπi] at hvar
          · by_cases huj : u = k <;>
              simp [Projection.substVar_apply, ProjVal.substVar_lit, hπi, huj] at hvar
        have hmem_EI' : π.substVar k β ∈ EI := by
          refine ⟨fun u => ?_, fun u => ?_⟩
          · rw [← hπEI.1 u]
            rcases hπu : π u with b | ⟨v, neg⟩
            · simp [Projection.substVar_apply, hπu]
            · by_cases hvk : v = k <;>
                simp [Projection.substVar_apply, ProjVal.substVar_lit, hπu, hvk, hkj]
          · rw [← hπEI.2 u]
            rcases hπu : π u with b | ⟨v, neg⟩
            · simp [Projection.substVar_apply, hπu]
            · by_cases hvk : v = k <;>
                simp [Projection.substVar_apply, ProjVal.substVar_lit, hπu, hvk, hkj]
        rw [Projection.substVar_comm π hkj.symm σ β] at hsubk
        exact hex₀ (π.substVar k β) hmem_EI' hsubk
      simp [this]
    rw [hlhs0, hrhs0, zero_div, mul_zero]

/-- **Lemma 4.4** (`lemma:shrinkage-with-conditioning`, multiplicative form,
`v019a007.tex:1207-1214`, `1418-1547`): for any $q$-fixing projection $\boldsymbol{\pi}$, Boolean
functions $f_1, f_2 : \{0, 1\}^n \to \{0, 1\}$, bits $\sigma, \tau$, and variable $y_j$,
$\Pr[L(f_2|_{\boldsymbol{\pi}_{y_j \gets \sigma}}) = 1 \wedge f_1|_{\boldsymbol{\pi}} =
  y_j^\tau] \le q \sqrt{L(f_2)} \cdot \Pr[f_1|_{\boldsymbol{\pi}} = y_j^\tau]$. -/
theorem lemma_shrinkage_with_conditioning_mul {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsFixingProjection q μ) (f₁ f₂ : BoolFun n) (j : Fin m) (σ τ : Bool) :
    probPMF μ {π | formulaComplexity (projFun f₂ (π.substVar j σ)) = 1 ∧
        projFun f₁ π = fun y => litEval (y j) τ} ≤
      q * Real.sqrt (formulaComplexity f₂) *
        probPMF μ {π | projFun f₁ π = fun y => litEval (y j) τ} := by
  classical
  obtain ⟨q₀, q₁, hpair, rfl⟩ := hμ
  let idxOf (π : Projection n m) : Finset (Fin n) × Finset (Fin n) :=
    (Finset.univ.filter fun i => π i = .lit j false,
     Finset.univ.filter fun i => π i = .lit j true)
  have hmem_idx : ∀ π, π ∈ preimageLitEvent (idxOf π).1 (idxOf π).2 j := by
    intro π
    simp [preimageLitEvent, idxOf]
  have hpart_prob : ∀ S : Set (Projection n m),
      probPMF μ S = ∑ p : Finset (Fin n) × Finset (Fin n),
        probPMF μ (S ∩ preimageLitEvent p.1 p.2 j) := by
    intro S
    simp only [probPMF_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_eq_single (idxOf π)]
    · simp [hmem_idx π]
    · intro p _ hne
      have hnot : π ∉ preimageLitEvent p.1 p.2 j := by
        rintro ⟨h1, h2⟩
        apply hne
        ext i
        · simp [idxOf, h1 i]
        · simp [idxOf, h2 i]
      simp [hnot]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hpart_prob, hpart_prob {π | projFun f₁ π = fun y => litEval (y j) τ}, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨Ipos, Ineg⟩ _ => ?_
  let EI := preimageLitEvent Ipos Ineg j
  let F_ev : Set (Projection n m) := {π | projFun f₁ π = fun y => litEval (y j) τ}
  let G_ev : Set (Projection n m) := {π | formulaComplexity (projFun f₂ (π.substVar j σ)) = 1}
  change probPMF μ ((G_ev ∩ F_ev) ∩ EI) ≤
    Real.sqrt (q₀ * q₁) * Real.sqrt (formulaComplexity f₂) * probPMF μ (F_ev ∩ EI)
  by_cases hFEI : 0 < probPMF μ (F_ev ∩ EI)
  · have hEI_pos : 0 < probPMF μ EI :=
      lt_of_lt_of_le hFEI (probPMF_mono μ Set.inter_subset_right)
    let ν := (condOnEventPMF μ EI hEI_pos).map (fun π => π.substVar j σ)
    have hν_fix : IsPairFixingProjection q₀ q₁ ν :=
      prop_conditioned_on_I_isFixing hpair Ipos Ineg j σ hEI_pos
    let E_filt : Set (Projection n m) :=
      {π' | (∀ u, (π' u).var? ≠ some j) ∧
        projFun f₁ (restoreLitJ Ipos Ineg j π') = fun y => litEval (y j) τ}
    have hE_isFilter : IsProjectionFilter E_filt := by
      rintro π' ⟨hnoj, hf₁⟩ k νbit
      refine ⟨fun u => ?_, ?_⟩
      · rcases hπ'u : π' u with b | ⟨v, neg⟩
        · simp [Projection.substVar_apply, hπ'u]
        · by_cases hvk : v = k
          · subst hvk
            simp [Projection.substVar_apply, hπ'u]
          · simpa [Projection.substVar_apply, ProjVal.substVar_lit, hπ'u, hvk] using hnoj u
      · by_cases hkj : k = j
        · subst hkj
          have hsame : π'.substVar k νbit = π' := by
            funext u
            simp only [Projection.substVar_apply]
            rcases hπ'u : π' u with b | ⟨v, neg⟩
            · rfl
            · have hvj : v ≠ k := fun h => hnoj u (by simp [hπ'u, h])
              exact ProjVal.substVar_lit_of_ne hvj neg νbit
          rwa [hsame]
        · have hrest : restoreLitJ Ipos Ineg j (π'.substVar k νbit) =
              (restoreLitJ Ipos Ineg j π').substVar k νbit := by
            funext u
            simp only [restoreLitJ, Projection.substVar_apply]
            split_ifs with hp hn
            · exact (ProjVal.substVar_lit_of_ne (Ne.symm hkj) false νbit).symm
            · exact (ProjVal.substVar_lit_of_ne (Ne.symm hkj) true νbit).symm
            · rfl
          rw [hrest, projFun_substVar, hf₁]
          funext y
          simp [Function.update_of_ne (Ne.symm hkj)]
    have hmem_Efilt_iff : ∀ π ∈ EI, π.substVar j σ ∈ E_filt ↔ π ∈ F_ev := by
      intro π hπEI
      refine ⟨fun ⟨_, hf₁⟩ => ?_, fun hF => ⟨fun u => ?_, ?_⟩⟩
      · rwa [restoreLitJ_substVar_of_mem hπEI σ] at hf₁
      · rcases hπu : π u with b | ⟨v, neg⟩
        · simp [Projection.substVar_apply, hπu]
        · by_cases hvj : v = j <;>
            simp [Projection.substVar_apply, ProjVal.substVar_lit, hπu, hvj]
      · rwa [restoreLitJ_substVar_of_mem hπEI σ]
    have hprob_ν_eq : ∀ S' : Set (Projection n m),
        probPMF ν S' =
          probPMF μ {π | π ∈ EI ∧ π.substVar j σ ∈ S'} / probPMF μ EI := by
      intro S'
      rw [probPMF_eq_sum]
      have hmap : ∀ π' : Projection n m,
          (ν π').toReal =
            (∑ π : Projection n m,
              if π ∈ EI ∧ π.substVar j σ = π' then (μ π).toReal else 0) / probPMF μ EI := by
        intro π'
        change ((condOnEventPMF μ EI hEI_pos).map (fun π => π.substVar j σ) π').toReal = _
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top],
          Finset.sum_div]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases hs : π.substVar j σ = π'
        · rw [ite_eq_left hs.symm, condOnEventPMF_toReal]
          by_cases hm : π ∈ EI <;> simp [hm, hs]
        · have hne' : π' ≠ π.substVar j σ := fun h => hs h.symm
          simp [hne', hs]
      simp_rw [hmap]
      have hdiv_pull : (∑ π' : Projection n m,
          if π' ∈ S' then
            (∑ π : Projection n m,
              if π ∈ EI ∧ π.substVar j σ = π' then (μ π).toReal else 0) / probPMF μ EI
          else 0) =
          (∑ π' : Projection n m,
            if π' ∈ S' then
              ∑ π : Projection n m,
                if π ∈ EI ∧ π.substVar j σ = π' then (μ π).toReal else 0
            else 0) / probPMF μ EI := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hdiv_pull]
      congr 1
      rw [probPMF_eq_sum]
      trans ∑ π' : Projection n m, ∑ π : Projection n m,
          if π' ∈ S' ∧ (π ∈ EI ∧ π.substVar j σ = π') then (μ π).toReal else 0
      · refine Finset.sum_congr rfl fun π' _ => ?_
        by_cases hS' : π' ∈ S' <;> simp [hS']
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_eq_single (π.substVar j σ)]
        · by_cases hm : π ∈ EI <;> simp [hm]
        · intro π' _ hne
          simp [hne.symm]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
    have hν_Efilt : probPMF ν E_filt = probPMF μ (F_ev ∩ EI) / probPMF μ EI := by
      rw [hprob_ν_eq]
      congr 2
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_comm (a := π ∈ F_ev)]
      exact and_congr_right fun hπEI => hmem_Efilt_iff π hπEI
    have hν_Efilt_pos : 0 < probPMF ν E_filt := by
      rw [hν_Efilt]
      exact div_pos hFEI hEI_pos
    let ν_cond := condOnEventPMF ν E_filt hν_Efilt_pos
    have hν_cond_fix : IsFixingProjection (Real.sqrt (q₀ * q₁)) ν_cond :=
      ⟨q₀, q₁, prop_conditioning_on_a_filter hν_fix hE_isFilter hν_Efilt_pos, rfl⟩
    have hL41 := lemma_shrinkage_to_single_literal f₂ hν_cond_fix
    rw [probPMF_condOnEventPMF] at hL41
    have hmul_ν : probPMF ν ({π' | formulaComplexity (projFun f₂ π') = 1} ∩ E_filt) ≤
        Real.sqrt (q₀ * q₁) * Real.sqrt (formulaComplexity f₂) * probPMF ν E_filt :=
      (div_le_iff₀ hν_Efilt_pos).mp hL41
    rw [hprob_ν_eq, hν_Efilt] at hmul_ν
    have heq_set : {π | π ∈ EI ∧ π.substVar j σ ∈
        {π' | formulaComplexity (projFun f₂ π') = 1} ∩ E_filt} = (G_ev ∩ F_ev) ∩ EI := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hEI, hG, hEf⟩
        exact ⟨⟨hG, (hmem_Efilt_iff π hEI).mp hEf⟩, hEI⟩
      · rintro ⟨⟨hG, hF⟩, hEI⟩
        exact ⟨hEI, hG, (hmem_Efilt_iff π hEI).mpr hF⟩
    rw [heq_set, mul_div_assoc'] at hmul_ν
    exact (div_le_div_iff_of_pos_right hEI_pos).mp hmul_ν
  · have h0 : probPMF μ (F_ev ∩ EI) = 0 :=
      le_antisymm (not_lt.mp hFEI) (probPMF_nonneg _ _)
    have hsub : (G_ev ∩ F_ev) ∩ EI ⊆ F_ev ∩ EI := fun _ ⟨⟨_, hF⟩, hEI⟩ => ⟨hF, hEI⟩
    have h0' : probPMF μ ((G_ev ∩ F_ev) ∩ EI) = 0 :=
      le_antisymm ((probPMF_mono μ hsub).trans h0.le) (probPMF_nonneg _ _)
    rw [h0, h0', mul_zero]

/-- **Lemma 4.4** (`lemma:shrinkage-with-conditioning`, conditional probability form,
`v019a007.tex:1207-1214`):
$\Pr[L(f_2|_{\boldsymbol{\pi}_{y_j \gets \sigma}}) = 1 \mid f_1|_{\boldsymbol{\pi}} =
  y_j^\tau] \le q \cdot \sqrt{L(f_2)}$. -/
theorem lemma_shrinkage_with_conditioning {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsFixingProjection q μ) (f₁ f₂ : BoolFun n) (j : Fin m) (σ τ : Bool) :
    condProbPMF μ
      {π | formulaComplexity (projFun f₂ (π.substVar j σ)) = 1}
      {π | projFun f₁ π = fun y => litEval (y j) τ} ≤
      q * Real.sqrt (formulaComplexity f₂) :=
  condProbPMF_le_of_mul_le (mul_nonneg hμ.nonneg (Real.sqrt_nonneg _))
    (lemma_shrinkage_with_conditioning_mul hμ f₁ f₂ j σ τ)

end Papers.arxiv_2012_02210
