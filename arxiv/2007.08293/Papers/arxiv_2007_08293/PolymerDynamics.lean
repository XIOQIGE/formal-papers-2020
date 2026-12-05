module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.StoppingMixing
public import TauCeti.Probability.MarkovChain.Coupling.Basic
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Polymer Clique Dynamics, Mixing Time, and Condition Comparison

Formalization of Section 3 (`polymer_dynamics.tex`), Remark `remark:spmc` (`algorithmic.tex`),
and Appendix B (`appendix.tex`) of *Polymer Dynamics via Cliques: New Conditions for
Approximations* (`arXiv:2007.08293`), proved under standard Lean axioms.

## Main declarations

- Transitions & convergence (`eq:transitions`, `eq:detailedBalance`, `lemma:convergence`):
  `cliqueDynamicsPMF_self_pos`, `card_symmDiff_le_one_of_cliqueDynamicsPMF_pos`,
  `cliqueDynamicsPMF_insert`, `cliqueDynamicsPMF_erase`, `cliqueDynamicsPMF_detailedBalance`,
  `cliqueDynamics_transitions`, `cliqueDynamicsKernel_isIrreducible`,
  `cliqueDynamicsKernel_isAperiodic`, `cliqueDynamicsKernel_invariant_gibbsMeasure`, `convergence`
- Coupling & mixing (`lemma:mixing`, repaired): `deltaAtom`, `cliquePotential`,
  `cliqueStepCouplingPMF`, `cliqueDynamicsCouplingPMF`, `cliqueDynamicsCouplingKernel`,
  `isCoupling_cliqueDynamicsCouplingKernel`, `PolymerFamily.card_le_cliqueCover_size`,
  `card_symmDiff_le_two_mul`, `mixing_isEpsApproxDist`, `mixing_of_bounds`, `mixing_finite`,
  `mixing`
- Main theorem (`thm:markov_chain`, repaired): `markov_chain_mixing_isEpsApproxDist`,
  `markov_chain_mixing_of_bounds`, `markov_chain_mixing_finite`, `markov_chain_mixing`,
  `markov_chain_mixing_nonvacuous`
- Condition comparison (`prop:comparison`, `remark:spmc`):
  `satisfiesFPC_implies_satisfiesSPMC`, `satisfiesSPMC_implies_satisfiesPMC`,
  `comparison_fpc_pmc`, `spmc_implies_restrictedPartitionFunction_le_two`,
  `spmc_implies_zMax_le_two`, `spmc_implies_pmc_and_zMax_le_two`

## Source correspondence

- `content/polymer_dynamics.tex`: `eq:transitions`,
  `lemma:convergence`, `lemma:mixing`, `thm:markov_chain`, `prop:comparison`.
- `content/algorithmic.tex`: lines 52-60 (`remark:spmc`).
- `content/appendix.tex`: lines 330-513 (Appendix B).

## Formalization Notes

- `lemma:mixing` (`polymer_dynamics.tex:73-87`) and `thm:markov_chain`
  (`polymer_dynamics.tex:91-107`): via `exp_potential`, repaired bounds add `+ 2 * Real.log 2`
  before squaring, replace `Real.log (1 / ε)` by `max 1 (Real.log (1 / ε))`, and use
  `Real.log (1 + 1 / (2 * m)) ≥ 1 / (3 * m)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2007_08293

section TransitionsAndConvergence
variable {C : Type*}

private lemma restrictedFamily_eq_empty_or_singleton {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) (Δ : RestrictedFamily P Λ) :
    Δ = ∅ ∨ ∃ γ : Λ, Δ = (restrictedFamilyCliqueEquiv hΛ).symm (some γ) := by
  rcases h : restrictedFamilyCliqueEquiv hΛ Δ with _ | γ
  · exact Or.inl <| by
      rw [← (restrictedFamilyCliqueEquiv hΛ).symm_apply_apply Δ, h]
      exact restrictedFamilyCliqueEquiv_symm_none hΛ
  · exact Or.inr ⟨γ, by rw [← (restrictedFamilyCliqueEquiv hΛ).symm_apply_apply Δ, h]⟩

private lemma tsum_option_real {α : Type*} (f : Option α → ℝ) (hf : Summable f) :
    ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq,
    (hf.comp_injective (Option.some_injective α)).tsum_sum Summable.of_finite,
    (hasSum_unique (f := fun u : PUnit ↦
      f ((Equiv.optionEquivSumPUnit.{0} α).symm (Sum.inr u)))).tsum_eq, add_comm]; rfl

private lemma tsum_restrictedFamily_clique {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) (g : RestrictedFamily P Λ → ℝ) (hg : Summable g) :
    (∑' Δ : RestrictedFamily P Λ, g Δ) =
      g ∅ + ∑' γ : Λ, g ((restrictedFamilyCliqueEquiv hΛ).symm (some γ)) := by
  rw [← (restrictedFamilyCliqueEquiv hΛ).symm.tsum_eq g,
    tsum_option_real (fun o ↦ g ((restrictedFamilyCliqueEquiv hΛ).symm o))
      (hg.comp_injective (restrictedFamilyCliqueEquiv hΛ).symm.injective),
    restrictedFamilyCliqueEquiv_symm_none]

private lemma restrictedGibbsPMF_empty_eq {P : PolymerModel C} (Λ : Set C) :
    restrictedGibbsPMF P Λ ∅ = ENNReal.ofReal (1 / restrictedPartitionFunction P Λ) := by
  simp [restrictedGibbsPMF_apply, familyWeight_def]

private lemma restrictedGibbsPMF_singleton_eq {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) (γ : Λ) :
    restrictedGibbsPMF P Λ ((restrictedFamilyCliqueEquiv hΛ).symm (some γ)) =
      ENNReal.ofReal (P.weight γ.1 / restrictedPartitionFunction P Λ) := by
  simp [restrictedGibbsPMF_apply, familyWeight_def]

private lemma cliqueStepTarget_singleton_of_eq [DecidableEq C] {P : PolymerModel C}
    {Λ : Set C} (hΛ : IsPolymerClique P Λ) (Γ : PolymerFamily P) (γ : Λ) :
    let Δ := (restrictedFamilyCliqueEquiv hΛ).symm (some γ)
    (IsPolymerFamily P (insert γ.1 Γ.val) → (cliqueStepTarget P Λ Γ Δ).val = insert γ.1 Γ.val) ∧
    (¬ IsPolymerFamily P (insert γ.1 Γ.val) → cliqueStepTarget P Λ Γ Δ = Γ) := by
  intro Δ; have hne : Δ.val ≠ ∅ := by rw [restrictedFamilyCliqueEquiv_symm_some]; simp
  have hun : Γ.val ∪ Δ.val = insert γ.1 Γ.val := by
    rw [restrictedFamilyCliqueEquiv_symm_some]; ext x; simp [Finset.mem_insert]
  exact ⟨fun hc ↦ by rw [cliqueStepTarget_singleton_of_compat P Λ Γ hne (hun.symm ▸ hc), hun],
    fun hc ↦ cliqueStepTarget_singleton_of_incompat P Λ Γ hne (hun.symm ▸ hc)⟩

private lemma cliqueStepPMF_self_pos (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) (Γ : PolymerFamily P) : 0 < cliqueStepPMF P Λ i Γ Γ := by
  classical
  rw [cliqueStepPMF_apply]; by_cases hex : ∃ γ ∈ Γ.val, γ ∈ Λ.clique i
  · obtain ⟨γ, hγΓ, hγi⟩ := hex; have hins := Finset.insert_eq_of_mem hγΓ
    let Δ := (restrictedFamilyCliqueEquiv (Λ.isClique i)).symm (some ⟨γ, hγi⟩)
    have ht : cliqueStepTarget P (Λ.clique i) Γ Δ = Γ := by
      ext1; rw [(cliqueStepTarget_singleton_of_eq _ Γ ⟨γ, hγi⟩).1 (hins.symm ▸ Γ.prop), hins]
    refine lt_of_lt_of_le ?_ (le_tsum _ Δ)
    rw [ite_eq_left ht.symm, restrictedGibbsPMF_singleton_eq, ENNReal.ofReal_pos]
    exact div_pos (P.weight_pos γ) (restrictedPartitionFunction_pos P _)
  · push Not at hex; refine lt_of_lt_of_le ?_ (le_tsum _ (∅ : RestrictedFamily P (Λ.clique i)))
    have ht : cliqueStepTarget P (Λ.clique i) Γ ∅ = Γ := by
      rw [cliqueStepTarget_empty P _ Γ (empty_restrictedFamily_val _ _)]
      ext x; simp only [mem_eraseClique, and_iff_left_iff_imp]; exact hex x
    rw [ite_eq_left ht.symm, restrictedGibbsPMF_empty_eq, ENNReal.ofReal_pos]
    exact div_pos zero_lt_one (restrictedPartitionFunction_pos P _)

/-- Every state of `cliqueDynamicsPMF` has a positive self-loop probability
(`polymer_dynamics.tex:49`). -/
theorem cliqueDynamicsPMF_self_pos (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ : PolymerFamily P) : 0 < cliqueDynamicsPMF P Λ Γ Γ := by
  rw [cliqueDynamicsPMF_apply]; exact ENNReal.div_pos (lt_of_lt_of_le
    (cliqueStepPMF_self_pos P Λ ⟨0, Λ.pos⟩ Γ) (Finset.single_le_sum
      (f := fun i ↦ cliqueStepPMF P Λ i Γ Γ) (fun _ _ ↦ bot_le)
      (Finset.mem_univ (⟨0, Λ.pos⟩ : Fin m)))).ne' (ENNReal.natCast_ne_top m)

/-- Support characterization of `cliqueDynamicsPMF` (`polymer_dynamics.tex:49`):
positive transitions change at most one polymer (`(symmDiff Γ.val Γ'.val).card ≤ 1`). -/
theorem card_symmDiff_le_one_of_cliqueDynamicsPMF_pos (P : PolymerModel C) [DecidableEq C]
    {m : ℕ} (Λ : CliqueCover P m) {Γ Γ' : PolymerFamily P}
    (hpos : 0 < cliqueDynamicsPMF P Λ Γ Γ') :
    (Γ' = Γ ∨ (∃ γ ∉ Γ.val, Γ'.val = insert γ Γ.val) ∨
        (∃ γ ∉ Γ'.val, Γ.val = insert γ Γ'.val)) ∧ (symmDiff Γ.val Γ'.val).card ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, 0 < cliqueStepPMF P Λ i Γ Γ' := by_contra fun h ↦ by
    push Not at h; rw [cliqueDynamicsPMF_apply,
      Finset.sum_eq_zero fun i _ ↦ nonpos_iff_eq_zero.mp (h i), ENNReal.zero_div] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : RestrictedFamily P (Λ.clique i),
      Γ' = cliqueStepTarget P (Λ.clique i) Γ Δ := by_contra fun hne ↦ by
    push Not at hne; rw [cliqueStepPMF_apply] at hi
    have h0 : ∀ Δ, (if Γ' = cliqueStepTarget P (Λ.clique i) Γ Δ then
        restrictedGibbsPMF P (Λ.clique i) Δ else 0) = 0 := fun Δ ↦ ite_eq_right (hne Δ)
    simp_rw [h0, tsum_zero] at hi; exact lt_irrefl _ hi
  have hcases : Γ' = Γ ∨ (∃ γ ∉ Γ.val, Γ'.val = insert γ Γ.val) ∨
      (∃ γ ∉ Γ'.val, Γ.val = insert γ Γ'.val) := by
    rcases restrictedFamily_eq_empty_or_singleton (Λ.isClique i) Δ with rfl | ⟨⟨γ, hγi⟩, rfl⟩
    · rw [cliqueStepTarget_empty P _ _ (empty_restrictedFamily_val _ _)] at hΔ
      by_cases hmem : ∃ γ ∈ Γ.val, γ ∈ Λ.clique i
      · obtain ⟨γ, hγΓ, hγi⟩ := hmem; refine Or.inr (Or.inr ⟨γ, by simp [hΔ, hγi], ?_⟩)
        ext x; simp only [Finset.mem_insert, hΔ, mem_eraseClique]
        refine ⟨fun hx ↦ if hxγ : x = γ then Or.inl hxγ else Or.inr ⟨hx, fun hxi ↦ hxγ <|
          by_contra fun hne ↦ isPolymerFamily_iff.mp Γ.prop x hx γ hγΓ hne
            (isPolymerClique_iff.mp (Λ.isClique i) x hxi γ hγi)⟩, ?_⟩
        rintro (rfl | ⟨hx, _⟩) <;> assumption
      · push Not at hmem; exact Or.inl (by
          rw [hΔ]; ext x; simp only [mem_eraseClique, and_iff_left_iff_imp]; exact hmem x)
    · have h := cliqueStepTarget_singleton_of_eq (Λ.isClique i) Γ ⟨γ, hγi⟩
      by_cases hc : IsPolymerFamily P (insert γ Γ.val)
      · have hval : Γ'.val = insert γ Γ.val := by rw [hΔ, h.1 hc]
        by_cases hγΓ : γ ∈ Γ.val
        · exact Or.inl (by ext x; simp [hval, hγΓ])
        · exact Or.inr (Or.inl ⟨γ, hγΓ, hval⟩)
      · exact Or.inl (by rw [hΔ, h.2 hc])
  have hsd : ∀ {A B : Finset C} {γ : C}, B = insert γ A → (symmDiff A B).card ≤ 1 :=
    fun {A B γ} hB ↦ (Finset.card_le_card (t := {γ}) fun x hx ↦ by
      simp only [Finset.mem_symmDiff, hB, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto).trans_eq (Finset.card_singleton _)
  refine ⟨hcases, ?_⟩; rcases hcases with rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    [simp; exact hsd h; simpa only [symmDiff_comm] using hsd h]

private lemma cliqueDynamicsPMF_of_ite {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m)
    {A B : PolymerFamily P} (γ : C) (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i)
    (Δ₀ : ∀ i, γ ∈ Λ.clique i → RestrictedFamily P (Λ.clique i))
    (hyes : ∀ i (hi : γ ∈ Λ.clique i), B = cliqueStepTarget P (Λ.clique i) A (Δ₀ i hi) ∧
      restrictedGibbsPMF P (Λ.clique i) (Δ₀ i hi) = ENNReal.ofReal (g i))
    (honly : ∀ i Δ, B = cliqueStepTarget P (Λ.clique i) A Δ →
      ∃ hi : γ ∈ Λ.clique i, Δ = Δ₀ i hi) :
    cliqueDynamicsPMF P Λ A B = ENNReal.ofReal ((∑ i : Fin m,
      @ite _ (γ ∈ Λ.clique i) (Classical.propDecidable _) (g i) 0) / (m : ℝ)) := by
  classical
  have hs : ∀ i : Fin m, cliqueStepPMF P Λ i A B =
      ENNReal.ofReal (if γ ∈ Λ.clique i then g i else 0) := fun i ↦ by
    rw [cliqueStepPMF_apply]; by_cases hi : γ ∈ Λ.clique i
    · rw [ite_eq_left hi, tsum_eq_single (Δ₀ i hi) fun Δ' hΔ' ↦
          ite_eq_right fun he ↦ hΔ' (honly i Δ' he).2, ite_eq_left (hyes i hi).1, (hyes i hi).2]
    · have h0 : ∀ Δ, (if B = cliqueStepTarget P (Λ.clique i) A Δ then
          restrictedGibbsPMF P (Λ.clique i) Δ else 0) = 0 :=
        fun Δ ↦ ite_eq_right fun he ↦ hi (honly i Δ he).1
      rw [ite_eq_right hi]; simp_rw [h0, tsum_zero, ENNReal.ofReal_zero]
  rw [cliqueDynamicsPMF_apply]; simp_rw [hs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs <;> [exact hg i; exact le_rfl]),
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Λ.pos)]

/-- Exact single-polymer addition transition formula (`eq:transitions`,
`polymer_dynamics.tex:54-57`). -/
theorem cliqueDynamicsPMF_insert (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) {Γ Γ' : PolymerFamily P} {γ : C} (hγ : γ ∉ Γ.val)
    (hins : Γ'.val = insert γ Γ.val) :
    cliqueDynamicsPMF P Λ Γ Γ' = ENNReal.ofReal (P.weight γ * (zWeight P Λ γ / (m : ℝ))) ∧
      (cliqueDynamicsPMF P Λ Γ Γ').toReal = P.weight γ * (zWeight P Λ γ / (m : ℝ)) ∧
      0 < cliqueDynamicsPMF P Λ Γ Γ' := by
  classical
  have heq : cliqueDynamicsPMF P Λ Γ Γ' =
      ENNReal.ofReal (P.weight γ * (zWeight P Λ γ / (m : ℝ))) := by
    rw [cliqueDynamicsPMF_of_ite Λ γ
      (fun i ↦ P.weight γ / restrictedPartitionFunction P (Λ.clique i))
      (fun i ↦ div_nonneg (P.weight_pos γ).le (restrictedPartitionFunction_pos P _).le)
      (fun i hi ↦ (restrictedFamilyCliqueEquiv (Λ.isClique i)).symm (some ⟨γ, hi⟩))
      (fun i hi ↦ ⟨PolymerFamily.ext <| by rw [(cliqueStepTarget_singleton_of_eq
          (Λ.isClique i) Γ ⟨γ, hi⟩).1 (hins ▸ Γ'.prop), hins],
        restrictedGibbsPMF_singleton_eq (Λ.isClique i) ⟨γ, hi⟩⟩)
      (fun i Δ hΔ ↦ by
        rcases restrictedFamily_eq_empty_or_singleton (Λ.isClique i) Δ with rfl | ⟨⟨x, hxi⟩, rfl⟩
        · have hx : γ ∈ (cliqueStepTarget P (Λ.clique i) Γ ∅).val := by rw [← hΔ, hins]; simp
          rw [cliqueStepTarget_empty P _ _ (empty_restrictedFamily_val _ _),
            mem_eraseClique] at hx
          exact False.elim (hγ hx.1)
        · have h := cliqueStepTarget_singleton_of_eq (Λ.isClique i) Γ ⟨x, hxi⟩
          by_cases hc : IsPolymerFamily P (insert x Γ.val)
          · have hm : γ ∈ insert x Γ.val := by rw [← h.1 hc, ← hΔ, hins]; simp
            obtain rfl := ((Finset.mem_insert.mp hm).resolve_right hγ).symm; exact ⟨hxi, rfl⟩
          · have hx : γ ∈ Γ'.val := by rw [hins]; simp
            rw [hΔ, h.2 hc] at hx; exact False.elim (hγ hx))]
    have hnum : (∑ i : Fin m, @ite _ (γ ∈ Λ.clique i) (Classical.propDecidable _)
        (P.weight γ / restrictedPartitionFunction P (Λ.clique i)) 0) = P.weight γ * ∑ i : Fin m,
        if γ ∈ Λ.clique i then 1 / restrictedPartitionFunction P (Λ.clique i) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : γ ∈ Λ.clique i <;> simp [hi]; ring
    rw [hnum, ← zWeight_eq_sum, mul_div_assoc]
  have hpos := mul_pos (P.weight_pos γ) (div_pos (zWeight_pos P Λ γ) (Nat.cast_pos.mpr Λ.pos))
  exact ⟨heq, by rw [heq, ENNReal.toReal_ofReal hpos.le], by rwa [heq, ENNReal.ofReal_pos]⟩

/-- Exact single-polymer removal transition formula (`eq:transitions`,
`polymer_dynamics.tex:58-61`). -/
theorem cliqueDynamicsPMF_erase (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) {Γ Γ' : PolymerFamily P} {γ : C} (hγ : γ ∉ Γ.val)
    (hins : Γ'.val = insert γ Γ.val) :
    cliqueDynamicsPMF P Λ Γ' Γ = ENNReal.ofReal (zWeight P Λ γ / (m : ℝ)) ∧
      (cliqueDynamicsPMF P Λ Γ' Γ).toReal = zWeight P Λ γ / (m : ℝ) ∧
      0 < cliqueDynamicsPMF P Λ Γ' Γ := by
  classical
  have heq : cliqueDynamicsPMF P Λ Γ' Γ = ENNReal.ofReal (zWeight P Λ γ / (m : ℝ)) := by
    rw [cliqueDynamicsPMF_of_ite Λ γ (fun i ↦ 1 / restrictedPartitionFunction P (Λ.clique i))
      (fun i ↦ div_nonneg zero_le_one (restrictedPartitionFunction_pos P _).le) (fun _ _ ↦ ∅)
      (fun i hγi ↦ ⟨by
        rw [cliqueStepTarget_empty P _ _ (empty_restrictedFamily_val _ _)]
        ext x; simp only [mem_eraseClique, hins, Finset.mem_insert]
        exact ⟨fun hx ↦ ⟨Or.inr hx, fun hxΛ ↦ isPolymerFamily_iff.mp Γ'.prop x
          (by simp [hins, hx]) γ (by simp [hins]) (fun e ↦ hγ (e ▸ hx))
          (isPolymerClique_iff.mp (Λ.isClique i) x hxΛ γ hγi)⟩,
          fun ⟨h1, hxΛ⟩ ↦ h1.resolve_left fun h ↦ hxΛ (h ▸ hγi)⟩,
        restrictedGibbsPMF_empty_eq (Λ.clique i)⟩)
      (fun i Δ hΔ ↦ by
        rcases restrictedFamily_eq_empty_or_singleton (Λ.isClique i) Δ with rfl | ⟨γ', rfl⟩
        · rw [cliqueStepTarget_empty P _ _ (empty_restrictedFamily_val _ _)] at hΔ
          exact ⟨by_contra fun hnot ↦ hγ
            (hΔ.symm ▸ mem_eraseClique.mpr ⟨by simp [hins], hnot⟩), rfl⟩
        · have h := cliqueStepTarget_singleton_of_eq (Λ.isClique i) Γ' γ'
          have hx : γ ∈ Γ'.val := by simp [hins]
          by_cases hc : IsPolymerFamily P (insert γ'.1 Γ'.val)
          · have hx2 : γ ∈ (cliqueStepTarget P (Λ.clique i) Γ'
                ((restrictedFamilyCliqueEquiv (Λ.isClique i)).symm (some γ'))).val := by
              rw [h.1 hc, Finset.mem_insert]; exact Or.inr hx
            rw [← hΔ] at hx2; exact False.elim (hγ hx2)
          · rw [← h.2 hc, ← hΔ] at hx; exact False.elim (hγ hx)), ← zWeight_def]
  have hpos := div_pos (zWeight_pos P Λ γ) (Nat.cast_pos.mpr Λ.pos)
  exact ⟨heq, by rw [heq, ENNReal.toReal_ofReal hpos.le], by rwa [heq, ENNReal.ofReal_pos]⟩

private lemma detailedBalance_of_insert (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) {Γ Γ' : PolymerFamily P} {γ : C} (hγ : γ ∉ Γ.val)
    (hins : Γ'.val = insert γ Γ.val) :
    gibbsPMF P Γ * cliqueDynamicsPMF P Λ Γ Γ' = gibbsPMF P Γ' * cliqueDynamicsPMF P Λ Γ' Γ := by
  have hwt : familyWeight P Γ' = P.weight γ * familyWeight P Γ := by
    rw [familyWeight_def, familyWeight_def, hins, Finset.prod_insert hγ]
  rw [(cliqueDynamicsPMF_insert P Λ hγ hins).1, (cliqueDynamicsPMF_erase P Λ hγ hins).1,
    ENNReal.ofReal_mul (P.weight_pos γ).le, gibbsPMF_apply, gibbsPMF_apply, hwt, mul_div_assoc,
    ENNReal.ofReal_mul (P.weight_pos γ).le]; ring

/-- Detailed balance of `cliqueDynamicsPMF` with respect to `gibbsPMF` (`eq:detailedBalance`,
`appendix.tex:342-357`). -/
theorem cliqueDynamicsPMF_detailedBalance (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ Γ' : PolymerFamily P) :
    gibbsPMF P Γ * cliqueDynamicsPMF P Λ Γ Γ' = gibbsPMF P Γ' * cliqueDynamicsPMF P Λ Γ' Γ := by
  classical
  have hstep : ∀ A B, 0 < cliqueDynamicsPMF P Λ A B →
      gibbsPMF P A * cliqueDynamicsPMF P Λ A B = gibbsPMF P B * cliqueDynamicsPMF P Λ B A :=
    fun A B h ↦ by rcases (card_symmDiff_le_one_of_cliqueDynamicsPMF_pos P Λ h).1 with
        rfl | ⟨γ, hγ, hins⟩ | ⟨γ, hγ, hins⟩ <;>
      [rfl; exact detailedBalance_of_insert P Λ hγ hins;
        exact (detailedBalance_of_insert P Λ hγ hins).symm]
  by_cases h1 : 0 < cliqueDynamicsPMF P Λ Γ Γ'
  · exact hstep Γ Γ' h1
  · by_cases h2 : 0 < cliqueDynamicsPMF P Λ Γ' Γ
    · exact (hstep Γ' Γ h2).symm
    · simp [nonpos_iff_eq_zero.mp (not_lt.mp h1), nonpos_iff_eq_zero.mp (not_lt.mp h2)]

/-- Combined transition properties of polymer clique dynamics (`eq:transitions`,
`eq:detailedBalance`, `polymer_dynamics.tex:49-62`). -/
theorem cliqueDynamics_transitions (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) :
    (∀ Γ : PolymerFamily P, 0 < cliqueDynamicsPMF P Λ Γ Γ) ∧
    (∀ Γ Γ' : PolymerFamily P, 0 < cliqueDynamicsPMF P Λ Γ Γ' →
      (symmDiff Γ.val Γ'.val).card ≤ 1) ∧
    (∀ Γ Γ' : PolymerFamily P, ∀ γ ∉ Γ.val, Γ'.val = insert γ Γ.val →
      (cliqueDynamicsPMF P Λ Γ Γ').toReal = P.weight γ * (zWeight P Λ γ / (m : ℝ)) ∧
        0 < cliqueDynamicsPMF P Λ Γ Γ' ∧
      (cliqueDynamicsPMF P Λ Γ' Γ).toReal = zWeight P Λ γ / (m : ℝ) ∧
        0 < cliqueDynamicsPMF P Λ Γ' Γ) ∧
    (∀ Γ Γ' : PolymerFamily P,
      gibbsPMF P Γ * cliqueDynamicsPMF P Λ Γ Γ' = gibbsPMF P Γ' * cliqueDynamicsPMF P Λ Γ' Γ) :=
  ⟨cliqueDynamicsPMF_self_pos P Λ,
   fun _ _ h ↦ (card_symmDiff_le_one_of_cliqueDynamicsPMF_pos P Λ h).2,
   fun _ _ _ hγ hins ↦ let h1 := cliqueDynamicsPMF_insert P Λ hγ hins
     let h2 := cliqueDynamicsPMF_erase P Λ hγ hins; ⟨h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩,
   cliqueDynamicsPMF_detailedBalance P Λ⟩

private lemma reaches_empty_and_from_empty (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    ∀ n : ℕ, ∀ Γ : PolymerFamily P, Γ.val.card = n →
      (cliqueDynamicsKernel P Λ).Reaches Γ ∅ ∧ (cliqueDynamicsKernel P Λ).Reaches ∅ Γ := by
  classical
  intro n; induction n with
  | zero => intro Γ hc; rw [show Γ = ∅ from by ext x; simp [Finset.card_eq_zero.mp hc]]
            exact ⟨Kernel.Reaches.refl ∅, Kernel.Reaches.refl ∅⟩
  | succ n ih =>
    intro Γ hc; obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < Γ.val.card)
    let Γ₀ : PolymerFamily P := ⟨Γ.val.erase γ, isPolymerFamily_iff.mpr fun a ha b hb hne ↦
      isPolymerFamily_iff.mp Γ.prop a (Finset.mem_of_mem_erase ha) b
        (Finset.mem_of_mem_erase hb) hne⟩
    have hins : Γ.val = insert γ Γ₀.val := (Finset.insert_erase hγ).symm
    obtain ⟨ih1, ih2⟩ := ih Γ₀ (by dsimp [Γ₀]; rw [Finset.card_erase_of_mem hγ, hc]; rfl)
    exact ⟨(Kernel.reaches_of_pos <| by rw [cliqueDynamicsKernel_apply_singleton]; exact
        (cliqueDynamicsPMF_erase P Λ (Finset.notMem_erase γ Γ.val) hins).2.2).trans ih1,
      ih2.trans (Kernel.reaches_of_pos <| by rw [cliqueDynamicsKernel_apply_singleton]; exact
        (cliqueDynamicsPMF_insert P Λ (Finset.notMem_erase γ Γ.val) hins).2.2)⟩

/-- `cliqueDynamicsKernel P Λ` is irreducible with respect to counting measure. -/
theorem cliqueDynamicsKernel_isIrreducible (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    Kernel.IsIrreducible Measure.count (cliqueDynamicsKernel P Λ) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  exact fun Γ Γ' ↦ (reaches_empty_and_from_empty P Λ Γ.val.card Γ rfl).1.trans
    (reaches_empty_and_from_empty P Λ Γ'.val.card Γ' rfl).2

/-- `cliqueDynamicsKernel P Λ` is aperiodic. -/
theorem cliqueDynamicsKernel_isAperiodic (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    (cliqueDynamicsKernel P Λ).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]; exact fun Γ ↦ Kernel.period_eq_one_of_pos_apply <| by
    rw [cliqueDynamicsKernel_apply_singleton]; exact cliqueDynamicsPMF_self_pos P Λ Γ

/-- `gibbsMeasure P` is invariant under `cliqueDynamicsKernel P Λ`. -/
theorem cliqueDynamicsKernel_invariant_gibbsMeasure (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) : (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P) :=
  Kernel.IsReversible.invariant <| by
    rw [cliqueDynamicsKernel_def, gibbsMeasure_def, Kernel.isReversible_ofPMF_toMeasure_iff]
    exact cliqueDynamicsPMF_detailedBalance P Λ

/-- Convergence of the polymer clique dynamics (`lemma:convergence`,
`polymer_dynamics.tex:66-69`, `appendix.tex:334-363`). -/
theorem convergence (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    Kernel.IsIrreducible Measure.count (cliqueDynamicsKernel P Λ) ∧
    (cliqueDynamicsKernel P Λ).IsAperiodic ∧
    (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P) ∧
    (∃! π : Measure (PolymerFamily P),
      IsProbabilityMeasure π ∧ (cliqueDynamicsKernel P Λ).Invariant π) ∧
    (∀ Γ : PolymerFamily P, (cliqueDynamicsKernel P Λ).IsPositiveRecurrent Γ) ∧
    (∀ ν : Measure (PolymerFamily P), IsProbabilityMeasure ν →
      Tendsto (fun n : ℕ ↦
        tvDist (((cliqueDynamicsKernel P Λ) ^ n : Kernel _ _) ∘ₘ ν) (gibbsMeasure P))
        atTop (𝓝 0)) := by
  have h_irr := cliqueDynamicsKernel_isIrreducible P Λ
  have h_aper := cliqueDynamicsKernel_isAperiodic P Λ
  have h_inv := cliqueDynamicsKernel_invariant_gibbsMeasure P Λ
  exact ⟨h_irr, h_aper, h_inv,
    ⟨gibbsMeasure P, ⟨inferInstance, h_inv⟩, fun π ⟨_, hπ⟩ ↦
      Kernel.invariant_eq_of_isProbabilityMeasure hπ h_inv⟩,
    fun Γ ↦ Kernel.Invariant.isPositiveRecurrent h_inv Γ,
    fun ν _ ↦ h_inv.tendsto_tvDist_pow_comp h_aper ν⟩

end TransitionsAndConvergence

section PotentialAndMixing
variable {C : Type*}

/-- Per-polymer potential weight `δ'(γ) = f(γ) / (z_γ (1 + w_γ))` (`appendix.tex:371`). -/
noncomputable def deltaAtom (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (f : C → ℝ)
    (γ : C) : ℝ := f γ / (zWeight P Λ γ * (1 + P.weight γ))

lemma deltaAtom_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (f : C → ℝ) (γ : C) :
    deltaAtom P Λ f γ = f γ / (zWeight P Λ γ * (1 + P.weight γ)) := by rfl

theorem deltaAtom_pos (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) {f : C → ℝ}
    (hf : ∀ γ, 0 < f γ) (γ : C) : 0 < deltaAtom P Λ f γ := by
  rw [deltaAtom_def]
  exact div_pos (hf γ) (mul_pos (zWeight_pos P Λ γ) (by linarith [P.weight_pos γ]))

/-- Symmetric-difference potential `δ(Γ, Γ') = ∑ γ ∈ Γ ⊕ Γ', δ'(γ)` (`appendix.tex:375`). -/
noncomputable def cliquePotential (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (f : C → ℝ) (Γ Γ' : PolymerFamily P) : ℝ := by
  classical
  exact ∑ γ ∈ symmDiff Γ.val Γ'.val, deltaAtom P Λ f γ

lemma cliquePotential_eq_sum (P : PolymerModel C) [DecidableEq C] {m : ℕ} (Λ : CliqueCover P m)
    (f : C → ℝ) (Γ Γ' : PolymerFamily P) :
    cliquePotential P Λ f Γ Γ' = ∑ γ ∈ symmDiff Γ.val Γ'.val, deltaAtom P Λ f γ := by
  classical
  dsimp only [cliquePotential]
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_symmDiff]) fun _ _ ↦ rfl

theorem cliquePotential_nonneg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) {f : C → ℝ}
    (hf : ∀ γ, 0 < f γ) (Γ Γ' : PolymerFamily P) : 0 ≤ cliquePotential P Λ f Γ Γ' := by
  classical
  rw [cliquePotential_eq_sum]; exact Finset.sum_nonneg fun γ _ ↦ (deltaAtom_pos P Λ hf γ).le

@[simp]
theorem cliquePotential_self (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (f : C → ℝ)
    (Γ : PolymerFamily P) : cliquePotential P Λ f Γ Γ = 0 := by
  classical
  rw [cliquePotential_eq_sum]; simp

theorem cliquePotential_eq_zero_iff (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : ∀ γ, 0 < f γ) (Γ Γ' : PolymerFamily P) :
    cliquePotential P Λ f Γ Γ' = 0 ↔ Γ = Γ' := by
  classical
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact cliquePotential_self P Λ f Γ⟩
  rw [cliquePotential_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun γ _ ↦ (deltaAtom_pos P Λ hf γ).le)] at h0
  ext x; by_contra hne
  exact (deltaAtom_pos P Λ hf x).ne' (h0 x (by rw [Finset.mem_symmDiff]; tauto))

/-- Single-clique coupled step PMF sharing the sampled `Δ ∈ ℱ_{Λ_i}` (`appendix.tex:380-385`). -/
noncomputable def cliqueStepCouplingPMF (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) (p : PolymerFamily P × PolymerFamily P) :
    PMF (PolymerFamily P × PolymerFamily P) :=
  (restrictedGibbsPMF P (Λ.clique i)).map fun Δ ↦
    (cliqueStepTarget P (Λ.clique i) p.1 Δ, cliqueStepTarget P (Λ.clique i) p.2 Δ)

lemma cliqueStepCouplingPMF_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (p : PolymerFamily P × PolymerFamily P) :
    cliqueStepCouplingPMF P Λ i p = (restrictedGibbsPMF P (Λ.clique i)).map fun Δ ↦
      (cliqueStepTarget P (Λ.clique i) p.1 Δ, cliqueStepTarget P (Λ.clique i) p.2 Δ) := by rfl

/-- One-step coupled PMF on `PolymerFamily P × PolymerFamily P` sharing `(i, Δ)`. -/
noncomputable def cliqueDynamicsCouplingPMF (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (p : PolymerFamily P × PolymerFamily P) : PMF (PolymerFamily P × PolymerFamily P) :=
  (uniformFinPMF m Λ.pos).bind fun i ↦ cliqueStepCouplingPMF P Λ i p

lemma cliqueDynamicsCouplingPMF_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (p : PolymerFamily P × PolymerFamily P) :
    cliqueDynamicsCouplingPMF P Λ p =
      (uniformFinPMF m Λ.pos).bind fun i ↦ cliqueStepCouplingPMF P Λ i p := by rfl

@[simp]
lemma cliqueDynamicsCouplingPMF_apply (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (p q : PolymerFamily P × PolymerFamily P) :
    cliqueDynamicsCouplingPMF P Λ p q =
      (∑ i : Fin m, cliqueStepCouplingPMF P Λ i p q) / (m : ℝ≥0∞) := by
  rw [cliqueDynamicsCouplingPMF_def, PMF.bind_apply, tsum_fintype]
  simp only [uniformFinPMF_apply]; rw [← Finset.mul_sum, mul_comm, div_eq_mul_inv]

/-- Coupled Markov kernel for `cliqueDynamicsKernel P Λ` (`appendix.tex:380-385`). -/
noncomputable def cliqueDynamicsCouplingKernel (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) :
    Kernel (PolymerFamily P × PolymerFamily P) (PolymerFamily P × PolymerFamily P) :=
  Kernel.ofPMF (cliqueDynamicsCouplingPMF P Λ)

lemma cliqueDynamicsCouplingKernel_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    cliqueDynamicsCouplingKernel P Λ = Kernel.ofPMF (cliqueDynamicsCouplingPMF P Λ) := by rfl

noncomputable instance instIsMarkovKernelCliqueDynamicsCoupling (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) : IsMarkovKernel (cliqueDynamicsCouplingKernel P Λ) := by
  rw [cliqueDynamicsCouplingKernel_def]; infer_instance

@[simp]
lemma cliqueDynamicsCouplingKernel_apply_singleton (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (p q : PolymerFamily P × PolymerFamily P) :
    cliqueDynamicsCouplingKernel P Λ p {q} = cliqueDynamicsCouplingPMF P Λ p q := by
  rw [cliqueDynamicsCouplingKernel_def, Kernel.ofPMF_apply_singleton]

theorem isCoupling_cliqueDynamicsCouplingKernel (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (p : PolymerFamily P × PolymerFamily P) :
    IsCoupling (cliqueDynamicsCouplingKernel P Λ p)
      (cliqueDynamicsKernel P Λ p.1) (cliqueDynamicsKernel P Λ p.2) := by
  have hmap : ∀ (f : PolymerFamily P × PolymerFamily P → PolymerFamily P) (hm : Measurable f)
      (_ : ∀ i Δ, f (cliqueStepTarget P (Λ.clique i) p.1 Δ,
        cliqueStepTarget P (Λ.clique i) p.2 Δ) = cliqueStepTarget P (Λ.clique i) (f p) Δ),
      (cliqueDynamicsCouplingKernel P Λ p).map f = cliqueDynamicsKernel P Λ (f p) := by
    intro f hm h; rw [cliqueDynamicsCouplingKernel_def, Kernel.ofPMF_apply,
      PMF.toMeasure_map _ _ hm, cliqueDynamicsKernel_def, Kernel.ofPMF_apply,
      cliqueDynamicsCouplingPMF_def, cliqueDynamicsPMF_def, PMF.map_bind]
    congr 2; funext i; rw [cliqueStepCouplingPMF_def, PMF.map_comp, cliqueStepPMF_def]
    exact congrArg (fun g ↦ (restrictedGibbsPMF P (Λ.clique i)).map g) (funext (h i))
  exact ⟨hmap Prod.fst measurable_fst fun _ _ ↦ rfl, hmap Prod.snd measurable_snd fun _ _ ↦ rfl⟩

/-- Every polymer family contains at most one polymer per clique, so `Γ.val.card ≤ m`
(`appendix.tex:473`), valid for arbitrary (possibly infinite countable) `C`. -/
theorem PolymerFamily.card_le_cliqueCover_size (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (Γ : PolymerFamily P) : Γ.val.card ≤ m := by
  classical
  let φ : C → Fin m := fun γ ↦ Classical.choose (Λ.cover γ)
  have hinj : Set.InjOn φ (Γ.val : Set C) := fun γ₁ h₁ γ₂ h₂ heq ↦ by_contra fun hne ↦
    isPolymerFamily_iff.mp Γ.prop γ₁ h₁ γ₂ h₂ hne (isPolymerClique_iff.mp (Λ.isClique (φ γ₁))
      γ₁ (Classical.choose_spec (Λ.cover γ₁)) γ₂ (heq ▸ Classical.choose_spec (Λ.cover γ₂)))
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Any two polymer families differ in at most `2 * m` polymers (`appendix.tex:474`). -/
theorem card_symmDiff_le_two_mul (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) (Γ Γ' : PolymerFamily P) : (symmDiff Γ.val Γ'.val).card ≤ 2 * m :=
  ((Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_symmDiff] at hx; rw [Finset.mem_union]; tauto).trans
    (Finset.card_union_le _ _)).trans <| by
      linarith [Γ.card_le_cliqueCover_size P Λ, Γ'.card_le_cliqueCover_size P Λ]

private lemma cliquePotential_range_bounds (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : ∀ γ, 0 < f γ) {dMin dMax : ℝ}
    (hd_bnd : ∀ γ, dMin ≤ deltaAtom P Λ f γ ∧ deltaAtom P Λ f γ ≤ dMax)
    (Γ Γ' : PolymerFamily P) :
    cliquePotential P Λ f Γ Γ' = 0 ∨ (dMin ≤ cliquePotential P Λ f Γ Γ' ∧
      cliquePotential P Λ f Γ Γ' ≤ 2 * (m : ℝ) * dMax) := by
  classical
  by_cases h : Γ = Γ'
  · exact Or.inl (h ▸ cliquePotential_self P Λ f Γ)
  · right
    have hne : (symmDiff Γ.val Γ'.val).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
      h <| PolymerFamily.ext <| Finset.ext fun x ↦ by
        have hx : x ∉ symmDiff Γ.val Γ'.val := by simp [he]
        rw [Finset.mem_symmDiff] at hx; tauto
    obtain ⟨γ₀, hγ₀⟩ := hne; obtain ⟨γ₁⟩ := P.nonempty; rw [cliquePotential_eq_sum]
    refine ⟨(hd_bnd γ₀).1.trans (Finset.single_le_sum (fun γ _ ↦ (deltaAtom_pos P Λ hf γ).le)
      hγ₀), (Finset.sum_le_sum fun γ _ ↦ (hd_bnd γ).2).trans ?_⟩
    simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_symmDiff_le_two_mul P Λ Γ Γ')
      ((deltaAtom_pos P Λ hf γ₁).le.trans (hd_bnd γ₁).2)

private lemma cliqueStepTarget_empty_potential (P : PolymerModel C) [DecidableEq C] {m : ℕ}
    (Λ : CliqueCover P m) (f : C → ℝ) (i : Fin m) [DecidablePred (· ∈ Λ.clique i)]
    (Γ Γ' : PolymerFamily P) :
    cliquePotential P Λ f (cliqueStepTarget P (Λ.clique i) Γ ∅)
        (cliqueStepTarget P (Λ.clique i) Γ' ∅) = cliquePotential P Λ f Γ Γ' -
      ∑ γ ∈ (symmDiff Γ.val Γ'.val).filter (· ∈ Λ.clique i), deltaAtom P Λ f γ := by
  rw [cliqueStepTarget_empty P _ Γ (empty_restrictedFamily_val _ _),
    cliqueStepTarget_empty P _ Γ' (empty_restrictedFamily_val _ _), cliquePotential_eq_sum,
    cliquePotential_eq_sum, show symmDiff (eraseClique P (Λ.clique i) Γ).val
      (eraseClique P (Λ.clique i) Γ').val = (symmDiff Γ.val Γ'.val).filter (· ∉ Λ.clique i) by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_filter, mem_eraseClique]; tauto]
  linarith [Finset.sum_filter_add_sum_filter_not (symmDiff Γ.val Γ'.val) (· ∈ Λ.clique i)
    (deltaAtom P Λ f)]

private lemma cliqueStepTarget_singleton_potential_le (P : PolymerModel C) [DecidableEq C]
    {m : ℕ} (Λ : CliqueCover P m) {f : C → ℝ} (hf : ∀ γ, 0 < f γ) (i : Fin m)
    (Γ Γ' : PolymerFamily P) (γ : Λ.clique i)
    [Decidable (∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a)] :
    let Δ := (restrictedFamilyCliqueEquiv (Λ.isClique i)).symm (some γ)
    cliquePotential P Λ f (cliqueStepTarget P (Λ.clique i) Γ Δ)
        (cliqueStepTarget P (Λ.clique i) Γ' Δ) ≤
      cliquePotential P Λ f Γ Γ' + (if ∃ a ∈ symmDiff Γ.val Γ'.val,
        P.incompat γ.1 a ∧ γ.1 ≠ a then deltaAtom P Λ f γ.1 else 0) -
        (if γ.1 ∈ symmDiff Γ.val Γ'.val then deltaAtom P Λ f γ.1 else 0) := by
  intro Δ; let X₁ := cliqueStepTarget P (Λ.clique i) Γ Δ
  let Y₁ := cliqueStepTarget P (Λ.clique i) Γ' Δ
  have hne : ∀ (A : PolymerFamily P) {x : C}, x ≠ γ.1 →
      (x ∈ (cliqueStepTarget P (Λ.clique i) A Δ).val ↔ x ∈ A.val) := fun A x hx ↦ by
    have h := cliqueStepTarget_singleton_of_eq (Λ.isClique i) A γ
    by_cases hc : IsPolymerFamily P (insert γ.1 A.val)
    · rw [h.1 hc, Finset.mem_insert, or_iff_right hx]
    · rw [h.2 hc]
  have hsd : (symmDiff X₁.val Y₁.val).erase γ.1 = (symmDiff Γ.val Γ'.val).erase γ.1 := by
    ext x; simp only [Finset.mem_erase, Finset.mem_symmDiff]
    by_cases h : x = γ.1 <;> [simp [h]; (dsimp only [X₁, Y₁]; rw [hne Γ h, hne Γ' h])]
  have hsub : ∀ (A B : PolymerFamily P),
      (¬ ∃ a ∈ symmDiff A.val B.val, P.incompat γ.1 a ∧ γ.1 ≠ a) →
      IsPolymerFamily P (insert γ.1 A.val) → IsPolymerFamily P (insert γ.1 B.val) := by
    intro A B hnot hA; rw [isPolymerFamily_iff]; intro a ha b hb hne hin
    have hA' : ∀ y ∈ B.val, γ.1 ≠ y → P.incompat γ.1 y → y ∈ A.val := fun y hy hny h ↦
      by_contra fun hyA ↦ hnot ⟨y, Finset.mem_symmDiff.mpr (Or.inr ⟨hy, hyA⟩), h, hny⟩
    rcases Finset.mem_insert.mp ha with rfl | haB <;>
      rcases Finset.mem_insert.mp hb with rfl | hbB
    · exact hne rfl
    · exact isPolymerFamily_iff.mp hA _ (Finset.mem_insert_self _ _) b
        (Finset.mem_insert_of_mem (hA' b hbB hne hin)) hne hin
    · exact isPolymerFamily_iff.mp hA a (Finset.mem_insert_of_mem (hA' a haB hne.symm
        (P.incompat_symm hin))) _ (Finset.mem_insert_self _ _) hne hin
    · exact isPolymerFamily_iff.mp B.prop a haB b hbB hne hin
  have hnotN : (¬ ∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a) →
      γ.1 ∉ symmDiff X₁.val Y₁.val := fun hN ↦ by
    have h1 := cliqueStepTarget_singleton_of_eq (Λ.isClique i) Γ γ
    have h2 := cliqueStepTarget_singleton_of_eq (Λ.isClique i) Γ' γ
    have hiff : IsPolymerFamily P (insert γ.1 Γ.val) ↔ IsPolymerFamily P (insert γ.1 Γ'.val) :=
      ⟨hsub Γ Γ' hN, hsub Γ' Γ fun ⟨a, ha, h⟩ ↦
        hN ⟨a, Finset.mem_symmDiff.mpr (Finset.mem_symmDiff.mp ha).symm, h⟩⟩
    by_cases hc : IsPolymerFamily P (insert γ.1 Γ.val)
    · rw [Finset.mem_symmDiff]
      have hx : γ.1 ∈ X₁.val := by rw [h1.1 hc]; simp
      have hy : γ.1 ∈ Y₁.val := by rw [h2.1 (hiff.mp hc)]; simp
      tauto
    · have hnot : γ.1 ∉ symmDiff Γ.val Γ'.val := fun hm ↦ by
        rcases Finset.mem_symmDiff.mp hm with ⟨hΓ, _⟩ | ⟨hΓ', _⟩
        · exact hc ((Finset.insert_eq_of_mem hΓ).symm ▸ Γ.prop)
        · exact (hiff.not.mp hc) ((Finset.insert_eq_of_mem hΓ').symm ▸ Γ'.prop)
      rwa [show X₁ = Γ from h1.2 hc, show Y₁ = Γ' from h2.2 (hiff.not.mp hc)]
  have her : ∀ S : Finset C, ∑ x ∈ S, deltaAtom P Λ f x = ∑ x ∈ S.erase γ.1, deltaAtom P Λ f x +
      (if γ.1 ∈ S then deltaAtom P Λ f γ.1 else 0) := fun S ↦ by
    by_cases h : γ.1 ∈ S
    · rw [ite_eq_left h, add_comm, Finset.add_sum_erase S (deltaAtom P Λ f) h]
    · rw [ite_eq_right h, Finset.erase_eq_of_notMem h, add_zero]
  rw [cliquePotential_eq_sum, cliquePotential_eq_sum, her (symmDiff X₁.val Y₁.val),
    her (symmDiff Γ.val Γ'.val), hsd]
  have hd : 0 ≤ deltaAtom P Λ f γ.1 := (deltaAtom_pos P Λ hf γ.1).le
  by_cases hN : ∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a
  · rw [ite_eq_left hN]
    by_cases hc : γ.1 ∈ symmDiff X₁.val Y₁.val <;> by_cases hΔ : γ.1 ∈ symmDiff Γ.val Γ'.val <;>
      simp [hc, hΔ] <;> linarith
  · rw [ite_eq_right hN, ite_eq_right (hnotN hN)]; simp only [add_zero]
    by_cases hΔ : γ.1 ∈ symmDiff Γ.val Γ'.val <;> simp [hΔ]

private lemma cliqueDynamicsCoupling_drift (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) (Γ Γ' : PolymerFamily P) :
    ∫ p, cliquePotential P Λ f p.1 p.2 ∂(cliqueDynamicsCouplingKernel P Λ (Γ, Γ')) ≤
      cliquePotential P Λ f Γ Γ' := by
  classical
  rcases satisfiesPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  let Δset := symmDiff Γ.val Γ'.val
  let NΔ : Set C := {x : C | ∃ a ∈ Δset, P.incompat x a ∧ x ≠ a}
  let g : C → ℝ := fun x ↦ f x * (P.weight x / (1 + P.weight x))
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (hf_pos x).le (div_nonneg (P.weight_pos x).le (by linarith [P.weight_pos x]))
  let g_ind : C → C → ℝ := fun a x ↦ Set.indicator {y : C | P.incompat y a ∧ y ≠ a} g x
  have hg_ind : ∀ a : C, Summable (g_ind a) ∧ ∑' x : C, g_ind a x ≤ f a := fun a ↦
    ⟨summable_subtype_iff_indicator.mp (hf_sum a).1,
      by rw [← tsum_subtype _ g]; exact (hf_sum a).2⟩
  let G_sum : C → ℝ := fun x ↦ ∑ a ∈ Δset, g_ind a x
  have hG_summ : Summable G_sum := summable_sum fun a _ ↦ (hg_ind a).1
  have hNΔ_le : ∀ x : C, NΔ.indicator g x ≤ G_sum x := fun x ↦ by
    by_cases hx : x ∈ NΔ
    · rw [Set.indicator_of_mem hx]; obtain ⟨a, haΔ, ha_inc⟩ := hx
      rw [show g x = g_ind a x by simp [g_ind, ha_inc]]
      exact Finset.single_le_sum (f := fun b ↦ g_ind b x)
        (fun b _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) x) haΔ
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun b _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _
  have hNΔ_summ : Summable (NΔ.indicator g) :=
    hG_summ.of_nonneg_of_le (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _) hNΔ_le
  have hNΔ_tsum : ∑' x : C, NΔ.indicator g x ≤ ∑ a ∈ Δset, f a :=
    (hNΔ_summ.tsum_le_tsum hNΔ_le hG_summ).trans <| by
      rw [Summable.tsum_finsetSum (s := Δset) fun a _ ↦ (hg_ind a).1]
      exact Finset.sum_le_sum fun a _ ↦ (hg_ind a).2
  let stepTarget (i : Fin m) (Δ : RestrictedFamily P (Λ.clique i)) :=
    (cliqueStepTarget P (Λ.clique i) Γ Δ, cliqueStepTarget P (Λ.clique i) Γ' Δ)
  let stepPot (i : Fin m) (Δ : RestrictedFamily P (Λ.clique i)) :=
    cliquePotential P Λ f (stepTarget i Δ).1 (stepTarget i Δ).2
  let p_i (i : Fin m) (Δ : RestrictedFamily P (Λ.clique i)) :=
    (restrictedGibbsPMF P (Λ.clique i) Δ).toReal
  have hp_nonneg : ∀ i Δ, 0 ≤ p_i i Δ := fun _ _ ↦ ENNReal.toReal_nonneg
  have hp_eq : ∀ i Δ, p_i i Δ =
      familyWeight P Δ.toPolymerFamily / restrictedPartitionFunction P (Λ.clique i) :=
    fun i Δ ↦ by dsimp only [p_i]; rw [restrictedGibbsPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (familyWeight_nonneg P _) (restrictedPartitionFunction_pos P _).le)]
  have hp_sing : ∀ (i : Fin m) (γ : Λ.clique i), p_i i ((restrictedFamilyCliqueEquiv
      (Λ.isClique i)).symm (some γ)) =
      P.weight γ.1 / restrictedPartitionFunction P (Λ.clique i) :=
    fun i γ ↦ by dsimp only [p_i]; rw [restrictedGibbsPMF_singleton_eq, ENNReal.toReal_ofReal
      (div_nonneg (P.weight_pos γ.1).le (restrictedPartitionFunction_pos P _).le)]
  have hp_summ : ∀ i, Summable (p_i i) ∧ ∑' Δ, p_i i Δ = 1 := fun i ↦
    ⟨((summable_restrictedFamilyWeight P (Λ.clique i)).div_const _).congr
        (fun Δ ↦ (hp_eq i Δ).symm),
      by simp_rw [hp_eq]; rw [tsum_div_const, ← restrictedPartitionFunction_def,
        div_self (restrictedPartitionFunction_pos P _).ne']⟩
  have hg_eq : ∀ x, g x = zWeight P Λ x * (P.weight x * deltaAtom P Λ f x) := fun x ↦ by
    rw [deltaAtom_def]; have := (zWeight_pos P Λ x).ne'
    have : 1 + P.weight x ≠ 0 := by linarith [P.weight_pos x]
    dsimp only [g]; field_simp
  let inc_fn : Fin m → C → ℝ := fun i x ↦ if x ∈ Λ.clique i ∧ x ∈ NΔ then
    (P.weight x / restrictedPartitionFunction P (Λ.clique i)) * deltaAtom P Λ f x else 0
  have h_inc_le : ∀ i x, inc_fn i x ≤ NΔ.indicator g x := fun i x ↦ by
    dsimp only [inc_fn]; by_cases hx : x ∈ Λ.clique i ∧ x ∈ NΔ
    · rw [ite_eq_left hx, Set.indicator_of_mem hx.2, hg_eq,
        show (P.weight x / restrictedPartitionFunction P (Λ.clique i)) * deltaAtom P Λ f x =
          (1 / restrictedPartitionFunction P (Λ.clique i)) *
            (P.weight x * deltaAtom P Λ f x) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (P.weight_pos x).le
        (deltaAtom_pos P Λ hf_pos x).le)
      rw [zWeight_eq_sum]; have ht : ∀ j : Fin m, 0 ≤ if x ∈ Λ.clique j then
          1 / restrictedPartitionFunction P (Λ.clique j) else 0 := fun j ↦ by
        split_ifs <;> [exact div_nonneg zero_le_one (restrictedPartitionFunction_pos P _).le; rfl]
      simpa [hx.1] using Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_univ i)
    · rw [ite_eq_right hx]; exact Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _
  have hs_inc : ∀ i, Summable (inc_fn i) := fun i ↦ hNΔ_summ.of_nonneg_of_le (fun x ↦ by
    dsimp only [inc_fn]
    split_ifs
    · exact mul_nonneg (div_nonneg (P.weight_pos _).le (restrictedPartitionFunction_pos P _).le)
        (deltaAtom_pos P Λ hf_pos _).le
    · rfl) (h_inc_le i)
  have hi_step : ∀ i : Fin m, Summable (fun Δ ↦ p_i i Δ * stepPot i Δ) ∧
      (∑' Δ, p_i i Δ * stepPot i Δ) ≤ cliquePotential P Λ f Γ Γ' + (∑' x : C, inc_fn i x) -
        (1 / restrictedPartitionFunction P (Λ.clique i)) *
          ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), (1 + P.weight γ) * deltaAtom P Λ f γ := fun i ↦ by
    let Z_i := restrictedPartitionFunction P (Λ.clique i)
    let q := (restrictedFamilyCliqueEquiv (Λ.isClique i)).symm
    let dec_C : C → ℝ := fun x ↦
      if x ∈ Λ.clique i ∧ x ∈ Δset then (1 / Z_i) * (P.weight x * deltaAtom P Λ f x) else 0
    have hZ_pos : 0 < Z_i := restrictedPartitionFunction_pos P (Λ.clique i)
    have hs1 : Summable fun γ : Λ.clique i ↦ p_i i (q (some γ)) * cliquePotential P Λ f Γ Γ' :=
      ((hp_summ i).1.comp_injective q.injective |>.comp_injective
        (Option.some_injective _)).mul_right _
    have hs_inc_cl : Summable fun γ : Λ.clique i ↦ inc_fn i γ.1 :=
      (hs_inc i).comp_injective Subtype.val_injective
    have hs_some : Summable fun γ : Λ.clique i ↦ p_i i (q (some γ)) * stepPot i (q (some γ)) := by
      refine (hs1.add hs_inc_cl).of_nonneg_of_le
        (fun γ ↦ mul_nonneg (hp_nonneg i _) (cliquePotential_nonneg P Λ hf_pos _ _)) fun γ ↦ ?_
      have hN_eq : (if ∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a then
            deltaAtom P Λ f γ.1 else 0) = if γ.1 ∈ NΔ then deltaAtom P Λ f γ.1 else 0 :=
        if_congr (by simp [NΔ, Δset]) rfl rfl
      have : 0 ≤ if γ.1 ∈ symmDiff Γ.val Γ'.val then deltaAtom P Λ f γ.1 else 0 := by
        split_ifs <;> [exact (deltaAtom_pos P Λ hf_pos _).le; rfl]
      have hbd1 : stepPot i (q (some γ)) ≤ cliquePotential P Λ f Γ Γ' +
          (if γ.1 ∈ NΔ then deltaAtom P Λ f γ.1 else 0) := by
        dsimp only [stepPot, stepTarget, q]
        linarith [cliqueStepTarget_singleton_potential_le P Λ hf_pos i Γ Γ' γ, hN_eq]
      refine ((mul_le_mul_of_nonneg_left hbd1 (hp_nonneg i _)).trans_eq
        (mul_add _ _ _)).trans_eq ?_
      congr 1; dsimp only [q, inc_fn]; by_cases hγN : γ.1 ∈ NΔ <;> simp [γ.2, hγN, hp_sing]
    have hs_sum : Summable fun s : Λ.clique i ⊕ PUnit ↦ p_i i (q ((Equiv.optionEquivSumPUnit.{0}
        _).symm s)) * stepPot i (q ((Equiv.optionEquivSumPUnit.{0} _).symm s)) :=
      Summable.sum _ hs_some Summable.of_finite
    have hs_all : Summable fun Δ ↦ p_i i Δ * stepPot i Δ :=
      ((hs_sum.comp_injective (Equiv.optionEquivSumPUnit.{0} _).injective).comp_injective
        (restrictedFamilyCliqueEquiv (Λ.isClique i)).injective).congr fun Δ ↦ by simp [q]
    refine ⟨hs_all, ?_⟩; rw [tsum_restrictedFamily_clique (Λ.isClique i) _ hs_all]
    have hp0 : p_i i ∅ = 1 / Z_i := by
      dsimp only [p_i]; rw [restrictedGibbsPMF_empty_eq,
        ENNReal.toReal_ofReal (div_nonneg zero_le_one hZ_pos.le)]
    have h0_eq : p_i i ∅ * stepPot i ∅ = p_i i ∅ * cliquePotential P Λ f Γ Γ' -
        (1 / Z_i) * ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), deltaAtom P Λ f γ := by
      change p_i i ∅ * cliquePotential P Λ f (cliqueStepTarget P (Λ.clique i) Γ ∅)
          (cliqueStepTarget P (Λ.clique i) Γ' ∅) = _
      rw [cliqueStepTarget_empty_potential P Λ f i Γ Γ', hp0]; ring
    have hs_dec : Summable fun γ : Λ.clique i ↦ dec_C γ.1 :=
      (summable_of_ne_finset_zero (s := Δset) (f := dec_C) fun x hx ↦
        ite_eq_right fun h ↦ hx h.2).comp_injective Subtype.val_injective
    have h_dec_eq : ∑' γ : Λ.clique i, dec_C γ.1 =
        (1 / Z_i) * ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), P.weight γ * deltaAtom P Λ f γ := by
      rw [tsum_subtype (Λ.clique i) dec_C, show (Λ.clique i).indicator dec_C = dec_C from funext
          fun x ↦ by by_cases hx : x ∈ Λ.clique i <;> simp [dec_C, hx],
        tsum_eq_sum (s := Δset) fun x hx ↦ ite_eq_right fun h ↦ hx h.2,
        Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ hγ ↦ by by_cases hγi : γ ∈ Λ.clique i <;> simp [hγi, hγ]
    have h_inc_eq : ∑' γ : Λ.clique i, inc_fn i γ.1 = ∑' x : C, inc_fn i x := by
      rw [tsum_subtype (Λ.clique i) (inc_fn i)]
      exact tsum_congr fun x ↦ by by_cases hx : x ∈ Λ.clique i <;> simp [inc_fn, hx]
    have hsum_eq := (hs1.add hs_inc_cl).tsum_sub hs_dec; rw [hs1.tsum_add hs_inc_cl] at hsum_eq
    have hle_some : ∑' γ : Λ.clique i, p_i i (q (some γ)) * stepPot i (q (some γ)) ≤
        (∑' γ : Λ.clique i, p_i i (q (some γ)) * cliquePotential P Λ f Γ Γ') +
          (∑' γ : Λ.clique i, inc_fn i γ.1) - ∑' γ : Λ.clique i, dec_C γ.1 := by
      refine (hs_some.tsum_le_tsum (fun γ ↦ ?_) ((hs1.add hs_inc_cl).sub hs_dec)).trans_eq hsum_eq
      refine (mul_le_mul_of_nonneg_left
        (cliqueStepTarget_singleton_potential_le P Λ hf_pos i Γ Γ' γ)
        (hp_nonneg i (q (some γ)))).trans_eq ?_
      have hN_iff : γ.1 ∈ NΔ ↔ ∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a := by
        simp [NΔ, Δset]
      dsimp only [inc_fn, dec_C, q]; rw [hp_sing]
      by_cases hγN : ∃ a ∈ symmDiff Γ.val Γ'.val, P.incompat γ.1 a ∧ γ.1 ≠ a <;>
        by_cases hγΔ : γ.1 ∈ symmDiff Γ.val Γ'.val <;> simp [γ.2, Δset, hN_iff, hγN, hγΔ] <;> ring
    have hp_split := tsum_restrictedFamily_clique (Λ.isClique i) (p_i i) (hp_summ i).1
    rw [(hp_summ i).2] at hp_split
    have hpot_sum : p_i i ∅ * cliquePotential P Λ f Γ Γ' +
        ∑' γ : Λ.clique i, p_i i (q (some γ)) * cliquePotential P Λ f Γ Γ' =
        cliquePotential P Λ f Γ Γ' := by rw [tsum_mul_right, ← add_mul, ← hp_split, one_mul]
    have hdec_comb : (1 / Z_i) * ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), deltaAtom P Λ f γ +
        (1 / Z_i) * ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), P.weight γ * deltaAtom P Λ f γ =
        (1 / Z_i) * ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), (1 + P.weight γ) * deltaAtom P Λ f γ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ by ring)
    dsimp only [Z_i, q] at h0_eq h_dec_eq hle_some hpot_sum hdec_comb
    linarith [h0_eq, h_inc_eq, h_dec_eq, hle_some, hpot_sum, hdec_comb]
  have hsum_inc : ∑ i : Fin m, (∑' x : C, inc_fn i x) = ∑' x : C, NΔ.indicator g x := by
    rw [← Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ hs_inc i]
    refine tsum_congr fun x ↦ ?_; by_cases hxN : x ∈ NΔ
    · rw [Set.indicator_of_mem hxN, hg_eq, zWeight_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hxi : x ∈ Λ.clique i <;> simp [inc_fn, hxN, hxi]; ring
    · rw [Set.indicator_of_notMem hxN]; exact Finset.sum_eq_zero fun i _ ↦ by simp [inc_fn, hxN]
  have hsum_dec : ∑ i : Fin m, (1 / restrictedPartitionFunction P (Λ.clique i)) *
      ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), (1 + P.weight γ) * deltaAtom P Λ f γ =
      ∑ γ ∈ Δset, f γ := by
    have hdt : ∀ i : Fin m, (1 / restrictedPartitionFunction P (Λ.clique i)) *
        ∑ γ ∈ Δset.filter (· ∈ Λ.clique i), (1 + P.weight γ) * deltaAtom P Λ f γ =
        ∑ γ ∈ Δset, (if γ ∈ Λ.clique i then
            1 / restrictedPartitionFunction P (Λ.clique i) else 0) *
          ((1 + P.weight γ) * deltaAtom P Λ f γ) := fun i ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ _ ↦ by by_cases hγi : γ ∈ Λ.clique i <;> simp [hγi]
    simp_rw [hdt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.sum_mul, ← zWeight_eq_sum, deltaAtom_def]
    have := (zWeight_pos P Λ γ).ne'; have : 1 + P.weight γ ≠ 0 := by linarith [P.weight_pos γ]
    field_simp
  have havg_le : (∑ i : Fin m, ∑' Δ, p_i i Δ * stepPot i Δ) / (m : ℝ) ≤
      cliquePotential P Λ f Γ Γ' := (div_le_iff₀' (Nat.cast_pos.mpr Λ.pos)).mpr <| by
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hi_step i).2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hsum_inc, hsum_dec] at hsum_le; linarith [hNΔ_tsum]
  let Φ : PolymerFamily P × PolymerFamily P → ℝ := fun q ↦ cliquePotential P Λ f q.1 q.2
  have hΦ_nn : ∀ q, 0 ≤ Φ q := fun q ↦ cliquePotential_nonneg P Λ hf_pos q.1 q.2
  have hq_term : ∀ q, ENNReal.ofReal (Φ q) * cliqueDynamicsCouplingKernel P Λ (Γ, Γ') {q} =
      (∑ i : Fin m, cliqueStepCouplingPMF P Λ i (Γ, Γ') q * ENNReal.ofReal (Φ q)) *
        (m : ℝ≥0∞)⁻¹ := fun q ↦ by
    rw [cliqueDynamicsCouplingKernel_apply_singleton, cliqueDynamicsCouplingPMF_apply,
      mul_comm (ENNReal.ofReal (Φ q)), div_eq_mul_inv,
      mul_right_comm _ (m : ℝ≥0∞)⁻¹ (ENNReal.ofReal (Φ q)), Finset.sum_mul]
  have hi_lint : ∀ i : Fin m,
      ∑' q, cliqueStepCouplingPMF P Λ i (Γ, Γ') q * ENNReal.ofReal (Φ q) =
        ENNReal.ofReal (∑' Δ, p_i i Δ * stepPot i Δ) := fun i ↦ by
    rw [show ∑' q, cliqueStepCouplingPMF P Λ i (Γ, Γ') q * ENNReal.ofReal (Φ q) =
        ∫⁻ q, ENNReal.ofReal (Φ q) ∂(cliqueStepCouplingPMF P Λ i (Γ, Γ')).toMeasure by
        rw [lintegral_countable']; exact tsum_congr fun q ↦ by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), mul_comm],
      cliqueStepCouplingPMF_def, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      lintegral_map (measurable_of_countable _).ennreal_ofReal (measurable_of_countable _),
      lintegral_countable']
    refine (tsum_congr fun Δ ↦ ?_).trans (ENNReal.ofReal_tsum_of_nonneg
      (fun Δ ↦ mul_nonneg (hp_nonneg i Δ) (hΦ_nn (stepTarget i Δ))) (hi_step i).1).symm
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Δ), mul_comm,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (restrictedGibbsPMF P (Λ.clique i)) Δ),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hlint_eq : ∫⁻ q, ENNReal.ofReal (Φ q) ∂(cliqueDynamicsCouplingKernel P Λ (Γ, Γ')) =
      ENNReal.ofReal ((∑ i : Fin m, ∑' Δ, p_i i Δ * stepPot i Δ) / (m : ℝ)) := by
    rw [lintegral_countable']; simp_rw [hq_term, ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv,
      Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ CompleteLattice.summable]
    simp_rw [hi_lint]; rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ tsum_nonneg fun Δ ↦
        mul_nonneg (hp_nonneg i Δ) (hΦ_nn (stepTarget i Δ))),
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Λ.pos)]
  have hΦ_int : Integrable Φ (cliqueDynamicsCouplingKernel P Λ (Γ, Γ')) :=
    ⟨(measurable_of_countable Φ).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun q ↦ Real.eNorm_eq_ofReal (hΦ_nn q), hlint_eq]
      exact ENNReal.ofReal_lt_top⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦ_nn)
    hΦ_int.aestronglyMeasurable, hlint_eq]
  exact (ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun i _ ↦
    tsum_nonneg fun Δ ↦ mul_nonneg (hp_nonneg i Δ) (hΦ_nn (stepTarget i Δ)))
    (Nat.cast_nonneg m))).trans_le havg_le

private lemma cliqueDynamicsCoupling_jump (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {zMin : ℝ} (hzMin : 0 < zMin)
    (hz_bnd : ∀ γ, zMin ≤ zWeight P Λ γ) {Γ Γ' : PolymerFamily P} (hne : Γ ≠ Γ') :
    zMin / (m : ℝ) ≤ (cliqueDynamicsCouplingKernel P Λ (Γ, Γ')).real
      {p | (1 / (2 * (m : ℝ))) * cliquePotential P Λ f Γ Γ' ≤
        |cliquePotential P Λ f p.1 p.2 - cliquePotential P Λ f Γ Γ'|} := by
  classical
  have hf_pos := (satisfiesPMC_iff.mp hf).1; let Δset := symmDiff Γ.val Γ'.val
  have hΔ_ne : Δset.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne <|
    PolymerFamily.ext <| Finset.ext fun x ↦ by
      have hx : x ∉ Δset := by simp [hemp]
      rw [Finset.mem_symmDiff] at hx; tauto
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  obtain ⟨γ₀, hγ₀_mem, hγ₀_ge⟩ : ∃ γ₀ ∈ Δset,
      (1 / (2 * (m : ℝ))) * cliquePotential P Λ f Γ Γ' ≤ deltaAtom P Λ f γ₀ := by
    by_contra h; push Not at h
    have hlt := (cliquePotential_eq_sum P Λ f Γ Γ').symm ▸
      Finset.sum_lt_sum_of_nonempty hΔ_ne fun γ hγ ↦ h γ hγ
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hdiv : (Δset.card : ℝ) / (2 * (m : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast card_symmDiff_le_two_mul P Λ Γ Γ')
    have hle : (Δset.card : ℝ) * (1 / (2 * (m : ℝ)) * cliquePotential P Λ f Γ Γ') ≤
        cliquePotential P Λ f Γ Γ' := by
      calc (Δset.card : ℝ) * (1 / (2 * (m : ℝ)) * cliquePotential P Λ f Γ Γ')
          = ((Δset.card : ℝ) / (2 * (m : ℝ))) * cliquePotential P Λ f Γ Γ' := by ring
        _ ≤ 1 * cliquePotential P Λ f Γ Γ' :=
          mul_le_mul_of_nonneg_right hdiv (cliquePotential_nonneg P Λ hf_pos Γ Γ')
        _ = cliquePotential P Λ f Γ Γ' := one_mul _
    linarith
  let A : Set (PolymerFamily P × PolymerFamily P) :=
    {p | (1 / (2 * (m : ℝ))) * cliquePotential P Λ f Γ Γ' ≤
      |cliquePotential P Λ f p.1 p.2 - cliquePotential P Λ f Γ Γ'|}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hstep : ∀ i : Fin m, (if γ₀ ∈ Λ.clique i then
        ENNReal.ofReal (1 / restrictedPartitionFunction P (Λ.clique i)) else 0) ≤
        (cliqueStepCouplingPMF P Λ i (Γ, Γ')).toMeasure A := fun i ↦ by
    by_cases hi : γ₀ ∈ Λ.clique i
    · rw [ite_eq_left hi, cliqueStepCouplingPMF_def,
        ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_apply (measurable_of_countable _) hA]
      refine le_trans (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        restrictedGibbsPMF_empty_eq]) (measure_mono fun Δ hΔ ↦ ?_)
      rw [Set.mem_singleton_iff] at hΔ; subst hΔ
      refine hγ₀_ge.trans ((Finset.single_le_sum (fun γ _ ↦ (deltaAtom_pos P Λ hf_pos γ).le)
        (Finset.mem_filter.mpr ⟨hγ₀_mem, hi⟩)).trans_eq ?_); dsimp only
      rw [cliqueStepTarget_empty_potential P Λ f i Γ Γ', sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun γ _ ↦ (deltaAtom_pos P Λ hf_pos γ).le)]
    · rw [ite_eq_right hi]; exact bot_le
  have hz_term : ∀ i : Fin m, (if γ₀ ∈ Λ.clique i then
      ENNReal.ofReal (1 / restrictedPartitionFunction P (Λ.clique i)) else 0) = ENNReal.ofReal
        (if γ₀ ∈ Λ.clique i then 1 / restrictedPartitionFunction P (Λ.clique i) else 0) :=
    fun i ↦ by by_cases h : γ₀ ∈ Λ.clique i <;> simp [h]
  have hz_eq : ENNReal.ofReal (zWeight P Λ γ₀ / (m : ℝ)) = (∑ i : Fin m, if γ₀ ∈ Λ.clique i then
      ENNReal.ofReal (1 / restrictedPartitionFunction P (Λ.clique i)) else 0) / (m : ℝ≥0∞) := by
    simp_rw [hz_term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by
        split_ifs
        · exact div_nonneg zero_le_one (restrictedPartitionFunction_pos P _).le
        · rfl),
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_div_of_pos hm_pos, zWeight_eq_sum]
  have hbt : ∀ i : Fin m, (Kernel.ofPMF (fun j ↦ cliqueStepCouplingPMF P Λ j (Γ, Γ')) i) A *
      (uniformFinPMF m Λ.pos).toMeasure {i} =
      (cliqueStepCouplingPMF P Λ i (Γ, Γ')).toMeasure A * (m : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      uniformFinPMF_apply]
  have hsum_A : cliqueDynamicsCouplingKernel P Λ (Γ, Γ') A =
      (∑ i : Fin m, (cliqueStepCouplingPMF P Λ i (Γ, Γ')).toMeasure A) / (m : ℝ≥0∞) := by
    rw [cliqueDynamicsCouplingKernel_def, Kernel.ofPMF_apply, cliqueDynamicsCouplingPMF_def,
      PMF.toMeasure_bind, Measure.bind_apply hA (Kernel.ofPMF _).aemeasurable,
      lintegral_countable']
    simp_rw [hbt, tsum_fintype, ← Finset.sum_mul, div_eq_mul_inv]
  have hker : ENNReal.ofReal (zMin / (m : ℝ)) ≤
      cliqueDynamicsCouplingKernel P Λ (Γ, Γ') A := by
    calc ENNReal.ofReal (zMin / (m : ℝ))
        ≤ ENNReal.ofReal (zWeight P Λ γ₀ / (m : ℝ)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hz_bnd γ₀) hm_pos.le)
      _ ≤ cliqueDynamicsCouplingKernel P Λ (Γ, Γ') A := by
          rw [hz_eq, hsum_A]
          exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ ↦ hstep i) _
  have hreal := ENNReal.toReal_mono (measure_ne_top _ A) hker
  rwa [ENNReal.toReal_ofReal (div_nonneg hzMin.le hm_pos.le), ← measureReal_def] at hreal

private lemma log_one_add_half_div_ge {m : ℕ} (hm : 0 < m) :
    1 / (3 * (m : ℝ)) ≤ Real.log (1 + 1 / (2 * (m : ℝ))) := by
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_sub_one_of_pos
    (one_div_pos.mpr (by positivity : 0 < 1 + 1 / (2 * (m : ℝ))))
  rw [one_div, Real.log_inv,
    show (1 + 1 / (2 * (m : ℝ)))⁻¹ - 1 = -(1 / (2 * (m : ℝ) + 1)) by field_simp; ring] at hlog
  linarith [one_div_le_one_div_of_le (by positivity : 0 < 2 * (m : ℝ) + 1)
    (by linarith : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ))]

private lemma ceil_real_mul_B_le {m : ℕ} (hm : 0 < m) {zMin dMin dMax : ℝ}
    (hzMin : 0 < zMin) (hz_le : zMin ≤ m) (hdMin : 0 < dMin) (hd_le : dMin ≤ dMax) (ε : ℝ) :
    let B := (Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 /
      ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)))
    (Nat.ceil (Real.exp 1 * B) : ℝ) * (Nat.ceil (max 0 (Real.log (1 / ε))) : ℝ) ≤
      122 * ((m : ℝ) ^ 3 / zMin *
        (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 * max 1 (Real.log (1 / ε))) := by
  intro B; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 := Real.log_two_gt_d9; have hexp := Real.exp_one_lt_d9
  have hmd1 : 1 ≤ (m : ℝ) * dMax / dMin := (one_le_div hdMin).mpr (by nlinarith)
  have h2md2 : 2 ≤ 2 * (m : ℝ) * dMax / dMin := by
    rw [show 2 * (m : ℝ) * dMax / dMin = 2 * ((m : ℝ) * dMax / dMin) by ring]; linarith
  have hlog_md := Real.log_nonneg hmd1; have hlog_η_ge := log_one_add_half_div_ge hm
  have hlog_η_pos : 0 < Real.log (1 + 1 / (2 * (m : ℝ))) :=
    lt_of_lt_of_le (by positivity) hlog_η_ge
  have hlog_η_le : Real.log (1 + 1 / (2 * (m : ℝ))) ≤ 1 / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * (m : ℝ)))
    have h2 : 1 / (2 * (m : ℝ)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hden_pos : 0 < (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)) :=
    mul_pos (sq_pos_of_pos hlog_η_pos) (div_pos hzMin hm_pos)
  have hden_le : (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)) ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ hlog_η_pos.le hlog_η_le 2
    have hzm : zMin / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hz_le; nlinarith
  have hlog_num_ge := Real.log_le_log (by norm_num) h2md2
  have hB_ge : 16 ≤ B := (le_div_iff₀ hden_pos).mpr (by nlinarith)
  have hceil_B : (Nat.ceil (Real.exp 1 * B) : ℝ) ≤ 3 * B := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg (Real.exp_pos 1).le (by linarith : 0 ≤ B))
    nlinarith
  have hceil_r : (Nat.ceil (max 0 (Real.log (1 / ε))) : ℝ) ≤ 2 * max 1 (Real.log (1 / ε)) := by
    rcases le_or_gt (Real.log (1 / ε)) 0 with h | h
    · rw [max_eq_left h, Nat.ceil_zero, Nat.cast_zero]
      linarith [le_max_left (1 : ℝ) (Real.log (1 / ε))]
    · rw [max_eq_right h.le]
      linarith [Nat.ceil_lt_add_one h.le, le_max_left (1 : ℝ) (Real.log (1 / ε)),
        le_max_right (1 : ℝ) (Real.log (1 / ε))]
  have hden_ge : zMin / (9 * (m : ℝ) ^ 3) ≤
      (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)) :=
    (show zMin / (9 * (m : ℝ) ^ 3) = (1 / (3 * (m : ℝ))) ^ 2 * (zMin / (m : ℝ)) by
      field_simp; ring).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hlog_η_ge 2) (div_nonneg hzMin.le hm_pos.le))
  have hnum_eq : Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2 =
      Real.log ((m : ℝ) * dMax / dMin) + 3 * Real.log 2 := by
    rw [show 2 * (m : ℝ) * dMax / dMin = 2 * ((m : ℝ) * dMax / dMin) by ring,
      Real.log_mul (by norm_num) (by positivity)]; ring
  have hnum_le : (Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 ≤
      (9 / 4 : ℝ) * (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 := by
    rw [hnum_eq]; exact (pow_le_pow_left₀ (by positivity) (by linarith :
      Real.log ((m : ℝ) * dMax / dMin) + 3 * Real.log 2 ≤
        (3 / 2 : ℝ) * (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2)) 2).trans_eq (by ring)
  have hB_le : B ≤ (81 / 4 : ℝ) * ((m : ℝ) ^ 3 / zMin *
      (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2) :=
    (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq (by field_simp; ring)
  have hmax_nn : 0 ≤ max 1 (Real.log (1 / ε)) := le_trans zero_le_one (le_max_left _ _)
  have hK_nn : 0 ≤ (m : ℝ) ^ 3 / zMin *
      (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 *
      max 1 (Real.log (1 / ε)) := by positivity
  calc (Nat.ceil (Real.exp 1 * B) : ℝ) * (Nat.ceil (max 0 (Real.log (1 / ε))) : ℝ)
      ≤ (3 * B) * (2 * max 1 (Real.log (1 / ε))) :=
        mul_le_mul hceil_B hceil_r (Nat.cast_nonneg _) (by linarith)
    _ ≤ 6 * ((81 / 4 : ℝ) * ((m : ℝ) ^ 3 / zMin *
          (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2) *
          max 1 (Real.log (1 / ε))) := by
        rw [show (3 * B) * (2 * max 1 (Real.log (1 / ε))) =
          6 * (B * max 1 (Real.log (1 / ε))) by ring]; gcongr
    _ ≤ 122 * _ := by linarith

/-- Step-count mixing bridge for `cliqueDynamicsKernel` (`lemma:mixing`,
`polymer_dynamics.tex:73-87`), valid for arbitrary (possibly infinite countable) `C`. -/
theorem mixing_isEpsApproxDist (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {zMin dMin dMax : ℝ}
    (hzMin : 0 < zMin) (hz_bnd : ∀ γ, zMin ≤ zWeight P Λ γ)
    (hdMin : 0 < dMin) (hd_bnd : ∀ γ, dMin ≤ deltaAtom P Λ f γ ∧ deltaAtom P Λ f γ ≤ dMax)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {t : ℕ}
    (ht : Nat.ceil (Real.exp 1 *
        ((Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 /
          ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ))))) *
        Nat.ceil (max 0 (Real.log (1 / ε))) ≤ t)
    (Γ : PolymerFamily P) :
    IsEpsApproxDist (((cliqueDynamicsKernel P Λ) ^ t : Kernel _ _) Γ) (gibbsMeasure P) ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Λ.pos
  have hf_pos := (satisfiesPMC_iff.mp hf).1; obtain ⟨γ₀⟩ := P.nonempty
  have hd_le : dMin ≤ dMax := (hd_bnd γ₀).1.trans (hd_bnd γ₀).2
  exact exp_potential_isEpsApproxDist (cliqueDynamicsKernel_invariant_gibbsMeasure P Λ)
    (isCoupling_cliqueDynamicsCouplingKernel P Λ) hdMin (by nlinarith)
    (cliquePotential_range_bounds P Λ hf_pos hd_bnd) (cliquePotential_eq_zero_iff P Λ hf_pos)
    (cliqueDynamicsCoupling_drift P Λ hf) (div_pos hzMin hm_pos)
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    (fun Γ₁ Γ₂ hne ↦ cliqueDynamicsCoupling_jump P Λ hf hzMin hz_bnd hne) hε
    (by simpa only [mul_div_assoc] using ht) Γ

/-- Exact mixing-time bound for `cliqueDynamicsKernel` under uniform lower/upper bounds on
`zWeight` and `deltaAtom` (`lemma:mixing`), valid for arbitrary `Countable C`. -/
theorem mixing_of_bounds (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {zMin dMin dMax : ℝ}
    (hzMin : 0 < zMin) (hz_bnd : ∀ γ, zMin ≤ zWeight P Λ γ)
    (hdMin : 0 < dMin) (hd_bnd : ∀ γ, dMin ≤ deltaAtom P Λ f γ ∧ deltaAtom P Λ f γ ≤ dMax)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let B := (Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 /
      ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)))
    kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ≤
      Nat.ceil (Real.exp 1 * B) * Nat.ceil (max 0 (Real.log (1 / ε))) :=
  kernelMixingTime_le fun Γ ↦ by
    simpa only [isEpsApproxDist_iff] using
      mixing_isEpsApproxDist P Λ hf hzMin hz_bnd hdMin hd_bnd hε le_rfl Γ

private lemma finite_range_min_max {α : Type*} [Finite α] [Nonempty α] (g : α → ℝ)
    (hg : ∀ x, 0 < g x) :
    0 < sInf (Set.range g) ∧ ∀ x, sInf (Set.range g) ≤ g x ∧ g x ≤ sSup (Set.range g) := by
  classical
  have : Fintype α := Fintype.ofFinite α; have hfin : (Set.range g).Finite := Set.finite_range g
  obtain ⟨x₀, _, hx₀⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  exact ⟨lt_of_lt_of_le (hg x₀) (le_csInf (Set.range_nonempty g)
      (by rintro _ ⟨x, rfl⟩; exact hx₀ x (Finset.mem_univ x))),
    fun x ↦ ⟨csInf_le hfin.bddBelow ⟨x, rfl⟩, le_csSup hfin.bddAbove ⟨x, rfl⟩⟩⟩

/-- Exact finite-polymer-space mixing-time bound (`lemma:mixing`, `polymer_dynamics.tex:73-87`)
using the exact infimum/supremum over `C`. -/
theorem mixing_finite (P : PolymerModel C) [Finite C] {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let zMin := sInf (Set.range (zWeight P Λ))
    let dMin := sInf (Set.range (deltaAtom P Λ f))
    let dMax := sSup (Set.range (deltaAtom P Λ f))
    let B := (Real.log (2 * (m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 /
      ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (zMin / (m : ℝ)))
    kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ≤
      Nat.ceil (Real.exp 1 * B) * Nat.ceil (max 0 (Real.log (1 / ε))) := by
  have := P.nonempty
  obtain ⟨hzMin, hz_bnd⟩ := finite_range_min_max (zWeight P Λ) (zWeight_pos P Λ)
  obtain ⟨hdMin, hd_bnd⟩ := finite_range_min_max (deltaAtom P Λ f)
    (deltaAtom_pos P Λ (satisfiesPMC_iff.mp hf).1)
  exact mixing_of_bounds P Λ hf hzMin (fun γ ↦ (hz_bnd γ).1) hdMin hd_bnd hε

/-- Repaired big-O mixing-time bound for `cliqueDynamicsKernel` (`lemma:mixing`,
`polymer_dynamics.tex:73-87`). -/
theorem mixing (P : PolymerModel C) [Finite C] {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let zMin := sInf (Set.range (zWeight P Λ))
    let dMin := sInf (Set.range (deltaAtom P Λ f))
    let dMax := sSup (Set.range (deltaAtom P Λ f))
    (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε : ℝ) ≤
      122 * ((m : ℝ) ^ 3 / zMin *
        (Real.log ((m : ℝ) * dMax / dMin) + 2 * Real.log 2) ^ 2 *
        max 1 (Real.log (1 / ε))) := by
  have := P.nonempty; obtain ⟨γ₀⟩ := P.nonempty
  obtain ⟨hzMin, hz_bnd⟩ := finite_range_min_max (zWeight P Λ) (zWeight_pos P Λ)
  obtain ⟨hdMin, hd_bnd⟩ := finite_range_min_max (deltaAtom P Λ f)
    (deltaAtom_pos P Λ (satisfiesPMC_iff.mp hf).1)
  exact (Nat.cast_le.mpr (mixing_finite P Λ hf hε)).trans (by
    push_cast; exact ceil_real_mul_B_le Λ.pos hzMin ((hz_bnd γ₀).1.trans (zWeight_le_card P Λ γ₀))
      hdMin ((hd_bnd γ₀).1.trans (hd_bnd γ₀).2) ε)

end PotentialAndMixing

section MarkovChainMixing
variable {C : Type*}

private lemma deltaAtom_bounds_of_f (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} {fMin fMax : ℝ} (hfMin : 0 < fMin) (hf_bnd : ∀ γ, fMin ≤ f γ ∧ f γ ≤ fMax)
    (γ : C) :
    fMin / ((m : ℝ) * zMax P Λ) ≤ deltaAtom P Λ f γ ∧ deltaAtom P Λ f γ ≤ zMax P Λ * fMax := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hzM := zMax_pos P Λ; have hw : 0 < 1 + P.weight γ := by linarith [P.weight_pos γ]
  have hfγ := hfMin.le.trans (hf_bnd γ).1; have hz := zWeight_pos P Λ γ
  have hlo : 1 / zMax P Λ ≤ zWeight P Λ γ * (1 + P.weight γ) := by
    simpa only [mul_one] using mul_le_mul (one_div_zMax_le_zWeight P Λ γ)
      (by linarith [P.weight_pos γ] : 1 ≤ 1 + P.weight γ) zero_le_one hz.le
  have hhi : zWeight P Λ γ * (1 + P.weight γ) ≤ (m : ℝ) * zMax P Λ :=
    mul_le_mul (zWeight_le_card P Λ γ) (one_add_weight_le_zMax P Λ γ) hw.le hm_pos.le
  rw [deltaAtom_def]
  exact ⟨(div_le_div_iff₀ (mul_pos hm_pos hzM) (mul_pos hz hw)).mpr
      (mul_le_mul (hf_bnd γ).1 hhi (mul_pos hz hw).le hfγ),
    ((div_le_div_iff₀ (mul_pos hz hw) (one_div_pos.mpr hzM)).mpr
      (mul_le_mul (hf_bnd γ).2 hlo (one_div_pos.mpr hzM).le
        (hfγ.trans (hf_bnd γ).2))).trans_eq (by rw [div_div_eq_mul_div, div_one, mul_comm])⟩

/-- Step-count mixing bridge for `cliqueDynamicsKernel` in terms of `zMax P Λ`, `fMin`, and `fMax`
(`thm:markov_chain`, `polymer_dynamics.tex:91-107`), valid for arbitrary `Countable C`. -/
theorem markov_chain_mixing_isEpsApproxDist (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {fMin fMax : ℝ}
    (hfMin : 0 < fMin) (hf_bnd : ∀ γ, fMin ≤ f γ ∧ f γ ≤ fMax)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {t : ℕ}
    (ht : Nat.ceil (Real.exp 1 *
        ((Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin)) + 2 * Real.log 2) ^ 2 /
          ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ))))) *
        Nat.ceil (max 0 (Real.log (1 / ε))) ≤ t)
    (Γ : PolymerFamily P) :
    IsEpsApproxDist (((cliqueDynamicsKernel P Λ) ^ t : Kernel _ _) Γ) (gibbsMeasure P) ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos; have hzM := zMax_pos P Λ
  refine mixing_isEpsApproxDist P Λ hf (one_div_pos.mpr hzM) (one_div_zMax_le_zWeight P Λ)
    (div_pos hfMin (mul_pos hm_pos hzM)) (deltaAtom_bounds_of_f P Λ hfMin hf_bnd) hε ?_ Γ
  rwa [show 2 * (m : ℝ) * (zMax P Λ * fMax) / (fMin / ((m : ℝ) * zMax P Λ)) =
      2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin) by field_simp,
    show (1 / zMax P Λ) / (m : ℝ) = 1 / ((m : ℝ) * zMax P Λ) by ring]

/-- Exact mixing-time bound for `cliqueDynamicsKernel` under uniform bounds `fMin ≤ f γ ≤ fMax`
(`thm:markov_chain`), valid for arbitrary `Countable C`. -/
theorem markov_chain_mixing_of_bounds (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {fMin fMax : ℝ}
    (hfMin : 0 < fMin) (hf_bnd : ∀ γ, fMin ≤ f γ ∧ f γ ≤ fMax)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let B := (Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin)) + 2 * Real.log 2) ^ 2 /
      ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ)))
    kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ≤
      Nat.ceil (Real.exp 1 * B) * Nat.ceil (max 0 (Real.log (1 / ε))) :=
  kernelMixingTime_le fun Γ ↦ by
    simpa only [isEpsApproxDist_iff] using
      markov_chain_mixing_isEpsApproxDist P Λ hf hfMin hf_bnd hε le_rfl Γ

/-- Exact finite-polymer-space mixing-time bound in terms of `zMax P Λ`, `min f`, and `max f`
(`thm:markov_chain`, `polymer_dynamics.tex:91-107`). -/
theorem markov_chain_mixing_finite (P : PolymerModel C) [Finite C] {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let fMin := sInf (Set.range f)
    let fMax := sSup (Set.range f)
    let B := (Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin)) + 2 * Real.log 2) ^ 2 /
      ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ)))
    kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε ≤
      Nat.ceil (Real.exp 1 * B) * Nat.ceil (max 0 (Real.log (1 / ε))) := by
  have := P.nonempty; obtain ⟨hfMin, hf_bnd⟩ := finite_range_min_max f (satisfiesPMC_iff.mp hf).1
  exact markov_chain_mixing_of_bounds P Λ hf hfMin hf_bnd hε

/-- Main polymer Markov chain mixing theorem (`thm:markov_chain`, `polymer_dynamics.tex:91-107`,
repaired): `cliqueDynamicsKernel P Λ` has `gibbsMeasure P` as its unique stationary probability
measure and satisfies the repaired explicit big-O mixing-time bound for all `ε ∈ (0, 1]`. -/
theorem markov_chain_mixing (P : PolymerModel C) [Finite C] {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) :
    (∃! π : Measure (PolymerFamily P),
      IsProbabilityMeasure π ∧ (cliqueDynamicsKernel P Λ).Invariant π) ∧
    (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P) ∧
    ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 1 →
      let fMin := sInf (Set.range f)
      let fMax := sSup (Set.range f)
      (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε : ℝ) ≤
        122 * ((m : ℝ) ^ 3 * zMax P Λ *
          (Real.log ((m : ℝ) ^ 2 * zMax P Λ ^ 2 * (fMax / fMin)) + 2 * Real.log 2) ^ 2 *
          max 1 (Real.log (1 / ε))) := by
  have := P.nonempty; obtain ⟨γ₀⟩ := P.nonempty
  obtain ⟨_, _, h_inv, h_uniq, _, _⟩ := convergence P Λ; refine ⟨h_uniq, h_inv, fun {ε} hε ↦ ?_⟩
  obtain ⟨hfMin, hf_bnd⟩ := finite_range_min_max f (satisfiesPMC_iff.mp hf).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Λ.pos
  have hzM := zMax_pos P Λ; have hzM_ge := one_le_zMax P Λ
  have h1 := div_le_self hfMin.le (by nlinarith : (1 : ℝ) ≤ m * zMax P Λ)
  have h2 := le_mul_of_one_le_left (hfMin.le.trans ((hf_bnd γ₀).1.trans (hf_bnd γ₀).2)) hzM_ge
  have hceil := ceil_real_mul_B_le (dMax := zMax P Λ * sSup (Set.range f)) Λ.pos
    (one_div_pos.mpr hzM)
    ((one_div_le_one_div_of_le zero_lt_one hzM_ge).trans (by rw [one_div_one]; exact hm_ge))
    (div_pos hfMin (mul_pos hm_pos hzM))
    (h1.trans (((hf_bnd γ₀).1.trans (hf_bnd γ₀).2).trans h2)) ε
  rw [show 2 * (m : ℝ) * (zMax P Λ * sSup (Set.range f)) / (sInf (Set.range f) /
      ((m : ℝ) * zMax P Λ)) = 2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
        (sSup (Set.range f) / sInf (Set.range f)) by field_simp,
    show (1 / zMax P Λ) / (m : ℝ) = 1 / ((m : ℝ) * zMax P Λ) by ring,
    show (m : ℝ) * (zMax P Λ * sSup (Set.range f)) / (sInf (Set.range f) /
      ((m : ℝ) * zMax P Λ)) = (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
        (sSup (Set.range f) / sInf (Set.range f)) by field_simp,
    show (m : ℝ) ^ 3 / (1 / zMax P Λ) = (m : ℝ) ^ 3 * zMax P Λ by
      rw [div_eq_mul_inv, one_div, inv_inv]] at hceil
  exact (Nat.cast_le.mpr (markov_chain_mixing_finite P Λ hf hε)).trans (by push_cast; exact hceil)

/-- Non-vacuity witness for `markov_chain_mixing`, `mixing`, and `convergence`. -/
theorem markov_chain_mixing_nonvacuous :
    ∃ (P : PolymerModel (Fin 2)) (Λ : CliqueCover P 2) (f : Fin 2 → ℝ),
      SatisfiesPMC P f ∧ 1 < partitionFunction P ∧ 1 < zMax P Λ ∧
        (cliqueDynamicsKernel P Λ).Invariant (gibbsMeasure P) := by
  obtain ⟨P, Λ, f, _, _, hpmc, hZ, hzMax⟩ := exists_nontrivial_polymerModel_witness
  exact ⟨P, Λ, f, hpmc, hZ, hzMax, cliqueDynamicsKernel_invariant_gibbsMeasure P Λ⟩

end MarkovChainMixing

section ComparisonAndSPMC
variable {C : Type*}

/-- Every polymer model satisfying the Fernández–Procacci condition `SatisfiesFPC` also satisfies
the strong clique dynamics condition `SatisfiesSPMC` for the same function `f`
(`appendix.tex:496-512`), valid for arbitrary (possibly infinite countable) `C`. -/
theorem satisfiesFPC_implies_satisfiesSPMC (P : PolymerModel C) {f : C → ℝ}
    (hf : SatisfiesFPC P f) : SatisfiesSPMC P f := by
  rcases satisfiesFPC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesSPMC_iff]; refine ⟨hf_pos, fun γ ↦ ?_⟩
  let ι : Option {γ' : C // P.incompat γ' γ} → RestrictedFamily P {γ' | P.incompat γ' γ}
    | none => ∅
    | some γ' => ⟨{γ'.1}, isPolymerFamily_singleton P γ'.1,
        fun _ hx ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)) ▸ γ'.2⟩
  have hι_inj : Function.Injective ι := by
    rintro (_ | γ₁) (_ | γ₂) h <;> first | rfl |
      exact absurd (congrArg RestrictedFamily.val h) (Finset.singleton_ne_empty _).symm |
      exact absurd (congrArg RestrictedFamily.val h) (Finset.singleton_ne_empty _) |
      exact congrArg some (Subtype.ext
        (Finset.singleton_injective (congrArg RestrictedFamily.val h)))
  let term : RestrictedFamily P {γ' | P.incompat γ' γ} → ℝ :=
    fun Γ ↦ ∏ γ' ∈ Γ.val, f γ' * P.weight γ'
  have hs_opt : Summable fun o ↦ term (ι o) := (hf_sum γ).1.comp_injective hι_inj
  have hcomp_le : (∑' o : Option {γ' : C // P.incompat γ' γ}, term (ι o)) ≤ f γ :=
    (tsum_comp_le_tsum_of_inj (hf_sum γ).1 (fun Γ ↦ Finset.prod_nonneg fun γ' _ ↦
      mul_nonneg (hf_pos γ').le (P.weight_pos γ').le) hι_inj).trans (hf_sum γ).2
  have hsome : ∀ γ' : {γ' : C // P.incompat γ' γ}, term (ι (some γ')) = f γ'.1 * P.weight γ'.1 :=
    fun γ' ↦ by simp [term, ι]
  refine ⟨(hs_opt.comp_injective (Option.some_injective _)).congr hsome, ?_⟩
  have htsum := tsum_option_real (fun o ↦ term (ι o)) hs_opt
  rw [show term (ι none) = 1 by simp [term, ι], tsum_congr hsome] at htsum; linarith

/-- Every polymer model satisfying `SatisfiesSPMC` also satisfies `SatisfiesPMC` for the same `f`,
valid for arbitrary `Countable C`. -/
theorem satisfiesSPMC_implies_satisfiesPMC (P : PolymerModel C) {f : C → ℝ}
    (hf : SatisfiesSPMC P f) : SatisfiesPMC P f := by
  rcases satisfiesSPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesPMC_iff]; refine ⟨hf_pos, fun γ ↦ ?_⟩
  let ι : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ} → {γ' : C // P.incompat γ' γ} :=
    fun x ↦ ⟨x.1, x.2.1⟩
  have hι : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {x : C // P.incompat x γ} ↦ x.1) h)
  have hs_sub := (hf_sum γ).1.comp_injective hι
  have hle : ∀ x : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ},
      f x.1 * (P.weight x.1 / (1 + P.weight x.1)) ≤ f x.1 * P.weight x.1 := fun x ↦
    mul_le_mul_of_nonneg_left (div_le_self (P.weight_pos _).le (by linarith [P.weight_pos x.1]))
      (hf_pos _).le
  have hs_pmc := hs_sub.of_nonneg_of_le (fun x ↦ mul_nonneg (hf_pos _).le
    (div_nonneg (P.weight_pos _).le (by linarith [P.weight_pos x.1]))) hle
  exact ⟨hs_pmc, (hs_pmc.tsum_le_tsum hle hs_sub).trans ((tsum_comp_le_tsum_of_inj (hf_sum γ).1
    (fun x ↦ mul_nonneg (hf_pos _).le (P.weight_pos _).le) hι).trans (hf_sum γ).2)⟩

/-- Comparison proposition (`prop:comparison`, `polymer_dynamics.tex:126-129`,
`appendix.tex:493-512`): `SatisfiesFPC P f` implies `SatisfiesPMC P f`. -/
theorem comparison_fpc_pmc (P : PolymerModel C) {f : C → ℝ} (hf : SatisfiesFPC P f) :
    SatisfiesPMC P f :=
  satisfiesSPMC_implies_satisfiesPMC P (satisfiesFPC_implies_satisfiesSPMC P hf)

/-- Remark (`remark:spmc`, `algorithmic.tex:52-60`), general clique bound: if `P` satisfies
`SatisfiesSPMC` for `f`, then every polymer clique `Λ` has `restrictedPartitionFunction P Λ ≤ 2`,
even when `C` and `Λ` are infinite and `f` does not attain its infimum on `Λ`. -/
theorem spmc_implies_restrictedPartitionFunction_le_two (P : PolymerModel C) {f : C → ℝ}
    (hf : SatisfiesSPMC P f) {Λ : Set C} (hΛ : IsPolymerClique P Λ) :
    restrictedPartitionFunction P Λ ≤ 2 := by
  rw [restrictedPartitionFunction_clique hΛ]
  rcases Set.eq_empty_or_nonempty Λ with rfl | ⟨γ₀, hγ₀⟩
  · have : IsEmpty (∅ : Set C) := Set.isEmpty_coe_sort.mpr rfl; simp
  · rcases satisfiesSPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
    let m₀ := sInf (f '' Λ); have hne : (f '' Λ).Nonempty := ⟨f γ₀, γ₀, hγ₀, rfl⟩
    have hbdd : BddBelow (f '' Λ) := ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact (hf_pos γ).le⟩
    have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (mul_pos (hf_pos γ₀) (P.weight_pos γ₀)) <|
      le_csInf hne (by rintro _ ⟨γ, hγ, rfl⟩; exact ((hf_sum γ).1.le_tsum
        ⟨γ₀, isPolymerClique_iff.mp hΛ γ₀ hγ₀ γ hγ⟩ fun x _ ↦
        mul_nonneg (hf_pos x.1).le (P.weight_pos x.1).le).trans (hf_sum γ).2)
    have hm₀_le_each : ∀ γ ∈ Λ, m₀ * (∑' γ' : Λ, P.weight γ'.1) ≤ f γ := by
      intro γ hγ
      let ι : Λ → {x : C // P.incompat x γ} :=
        fun x ↦ ⟨x.1, isPolymerClique_iff.mp hΛ x.1 x.2 γ hγ⟩
      have hι : Function.Injective ι :=
        fun _ _ h ↦ Subtype.ext (congrArg (fun x : {x : C // P.incompat x γ} ↦ x.1) h)
      have hs1 : Summable fun x : Λ ↦ m₀ * P.weight x.1 :=
        (summable_weight_clique hΛ).mul_left m₀
      have hs2 : Summable fun x : Λ ↦ f x.1 * P.weight x.1 := (hf_sum γ).1.comp_injective hι
      calc m₀ * (∑' γ' : Λ, P.weight γ'.1)
          = ∑' x : Λ, m₀ * P.weight x.1 := tsum_mul_left.symm
        _ ≤ ∑' x : Λ, f x.1 * P.weight x.1 :=
          hs1.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right
            (csInf_le hbdd ⟨x.1, x.2, rfl⟩) (P.weight_pos x.1).le) hs2
        _ ≤ ∑' x : {x : C // P.incompat x γ}, f x.1 * P.weight x.1 :=
          tsum_comp_le_tsum_of_inj (hf_sum γ).1
            (fun x ↦ mul_nonneg (hf_pos x.1).le (P.weight_pos x.1).le) hι
        _ ≤ f γ := (hf_sum γ).2
    have hm₀_le : m₀ * (∑' γ' : Λ, P.weight γ'.1) ≤ m₀ :=
      le_csInf hne (by rintro _ ⟨γ, hγ, rfl⟩; exact hm₀_le_each γ hγ)
    linarith [le_of_mul_le_mul_left (hm₀_le.trans_eq (mul_one m₀).symm) hm₀_pos]

/-- Remark (`remark:spmc`, `algorithmic.tex:52-60`): `SatisfiesSPMC` implies `zMax P Λ ≤ 2`
for every clique cover `Λ`, valid for arbitrary `Countable C`. -/
theorem spmc_implies_zMax_le_two (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesSPMC P f) : zMax P Λ ≤ 2 := by
  rw [zMax_def]; exact Finset.sup'_le _ _ fun i _ ↦
    spmc_implies_restrictedPartitionFunction_le_two P hf (Λ.isClique i)

/-- Combined conclusion of `remark:spmc` (`algorithmic.tex:52-60`): `SatisfiesSPMC` implies both
`SatisfiesPMC` and `zMax P Λ ≤ 2`. -/
theorem spmc_implies_pmc_and_zMax_le_two (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesSPMC P f) : SatisfiesPMC P f ∧ zMax P Λ ≤ 2 :=
  ⟨satisfiesSPMC_implies_satisfiesPMC P hf, spmc_implies_zMax_le_two P Λ hf⟩

end ComparisonAndSPMC

end Papers.arxiv_2007_08293
