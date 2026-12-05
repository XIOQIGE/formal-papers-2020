module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodExpansion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singleton Elimination, Expected Trace Bound, and Nearly-Duplicative Linkages

Sections F.2 and F.3 of Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes, *The SDP Value for
Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020, 50:1–50:17, DOI: `10.4230/LIPIcs.STACS.2020.50`):

## Main results

- `expected_weight_eq_zero_of_not_singletonFree` & `expected_selectiveTrace_le_sum_prob`
  (**Equations (15)–(17)**): singleton elimination under any 1-wise edge-uniform negation law.
- `expected_selectiveTrace_le_R` (**Lemma 75 + Equation (17)**): reduction of `E[S]` to valid,
  internally `ℓ`-tangle-free, singleton-free linkages.
- `prob_spectralRadius_gt_of_expected_le` (**Lemma 70 + Lemma 76**): Markov tail combined with
  tangle-freeness.
- `card_degree_le_one_linkage_le`, `card_degree_ge_three_linkage_le` (**Lemma 77**), and
  `card_vertSet_le_of_valid_singletonFree` (**Corollary 78**): nearly-duplicative vertex bound
  `|V(C)| - 1 ≤ 2k(ℓ + 1) + r² · w₃₊`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open Matrix SimpleGraph

/-! ### Singleton elimination (Equations (15)–(17)) and Lemma 76 -/

/-- **Singleton elimination**: If `C` contains a singleton constraint vertex and `ν` is a 1-wise
edge-uniform negation law for `A`, then `E_ξ[wt(C)] = 0`. -/
theorem expected_weight_eq_zero_of_not_singletonFree {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    (hν : IsEdgeUniformNegationLaw A ν) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {C : Linkage A n k ℓ} (hnot : ¬ C.isSingletonFree) :
    ∑ ξ : SignAssignment r c n,
      (∏ f : Fin c × Fin n, (ν f.1 (ξ f)).toReal) * C.weight ξ = 0 := by
  classical
  have hk2 : 0 < 2 * k := by omega
  rw [Linkage.isSingletonFree_iff] at hnot
  push Not at hnot
  obtain ⟨f₀, hcard1⟩ := hnot
  obtain ⟨⟨s₀, t₀⟩, huniq⟩ := Finset.card_eq_one.mp hcard1
  have hf₀_eq : C.conVert s₀ t₀ = f₀ := by
    have hmem : (s₀, t₀) ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
        C.conVert p.1 p.2 = f₀) := by rw [huniq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  have hother_ne : ∀ (s : Fin (2 * k)) (t : Fin (ℓ + 1)), (s, t) ≠ (s₀, t₀) →
      C.conVert s t ≠ f₀ := by
    intro s t hne heq
    have hmem : (s, t) ∈ ({(s₀, t₀)} : Finset _) := by
      rw [← huniq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    exact hne (Finset.mem_singleton.mp hmem)
  have ht₀_ne0 : t₀.1 ≠ 0 := by
    intro h0
    let s_prev : Fin (2 * k) := ⟨(s₀.1 + (2 * k - 1)) % (2 * k), Nat.mod_lt _ hk2⟩
    have hnext : (s_prev.1 + 1) % (2 * k) = s₀.1 := by
      dsimp [s_prev]
      rw [Nat.mod_add_mod]
      have : s₀.1 + (2 * k - 1) + 1 = s₀.1 + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s₀.isLt]
    have hsp := C.spur_con s_prev hk2
    have hsp' : C.conVert s₀ 0 = C.conVert s_prev ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
      have : (⟨(s_prev.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩ : Fin (2 * k)) = s₀ := Fin.ext hnext
      rwa [this] at hsp
    have ht0_eq : t₀ = 0 := Fin.ext h0
    have hne : (s_prev, ⟨ℓ, Nat.lt_succ_self ℓ⟩) ≠ (s₀, t₀) := by
      intro h
      have ht := congr_arg (fun p : Fin (2 * k) × Fin (ℓ + 1) ↦ p.2.1) h
      dsimp at ht; omega
    exact hother_ne s_prev ⟨ℓ, Nat.lt_succ_self ℓ⟩ hne (hsp'.symm.trans (ht0_eq ▸ hf₀_eq))
  have ht₀_neℓ : t₀.1 ≠ ℓ := by
    intro hℓeq
    let s_next : Fin (2 * k) := ⟨(s₀.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩
    have hsp := C.spur_con s₀ hk2
    have htℓ_eq : t₀ = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hℓeq
    have hne : (s_next, (0 : Fin (ℓ + 1))) ≠ (s₀, t₀) := by
      intro h
      have ht := congr_arg (fun p : Fin (2 * k) × Fin (ℓ + 1) ↦ p.2.1) h
      dsimp at ht; omega
    exact hother_ne s_next 0 hne (hsp.trans (htℓ_eq ▸ hf₀_eq))
  let t₀' : Fin (ℓ - 1) := ⟨t₀.1 - 1, by omega⟩
  have ht₀'_eq : (⟨t₀'.1 + 1, by omega⟩ : Fin (ℓ + 1)) = t₀ := Fin.ext (by dsimp [t₀']; omega)
  let factor (ξ : SignAssignment r c n) (p : Fin (2 * k) × Fin (ℓ - 1)) : ℝ :=
    signedAtomWeight A ξ (C.conVert p.1 ⟨p.2.1 + 1, by omega⟩).1
      (C.conVert p.1 ⟨p.2.1 + 1, by omega⟩).2
      (C.varVert p.1 ⟨p.2.1 + 1, by omega⟩).1
      (C.varVert p.1 ⟨p.2.1 + 2, by omega⟩).1
  let restWt (ξ : SignAssignment r c n) : ℝ :=
    ∏ p ∈ (Finset.univ : Finset (Fin (2 * k) × Fin (ℓ - 1))).erase (s₀, t₀'), factor ξ p
  have hwt_split : ∀ ξ : SignAssignment r c n,
      C.weight ξ =
        signedAtomWeight A ξ f₀.1 f₀.2 (C.varVert s₀ t₀.castSucc).1 (C.varVert s₀ t₀.succ).1 *
          restWt ξ := by
    intro ξ
    rw [C.weight_eq]
    have hprod_eq : (∏ s : Fin (2 * k), ∏ t : Fin (ℓ - 1), factor ξ (s, t)) =
        ∏ p : Fin (2 * k) × Fin (ℓ - 1), factor ξ p := (Fintype.prod_prod_type (factor ξ)).symm
    change (∏ s : Fin (2 * k), ∏ t : Fin (ℓ - 1), factor ξ (s, t)) = _
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ (factor ξ) (Finset.mem_univ (s₀, t₀'))]
    congr 1
    have hv1 : (⟨t₀'.1 + 1, by omega⟩ : Fin (ℓ + 2)) = t₀.castSucc :=
      Fin.ext (by dsimp [t₀']; omega)
    have hv2 : (⟨t₀'.1 + 2, by omega⟩ : Fin (ℓ + 2)) = t₀.succ := Fin.ext (by dsimp [t₀']; omega)
    dsimp only [factor]
    rw [ht₀'_eq, hf₀_eq, hv1, hv2]
  let splitEqv : SignAssignment r c n ≃
      (Fin r → ℤˣ) × ({f : Fin c × Fin n // f ≠ f₀} → (Fin r → ℤˣ)) :=
    { toFun := fun ξ ↦ (ξ f₀, fun f ↦ ξ f.1)
      invFun := fun p f ↦ if h : f = f₀ then p.1 else p.2 ⟨f, h⟩
      left_inv := fun ξ ↦ funext fun f ↦ by by_cases h : f = f₀ <;> simp [h]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun f ↦ by simp [f.2]) }
  rw [← Equiv.sum_comp splitEqv.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun ξ_rest _ ↦ ?_
  let ξ₀ : SignAssignment r c n := splitEqv.symm (fun _ ↦ 1, ξ_rest)
  have hrest_indep : ∀ s : Fin r → ℤˣ, restWt (splitEqv.symm (s, ξ_rest)) = restWt ξ₀ := by
    intro s
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_ne : p ≠ (s₀, t₀') := (Finset.mem_erase.mp hp).1
    have hpair_ne : (p.1, (⟨p.2.1 + 1, by omega⟩ : Fin (ℓ + 1))) ≠ (s₀, t₀) := by
      intro h
      apply hp_ne
      have h1 : p.1 = s₀ := congr_arg Prod.fst h
      have h2 : p.2.1 + 1 = t₀.1 := congr_arg (fun q : Fin (2 * k) × Fin (ℓ + 1) ↦ q.2.1) h
      exact Prod.ext h1 (Fin.ext (by dsimp [t₀']; omega))
    have hf_ne : C.conVert p.1 ⟨p.2.1 + 1, by omega⟩ ≠ f₀ := hother_ne _ _ hpair_ne
    dsimp only [factor]
    rw [signedAtomWeight_eq, signedAtomWeight_eq]
    have hval : splitEqv.symm (s, ξ_rest) (C.conVert p.1 ⟨p.2.1 + 1, by omega⟩) =
        ξ₀ (C.conVert p.1 ⟨p.2.1 + 1, by omega⟩) := by
      simp [splitEqv, ξ₀, hf_ne]
    rw [hval]
  have hprob_split : ∀ s : Fin r → ℤˣ,
      (∏ f : Fin c × Fin n, (ν f.1 (splitEqv.symm (s, ξ_rest) f)).toReal) =
        (ν f₀.1 s).toReal *
          ∏ f ∈ (Finset.univ : Finset (Fin c × Fin n)).erase f₀, (ν f.1 (ξ₀ f)).toReal := by
    intro s
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]
    congr 1
    · simp [splitEqv]
    · refine Finset.prod_congr rfl fun f hf ↦ ?_
      have hne : f ≠ f₀ := (Finset.mem_erase.mp hf).1
      simp [splitEqv, ξ₀, hne]
  have hfactor : ∀ s : Fin r → ℤˣ,
      (∏ f : Fin c × Fin n, (ν f.1 (splitEqv.symm (s, ξ_rest) f)).toReal) *
        C.weight (splitEqv.symm (s, ξ_rest)) =
      ((∏ f ∈ (Finset.univ : Finset (Fin c × Fin n)).erase f₀, (ν f.1 (ξ₀ f)).toReal) *
        restWt ξ₀ * A f₀.1 (C.varVert s₀ t₀.castSucc).1 (C.varVert s₀ t₀.succ).1) *
        ((ν f₀.1 s).toReal * ((s (C.varVert s₀ t₀.castSucc).1 : ℤ) : ℝ) *
          ((s (C.varVert s₀ t₀.succ).1 : ℤ) : ℝ)) := by
    intro s
    rw [hprob_split s, hwt_split, hrest_indep s, signedAtomWeight_eq]
    simp only [splitEqv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hnz : A f₀.1 (C.varVert s₀ t₀.castSucc).1 (C.varVert s₀ t₀.succ).1 ≠ 0 := by
    have := C.atom_adj s₀ t₀
    rwa [hf₀_eq] at this
  rw [hν.sum_eq_zero f₀.1 hnz, mul_zero]

/-- **Equations (15)–(17)**: Expected selective trace is upper-bounded by the sum of `Pr[C in H]`
over valid, internally `ℓ`-tangle-free, singleton-free linkages. -/
theorem expected_selectiveTrace_le_sum_prob {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    (hA : ∀ j, (A j).IsSymm) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hν : IsEdgeUniformNegationLaw A ν) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∑ p : ConstraintLift r c n × SignAssignment r c n,
      (randomSignedLiftPMF ν n p).toReal * selectiveTrace A p.1 p.2 k ℓ) ≤
      ∑ C : Linkage A n k ℓ,
        @ite ℝ (C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree)
          (Classical.propDecidable _)
          (∑ H : ConstraintLift r c n,
            if H.containsEdgeSet C.edgeSet then (randomLiftPMF r c n H).toReal else 0)
          0 := by
  classical
  have hprod_toReal : ∀ ξ : SignAssignment r c n,
      (∏ f : Fin c × Fin n, ν f.1 (ξ f)).toReal =
        ∏ f : Fin c × Fin n, (ν f.1 (ξ f)).toReal := fun ξ ↦
    ENNReal.toReal_prod Finset.univ (fun f ↦ ν f.1 (ξ f))
  have hsign_sum : ∑ ξ : SignAssignment r c n,
      ∏ f : Fin c × Fin n, (ν f.1 (ξ f)).toReal = 1 := by
    have htsum : ∑ ξ : SignAssignment r c n, ∏ f : Fin c × Fin n, ν f.1 (ξ f) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun f _ ↦ ?_
      simpa [tsum_fintype] using (ν f.1).tsum_coe
    have hne : ∀ ξ ∈ (Finset.univ : Finset (SignAssignment r c n)),
        ∏ f : Fin c × Fin n, ν f.1 (ξ f) ≠ ⊤ := fun ξ _ ↦
      ENNReal.prod_ne_top fun f _ ↦ (ν f.1).apply_ne_top (ξ f)
    simp_rw [← hprod_toReal]
    rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]
  rw [Fintype.sum_prod_type]
  simp_rw [selectiveTrace_eq_sum_linkages hA hpm hk hℓ, randomSignedLiftPMF_apply,
    ENNReal.toReal_mul, hprod_toReal, Finset.mul_sum]
  have hswap2 : ∀ H : ConstraintLift r c n,
      (∑ ξ : SignAssignment r c n, ∑ C : Linkage A n k ℓ,
        (randomLiftPMF r c n H).toReal * (∏ f, (ν f.1 (ξ f)).toReal) *
          if C.inLift H ∧ C.isExternallyTangleFree H then C.weight ξ else 0) =
      ∑ C : Linkage A n k ℓ,
        if C.inLift H ∧ C.isExternallyTangleFree H then
          (randomLiftPMF r c n H).toReal *
            ∑ ξ : SignAssignment r c n, (∏ f, (ν f.1 (ξ f)).toReal) * C.weight ξ
        else 0 := by
    intro H
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ by ring
    · simp
  have hlhs : (∑ H : ConstraintLift r c n, ∑ ξ : SignAssignment r c n, ∑ C : Linkage A n k ℓ,
        (randomLiftPMF r c n H).toReal * (∏ f, (ν f.1 (ξ f)).toReal) *
          if C.inLift H ∧ C.isExternallyTangleFree H then C.weight ξ else 0) =
      ∑ C : Linkage A n k ℓ,
        (∑ H : ConstraintLift r c n,
          if C.inLift H ∧ C.isExternallyTangleFree H then (randomLiftPMF r c n H).toReal else 0) *
        (∑ ξ : SignAssignment r c n, (∏ f, (ν f.1 (ξ f)).toReal) * C.weight ξ) := by
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs <;> ring
  have hlhs_align : (∑ H : ConstraintLift r c n, ∑ ξ : SignAssignment r c n, ∑ C : Linkage A n k ℓ,
        (randomLiftPMF r c n H).toReal * (∏ f, (ν f.1 (ξ f)).toReal) *
          @ite ℝ (C.inLift H ∧ C.isExternallyTangleFree H) (Classical.propDecidable _)
            (C.weight ξ) 0) =
      ∑ H : ConstraintLift r c n, ∑ ξ : SignAssignment r c n, ∑ C : Linkage A n k ℓ,
        (randomLiftPMF r c n H).toReal * (∏ f, (ν f.1 (ξ f)).toReal) *
          if C.inLift H ∧ C.isExternallyTangleFree H then C.weight ξ else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hlhs_align, hlhs]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  by_cases hsf : C.isSingletonFree
  · by_cases hvi : C.isValid ∧ C.isInternallyTangleFree
    · rw [ite_eq_left ⟨hvi.1, hvi.2, hsf⟩]
      have hwt_le1 : ∑ ξ : SignAssignment r c n, (∏ f, (ν f.1 (ξ f)).toReal) * C.weight ξ ≤ 1 := by
        calc _ ≤ ∑ ξ : SignAssignment r c n, (∏ f, (ν f.1 (ξ f)).toReal) * 1 := by
              refine Finset.sum_le_sum fun ξ _ ↦ ?_
              have hle1 : C.weight ξ ≤ 1 := by
                have hsq := C.weight_sq_eq_one hpm ξ
                nlinarith [sq_nonneg (C.weight ξ - 1)]
              exact mul_le_mul_of_nonneg_left hle1
                (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          _ = 1 := by simp [hsign_sum]
      have hH_le : (∑ H : ConstraintLift r c n,
            if C.inLift H ∧ C.isExternallyTangleFree H then (randomLiftPMF r c n H).toReal else 0) ≤
          ∑ H : ConstraintLift r c n,
            if H.containsEdgeSet C.edgeSet then (randomLiftPMF r c n H).toReal else 0 := by
        refine Finset.sum_le_sum fun H _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ((C.inLift_iff_containsEdgeSet H).mp h1.1) h2
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hH_nn : 0 ≤ ∑ H : ConstraintLift r c n,
          if C.inLift H ∧ C.isExternallyTangleFree H then (randomLiftPMF r c n H).toReal else 0 :=
        Finset.sum_nonneg fun H _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      calc _ ≤ (∑ H : ConstraintLift r c n,
              if C.inLift H ∧ C.isExternallyTangleFree H then
                (randomLiftPMF r c n H).toReal else 0) * 1 :=
            mul_le_mul_of_nonneg_left hwt_le1 hH_nn
        _ = _ := mul_one _
        _ ≤ _ := hH_le
    · have hzero : (∑ H : ConstraintLift r c n,
          if C.inLift H ∧ C.isExternallyTangleFree H then (randomLiftPMF r c n H).toReal else 0) =
          0 := by
        refine Finset.sum_eq_zero fun H _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hgood ↦ ?_
        exact absurd ⟨C.isValid_of_inLift hgood.1,
          C.isInternallyTangleFree_of_external hgood.1 hgood.2⟩ hvi
      rw [hzero, zero_mul]
      split_ifs <;> positivity
  · rw [expected_weight_eq_zero_of_not_singletonFree hν hk hℓ hsf, mul_zero]
    split_ifs <;> positivity

/-- **Lemma 75 + Equation (17)**: For `4 * k * (ℓ + 1) < n`,
`E[S] ≤ exp((4k(ℓ+1))² / (n - 4k(ℓ+1))) · R`, where `R` sums `n^{-|E(C)|}` over valid, internally
`ℓ`-tangle-free, singleton-free linkages. -/
theorem expected_selectiveTrace_le_R {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    (hA : ∀ j, (A j).IsSymm) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hν : IsEdgeUniformNegationLaw A ν) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hsmall : 4 * k * (ℓ + 1) < n) :
    (∑ p : ConstraintLift r c n × SignAssignment r c n,
      (randomSignedLiftPMF ν n p).toReal * selectiveTrace A p.1 p.2 k ℓ) ≤
      Real.exp (((4 * k * (ℓ + 1) : ℕ) : ℝ) ^ 2 / ((n : ℝ) - ((4 * k * (ℓ + 1) : ℕ) : ℝ))) *
        ∑ C : Linkage A n k ℓ,
          @ite ℝ (C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree)
            (Classical.propDecidable _)
            (((n : ℝ)⁻¹) ^ C.edgeSet.card)
            0 := by
  classical
  refine (expected_selectiveTrace_le_sum_prob hA hpm hν hk hℓ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  split_ifs with h
  · have hcard_le : C.edgeSet.card ≤ 4 * k * (ℓ + 1) := C.card_edgeSet_le
    have hlt : C.edgeSet.card < n := lt_of_le_of_lt hcard_le hsmall
    refine (randomLiftPMF_containsEdgeSet_le_exp ((C.isValid_iff).mp h.1) hlt).trans ?_
    have hden_pos : (0 : ℝ) < (n : ℝ) - ((4 * k * (ℓ + 1) : ℕ) : ℝ) := by
      have : ((4 * k * (ℓ + 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hsmall
      linarith
    have hleR : (C.edgeSet.card : ℝ) ≤ ((4 * k * (ℓ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
    gcongr
  · simp

/-- **Lemma 70 + Lemma 76 (Markov + Proposition 64)**: If `E[S] ≤ R` with `R > 0`, then
`Pr[ρ(B_n)^{2kℓ} > n · R] ≤ Pr[¬ IsTangleFree H ℓ] + 1 / n`. -/
theorem prob_spectralRadius_gt_of_expected_le {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    {R : ℝ} (hR : 0 < R) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hexp : (∑ p : ConstraintLift r c n × SignAssignment r c n,
      (randomSignedLiftPMF ν n p).toReal * selectiveTrace A p.1 p.2 k ℓ) ≤ R) :
    (∑ p : ConstraintLift r c n × SignAssignment r c n,
      @ite ℝ ((n : ℝ) * R < (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k * ℓ))
        (Classical.propDecidable _)
        (randomSignedLiftPMF ν n p).toReal
        0) ≤
      (∑ H : ConstraintLift r c n,
        @ite ℝ (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _)
          (randomLiftPMF r c n H).toReal 0) +
        1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsign_sum : ∑ ξ : SignAssignment r c n,
      (∏ f : Fin c × Fin n, ν f.1 (ξ f)).toReal = 1 := by
    have htsum : ∑ ξ : SignAssignment r c n, ∏ f : Fin c × Fin n, ν f.1 (ξ f) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun f _ ↦ ?_
      simpa [tsum_fintype] using (ν f.1).tsum_coe
    have hne : ∀ ξ ∈ (Finset.univ : Finset (SignAssignment r c n)),
        ∏ f : Fin c × Fin n, ν f.1 (ξ f) ≠ ⊤ := fun ξ _ ↦
      ENNReal.prod_ne_top fun f _ ↦ (ν f.1).apply_ne_top (ξ f)
    rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]
  have hmarkov : (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ then
          (randomSignedLiftPMF ν n p).toReal else 0) ≤ 1 / (n : ℝ) := by
    have hmul : ((n : ℝ) * R) *
        (∑ p : ConstraintLift r c n × SignAssignment r c n,
          if (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ then
            (randomSignedLiftPMF ν n p).toReal else 0) ≤ R := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p _ ↦ ?_).trans hexp
      split_ifs with hgt
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (selectiveTrace_nonneg A p.1 p.2 k ℓ)
    have hpos_nR : 0 < (n : ℝ) * R := mul_pos hn_pos hR
    have h1 : (∑ p : ConstraintLift r c n × SignAssignment r c n,
          if (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ then
            (randomSignedLiftPMF ν n p).toReal else 0) ≤ R / ((n : ℝ) * R) :=
      (le_div_iff₀' hpos_nR).mpr hmul
    have hsimp : R / ((n : ℝ) * R) = 1 / (n : ℝ) := by field_simp [hR.ne', hn_pos.ne']
    rwa [hsimp] at h1
  have htf_marg : (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if ¬ IsTangleFree p.1.bipartiteGraph ℓ then
          (randomSignedLiftPMF ν n p).toReal else 0) =
      ∑ H : ConstraintLift r c n,
        if ¬ IsTangleFree H.bipartiteGraph ℓ then (randomLiftPMF r c n H).toReal else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    dsimp only
    by_cases h : IsTangleFree H.bipartiteGraph ℓ
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      simp_rw [randomSignedLiftPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum, hsign_sum, mul_one]
  have htf_align : (∑ H : ConstraintLift r c n,
        @ite ℝ (¬ IsTangleFree H.bipartiteGraph ℓ) (Classical.propDecidable _)
          (randomLiftPMF r c n H).toReal 0) =
      ∑ H : ConstraintLift r c n,
        if ¬ IsTangleFree H.bipartiteGraph ℓ then (randomLiftPMF r c n H).toReal else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [htf_align, ← htf_marg]
  have hunion : (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if (n : ℝ) * R < (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k * ℓ)
        then (randomSignedLiftPMF ν n p).toReal else 0) ≤
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if ¬ IsTangleFree p.1.bipartiteGraph ℓ then
          (randomSignedLiftPMF ν n p).toReal else 0) +
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        if (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ then
          (randomSignedLiftPMF ν n p).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases htf : IsTangleFree p.1.bipartiteGraph ℓ
    · have hS_eq := selectiveTrace_eq_trace_of_isTangleFree A p.1 p.2 k ℓ htf
      have hspec_le := matrixSpectralRadius_pow_le_trace (nomadicMatrix A p.1 p.2) hk hℓ
      by_cases hgt : (n : ℝ) * R < (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k * ℓ)
      · have hSgt : (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ := by linarith
        simp [htf, hgt, hSgt]
      · simp only [hgt, ↓reduceIte]
        split_ifs <;> positivity
    · by_cases hgt : (n : ℝ) * R < (matrixSpectralRadius (nomadicMatrix A p.1 p.2)) ^ (2 * k * ℓ)
      · simp only [hgt, htf, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ if (n : ℝ) * R < selectiveTrace A p.1 p.2 k ℓ then
            (randomSignedLiftPMF ν n p).toReal else 0 := by
          split_ifs <;> positivity
        linarith
      · simp only [hgt, ↓reduceIte]
        split_ifs <;> positivity
  linarith

/-! ### Section F.3: Lemma 77 and Corollary 78 (nearly-duplicative linkages) -/

/-- In `G(C)` (for loopless atoms `A` and `k ≥ 1`), at most `2 * k` vertices have degree `≤ 1`
(only the spur endpoints `varVert s 0` can have degree `≤ 1`). -/
theorem card_degree_le_one_linkage_le {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hdiag : ∀ j i, A j i i = 0)
    (hk : 1 ≤ k) (C : Linkage A n k ℓ) [DecidableRel C.graph.Adj] :
    (Finset.univ.filter fun v : C.vertSet ↦ C.graph.degree v ≤ 1).card ≤ 2 * k := by
  classical
  have hsub : (Finset.univ.filter fun v : C.vertSet ↦ C.graph.degree v ≤ 1) ⊆
      Finset.univ.image (fun s : Fin (2 * k) ↦
        (⟨Sum.inl (C.varVert s 0), (C.mem_vertSet_iff _).mpr ⟨s, 0, Or.inl rfl⟩⟩ : C.vertSet)) := by
    intro v hv
    have hdeg1 : C.graph.degree v ≤ 1 := (Finset.mem_filter.mp hv).2
    have htwo_nbrs : ∀ w₁ w₂ : C.vertSet, w₁ ≠ w₂ → C.graph.Adj v w₁ → C.graph.Adj v w₂ →
        False := by
      intro w₁ w₂ hne h1 h2
      have hcard : 2 ≤ (C.graph.neighborFinset v).card := by
        have hpair : ({w₁, w₂} : Finset C.vertSet) ⊆ C.graph.neighborFinset v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (C.graph.mem_neighborFinset v x).mpr h1
          · rw [Finset.mem_singleton.mp hx]; exact (C.graph.mem_neighborFinset v w₂).mpr h2
        calc 2 = ({w₁, w₂} : Finset C.vertSet).card := (Finset.card_pair hne).symm
          _ ≤ (C.graph.neighborFinset v).card := Finset.card_le_card hpair
      rw [C.graph.card_neighborFinset_eq_degree] at hcard
      omega
    obtain ⟨s, t, hv_eq | hv_eq | hv_eq⟩ := (C.mem_vertSet_iff v.1).mp v.2
    · by_cases ht0 : t.1 = 0
      · refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only
        rw [hv_eq]; congr 2; exact Fin.ext (by simp [ht0])
      · exfalso
        let tprev : Fin (ℓ + 1) := ⟨t.1 - 1, by omega⟩
        let w₁ : C.vertSet := ⟨Sum.inr (C.conVert s tprev),
          (C.mem_vertSet_iff _).mpr ⟨s, tprev, Or.inr (Or.inl rfl)⟩⟩
        let w₂ : C.vertSet := ⟨Sum.inr (C.conVert s t),
          (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩⟩
        have hne : w₁ ≠ w₂ := fun h ↦ by
          have h1 := congr_arg (fun z : C.vertSet ↦ z.1) h
          dsimp [w₁, w₂] at h1
          have hgrp := congr_arg Prod.fst (Sum.inr.inj h1)
          have hnb := C.nb_var s ⟨t.1 - 1, by omega⟩
          have ht_eq : (⟨t.1 - 1, by omega⟩ : Fin ℓ).succ = t := Fin.ext (by dsimp; omega)
          rw [ht_eq] at hnb
          exact hnb hgrp
        refine htwo_nbrs w₁ w₂ hne ?_ ?_
        · rw [C.graph_adj_iff]
          refine Or.inl ⟨C.varVert s t.castSucc, C.conVert s tprev, hv_eq, rfl, ?_⟩
          have ht_eq : tprev.succ = t.castSucc := Fin.ext (by dsimp [tprev]; omega)
          rw [← ht_eq]
          exact (C.mem_edgeSet_iff _).mpr ⟨s, tprev, Or.inr rfl⟩
        · rw [C.graph_adj_iff]
          exact Or.inl ⟨C.varVert s t.castSucc, C.conVert s t, hv_eq, rfl,
            (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inl rfl⟩⟩
    · exfalso
      let w₁ : C.vertSet := ⟨Sum.inl (C.varVert s t.castSucc),
        (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩⟩
      let w₂ : C.vertSet := ⟨Sum.inl (C.varVert s t.succ),
        (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩⟩
      have hne : w₁ ≠ w₂ := fun h ↦ by
        have h1 := congr_arg (fun z : C.vertSet ↦ z.1) h
        dsimp [w₁, w₂] at h1
        have hgrp := congr_arg Prod.fst (Sum.inl.inj h1)
        have hnz := C.atom_adj s t
        rw [hgrp, hdiag] at hnz
        exact hnz rfl
      refine htwo_nbrs w₁ w₂ hne ?_ ?_
      · rw [C.graph_adj_iff]
        exact Or.inr ⟨C.conVert s t, C.varVert s t.castSucc, hv_eq, rfl,
          (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inl rfl⟩⟩
      · rw [C.graph_adj_iff]
        exact Or.inr ⟨C.conVert s t, C.varVert s t.succ, hv_eq, rfl,
          (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inr rfl⟩⟩
    · by_cases htℓ : t.1 < ℓ
      · exfalso
        let tnext : Fin (ℓ + 1) := ⟨t.1 + 1, by omega⟩
        let w₁ : C.vertSet := ⟨Sum.inr (C.conVert s t),
          (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩⟩
        let w₂ : C.vertSet := ⟨Sum.inr (C.conVert s tnext),
          (C.mem_vertSet_iff _).mpr ⟨s, tnext, Or.inr (Or.inl rfl)⟩⟩
        have hne : w₁ ≠ w₂ := fun h ↦ by
          have h1 := congr_arg (fun z : C.vertSet ↦ z.1) h
          dsimp [w₁, w₂] at h1
          have hgrp := congr_arg Prod.fst (Sum.inr.inj h1)
          exact C.nb_var s ⟨t.1, htℓ⟩ hgrp
        refine htwo_nbrs w₁ w₂ hne ?_ ?_
        · rw [C.graph_adj_iff]
          exact Or.inl ⟨C.varVert s t.succ, C.conVert s t, hv_eq, rfl,
            (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inr rfl⟩⟩
        · rw [C.graph_adj_iff]
          refine Or.inl ⟨C.varVert s t.succ, C.conVert s tnext, hv_eq, rfl, ?_⟩
          have ht_eq : tnext.castSucc = t.succ := Fin.ext rfl
          rw [← ht_eq]
          exact (C.mem_edgeSet_iff _).mpr ⟨s, tnext, Or.inl rfl⟩
      · have hk2 : 0 < 2 * k := by omega
        let s' : Fin (2 * k) := ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩
        refine Finset.mem_image.mpr ⟨s', Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only
        rw [hv_eq, C.spur_var0 s hk2]
        congr 2; apply Fin.ext; dsimp; omega
  calc (Finset.univ.filter fun v : C.vertSet ↦ C.graph.degree v ≤ 1).card
      ≤ (Finset.univ.image fun s : Fin (2 * k) ↦
          (⟨Sum.inl (C.varVert s 0), (C.mem_vertSet_iff _).mpr ⟨s, 0, Or.inl rfl⟩⟩ :
            C.vertSet)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_image_le
    _ = 2 * k := by simp

/-- **Lemma 77**: For an internally `ℓ`-tangle-free linkage `C` on loopless atoms with `k ≥ 1`,
`ℓ ≥ 4`, and `log (4k(ℓ + 1)) ≤ (ℓ / 2 - 1) / 2`, the number `w₃₊` of vertices of degree `≥ 3` in
`G(C)` satisfies `w₃₊ ≤ 10 k + 2 + 8 k (ℓ + 1) log(4k(ℓ + 1)) / (ℓ / 2 - 1)`. -/
theorem card_degree_ge_three_linkage_le {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hdiag : ∀ j i, A j i i = 0)
    (hk : 1 ≤ k) (hℓ : 4 ≤ ℓ) {C : Linkage A n k ℓ} [DecidableRel C.graph.Adj]
    (htf : C.isInternallyTangleFree)
    (hlog : Real.log ((4 * k * (ℓ + 1) : ℕ) : ℝ) ≤ (((ℓ / 2) - 1 : ℕ) : ℝ) / 2) :
    ((Finset.univ.filter fun v : C.vertSet ↦ 3 ≤ C.graph.degree v).card : ℝ) ≤
      10 * (k : ℝ) + 2 +
        2 * ((4 * k * (ℓ + 1) : ℕ) : ℝ) * Real.log ((4 * k * (ℓ + 1) : ℕ) : ℝ) /
          (((ℓ / 2) - 1 : ℕ) : ℝ) := by
  have hw_le : Fintype.card C.vertSet ≤ 4 * k * (ℓ + 1) := by
    rw [Fintype.card_coe]; exact C.card_vertSet_le
  have hw_pos : 1 ≤ Fintype.card C.vertSet := by
    rw [Fintype.card_coe]
    have hk2 : 0 < 2 * k := by omega
    exact Finset.card_pos.mpr ⟨Sum.inl (C.varVert ⟨0, hk2⟩ 0),
      (C.mem_vertSet_iff _).mpr ⟨⟨0, hk2⟩, 0, Or.inl rfl⟩⟩
  have hlog_w : Real.log (Fintype.card C.vertSet : ℝ) ≤
      Real.log ((4 * k * (ℓ + 1) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hw_pos) (by exact_mod_cast hw_le)
  have hbase := card_degree_ge_three_of_tangleFree C.graph (C.graph_connected hk) hℓ
    ((C.isInternallyTangleFree_iff).mp htf) (hlog_w.trans hlog)
  have hw1 : ((Finset.univ.filter fun v : C.vertSet ↦ C.graph.degree v ≤ 1).card : ℝ) ≤
      2 * (k : ℝ) := by
    exact_mod_cast card_degree_le_one_linkage_le hdiag hk C
  have hdiv : ((Fintype.card C.vertSet / (ℓ + 1) + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) + 1 := by
    have hnat : Fintype.card C.vertSet / (ℓ + 1) ≤ 4 * k := by
      have h1 : Fintype.card C.vertSet / (ℓ + 1) ≤ (4 * k * (ℓ + 1)) / (ℓ + 1) :=
        Nat.div_le_div_right hw_le
      rwa [Nat.mul_div_cancel _ (Nat.succ_pos ℓ)] at h1
    have : Fintype.card C.vertSet / (ℓ + 1) + 1 ≤ 4 * k + 1 := by omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (((ℓ / 2) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < ℓ / 2 - 1 by omega)
  have hlog_nn : 0 ≤ Real.log (Fintype.card C.vertSet : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hw_pos)
  have hterm : 2 * (Fintype.card C.vertSet : ℝ) * Real.log (Fintype.card C.vertSet : ℝ) /
      (((ℓ / 2) - 1 : ℕ) : ℝ) ≤
      2 * ((4 * k * (ℓ + 1) : ℕ) : ℝ) * Real.log ((4 * k * (ℓ + 1) : ℕ) : ℝ) /
        (((ℓ / 2) - 1 : ℕ) : ℝ) := by
    have hleR : (Fintype.card C.vertSet : ℝ) ≤ ((4 * k * (ℓ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hw_le
    gcongr
  linarith

/-- Helper: quotient and remainder of `j - 1` vs `j` modulo `m + 1`. -/
private theorem div_mod_pred_of_mod_eq_zero {j m : ℕ} (hj : j ≠ 0) (hmod : j % (m + 1) = 0) :
    j / (m + 1) = (j - 1) / (m + 1) + 1 ∧ (j - 1) % (m + 1) = m := by
  have hm : 0 < m + 1 := Nat.succ_pos m
  set q := (j - 1) / (m + 1)
  set r := (j - 1) % (m + 1)
  have hqr : (m + 1) * q + r = j - 1 := Nat.div_add_mod (j - 1) (m + 1)
  have hrlt : r < m + 1 := Nat.mod_lt (j - 1) hm
  have hj_eq : j = (m + 1) * q + (r + 1) := by omega
  have hr_eq : r = m := by
    by_contra hne
    have hr1 : r + 1 < m + 1 := by omega
    have hmod' : j % (m + 1) = r + 1 := by
      rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
    omega
  refine ⟨?_, hr_eq⟩
  have hj_mul : j = (m + 1) * (q + 1) := by rw [hj_eq, hr_eq]; ring
  rw [hj_mul, Nat.mul_div_right _ hm]

private theorem div_mod_pred_of_mod_ne_zero {j m : ℕ} (hj : j ≠ 0) (hmod : j % (m + 1) ≠ 0) :
    j / (m + 1) = (j - 1) / (m + 1) ∧ j % (m + 1) = (j - 1) % (m + 1) + 1 := by
  have hm : 0 < m + 1 := Nat.succ_pos m
  set q := (j - 1) / (m + 1)
  set r := (j - 1) % (m + 1)
  have hqr : (m + 1) * q + r = j - 1 := Nat.div_add_mod (j - 1) (m + 1)
  have hrlt : r < m + 1 := Nat.mod_lt (j - 1) hm
  have hj_eq : j = (m + 1) * q + (r + 1) := by omega
  have hr1 : r + 1 < m + 1 := by
    by_contra hge
    have hr_eq : r = m := by omega
    have hj_mul : j = (m + 1) * (q + 1) := by rw [hj_eq, hr_eq]; ring
    exact hmod (by rw [hj_mul, Nat.mul_mod_right])
  exact ⟨by rw [hj_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt hr1, add_zero],
    by rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]⟩

/-- **Corollary 78**: For any valid, singleton-free linkage `C` on loopless atoms with `k ≥ 1`,
`|V(C)| - 1 ≤ 2k(ℓ + 1) + r² · w₃₊`, where `w₃₊` is the number of degree-`≥ 3` vertices in
`G(C)`. -/
theorem card_vertSet_le_of_valid_singletonFree {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hdiag : ∀ j i, A j i i = 0)
    (hk : 1 ≤ k) {C : Linkage A n k ℓ} [DecidableRel C.graph.Adj]
    (hval : C.isValid) (hsf : C.isSingletonFree) :
    C.vertSet.card - 1 ≤
      2 * k * (ℓ + 1) +
        r * r * (Finset.univ.filter fun v : C.vertSet ↦ 3 ≤ C.graph.degree v).card := by
  classical
  let N := 2 * k * (ℓ + 1)
  have hdiv_lt : ∀ a : ℕ, a < N → a / (ℓ + 1) < 2 * k := fun a ha ↦ by
    have hmul : a < (ℓ + 1) * (2 * k) := by dsimp [N] at ha; linarith
    exact Nat.div_lt_of_lt_mul hmul
  let idxToPair (m : Fin N) : Fin (2 * k) × Fin (ℓ + 1) :=
    (⟨m.1 / (ℓ + 1), hdiv_lt m.1 m.isLt⟩,
     ⟨m.1 % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩)
  let pairToIdx (s : Fin (2 * k)) (t : Fin (ℓ + 1)) : Fin N :=
    ⟨s.1 * (ℓ + 1) + t.1, by
      have h1 : s.1 + 1 ≤ 2 * k := s.isLt
      have h2 : t.1 < ℓ + 1 := t.isLt
      dsimp [N]; nlinarith⟩
  have hidx_pair : ∀ (s : Fin (2 * k)) (t : Fin (ℓ + 1)), idxToPair (pairToIdx s t) = (s, t) := by
    intro s t
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp [idxToPair, pairToIdx]
      rw [mul_comm s.1 (ℓ + 1), Nat.mul_add_div (Nat.succ_pos ℓ), Nat.div_eq_of_lt t.isLt, add_zero]
    · dsimp [idxToPair, pairToIdx]
      rw [mul_comm s.1 (ℓ + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  let key (m : Fin N) : (Fin c × Fin n) × Sym2 (Fin r × Fin n) :=
    let p := idxToPair m
    (C.conVert p.1 p.2, s(C.varVert p.1 p.2.castSucc, C.varVert p.1 p.2.succ))
  let isUndup (m : Fin N) : Prop := ∀ m' : Fin N, key m' = key m → m' = m
  let isFirst (m : Fin N) : Prop := ∀ m' : Fin N, m'.1 < m.1 → key m' ≠ key m
  let U := Finset.univ.filter isUndup
  let F := Finset.univ.filter isFirst
  have hU_le : U.card ≤
      r * r * (Finset.univ.filter fun v : C.vertSet ↦ 3 ≤ C.graph.degree v).card := by
    let W3 := Finset.univ.filter fun v : C.vertSet ↦ 3 ≤ C.graph.degree v
    have hmap_in_W3 : ∀ m ∈ U,
        (⟨Sum.inr (C.conVert (idxToPair m).1 (idxToPair m).2),
          (C.mem_vertSet_iff _).mpr ⟨_, _, Or.inr (Or.inl rfl)⟩⟩ : C.vertSet) ∈ W3 := by
      intro m hm
      have hundup : isUndup m := (Finset.mem_filter.mp hm).2
      let p := idxToPair m
      let f := C.conVert p.1 p.2
      have hcard_ne1 := (C.isSingletonFree_iff).mp hsf f
      let S_f := Finset.univ.filter fun q : Fin (2 * k) × Fin (ℓ + 1) ↦ C.conVert q.1 q.2 = f
      have hp_in : p ∈ S_f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_gt1 : 1 < S_f.card := by
        have hpos := Finset.card_pos.mpr ⟨p, hp_in⟩
        change S_f.card ≠ 1 at hcard_ne1
        omega
      obtain ⟨q, hq_in, hq_ne⟩ := Finset.exists_mem_ne hcard_gt1 p
      have hq_f : C.conVert q.1 q.2 = f := (Finset.mem_filter.mp hq_in).2
      let m' : Fin N := pairToIdx q.1 q.2
      have hm'_pair : idxToPair m' = q := hidx_pair q.1 q.2
      have hm'_ne : m' ≠ m := fun heq ↦ hq_ne (hm'_pair.symm.trans (congr_arg idxToPair heq))
      have hkey_ne : key m' ≠ key m := fun h ↦ hm'_ne (hundup m' h)
      have hpair_ne : s(C.varVert q.1 q.2.castSucc, C.varVert q.1 q.2.succ) ≠
          s(C.varVert p.1 p.2.castSucc, C.varVert p.1 p.2.succ) := fun h ↦
        hkey_ne (Prod.ext (by simp [key, hm'_pair, hq_f, f, p]) (by simpa [key, hm'_pair] using h))
      let vf : C.vertSet := ⟨Sum.inr f, (C.mem_vertSet_iff _).mpr ⟨p.1, p.2, Or.inr (Or.inl rfl)⟩⟩
      let a₁ : C.vertSet := ⟨Sum.inl (C.varVert p.1 p.2.castSucc),
        (C.mem_vertSet_iff _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩
      let a₂ : C.vertSet := ⟨Sum.inl (C.varVert p.1 p.2.succ),
        (C.mem_vertSet_iff _).mpr ⟨p.1, p.2, Or.inr (Or.inr rfl)⟩⟩
      let b₁ : C.vertSet := ⟨Sum.inl (C.varVert q.1 q.2.castSucc),
        (C.mem_vertSet_iff _).mpr ⟨q.1, q.2, Or.inl rfl⟩⟩
      let b₂ : C.vertSet := ⟨Sum.inl (C.varVert q.1 q.2.succ),
        (C.mem_vertSet_iff _).mpr ⟨q.1, q.2, Or.inr (Or.inr rfl)⟩⟩
      have ha_ne : a₁ ≠ a₂ := fun h ↦ by
        have h1 := congr_arg Prod.fst (Sum.inl.inj (congr_arg Subtype.val h))
        have hnz := C.atom_adj p.1 p.2; rw [h1, hdiag] at hnz; exact hnz rfl
      have hb_ne : b₁ ≠ b₂ := fun h ↦ by
        have h1 := congr_arg Prod.fst (Sum.inl.inj (congr_arg Subtype.val h))
        have hnz := C.atom_adj q.1 q.2; rw [h1, hdiag] at hnz; exact hnz rfl
      have hex3 : b₁ ∉ ({a₁, a₂} : Finset C.vertSet) ∨ b₂ ∉ ({a₁, a₂} : Finset C.vertSet) := by
        by_contra hboth
        push Not at hboth
        rcases Finset.mem_insert.mp hboth.1 with h1 | h1
        · rcases Finset.mem_insert.mp hboth.2 with h2 | h2
          · exact hb_ne (h1.trans h2.symm)
          · have h2' := Finset.mem_singleton.mp h2
            apply hpair_ne
            rw [Sum.inl.inj (congr_arg Subtype.val h1), Sum.inl.inj (congr_arg Subtype.val h2')]
        · have h1' := Finset.mem_singleton.mp h1
          rcases Finset.mem_insert.mp hboth.2 with h2 | h2
          · apply hpair_ne
            rw [Sum.inl.inj (congr_arg Subtype.val h1'), Sum.inl.inj (congr_arg Subtype.val h2),
              Sym2.eq_swap]
          · exact hb_ne (h1'.trans (Finset.mem_singleton.mp h2).symm)
      have hadj : ∀ x ∈ ({a₁, a₂, b₁, b₂} : Finset C.vertSet), C.graph.Adj vf x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [C.graph_adj_iff]
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨f, _, rfl, rfl, (C.mem_edgeSet_iff _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩
        · exact Or.inr ⟨f, _, rfl, rfl, (C.mem_edgeSet_iff _).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩
        · exact Or.inr ⟨f, _, rfl, rfl,
            hq_f ▸ (C.mem_edgeSet_iff _).mpr ⟨q.1, q.2, Or.inl rfl⟩⟩
        · exact Or.inr ⟨f, _, rfl, rfl,
            hq_f ▸ (C.mem_edgeSet_iff _).mpr ⟨q.1, q.2, Or.inr rfl⟩⟩
      have hdeg3 : 3 ≤ C.graph.degree vf := by
        rw [← C.graph.card_neighborFinset_eq_degree]
        rcases hex3 with hnot | hnot
        · have hsub3 : insert b₁ ({a₁, a₂} : Finset C.vertSet) ⊆ C.graph.neighborFinset vf := by
            intro x hx; rw [C.graph.mem_neighborFinset]
            exact hadj x (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          calc 3 = (insert b₁ ({a₁, a₂} : Finset C.vertSet)).card := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_pair ha_ne]
            _ ≤ (C.graph.neighborFinset vf).card := Finset.card_le_card hsub3
        · have hsub3 : insert b₂ ({a₁, a₂} : Finset C.vertSet) ⊆ C.graph.neighborFinset vf := by
            intro x hx; rw [C.graph.mem_neighborFinset]
            exact hadj x (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          calc 3 = (insert b₂ ({a₁, a₂} : Finset C.vertSet)).card := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_pair ha_ne]
            _ ≤ (C.graph.neighborFinset vf).card := Finset.card_le_card hsub3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg3⟩
    let encU (m : Fin N) : C.vertSet × Fin r × Fin r :=
      let p := idxToPair m
      (⟨Sum.inr (C.conVert p.1 p.2), (C.mem_vertSet_iff _).mpr ⟨p.1, p.2, Or.inr (Or.inl rfl)⟩⟩,
       (C.varVert p.1 p.2.castSucc).1, (C.varVert p.1 p.2.succ).1)
    have henc_inj : Set.InjOn encU (U : Set (Fin N)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hcon : C.conVert (idxToPair m₁).1 (idxToPair m₁).2 =
          C.conVert (idxToPair m₂).1 (idxToPair m₂).2 :=
        Sum.inr.inj (congr_arg Subtype.val (congr_arg Prod.fst heq))
      have hi1 : (C.varVert (idxToPair m₁).1 (idxToPair m₁).2.castSucc).1 =
          (C.varVert (idxToPair m₂).1 (idxToPair m₂).2.castSucc).1 :=
        congr_arg (fun x ↦ x.2.1) heq
      have hi2 : (C.varVert (idxToPair m₁).1 (idxToPair m₁).2.succ).1 =
          (C.varVert (idxToPair m₂).1 (idxToPair m₂).2.succ).1 :=
        congr_arg (fun x ↦ x.2.2) heq
      have hv1 : C.varVert (idxToPair m₁).1 (idxToPair m₁).2.castSucc =
          C.varVert (idxToPair m₂).1 (idxToPair m₂).2.castSucc := by
        refine Prod.ext hi1 ?_
        have hvalid := (isValidBipartiteEdgeSet_iff C.edgeSet).mp ((C.isValid_iff).mp hval)
        exact (hvalid _ ((C.mem_edgeSet_iff _).mpr ⟨_, _, Or.inl rfl⟩)
          _ ((C.mem_edgeSet_iff _).mpr ⟨_, _, Or.inl rfl⟩)).2 ⟨hcon, hi1⟩
      have hv2 : C.varVert (idxToPair m₁).1 (idxToPair m₁).2.succ =
          C.varVert (idxToPair m₂).1 (idxToPair m₂).2.succ := by
        refine Prod.ext hi2 ?_
        have hvalid := (isValidBipartiteEdgeSet_iff C.edgeSet).mp ((C.isValid_iff).mp hval)
        exact (hvalid _ ((C.mem_edgeSet_iff _).mpr ⟨_, _, Or.inr rfl⟩)
          _ ((C.mem_edgeSet_iff _).mpr ⟨_, _, Or.inr rfl⟩)).2 ⟨hcon, hi2⟩
      exact (Finset.mem_filter.mp hm₂).2 m₁ (Prod.ext hcon (by simp only [key, hv1, hv2]))
    have hsub_prod : U.image encU ⊆ W3 ×ˢ (Finset.univ : Finset (Fin r)) ×ˢ Finset.univ := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨hmap_in_W3 m hm, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩⟩
    calc U.card = (U.image encU).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ (W3 ×ˢ (Finset.univ : Finset (Fin r)) ×ˢ Finset.univ).card :=
          Finset.card_le_card hsub_prod
      _ = r * r * W3.card := by simp [Finset.card_product]; ring
  have hF_le : 2 * F.card ≤ N + U.card := by
    let FU : Finset (Fin N) := F \ U
    have hsecond : ∀ m ∈ FU, ∃ m' : Fin N, m' ∉ F ∧ key m' = key m := by
      intro m hm
      have hmF : isFirst m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
      have hmNotU : ¬ isUndup m := fun hu ↦
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      unfold isUndup at hmNotU
      push Not at hmNotU
      obtain ⟨m', hm'_key, hm'_ne⟩ := hmNotU
      have hm'_gt : m.1 < m'.1 := by
        by_contra hle
        have hlt : m'.1 < m.1 := lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ hm'_ne (Fin.ext h))
        exact hmF m' hlt hm'_key
      refine ⟨m', fun hF' ↦ (Finset.mem_filter.mp hF').2 m hm'_gt hm'_key.symm, hm'_key⟩
    have hinj_sec : FU.card ≤ (Finset.univ \ F).card := by
      let f : Fin N → Fin N := fun m ↦
        if h : m ∈ FU then Classical.choose (hsecond m h) else m
      have hmaps : FU.image f ⊆ Finset.univ \ F := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        simp only [f, hm, ↓reduceDIte]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hsecond m hm)).1⟩
      have hinj : Set.InjOn f (FU : Set (Fin N)) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hm₁' : m₁ ∈ FU := Finset.mem_coe.mp hm₁
        have hm₂' : m₂ ∈ FU := Finset.mem_coe.mp hm₂
        simp only [f, hm₁', hm₂', ↓reduceDIte] at heq
        have hk1 := (Classical.choose_spec (hsecond m₁ hm₁')).2
        have hk2 := (Classical.choose_spec (hsecond m₂ hm₂')).2
        have hkeq : key m₁ = key m₂ := hk1.symm.trans (heq ▸ hk2)
        have hf1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm₁').1).2
        have hf2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm₂').1).2
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · exact hf2 m₁ hlt hkeq
        · exact hf1 m₂ hgt hkeq.symm
      calc FU.card = (FU.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ \ F).card := Finset.card_le_card hmaps
    have hFU : F.card ≤ FU.card + U.card := by
      have hsub : F ⊆ FU ∪ U := fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact Finset.mem_union_right _ hxU
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcompl : F.card + (Finset.univ \ F).card = N := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hle : F.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ F
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    omega
  have hV_le : C.vertSet.card ≤ 1 + 2 * F.card := by
    let conImg := F.image fun m ↦
      (Sum.inr (C.conVert (idxToPair m).1 (idxToPair m).2) : ConstraintVertex r c n)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    let initV : ConstraintVertex r c n := Sum.inl (C.varVert ⟨0, by omega⟩ 0)
    let varPrefix (j : ℕ) : Finset (ConstraintVertex r c n) :=
      insert initV ((Finset.univ.filter fun m : Fin N ↦ m.1 < j).biUnion fun m ↦
        {Sum.inl (C.varVert (idxToPair m).1 (idxToPair m).2.castSucc),
         Sum.inl (C.varVert (idxToPair m).1 (idxToPair m).2.succ)})
    have hstep_var : ∀ (j : ℕ) (hj : j < N),
        (varPrefix (j + 1)).card ≤ (varPrefix j).card +
          if isFirst ⟨j, hj⟩ then 1 else 0 := by
      intro j hj
      let m : Fin N := ⟨j, hj⟩
      let v1 : ConstraintVertex r c n :=
        Sum.inl (C.varVert (idxToPair m).1 (idxToPair m).2.castSucc)
      let v2 : ConstraintVertex r c n :=
        Sum.inl (C.varVert (idxToPair m).1 (idxToPair m).2.succ)
      have hvp_eq : varPrefix (j + 1) = insert v1 (insert v2 (varPrefix j)) := by
        ext x
        simp only [varPrefix, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨m', hm', hx⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · by_cases hmj : m'.1 = j
            · have hm_eq : m' = m := Fin.ext hmj
              rw [hm_eq] at hx
              rcases hx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr ⟨m', by omega, hx⟩))
        · rintro (rfl | rfl | rfl | ⟨m', hm', hx⟩)
          · exact Or.inr ⟨m, by dsimp [m]; omega, Or.inl rfl⟩
          · exact Or.inr ⟨m, by dsimp [m]; omega, Or.inr rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m', by omega, hx⟩
      have hv1_in : v1 ∈ varPrefix j := by
        by_cases hj0 : j = 0
        · have : v1 = initV := by
            simp only [v1, initV, idxToPair, m, hj0]
            congr 2; apply Fin.ext; simp
          rw [this]; exact Finset.mem_insert_self _ _
        · let mprev : Fin N := ⟨j - 1, by omega⟩
          have hv1_eq : v1 = Sum.inl (C.varVert (idxToPair mprev).1 (idxToPair mprev).2.succ) := by
            dsimp [v1, idxToPair, m, mprev]
            congr 1
            by_cases hmod : j % (ℓ + 1) = 0
            · obtain ⟨hdiv, hrem⟩ := div_mod_pred_of_mod_eq_zero hj0 hmod
              have hk2 : 0 < 2 * k := by omega
              have hsp := C.spur_var0 ⟨(j - 1) / (ℓ + 1), hdiv_lt (j - 1) (by omega)⟩ hk2
              have hmod2 : ((j - 1) / (ℓ + 1) + 1) % (2 * k) = j / (ℓ + 1) := by
                rw [← hdiv]
                exact Nat.mod_eq_of_lt (hdiv_lt j hj)
              have hfin1 : (⟨j / (ℓ + 1), hdiv_lt j hj⟩ : Fin (2 * k)) =
                  ⟨((j - 1) / (ℓ + 1) + 1) % (2 * k), Nat.mod_lt _ hk2⟩ := Fin.ext hmod2.symm
              have hfin2 : (⟨j % (ℓ + 1), by
                  have := Nat.mod_lt j (Nat.succ_pos ℓ); omega⟩ : Fin (ℓ + 2)) = 0 := Fin.ext hmod
              have hfin3 : (⟨(j - 1) % (ℓ + 1) + 1, by
                  have := Nat.mod_lt (j - 1) (Nat.succ_pos ℓ); omega⟩ : Fin (ℓ + 2)) =
                  ⟨ℓ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2, hfin3, hsp]
            · obtain ⟨hdiv, hrem⟩ := div_mod_pred_of_mod_ne_zero hj0 hmod
              have hfin1 : (⟨j / (ℓ + 1), hdiv_lt j hj⟩ : Fin (2 * k)) =
                  ⟨(j - 1) / (ℓ + 1), hdiv_lt (j - 1) (by omega)⟩ := Fin.ext hdiv
              have hfin2 : (⟨j % (ℓ + 1), by
                  have := Nat.mod_lt j (by omega : 0 < ℓ + 1); omega⟩ : Fin (ℓ + 2)) =
                  ⟨(j - 1) % (ℓ + 1) + 1, by
                    have := Nat.mod_lt (j - 1) (by omega : 0 < ℓ + 1); omega⟩ := Fin.ext hrem
              rw [hfin1, hfin2]
          rw [hv1_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨mprev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mprev]; omega⟩,
              by simp⟩)
      rw [hvp_eq, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hv1_in)]
      by_cases hf : isFirst m
      · simp only [m, hf, ↓reduceIte]
        exact Finset.card_insert_le v2 (varPrefix j)
      · simp only [m, hf, ↓reduceIte, add_zero]
        unfold isFirst at hf
        push Not at hf
        obtain ⟨m', hm'_lt, hm'_key⟩ := hf
        have hsym : s(C.varVert (idxToPair m').1 (idxToPair m').2.castSucc,
            C.varVert (idxToPair m').1 (idxToPair m').2.succ) =
            s(C.varVert (idxToPair m).1 (idxToPair m).2.castSucc,
              C.varVert (idxToPair m).1 (idxToPair m).2.succ) := congr_arg Prod.snd hm'_key
        have hv2_mem : v2 ∈ varPrefix j := by
          have hm'_in : m' ∈ Finset.univ.filter fun q : Fin N ↦ q.1 < j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'_lt⟩
          rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m', hm'_in, by
              simp [v2, ← h2]⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m', hm'_in, by
              simp [v2, ← h1]⟩)
        rw [Finset.insert_eq_of_mem hv2_mem]
    have hvar_card : (varPrefix N).card ≤ 1 + F.card := by
      have hind : ∀ j : ℕ, j ≤ N →
          (varPrefix j).card ≤
            1 + (Finset.univ.filter fun m : Fin N ↦ m.1 < j ∧ isFirst m).card := by
        intro j hj
        induction j with
        | zero =>
            have h0 : varPrefix 0 = {initV} := by ext x; simp [varPrefix]
            simp [h0]
        | succ j ih =>
            have h1 := hstep_var j (by omega)
            have h2 := ih (by omega)
            have hfilt : (Finset.univ.filter fun m : Fin N ↦ m.1 < j + 1 ∧ isFirst m).card =
                (Finset.univ.filter fun m : Fin N ↦ m.1 < j ∧ isFirst m).card +
                  if isFirst ⟨j, by omega⟩ then 1 else 0 := by
              by_cases hf : isFirst ⟨j, by omega⟩
              · have heq : (Finset.univ.filter fun m : Fin N ↦ m.1 < j + 1 ∧ isFirst m) =
                    insert ⟨j, by omega⟩
                      (Finset.univ.filter fun m : Fin N ↦ m.1 < j ∧ isFirst m) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]
                  constructor
                  · rintro ⟨hlt, hfm⟩
                    by_cases hmj : m.1 = j
                    · exact Or.inl hmj
                    · exact Or.inr ⟨by omega, hfm⟩
                  · rintro (hmj | ⟨hlt, hfm⟩)
                    · refine ⟨by omega, ?_⟩
                      have : m = ⟨j, by omega⟩ := Fin.ext hmj
                      rwa [this]
                    · exact ⟨by omega, hfm⟩
                rw [heq, Finset.card_insert_of_notMem (by simp),
                  ite_eq_left_iff.mpr fun h ↦ absurd hf h]
              · have heq : (Finset.univ.filter fun m : Fin N ↦ m.1 < j + 1 ∧ isFirst m) =
                    Finset.univ.filter fun m : Fin N ↦ m.1 < j ∧ isFirst m := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hlt, hfm⟩
                    have hne : m.1 ≠ j := fun h ↦ hf (by
                      have : (⟨j, by omega⟩ : Fin N) = m := Fin.ext h.symm
                      rwa [this])
                    exact ⟨by omega, hfm⟩
                  · rintro ⟨hlt, hfm⟩; exact ⟨by omega, hfm⟩
                rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hf, add_zero]
            omega
      have hN := hind N le_rfl
      have hfiltN : (Finset.univ.filter fun m : Fin N ↦ m.1 < N ∧ isFirst m) = F := by
        ext m; simp [F]
      rwa [hfiltN] at hN
    have hV_sub : C.vertSet ⊆ varPrefix N ∪ conImg := by
      intro v hv
      obtain ⟨s, t, rfl | rfl | rfl⟩ := (C.mem_vertSet_iff v).mp hv
      · let m : Fin N := pairToIdx s t
        have hm_pair : idxToPair m = (s, t) := hidx_pair s t
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, by simp [hm_pair]⟩))
      · let m₀ : Fin N := pairToIdx s t
        have hm₀_pair : idxToPair m₀ = (s, t) := hidx_pair s t
        let Ssame := Finset.univ.filter fun m : Fin N ↦ key m = key m₀
        have hSne : Ssame.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let mMin := Ssame.min' hSne
        have hmMin_key : key mMin = key m₀ :=
          (Finset.mem_filter.mp (Finset.min'_mem Ssame hSne)).2
        have hmMin_F : mMin ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m' hlt hkeq ↦ ?_⟩
          have hm'_in : m' ∈ Ssame :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq.trans hmMin_key⟩
          have hle : mMin ≤ m' := Finset.min'_le Ssame m' hm'_in
          exact not_le_of_gt hlt hle
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨mMin, hmMin_F, ?_⟩)
        have hcon := congr_arg Prod.fst hmMin_key
        simpa [key, hm₀_pair] using hcon
      · let m : Fin N := pairToIdx s t
        have hm_pair : idxToPair m = (s, t) := hidx_pair s t
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, by simp [hm_pair]⟩))
    calc C.vertSet.card ≤ (varPrefix N ∪ conImg).card := Finset.card_le_card hV_sub
      _ ≤ (varPrefix N).card + conImg.card := Finset.card_union_le _ _
      _ ≤ (1 + F.card) + F.card := Nat.add_le_add hvar_card Finset.card_image_le
      _ = 1 + 2 * F.card := by omega
  omega

end Papers.lipics_stacs_2020_50
