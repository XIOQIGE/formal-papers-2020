module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Meister, Simon C. Benjamin, Earl T.
   Campbell, "Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
   Combination of Unitaries", arXiv:2007.11624, https://arxiv.org/abs/2007.11624, DOI:
   https://doi.org/10.22331/q-2022-02-02-637. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2007_11624.Circuit
public import Papers.arxiv_2007_11624.Defs
public import Papers.arxiv_2007_11624.ErrorBounds
public import Papers.arxiv_2007_11624.ErrorScaling
public import Papers.arxiv_2007_11624.GateConstruction
public import Papers.arxiv_2007_11624.Greedy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Modified Truncation Error and Complexity Bounds: Lemma 8 and Corollaries 9–10 (`arXiv:2007.11624`)

This module formalizes **Lemma 8** (`lemma:error_bound_eps_L`, `main.tex:1180–1187`),
**Corollary 9** (`coroll:modified_complexity`, `main.tex:1189–1197`), and **Corollary 10**
(`coroll:total_error_complexity`, `main.tex:246–250, 1199–1207`) of Meister, Benjamin, and Campbell
(`arXiv:2007.11624`), together with an end-to-end operator-error corollary and a concrete 2-term
non-commuting Pauli Hamiltonian witness (`pauliTwoTerm_joint_witness`).
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators
open Filter Asymptotics

section LemmaErrorBoundEpsL

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- Minimum achievable single-step error bound `ε_{L_vec}` over all truncations of cost `≤ C`
(`lemma:error_bound_eps_L`, `main.tex:1180–1187`). -/
noncomputable def LCUHamiltonian.minErrorBound (H : LCUHamiltonian ℋ L) (C : ℕ) : ℝ :=
  sInf { x : ℝ | ∃ τ : Truncation L, τ.cost ≤ C ∧ x = H.errorBound τ }

/-- Build a truncation supported on `Fin C` from a prefix vector `f : Fin C → Fin (L + 1)`. -/
private noncomputable def truncOfPrefix (L C : ℕ) (f : Fin C → Fin (L + 1)) : Truncation L where
  entry := by
    classical
    exact Finsupp.onFinset (Finset.range C)
      (fun k ↦ if hk : k < C then (f ⟨k, hk⟩ : ℕ) else 0)
      (fun k hk ↦ by
        simp only [Finset.mem_range]
        by_contra h
        simp [h] at hk)
  le_bound k := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs with hk
    · exact Nat.le_of_lt_succ (f ⟨k, hk⟩).2
    · exact Nat.zero_le L

private theorem truncOfPrefix_entry (L C : ℕ) (f : Fin C → Fin (L + 1)) (k : ℕ) :
    (truncOfPrefix L C f).entry k = if hk : k < C then (f ⟨k, hk⟩ : ℕ) else 0 := by
  classical
  simp [truncOfPrefix]

/-- The set of error bounds achievable with cost `≤ C` is finite and nonempty, so `minErrorBound`
is attained by an actual truncation `τ` with `τ.cost ≤ C`. -/
theorem LCUHamiltonian.exists_minErrorBound_attained (H : LCUHamiltonian ℋ L) (C : ℕ) :
    ∃ τ : Truncation L, τ.cost ≤ C ∧ H.errorBound τ = H.minErrorBound C := by
  classical
  set S : Set ℝ := { x : ℝ | ∃ τ : Truncation L, τ.cost ≤ C ∧ x = H.errorBound τ }
  have hS_ne : S.Nonempty := ⟨H.errorBound (Truncation.zero L),
    ⟨Truncation.zero L, by simp, rfl⟩⟩
  have hS_fin : S.Finite := by
    set F : Set (Fin C → Fin (L + 1)) := Set.univ
    have hsub : S ⊆ (fun f : Fin C → Fin (L + 1) ↦ H.errorBound (truncOfPrefix L C f)) '' F := by
      rintro x ⟨τ, hcost, rfl⟩
      let f : Fin C → Fin (L + 1) := fun j ↦ ⟨τ.entry j.1, Nat.lt_succ_of_le (τ.le_bound j.1)⟩
      refine ⟨f, Set.mem_univ f, ?_⟩
      have hact : (truncOfPrefix L C f).activeOrder = τ.activeOrder := by
        have hact_le : τ.activeOrder ≤ C := le_trans τ.activeOrder_le_cost hcost
        apply le_antisymm
        · refine Truncation.activeOrder_le_of_entry_eq_zero ?_
          rw [truncOfPrefix_entry]
          split_ifs with hlt
          · exact τ.entry_activeOrder
          · rfl
        · by_contra hlt
          push Not at hlt
          have h0 := (truncOfPrefix L C f).entry_activeOrder
          have hltC : (truncOfPrefix L C f).activeOrder < C := lt_of_lt_of_le hlt hact_le
          simp only [truncOfPrefix_entry, hltC, dite_true] at h0
          have hpos := τ.pos_of_lt_activeOrder hlt
          exact absurd h0 (Nat.ne_of_gt hpos)
      dsimp only
      rw [H.errorBound_eq, H.errorBound_eq]
      congr 1
      rw [H.normConst_eq_sum_range _ _ le_rfl, H.normConst_eq_sum_range _ _ le_rfl, hact]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1
      rw [H.weightProd_eq, H.weightProd_eq]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjC : j < C := by
        have h1 := Finset.mem_range.mp hk
        have h2 := Finset.mem_range.mp hj
        have h3 := le_trans τ.activeOrder_le_cost hcost
        omega
      simp only [truncOfPrefix_entry, hjC, dite_true, f]
    exact (Set.finite_univ.image _).subset hsub
  let T : Finset ℝ := hS_fin.toFinset
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hS_ne
    exact ⟨x, (hS_fin.mem_toFinset).mpr hx⟩
  have hmin_mem : T.min' hT_ne ∈ S := (hS_fin.mem_toFinset).mp (Finset.min'_mem T hT_ne)
  have hmin_eq : sInf S = T.min' hT_ne := by
    apply le_antisymm
    · exact csInf_le ⟨T.min' hT_ne, fun x hx ↦ Finset.min'_le T x ((hS_fin.mem_toFinset).mpr hx)⟩
        hmin_mem
    · exact le_csInf hS_ne fun x hx ↦ Finset.min'_le T x ((hS_fin.mem_toFinset).mpr hx)
  have hmem : sInf S ∈ S := hmin_eq ▸ hmin_mem
  obtain ⟨τ, hcost, hτ⟩ := hmem
  exact ⟨τ, hcost, hτ.symm⟩

/-- For every truncation `τ` with `τ.cost ≤ C`, `minErrorBound H C ≤ H.errorBound τ`. -/
theorem LCUHamiltonian.minErrorBound_le (H : LCUHamiltonian ℋ L) (hL : 0 < L) {C : ℕ}
    {τ : Truncation L} (hcost : τ.cost ≤ C) :
    H.minErrorBound C ≤ H.errorBound τ := by
  refine csInf_le ?_ ⟨τ, hcost, rfl⟩
  refine ⟨0, ?_⟩
  rintro x ⟨σ, _, rfl⟩
  exact H.errorBound_nonneg hL σ

/-- Universal lower bound on `H.errorBound τ`: for every `τ` with `τ.cost ≤ C`,
`fullErrorBound C ≤ H.errorBound τ`. -/
theorem LCUHamiltonian.fullErrorBound_le_errorBound (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {C : ℕ} {τ : Truncation L} (hcost : τ.cost ≤ C) :
    LCUHamiltonian.fullErrorBound C ≤ H.errorBound τ := by
  rw [LCUHamiltonian.fullErrorBound_eq, H.errorBound_eq]
  have hle : τ.activeOrder ≤ C := le_trans τ.activeOrder_le_cost hcost
  rw [H.normConst_eq_sum_range τ H.timeStepInfty hle]
  have hsum_le : ∑ k ∈ Finset.range (C + 1),
      (H.timeStepInfty ^ k / (k.factorial : ℝ)) * H.weightProd τ k ≤
      ∑ k ∈ Finset.range (C + 1), (Real.log 2) ^ k / (k.factorial : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcoeff_nn : 0 ≤ H.timeStepInfty ^ k / (k.factorial : ℝ) :=
      div_nonneg (pow_nonneg (le_of_lt (H.timeStepInfty_pos hL)) k) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (H.weightProd_le_pow τ k) hcoeff_nn
    have h2 : (H.timeStepInfty ^ k / (k.factorial : ℝ)) * H.totalWeight ^ k =
        (Real.log 2) ^ k / (k.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow, H.timeStepInfty_mul_totalWeight hL]
    linarith
  linarith

/-- Strict lower bound for every multi-term Hamiltonian (`2 ≤ L`) and positive budget (`1 ≤ C`):
every truncation `τ` with `τ.cost ≤ C` satisfies `fullErrorBound C < H.errorBound τ`. -/
theorem LCUHamiltonian.fullErrorBound_lt_errorBound (H : LCUHamiltonian ℋ L) (hL : 2 ≤ L)
    {C : ℕ} (hC : 1 ≤ C) {τ : Truncation L} (hcost : τ.cost ≤ C) :
    LCUHamiltonian.fullErrorBound C < H.errorBound τ := by
  have hL0 : 0 < L := by omega
  have hle := H.fullErrorBound_le_errorBound hL0 hcost
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [LCUHamiltonian.fullErrorBound_eq, H.errorBound_eq] at heq
  have hact_le : τ.activeOrder ≤ C := le_trans τ.activeOrder_le_cost hcost
  rw [H.normConst_eq_sum_range τ H.timeStepInfty hact_le] at heq
  have hsum_eq : ∑ k ∈ Finset.range (C + 1),
      (H.timeStepInfty ^ k / (k.factorial : ℝ)) * H.weightProd τ k =
      ∑ k ∈ Finset.range (C + 1), (Real.log 2) ^ k / (k.factorial : ℝ) := by linarith
  have hterm_le : ∀ k ∈ Finset.range (C + 1),
      (H.timeStepInfty ^ k / (k.factorial : ℝ)) * H.weightProd τ k ≤
        (Real.log 2) ^ k / (k.factorial : ℝ) := fun k _ ↦ by
    have hcoeff_nn : 0 ≤ H.timeStepInfty ^ k / (k.factorial : ℝ) :=
      div_nonneg (pow_nonneg (le_of_lt (H.timeStepInfty_pos hL0)) k) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (H.weightProd_le_pow τ k) hcoeff_nn
    have h2 : (H.timeStepInfty ^ k / (k.factorial : ℝ)) * H.totalWeight ^ k =
        (Real.log 2) ^ k / (k.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow, H.timeStepInfty_mul_totalWeight hL0]
    linarith
  have hC_eq : (H.timeStepInfty ^ C / (C.factorial : ℝ)) * H.weightProd τ C =
      (Real.log 2) ^ C / (C.factorial : ℝ) := by
    by_contra hne
    have hlt : (H.timeStepInfty ^ C / (C.factorial : ℝ)) * H.weightProd τ C <
        (Real.log 2) ^ C / (C.factorial : ℝ) :=
      lt_of_le_of_ne (hterm_le C (Finset.mem_range.mpr (Nat.lt_succ_self C))) hne
    have hsum_lt := Finset.sum_lt_sum hterm_le
      ⟨C, Finset.mem_range.mpr (Nat.lt_succ_self C), hlt⟩
    linarith
  have hwp_eq : H.weightProd τ C = H.totalWeight ^ C := by
    have hpos : 0 < H.timeStepInfty ^ C / (C.factorial : ℝ) :=
      div_pos (pow_pos (H.timeStepInfty_pos hL0) C) (by positivity)
    have h2 : (H.timeStepInfty ^ C / (C.factorial : ℝ)) * H.totalWeight ^ C =
        (Real.log 2) ^ C / (C.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow, H.timeStepInfty_mul_totalWeight hL0]
    exact mul_left_cancel₀ (ne_of_gt hpos) (hC_eq.trans h2.symm)
  have hall_full : ∀ j < C, τ.entry j = L := by
    intro j hj
    by_contra hne
    have hlt : τ.entry j < L := lt_of_le_of_ne (τ.le_bound j) hne
    have hpw_lt : H.partialWeight (τ.entry j) < H.totalWeight :=
      H.partialWeight_lt_totalWeight hlt
    have hprod_lt : H.weightProd τ C < H.totalWeight ^ C := by
      rw [H.weightProd_eq, show H.totalWeight ^ C = ∏ _i ∈ Finset.range C, H.totalWeight by simp]
      have hj_mem : j ∈ Finset.range C := Finset.mem_range.mpr hj
      rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hrest_le : ∏ i ∈ (Finset.range C).erase j, H.partialWeight (τ.entry i) ≤
          ∏ _i ∈ (Finset.range C).erase j, H.totalWeight :=
        Finset.prod_le_prod₀ (fun _ _ ↦ H.partialWeight_nonneg _)
          (fun i _ ↦ H.partialWeight_le_totalWeight _)
      have hrest_pos : 0 < ∏ _i ∈ (Finset.range C).erase j, H.totalWeight :=
        Finset.prod_pos fun _ _ ↦ H.totalWeight_pos hL0
      have hpw_nn : 0 ≤ H.partialWeight (τ.entry j) := H.partialWeight_nonneg _
      have hrest_nn : 0 ≤ ∏ i ∈ (Finset.range C).erase j, H.partialWeight (τ.entry i) :=
        Finset.prod_nonneg fun _ _ ↦ H.partialWeight_nonneg _
      calc
        H.partialWeight (τ.entry j) *
            ∏ i ∈ (Finset.range C).erase j, H.partialWeight (τ.entry i)
            ≤ H.partialWeight (τ.entry j) *
                ∏ _i ∈ (Finset.range C).erase j, H.totalWeight :=
              mul_le_mul_of_nonneg_left hrest_le hpw_nn
        _ < H.totalWeight * ∏ _i ∈ (Finset.range C).erase j, H.totalWeight :=
              mul_lt_mul_of_pos_right hpw_lt hrest_pos
    linarith
  have hcost_ge : C * L ≤ τ.cost := by
    classical
    have hsub : Finset.range C ⊆ τ.entry.support := fun j hj ↦ by
      rw [Finsupp.mem_support_iff, hall_full j (Finset.mem_range.mp hj)]
      omega
    calc
      C * L = ∑ _j ∈ Finset.range C, L := by simp [Finset.sum_const]
      _ = ∑ j ∈ Finset.range C, τ.entry j :=
            Finset.sum_congr rfl fun j hj ↦ (hall_full j (Finset.mem_range.mp hj)).symm
      _ ≤ ∑ j ∈ τ.entry.support, τ.entry j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = τ.cost := (Truncation.cost_eq τ).symm
  nlinarith

/-- **Lemma 8 (exact error sandwich, `lemma:error_bound_eps_L`, `main.tex:1180–1187`)**:
for any Hamiltonian with `2 ≤ L` and budget `1 ≤ C`,
`fullErrorBound C < H.minErrorBound C ≤ fullErrorBound (C / L)`, and equivalently
`log (1 / fullErrorBound (C / L)) ≤ log (1 / H.minErrorBound C) < log (1 / fullErrorBound C)`. -/
theorem lemma_error_bound_eps_L_strict_sandwich (H : LCUHamiltonian ℋ L) (hL : 2 ≤ L)
    {C : ℕ} (hC : 1 ≤ C) :
    LCUHamiltonian.fullErrorBound C < H.minErrorBound C ∧
      H.minErrorBound C ≤ LCUHamiltonian.fullErrorBound (C / L) := by
  have hL0 : 0 < L := by omega
  obtain ⟨τ, hcost, hτ⟩ := H.exists_minErrorBound_attained C
  constructor
  · rw [← hτ]
    exact H.fullErrorBound_lt_errorBound hL hC hcost
  · have hfull_cost : (Truncation.full L (C / L)).cost ≤ C := by
      rw [Truncation.cost_full]
      exact Nat.div_mul_le_self C L
    rw [← H.errorBound_full hL0 (C / L)]
    exact H.minErrorBound_le hL0 hfull_cost

/-- **Lemma 8 (explicit logarithmic scaling bounds, `lemma:error_bound_eps_L`,
`main.tex:1180–1187`)**: for any Hamiltonian with `2 ≤ L` and `2 * L ≤ C`,
`(1 / 2) * (C / L) * log (C / L) ≤ log (1 / minErrorBound H C) < 5 * C * log C`. -/
theorem lemma_error_bound_eps_L (H : LCUHamiltonian ℋ L) (hL : 2 ≤ L) {C : ℕ} (hC : 2 * L ≤ C) :
    (1 / 2 : ℝ) * ((C / L : ℕ) : ℝ) * Real.log ((C / L : ℕ) : ℝ) ≤
        Real.log (1 / H.minErrorBound C) ∧
      Real.log (1 / H.minErrorBound C) < 5 * (C : ℝ) * Real.log (C : ℝ) := by
  have hC1 : 1 ≤ C := by omega
  have hC2 : 2 ≤ C := by omega
  have hdiv2 : 2 ≤ C / L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  obtain ⟨hlt, hle⟩ := lemma_error_bound_eps_L_strict_sandwich H hL hC1
  have hmin_pos : 0 < H.minErrorBound C := lt_trans (fullErrorBound_pos C) hlt
  have hlog_ge : Real.log (1 / LCUHamiltonian.fullErrorBound (C / L)) ≤
      Real.log (1 / H.minErrorBound C) :=
    Real.log_le_log (one_div_pos.mpr (fullErrorBound_pos (C / L)))
      ((one_div_le_one_div (fullErrorBound_pos (C / L)) hmin_pos).mpr hle)
  have hlog_lt : Real.log (1 / H.minErrorBound C) <
      Real.log (1 / LCUHamiltonian.fullErrorBound C) :=
    Real.log_lt_log (one_div_pos.mpr hmin_pos)
      ((one_div_lt_one_div hmin_pos (fullErrorBound_pos C)).mpr hlt)
  exact ⟨le_trans (half_mul_log_le_log_inv_fullErrorBound hdiv2) hlog_ge,
    lt_of_lt_of_le hlog_lt (log_inv_fullErrorBound_le_five_mul_log hC2)⟩

/-- **Lemma 8 lower-endpoint sharpness (`main.tex:1184`)**:
for any uniform-weight Hamiltonian (`α_ℓ = c`), `H.minErrorBound (n * L) = fullErrorBound n`. -/
theorem LCUHamiltonian.minErrorBound_uniform_eq_fullErrorBound (H : LCUHamiltonian ℋ L)
    (hL : 0 < L) {c : ℝ} (hunif : ∀ ℓ : Fin L, H.coeff ℓ = c) (n : ℕ) :
    H.minErrorBound (n * L) = LCUHamiltonian.fullErrorBound n := by
  apply le_antisymm
  · rw [← H.errorBound_full hL n]
    exact H.minErrorBound_le hL (by rw [Truncation.cost_full])
  · obtain ⟨τ, hcost, hτ⟩ := H.exists_minErrorBound_attained (n * L)
    rw [← hτ]
    exact H.errorBound_full_le_of_uniform hL hunif n τ hcost

/-- **Lemma 8 upper-endpoint quantitative bound (`main.tex:1186`)**:
retaining only the leading term `h_0` at each order `0, …, C - 1` gives
`H.minErrorBound C ≤ fullErrorBound C + 2 * (1 - (α_0 / Λ)^C)`. -/
theorem LCUHamiltonian.minErrorBound_dominant_bound (H : LCUHamiltonian ℋ L) (hL : 0 < L) (C : ℕ) :
    H.minErrorBound C ≤
      LCUHamiltonian.fullErrorBound C +
        2 * (1 - (H.coeff ⟨0, hL⟩ / H.totalWeight) ^ C) := by
  let τ : Truncation L := {
    entry := by
      classical
      exact Finsupp.onFinset (Finset.range C) (fun k ↦ if k < C then 1 else 0)
        (fun k hk ↦ by
          simp only [Finset.mem_range]
          by_contra h; simp [h] at hk)
    le_bound := fun k ↦ by
      classical
      simp only [Finsupp.onFinset_apply]
      split_ifs <;> omega
  }
  have hτ_entry : ∀ k, τ.entry k = if k < C then 1 else 0 := fun k ↦ by
    classical
    simp [τ]
  have hτ_cost : τ.cost = C := by
    classical
    rw [Truncation.cost_eq, Finsupp.sum_of_support_subset _ (s := Finset.range C)]
    · calc
        ∑ k ∈ Finset.range C, τ.entry k = ∑ _k ∈ Finset.range C, 1 :=
          Finset.sum_congr rfl fun k hk ↦ by simp only [hτ_entry, Finset.mem_range.mp hk, ite_true]
        _ = C := by simp
    · intro k hk
      rw [Finsupp.mem_support_iff, hτ_entry] at hk
      by_contra h
      have hge : ¬ k < C := by simpa [Finset.mem_range] using h
      simp [hge] at hk
    · intro _ _; rfl
  have hτ_act : τ.activeOrder = C := by
    apply le_antisymm
    · exact Truncation.activeOrder_le_of_entry_eq_zero (by rw [hτ_entry]; simp)
    · by_contra hlt
      push Not at hlt
      have h0 := τ.entry_activeOrder
      simp only [hτ_entry, hlt, ite_true] at h0
      omega
  have hpw1 : H.partialWeight 1 = H.coeff ⟨0, hL⟩ := by
    rw [H.partialWeight_eq, Finset.sum_eq_single ⟨0, hL⟩]
    · simp
    · intro ℓ _ hne
      have hpos : ¬ (ℓ : ℕ) < 1 := by
        intro hlt
        exact hne (Fin.ext (Nat.lt_one_iff.mp hlt))
      simp [hpos]
    · intro h; exact absurd (Finset.mem_univ _) h
  set r : ℝ := H.coeff ⟨0, hL⟩ / H.totalWeight
  have hr_pos : 0 < r := div_pos (H.coeff_pos _) (H.totalWeight_pos hL)
  have hr_le : r ≤ 1 := by
    rw [div_le_one (H.totalWeight_pos hL)]
    rw [← hpw1]
    exact H.partialWeight_le_totalWeight 1
  have hnorm_ge : r ^ C * (2 - LCUHamiltonian.fullErrorBound C) ≤
      H.normConst τ H.timeStepInfty := by
    rw [LCUHamiltonian.fullErrorBound_eq, sub_sub_cancel, Finset.mul_sum,
      H.normConst_eq_sum_range τ H.timeStepInfty le_rfl, hτ_act]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ C := by have := Finset.mem_range.mp hk; omega
    have hwp_k : H.weightProd τ k = (H.coeff ⟨0, hL⟩) ^ k := by
      rw [H.weightProd_eq]
      calc
        ∏ j ∈ Finset.range k, H.partialWeight (τ.entry j)
            = ∏ _j ∈ Finset.range k, H.coeff ⟨0, hL⟩ := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjC : j < C := lt_of_lt_of_le (Finset.mem_range.mp hj) hk_le
              simp only [hτ_entry, hjC, ite_true, hpw1]
        _ = (H.coeff ⟨0, hL⟩) ^ k := by simp
    rw [hwp_k, H.timeStepInfty_eq]
    have hterm : (Real.log 2 / H.totalWeight) ^ k / (k.factorial : ℝ) * (H.coeff ⟨0, hL⟩) ^ k =
        r ^ k * ((Real.log 2) ^ k / (k.factorial : ℝ)) := by
      rw [div_pow, div_pow]
      have hΛ_ne : H.totalWeight ≠ 0 := ne_of_gt (H.totalWeight_pos hL)
      field_simp [hΛ_ne]
    rw [hterm]
    have hpow_le : r ^ C ≤ r ^ k := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le hk_le
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hmin_le : H.minErrorBound C ≤ H.errorBound τ := H.minErrorBound_le hL (le_of_eq hτ_cost)
  rw [H.errorBound_eq] at hmin_le
  have hεC_pos : 0 ≤ LCUHamiltonian.fullErrorBound C := le_of_lt (fullErrorBound_pos C)
  have h1_sub_nn : 0 ≤ 1 - r ^ C := sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr_pos) hr_le)
  nlinarith

/-- **Lemma 8 dominant-term limit (`main.tex:1186`)**:
for any family of `L`-term Hamiltonians (`L ≥ 1`) whose leading weight fraction `α_0 / Λ → 1`
(equivalently `α_ℓ / α_0 → 0` for all `ℓ ≥ 1`), `minErrorBound (H n) C → fullErrorBound C`. -/
theorem tendsto_minErrorBound_dominant {ι : Type*} {l : Filter ι} (hL : 0 < L) (C : ℕ)
    (H : ι → LCUHamiltonian ℋ L)
    (hdom : Tendsto (fun i ↦ (H i).coeff ⟨0, hL⟩ / (H i).totalWeight) l (nhds 1)) :
    Tendsto (fun i ↦ (H i).minErrorBound C) l (nhds (LCUHamiltonian.fullErrorBound C)) := by
  have hupper : Tendsto (fun i ↦ LCUHamiltonian.fullErrorBound C +
      2 * (1 - ((H i).coeff ⟨0, hL⟩ / (H i).totalWeight) ^ C)) l
      (nhds (LCUHamiltonian.fullErrorBound C)) := by
    have h1 : Tendsto (fun i ↦ ((H i).coeff ⟨0, hL⟩ / (H i).totalWeight) ^ C) l (nhds (1 ^ C)) :=
      hdom.pow C
    rw [one_pow] at h1
    simpa using (tendsto_const_nhds (x := LCUHamiltonian.fullErrorBound C)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro i
    dsimp only
    obtain ⟨τ, hcost, hτ⟩ := (H i).exists_minErrorBound_attained C
    rw [← hτ]
    exact (H i).fullErrorBound_le_errorBound hL hcost
  · intro i
    exact (H i).minErrorBound_dominant_bound hL C

end LemmaErrorBoundEpsL

section CorollariesModifiedAndTotalComplexity

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- Existence of a truncation achieving error bound `≤ ε` for any `H` (`L > 0`) and `ε > 0`. -/
theorem LCUHamiltonian.exists_cost_errorBound_le (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, H.minErrorBound C ≤ ε := by
  obtain ⟨n, hn⟩ := exists_fullErrorBound_le hε
  refine ⟨n * L, ?_⟩
  have hle : H.minErrorBound (n * L) ≤ H.errorBound (Truncation.full L n) :=
    H.minErrorBound_le hL (by rw [Truncation.cost_full])
  rw [H.errorBound_full hL n] at hle
  exact le_trans hle hn

/-- Minimum gate complexity `C_ε` of the modified truncation scheme to achieve single-step error
bound `≤ ε` (`coroll:modified_complexity`, `main.tex:1190`). -/
noncomputable def LCUHamiltonian.modifiedComplexity (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (ε : ℝ) (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (H.exists_cost_errorBound_le hL hε)

/-- `modifiedComplexity` achieves `minErrorBound ≤ ε`, and is attained by an explicit truncation
`τ` with `τ.cost ≤ modifiedComplexity`. -/
theorem LCUHamiltonian.exists_truncation_of_modifiedComplexity (H : LCUHamiltonian ℋ L)
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Truncation L, τ.cost ≤ H.modifiedComplexity hL ε hε ∧ H.errorBound τ ≤ ε := by
  classical
  have hspec : H.minErrorBound (H.modifiedComplexity hL ε hε) ≤ ε :=
    Nat.find_spec (H.exists_cost_errorBound_le hL hε)
  obtain ⟨τ, hcost, hτ⟩ := H.exists_minErrorBound_attained (H.modifiedComplexity hL ε hε)
  exact ⟨τ, hcost, hτ.symm ▸ hspec⟩

/-- Exact order sandwich:
`fullOrderOfError ε hε ≤ modifiedComplexity H hL ε hε ≤ fullComplexity L ε hε`. -/
theorem LCUHamiltonian.modifiedComplexity_sandwich (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    fullOrderOfError ε hε ≤ H.modifiedComplexity hL ε hε ∧
      H.modifiedComplexity hL ε hε ≤ fullComplexity L ε hε := by
  classical
  constructor
  · obtain ⟨τ, hcost, hτ⟩ := H.exists_truncation_of_modifiedComplexity hL hε
    have hfull : LCUHamiltonian.fullErrorBound (H.modifiedComplexity hL ε hε) ≤ ε :=
      le_trans (H.fullErrorBound_le_errorBound hL hcost) hτ
    exact (fullOrderOfError_le_iff hε _).mpr hfull
  · refine Nat.find_min' (H.exists_cost_errorBound_le hL hε) ?_
    have hle : H.minErrorBound (fullComplexity L ε hε) ≤
        H.errorBound (Truncation.full L (fullOrderOfError ε hε)) :=
      H.minErrorBound_le hL
        (by rw [Truncation.cost_full, fullComplexity_eq_mul_fullOrderOfError, mul_comm])
    rw [H.errorBound_full hL] at hle
    exact le_trans hle (fullErrorBound_fullOrderOfError_le hε)

/-- Strict lower inequality `fullOrderOfError < modifiedComplexity` at `ε = fullErrorBound n`
for every multi-term Hamiltonian (`2 ≤ L`) and `1 ≤ n` (`coroll:modified_complexity`). -/
theorem LCUHamiltonian.coroll_modified_complexity_strict_lt (H : LCUHamiltonian ℋ L) (hL : 2 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) :
    fullOrderOfError (LCUHamiltonian.fullErrorBound n) (fullErrorBound_pos n) <
      H.modifiedComplexity (by omega) (LCUHamiltonian.fullErrorBound n) (fullErrorBound_pos n) := by
  rw [fullOrderOfError_fullErrorBound]
  have hge := (H.modifiedComplexity_sandwich (by omega) (fullErrorBound_pos n)).1
  rw [fullOrderOfError_fullErrorBound] at hge
  refine lt_of_le_of_ne hge ?_
  intro heq
  obtain ⟨τ, hcost, hτ⟩ := H.exists_truncation_of_modifiedComplexity (by omega)
    (fullErrorBound_pos n)
  rw [← heq] at hcost
  have hlt := H.fullErrorBound_lt_errorBound hL hn hcost
  linarith

/-- **Corollary 9 (explicit uniform two-sided bounds, `coroll:modified_complexity`,
`main.tex:1189–1197`)**: for every Hamiltonian (`0 < L`) and `0 < ε ≤ exp(-e)`,
`(1 / 16) * log(1/ε) / log(log(1/ε)) < C_ε ≤ 5 * L * log(1/ε) / log(log(1/ε))`. -/
theorem coroll_modified_complexity (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-Real.exp 1)) :
    (1 / 16 : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) <
        (H.modifiedComplexity hL ε hε : ℝ) ∧
      (H.modifiedComplexity hL ε hε : ℝ) ≤
        5 * (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by
  obtain ⟨hlo_ord, hhi_ord⟩ := fullOrderOfError_bounds hε hsmall
  obtain ⟨hlo_sand, hhi_sand⟩ := H.modifiedComplexity_sandwich hL hε
  have hlo_cast : (fullOrderOfError ε hε : ℝ) ≤ (H.modifiedComplexity hL ε hε : ℝ) := by
    exact_mod_cast hlo_sand
  have hhi_cast : (H.modifiedComplexity hL ε hε : ℝ) ≤ (fullComplexity L ε hε : ℝ) := by
    exact_mod_cast hhi_sand
  have hy_pos : 0 < Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
    have hy_ge : Real.exp 1 ≤ Real.log (1 / ε) := by
      have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        calc
          Real.exp (Real.exp 1) * ε ≤ Real.exp (Real.exp 1) * Real.exp (-Real.exp 1) :=
            mul_le_mul_of_nonneg_left hsmall (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    have hlogy_ge : 1 ≤ Real.log (Real.log (1 / ε)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hy_ge
      rwa [Real.log_exp] at h
    exact div_pos (lt_of_lt_of_le (Real.exp_pos 1) hy_ge) (by linarith)
  have hhi_full := (coroll_epsilon_complexity_bounds L hε hsmall).2
  exact ⟨by linarith, le_trans hhi_cast hhi_full⟩

/-- **Corollary 9 (`Θ`-scaling in `ε`, `coroll:modified_complexity`, `main.tex:1192`)**:
for any fixed Hamiltonian (`0 < L`), as `ε → 0⁺`, `C_ε = Θ(log(1/ε) / log(log(1/ε)))` (with
implied constant between `1/15` and `5 L`). -/
theorem coroll_modified_complexity_isBigO (H : LCUHamiltonian ℋ L) (hL : 0 < L) :
    (fun ε : ℝ ↦ if hε : 0 < ε then (H.modifiedComplexity hL ε hε : ℝ) else 0)
      =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ε ≤ Real.exp (-Real.exp 1) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (Real.exp_pos (-Real.exp 1)))] with ε h1 h2
    exact ⟨h1, le_of_lt h2⟩
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [hev] with ε ⟨hε, hsmall⟩
  have hbound := (coroll_modified_complexity H hL hε hsmall).2
  have hy_ge : Real.exp 1 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      calc
        Real.exp (Real.exp 1) * ε ≤ Real.exp (Real.exp 1) * Real.exp (-Real.exp 1) :=
          mul_le_mul_of_nonneg_left hsmall (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  have hlogy : 1 ≤ Real.log (Real.log (1 / ε)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hy_ge
    rwa [Real.log_exp] at h
  have hnn : 0 ≤ (L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
    have h1 : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hy_ge
    have h2 : 0 < Real.log (Real.log (1 / ε)) := by linarith
    positivity
  simp only [hε, dite_true, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn]
  linarith [show 5 * (L : ℝ) * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) =
    5 * ((L : ℝ) * Real.log (1 / ε) / Real.log (Real.log (1 / ε))) by ring]

/-- Total gate complexity `C_ϵ = r * C_{ϵ/r}` for simulating `r` time steps (total time
`τ_tot = r * t_∞ = r * log(2) / Λ`) with total error bound `ε` (`coroll:total_error_complexity`,
`main.tex:246–250, 1199–1207`). -/
noncomputable def LCUHamiltonian.totalComplexity (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  r * H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε (Nat.cast_pos.mpr hr))

/-- **Corollary 10 (`coroll:total_error_complexity`, `main.tex:248, 1199–1207`)**:
for total simulation time `τ_tot = r * t_∞ = r * log(2) / Λ` (`r ≥ 1`) and total error bound
`ε > 0` satisfying `Λ * τ_tot / ε ≥ exp(e)`,
`(1 / 32) * Λ * τ_tot * log(Λ τ_tot / ε) / log(log(Λ τ_tot / ε)) < C_ε ≤
  20 * L * Λ * τ_tot * log(Λ τ_tot / ε) / log(log(Λ τ_tot / ε))`. -/
theorem coroll_total_error_complexity (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (r : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hregime : Real.exp (Real.exp 1) ≤ H.totalWeight * ((r : ℝ) * H.timeStepInfty) / ε) :
    let τ_tot := (r : ℝ) * H.timeStepInfty
    let X := H.totalWeight * τ_tot / ε
    (1 / 32 : ℝ) * (H.totalWeight * τ_tot * Real.log X / Real.log (Real.log X)) <
        (H.totalComplexity hL r hr ε hε : ℝ) ∧
      (H.totalComplexity hL r hr ε hε : ℝ) ≤
        20 * (L : ℝ) * (H.totalWeight * τ_tot * Real.log X / Real.log (Real.log X)) := by
  intro τ_tot X
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hΛτ : H.totalWeight * τ_tot = (r : ℝ) * Real.log 2 := by
    dsimp only [τ_tot]
    rw [mul_left_comm, mul_comm H.totalWeight H.timeStepInfty,
      H.timeStepInfty_mul_totalWeight hL]
  have hX_eq : X = (r : ℝ) * Real.log 2 / ε := by
    dsimp only [X]; rw [hΛτ]
  have hX_ge : Real.exp (Real.exp 1) ≤ X := hregime
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_ge
  have hlogX_ge : Real.exp 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hX_ge
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) hlogX_ge
  have hloglogX_ge : 1 ≤ Real.log (Real.log X) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlogX_ge
    rwa [Real.log_exp] at h
  have hloglogX_pos : 0 < Real.log (Real.log X) := by linarith
  have hstep_ratio : 1 / (ε / (r : ℝ)) = X / Real.log 2 := by
    rw [hX_eq]
    field_simp [ne_of_gt hε, ne_of_gt hr_pos, ne_of_gt hlog2_pos]
  have hX_lt_step : X < 1 / (ε / (r : ℝ)) := by
    rw [hstep_ratio, lt_div_iff₀ hlog2_pos]
    nlinarith
  have hstep_lt_2X : 1 / (ε / (r : ℝ)) < 2 * X := by
    rw [hstep_ratio, div_lt_iff₀ hlog2_pos]
    nlinarith
  have hsmall : ε / (r : ℝ) ≤ Real.exp (-Real.exp 1) := by
    have h1 : Real.exp (Real.exp 1) ≤ 1 / (ε / (r : ℝ)) := le_trans hX_ge (le_of_lt hX_lt_step)
    rw [Real.exp_neg, le_inv_comm₀ (div_pos hε hr_pos) (Real.exp_pos _)]
    rwa [one_div] at h1
  obtain ⟨hlo_m, hhi_m⟩ := coroll_modified_complexity H hL (div_pos hε hr_pos) hsmall
  have hlog_gt : Real.log X < Real.log (1 / (ε / (r : ℝ))) :=
    Real.log_lt_log hX_pos hX_lt_step
  have hlog_lt : Real.log (1 / (ε / (r : ℝ))) < 2 * Real.log X := by
    have h1 : Real.log (1 / (ε / (r : ℝ))) < Real.log (2 * X) :=
      Real.log_lt_log (one_div_pos.mpr (div_pos hε hr_pos)) hstep_lt_2X
    rw [Real.log_mul (by norm_num) (ne_of_gt hX_pos)] at h1
    have : Real.log 2 < Real.log X := lt_trans hlog2_lt (lt_of_lt_of_le
      (by linarith [Real.exp_one_gt_d9]) hlogX_ge)
    linarith
  have hloglog_gt : Real.log (Real.log X) < Real.log (Real.log (1 / (ε / (r : ℝ)))) :=
    Real.log_lt_log hlogX_pos hlog_gt
  have hloglog_lt : Real.log (Real.log (1 / (ε / (r : ℝ)))) < 2 * Real.log (Real.log X) := by
    have h1 : Real.log (Real.log (1 / (ε / (r : ℝ)))) < Real.log (2 * Real.log X) :=
      Real.log_lt_log (lt_trans hlogX_pos hlog_gt) hlog_lt
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
    linarith
  have hfrac_gt : (1 / 2 : ℝ) * (Real.log X / Real.log (Real.log X)) <
      Real.log (1 / (ε / (r : ℝ))) / Real.log (Real.log (1 / (ε / (r : ℝ)))) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (lt_trans hloglogX_pos hloglog_gt)]
    nlinarith
  have hfrac_lt : Real.log (1 / (ε / (r : ℝ))) / Real.log (Real.log (1 / (ε / (r : ℝ)))) <
      2 * (Real.log X / Real.log (Real.log X)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (lt_trans hloglogX_pos hloglog_gt) hloglogX_pos]
    nlinarith
  have hr_gt : H.totalWeight * τ_tot < (r : ℝ) := by
    rw [hΛτ]; nlinarith
  have hr_lt : (r : ℝ) < 2 * (H.totalWeight * τ_tot) := by
    rw [hΛτ]; nlinarith
  have hΛτ_pos : 0 < H.totalWeight * τ_tot := by rw [hΛτ]; positivity
  have hfracX_pos : 0 < Real.log X / Real.log (Real.log X) := div_pos hlogX_pos hloglogX_pos
  unfold LCUHamiltonian.totalComplexity
  rw [Nat.cast_mul]
  constructor
  · have h1 : (1 / 32 : ℝ) * (Real.log X / Real.log (Real.log X)) <
        (H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε hr_pos) : ℝ) := by linarith
    have h2 : (H.totalWeight * τ_tot) * ((1 / 32 : ℝ) * (Real.log X / Real.log (Real.log X))) <
        (r : ℝ) * (H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε hr_pos) : ℝ) :=
      mul_lt_mul'' hr_gt h1 (le_of_lt hΛτ_pos) (by positivity)
    linarith [show (1 / 32 : ℝ) * (H.totalWeight * τ_tot * Real.log X / Real.log (Real.log X)) =
      (H.totalWeight * τ_tot) * ((1 / 32 : ℝ) * (Real.log X / Real.log (Real.log X))) by ring]
  · have h1 : (H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε hr_pos) : ℝ) ≤
        10 * (L : ℝ) * (Real.log X / Real.log (Real.log X)) :=
      calc
        (H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε hr_pos) : ℝ)
            ≤ 5 * (L : ℝ) *
                (Real.log (1 / (ε / (r : ℝ))) / Real.log (Real.log (1 / (ε / (r : ℝ))))) := hhi_m
        _ ≤ 5 * (L : ℝ) * (2 * (Real.log X / Real.log (Real.log X))) :=
              mul_le_mul_of_nonneg_left (le_of_lt hfrac_lt) (by positivity)
        _ = 10 * (L : ℝ) * (Real.log X / Real.log (Real.log X)) := by ring
    have h2 : (r : ℝ) * (H.modifiedComplexity hL (ε / (r : ℝ)) (div_pos hε hr_pos) : ℝ) ≤
        (2 * (H.totalWeight * τ_tot)) * (10 * (L : ℝ) * (Real.log X / Real.log (Real.log X))) :=
      mul_le_mul (le_of_lt hr_lt) h1 (Nat.cast_nonneg _) (by positivity)
    linarith [show 20 * (L : ℝ) * (H.totalWeight * τ_tot * Real.log X / Real.log (Real.log X)) =
      (2 * (H.totalWeight * τ_tot)) * (10 * (L : ℝ) * (Real.log X / Real.log (Real.log X))) by ring]

/-- End-to-end simulation accuracy guarantee connecting Corollary 10 with Lemmas 4–5:
there exists a truncation `τ` with `r`-step gate cost `r * τ.cost ≤ totalComplexity H hL r hr ε hε`
whose `r`-step amplified evolution satisfies
`‖U(r * t_∞) - Ã_{L_vec}(t_∞)^r‖ ≤ ε + 15 * ε² / r`. -/
theorem coroll_total_error_complexity_operator_error (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (r : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Truncation L,
      r * τ.cost ≤ H.totalComplexity hL r hr ε hε ∧
      ‖H.timeEvolution ((r : ℝ) * H.timeStepInfty) -
        (LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
          (H.normConst τ H.timeStepInfty)) ^ r‖ ≤ ε + 15 * ε ^ 2 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  obtain ⟨τ, hcost, hτ⟩ := H.exists_truncation_of_modifiedComplexity hL (div_pos hε hr_pos)
  refine ⟨τ, Nat.mul_le_mul_left r hcost, ?_⟩
  have hrep := lemma_error_repetitions_totalTime H hL τ r
  have hstep := lemma_delta_L H hL τ
  have hε_nn : 0 ≤ H.errorBound τ := H.errorBound_nonneg hL τ
  have hquad : H.errorBound τ + 15 * H.errorBound τ ^ 2 ≤ ε / (r : ℝ) + 15 * (ε / (r : ℝ)) ^ 2 := by
    have hsq : H.errorBound τ ^ 2 ≤ (ε / (r : ℝ)) ^ 2 := by nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left (le_trans hstep hquad) (le_of_lt hr_pos)
  have halg : (r : ℝ) * (ε / (r : ℝ) + 15 * (ε / (r : ℝ)) ^ 2) = ε + 15 * ε ^ 2 / (r : ℝ) := by
    field_simp [ne_of_gt hr_pos]
  linarith

end CorollariesModifiedAndTotalComplexity

section JointNonVacuityWitness

/-- Pauli `Z` operator on `ℂ²` (`diag(1, -1)`). -/
private noncomputable def pauliZOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [add_comm, neg_add_rev]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp }

/-- Pauli `X` operator on `ℂ²` (swaps coordinates `0` and `1`). -/
private noncomputable def pauliXOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp }

private theorem pauliZOp_selfAdjoint : ContinuousLinearMap.adjoint pauliZOp = pauliZOp := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff pauliZOp pauliZOp).mpr fun x y ↦ ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_two, pauliZOp, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_neg_left, inner_neg_right]

private theorem pauliXOp_selfAdjoint : ContinuousLinearMap.adjoint pauliXOp = pauliXOp := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff pauliXOp pauliXOp).mpr fun x y ↦ ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_two, pauliXOp, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem pauliZOp_mem_unitary :
    pauliZOp ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint pauliZOp ∘L pauliZOp = 1 ∧
    pauliZOp ∘L ContinuousLinearMap.adjoint pauliZOp = 1
  rw [pauliZOp_selfAdjoint]
  have hsq : pauliZOp ∘L pauliZOp = 1 := by
    ext v i
    fin_cases i <;> simp [pauliZOp]
  exact ⟨hsq, hsq⟩

private theorem pauliXOp_mem_unitary :
    pauliXOp ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint pauliXOp ∘L pauliXOp = 1 ∧
    pauliXOp ∘L ContinuousLinearMap.adjoint pauliXOp = 1
  rw [pauliXOp_selfAdjoint]
  have hsq : pauliXOp ∘L pauliXOp = 1 := by
    ext v i
    fin_cases i <;> simp [pauliXOp]
  exact ⟨hsq, hsq⟩

/-- Concrete 2-term non-commuting Pauli Hamiltonian `H = 2 Z + 1 X` on `ℂ²` (`L = 2`, strictly
descending weights `α_0 = 2 > α_1 = 1 > 0`). -/
noncomputable def pauliTwoTermHamiltonian : LCUHamiltonian (EuclideanSpace ℂ (Fin 2)) 2 where
  coeff := ![2, 1]
  coeff_pos := fun i ↦ by fin_cases i <;> norm_num
  term := ![pauliZOp, pauliXOp]
  term_mem_unitary := fun i ↦ by
    fin_cases i
    · exact pauliZOp_mem_unitary
    · exact pauliXOp_mem_unitary
  hamiltonian_selfAdjoint := by
    change ContinuousLinearMap.adjoint
      (∑ ℓ : Fin 2, ((![(2 : ℝ), 1] ℓ : ℝ) : ℂ) • ![pauliZOp, pauliXOp] ℓ) =
      ∑ ℓ : Fin 2, ((![(2 : ℝ), 1] ℓ : ℝ) : ℂ) • ![pauliZOp, pauliXOp] ℓ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smulₛₗ, Complex.conj_ofReal, pauliZOp_selfAdjoint, pauliXOp_selfAdjoint]

/-- **Joint non-vacuity witness** on the non-degenerate, non-commuting 2-term Pauli Hamiltonian
`H = 2 Z + 1 X` on `ℂ²`:
1. The terms genuinely fail to commute (`Z X ≠ X Z`) and the weights are strictly unequal
   (`Λ = 3`, `t_∞ = log(2) / 3`).
2. A genuine non-uniform truncation `τ = (2, 1)` (`cost = 3`, `activeOrder = 2`) satisfies
   the multi-register gate realization (Lemma 3), the error bound (Lemma 4), the multi-step bound
   (Lemma 5), and the strict error sandwich (Lemma 8). -/
theorem pauliTwoTerm_joint_witness :
    pauliTwoTermHamiltonian.term 0 ∘L pauliTwoTermHamiltonian.term 1 ≠
      pauliTwoTermHamiltonian.term 1 ∘L pauliTwoTermHamiltonian.term 0 ∧
    pauliTwoTermHamiltonian.totalWeight = 3 ∧
    (∃ τ : Truncation 2, τ.cost = 3 ∧ τ.activeOrder = 2 ∧
      pauliTwoTermHamiltonian.stepError τ ≤
        pauliTwoTermHamiltonian.errorBound τ + 15 * pauliTwoTermHamiltonian.errorBound τ ^ 2 ∧
      LCUHamiltonian.fullErrorBound 3 < pauliTwoTermHamiltonian.errorBound τ ∧
      (∃ (P_q : EuclideanSpace ℂ (Fin (τ.activeOrder + 1)) →L[ℂ]
            EuclideanSpace ℂ (Fin (τ.activeOrder + 1)))
         (P_c : ∀ j : Fin τ.activeOrder, EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ]
            EuclideanSpace ℂ (Fin (τ.entry j))),
        P_q ∈ unitary _ ∧ (∀ j, P_c j ∈ unitary _) ∧
        lcuWalk (tensorPrepare τ τ.activeOrder P_q P_c)
          (regSelectBranch pauliTwoTermHamiltonian τ τ.activeOrder) =
        lcuWalk (controlledPrepare τ τ.activeOrder P_q P_c)
          (regSelectBranch pauliTwoTermHamiltonian τ τ.activeOrder))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hv := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (f (Cslib.Quantum.ket (0 : Fin 2))).ofLp 1) heq
    simp [pauliTwoTermHamiltonian, pauliZOp, pauliXOp, Cslib.Quantum.ket_apply] at hv
    norm_num at hv
  · rw [LCUHamiltonian.totalWeight_eq]
    simp [pauliTwoTermHamiltonian, Fin.sum_univ_two]
    norm_num
  · let τ : Truncation 2 := {
      entry := by
        classical
        exact Finsupp.onFinset (Finset.range 2)
          (fun k ↦ if k = 0 then 2 else if k = 1 then 1 else 0)
          (fun k hk ↦ by
            simp only [Finset.mem_range]
            by_contra h
            have h1 : k ≠ 0 := by omega
            have h2 : k ≠ 1 := by omega
            simp [h1, h2] at hk)
      le_bound := fun k ↦ by
        classical
        simp only [Finsupp.onFinset_apply]
        split_ifs <;> omega
    }
    have hτ_entry : ∀ k, τ.entry k = if k = 0 then 2 else if k = 1 then 1 else 0 := fun k ↦ by
      classical
      simp [τ]
    have hτ_cost : τ.cost = 3 := by
      classical
      rw [Truncation.cost_eq, Finsupp.sum_of_support_subset _ (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, hτ_entry]
      · intro k hk
        rw [Finsupp.mem_support_iff, hτ_entry] at hk
        by_contra h
        have hge : 2 ≤ k := by rw [Finset.mem_range] at h; omega
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ 1 := by omega
        simp [h1, h2] at hk
      · intro _ _; rfl
    have hτ_act : τ.activeOrder = 2 := by
      apply le_antisymm
      · exact Truncation.activeOrder_le_of_entry_eq_zero (by rw [hτ_entry]; simp)
      · by_contra hlt
        push Not at hlt
        have h0 := τ.entry_activeOrder
        rw [hτ_entry] at h0
        interval_cases τ.activeOrder <;> simp at h0
    obtain ⟨P_q, P_c, hPq_u, hPc_u, _, _⟩ :=
      exists_unitary_p_star pauliTwoTermHamiltonian (by norm_num) τ
        (le_of_lt (pauliTwoTermHamiltonian.timeStepInfty_pos (by norm_num)))
    have hwalk := lemma_p_star_operator pauliTwoTermHamiltonian τ τ.activeOrder P_q hPc_u
    exact ⟨τ, hτ_cost, hτ_act,
      lemma_delta_L pauliTwoTermHamiltonian (by norm_num) τ,
      pauliTwoTermHamiltonian.fullErrorBound_lt_errorBound (by norm_num) (by norm_num)
        (le_of_eq hτ_cost),
      ⟨P_q, P_c, hPq_u, hPc_u, hwalk⟩⟩

end JointNonVacuityWitness

end Papers.arxiv_2007_11624

end
