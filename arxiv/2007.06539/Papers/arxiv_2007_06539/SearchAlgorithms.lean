module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Gwinner, Marcin Briański, Wojciech
   Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi, "Benchmarking 16-element quantum search
   algorithms on superconducting quantum processors", arXiv:2007.06539,
   https://arxiv.org/abs/2007.06539. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2007_06539.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Analysis of 16-Element Quantum Search Algorithms (`arXiv:2007.06539`)

This module proves the theoretical properties of the unstructured search algorithms benchmarked
in `arXiv:2007.06539`:

1. **Upstream Grover & BBBV bounds (`main.tex:158, 322`)**: recalls `Cslib.Quantum.grover_success`
   and `Cslib.Quantum.card_sub_two_le`, and evaluates `Cslib.Quantum.regProb_run_grover` at
   `N = 16`, `k = 1` to `121 / 256 ≈ 47.27%`.
2. **Bitwise XOR oracle alignment (`main.tex:303`)**: proves for every local-diffusion schedule
   (including all `D_j` circuits and their prefixes) that shifting measured outcomes by `y ⊕ z`
   yields an oracle-independent distribution, justifying aggregation across all `2^n` oracles.
3. **General `k`-qubit partial diffusion and two-block `D_2([k₁, k₂])` formulas (`def:Drzewker`,
   `fig:drzewker`, `Fig:various`)**: exact amplitudes and measurement probabilities for arbitrary
   `k ≤ n` and arbitrary two-block partitions `(k₁, k₂)`, specializing to all four 4-qubit
   benchmark algorithms (`G_2`, 2-step `D_2(2,2)`, `G_3`, `G_4`), full 3-step `D_2(2,2)`, and
   `D_2(4,3)` (`fig:drzewker`).
4. **Probability comparisons, modified-state fractions, and full search-space entanglement
   (`main.tex:169, 733, 783, 786`)**: establishes the exact success-probability hierarchy, exact
   affected-state fractions (`1/4`, `1/2`, `1`, `1`), and genuine bipartite non-separability
   across every nontrivial bipartition of the 4 search qubits for `G_4` and 2-step `D_2(2,2)`.
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum

/-! ### Upstream Grover query complexity & `N = 16` single-iteration bridge (`main.tex:158, 322`) -/

/-- Grover's `O(√N)` quantum search upper bound (`main.tex:158`), recalled from `CslibFrontier`. -/
theorem grover_query_complexity_upper {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤ regProb (run (grover N) (uniform N) (marked z)
        ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  grover_success hN z

/-- BBBV quantum unstructured search lower bound (`main.tex:158`), recalled from `CslibFrontier`. -/
theorem quantum_search_query_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z, 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  classical
  exact card_sub_two_le U hψ₀ T hsucc

/-- After one iteration of 4-qubit (`N = 16`) Grover's algorithm in the `Cslib.Quantum` query model,
the theoretical success probability is `121 / 256` (`47.265625%`, `main.tex:322`). -/
theorem grover_sixteen_one_iter_regProb (z : Fin 16) :
    regProb (run (grover 16) (uniform 16) (marked z) 1) z = 121 / 256 := by
  rw [regProb_run_grover (by omega : 2 ≤ 16)]
  set θ := groverAngle 16
  have hsin : Real.sin θ = 1 / 4 := by
    have h4 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hθ : θ = Real.arcsin ((4 : ℝ)⁻¹) := by
      rw [show θ = Real.arcsin (Real.sqrt ((16 : ℕ) : ℝ))⁻¹ from rfl, h4]
    rw [hθ, Real.sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  have h3 : (2 * (1 : ℕ) + 1) * θ = 2 * θ + θ := by push_cast; ring
  have hsin3 : Real.sin ((2 * (1 : ℕ) + 1) * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
    rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination (4 * Real.sin θ) * hcs
  rw [hsin3, hsin]
  norm_num

/-! ### Bitwise XOR alignment covariance theorem (`main.tex:303`) -/

/-- Conjugating any local-diffusion schedule running on the all-zero oracle by `X^{⊗z}` produces
the exact same schedule running on `singlePhaseOracle z`. -/
theorem evalSearchSchedule_bitFlip_conj {n : ℕ} (S : List (SearchStep n)) (z : Fin n → Bool) :
    bitFlipGate z * evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) S * bitFlipGate z =
      evalSearchSchedule (singlePhaseOracle z) S := by
  induction S with
  | nil =>
    simp [evalSearchSchedule_nil, bitFlipGate_mul_self]
  | cons s rest ih =>
    rcases s with ⟨k, e⟩
    rw [evalSearchSchedule_cons, evalSearchSchedule_cons, ← ih]
    set X := bitFlipGate z
    set R := evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) rest
    set D := place e (diffusionGate k)
    set O₀ := singlePhaseOracle (fun _ ↦ false)
    have hself : X * X = 1 := bitFlipGate_mul_self z
    have hcomm : X * D = D * X := bitFlipGate_comm_place_diffusion e z
    have hor : X * O₀ * X = singlePhaseOracle z := bitFlipGate_conj_singlePhaseOracle z
    calc
      X * (R * D * O₀) * X
          = X * R * (1 * D) * (1 * O₀ * X) := by simp only [one_mul, mul_assoc]
      _ = X * R * (X * X * D) * (X * X * O₀ * X) := by rw [← hself]
      _ = (X * R * X) * (X * D * X) * (X * O₀ * X) := by simp only [mul_assoc]
      _ = (X * R * X) * D * singlePhaseOracle z := by
          rw [hor, hcomm, mul_assoc D X X, hself, mul_one]

/-- State-level XOR covariance: running any local-diffusion schedule on oracle `z` produces
`X^{⊗z}` applied to the output state for the all-zero oracle. -/
theorem evalSearchSchedule_state_xor_alignment {n : ℕ} (S : List (SearchStep n))
    (z y : Fin n → Bool) :
    (unitaryEquiv (evalSearchSchedule (singlePhaseOracle z) S) (uniformState n)).ofLp y =
      (unitaryEquiv (evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) S)
        (uniformState n)).ofLp (fun i ↦ xor (y i) (z i)) := by
  rw [← evalSearchSchedule_bitFlip_conj S z, unitaryEquiv_mul, unitaryEquiv_mul,
    bitFlipGate_fixes_uniformState, unitaryEquiv_bitFlipGate_apply]

/-- Probability-level XOR alignment (`main.tex:303`): for every local-diffusion schedule, the
probability of measuring `y` given marked element `z` depends only on the bitwise XOR `y ⊕ z`. -/
theorem evalSearchSchedule_prob_xor_alignment {n : ℕ} (S : List (SearchStep n))
    (z y : Fin n → Bool) :
    ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle z) S) (uniformState n)).ofLp y‖ ^ 2 =
      ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) S)
        (uniformState n)).ofLp (fun i ↦ xor (y i) (z i))‖ ^ 2 := by
  rw [evalSearchSchedule_state_xor_alignment]

/-- XOR alignment for Definition 1's recursive `D_j` circuit family (`def:Drzewker`,
`main.tex:303, 795-808`). -/
theorem drzewkerUnitary_prob_xor_alignment (ks : List ℕ) (j : ℕ) (hj : j ≤ ks.length)
    (z y : Fin ks.sum → Bool) :
    ‖(unitaryEquiv (drzewkerUnitary ks (singlePhaseOracle z) j hj)
        (uniformState ks.sum)).ofLp y‖ ^ 2 =
      ‖(unitaryEquiv (drzewkerUnitary ks (singlePhaseOracle (fun _ ↦ false)) j hj)
        (uniformState ks.sum)).ofLp (fun i ↦ xor (y i) (z i))‖ ^ 2 := by
  rw [← evalSearchSchedule_drzewkerSchedule, ← evalSearchSchedule_drzewkerSchedule]
  exact evalSearchSchedule_prob_xor_alignment (drzewkerSchedule ks j hj) z y

/-- Oracle aggregation theorem (`main.tex:303`): averaging the `y ⊕ z`-aligned measurement
probabilities uniformly over all `2^n` single-element oracles recovers the exact distribution
for the reference oracle `z = 0`. -/
theorem average_xor_shifted_prob_eq {n : ℕ} (S : List (SearchStep n)) (δ : Fin n → Bool) :
    ((2 ^ n : ℝ)⁻¹) *
        ∑ z : Fin n → Bool,
          ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle z) S)
            (uniformState n)).ofLp (fun i ↦ xor (δ i) (z i))‖ ^ 2 =
      ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) S)
        (uniformState n)).ofLp δ‖ ^ 2 := by
  have hterm (z : Fin n → Bool) :
      ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle z) S)
          (uniformState n)).ofLp (fun i ↦ xor (δ i) (z i))‖ ^ 2 =
        ‖(unitaryEquiv (evalSearchSchedule (singlePhaseOracle (fun _ ↦ false)) S)
          (uniformState n)).ofLp δ‖ ^ 2 := by
    rw [evalSearchSchedule_prob_xor_alignment]
    have hcancel : (fun i ↦ xor (xor (δ i) (z i)) (z i)) = δ := by
      funext i; cases δ i <;> cases z i <;> rfl
    rw [hcancel]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### General single-step `k`-qubit partial diffuser (`main.tex:729-733, 786`) -/

/-- Exact amplitude after one step of a `k`-qubit local diffusion operator `G_k[e]` following
`singlePhaseOracle z` on `uniformState n`. -/
theorem singleStepPartialDiffuser_apply {n k : ℕ} (e : Fin k ↪ Fin n) (z y : Fin n → Bool) :
    (unitaryEquiv (place e (diffusionGate k) * singlePhaseOracle z)
        (uniformState n)).ofLp y =
      (if y = z then (3 : ℂ) - 4 / (2 ^ k : ℂ)
       else if AgreeOff e y z then (1 : ℂ) - 4 / (2 ^ k : ℂ)
       else 1) * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [unitaryEquiv_mul, unitaryEquiv_place_diffusionGate_apply]
  simp_rw [unitaryEquiv_singlePhaseOracle_apply, uniformState_apply]
  set c : ℂ := (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)
  have hcard : (Fintype.card (Fin k → Bool) : ℂ) = (2 ^ k : ℂ) := by simp
  have h2k : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
  by_cases hA : AgreeOff e y z
  · have hsum :
        (∑ b : Fin k → Bool, (if glue e b y = z then (-1 : ℂ) else 1) * c) =
          ((2 ^ k : ℂ) - 2) * c := by
      have hiff (b : Fin k → Bool) : glue e b y = z ↔ b = z ∘ e := by
        constructor
        · intro h; rw [← h, glue_comp]
        · rintro rfl
          funext j
          by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj; exact glue_apply_emb e (z ∘ e) y i
          · rw [glue_of_not e (z ∘ e) y (not_exists.mp hj)]
            exact hA j (not_exists.mp hj)
      have hsplit (b : Fin k → Bool) :
          (if glue e b y = z then (-1 : ℂ) else 1) * c =
            (1 - if b = z ∘ e then (2 : ℂ) else 0) * c := by
        rw [if_congr (hiff b) rfl rfl]
        by_cases hb : b = z ∘ e
        · simp [hb]; ring
        · simp [hb]
      simp_rw [hsplit]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hcard]
      simp
    rw [hsum]
    by_cases hyz : y = z
    · simp only [hyz, ↓reduceIte]
      field_simp
      ring
    · simp only [hyz, hA, ↓reduceIte]
      field_simp
      ring
  · have hne : y ≠ z := fun h ↦ hA (h ▸ AgreeOff.refl e z)
    have hnone (b : Fin k → Bool) : glue e b y ≠ z := fun h ↦
      hA ((agreeOff_glue e b y).symm.trans (h ▸ AgreeOff.refl e z))
    simp only [hnone, hne, hA, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    field_simp
    ring

/-- Exact measurement probability after one step of a `k`-qubit local diffusion operator `G_k[e]`
on `n` qubits. -/
theorem singleStepPartialDiffuser_prob {n k : ℕ} (e : Fin k ↪ Fin n) (z y : Fin n → Bool) :
    ‖(unitaryEquiv (place e (diffusionGate k) * singlePhaseOracle z)
        (uniformState n)).ofLp y‖ ^ 2 =
      (if y = z then (3 - 4 / (2 ^ k : ℝ)) ^ 2
       else if AgreeOff e y z then (1 - 4 / (2 ^ k : ℝ)) ^ 2
       else 1) / (2 ^ n : ℕ) := by
  rw [singleStepPartialDiffuser_apply]
  have hcast :
      (if y = z then (3 : ℂ) - 4 / (2 ^ k : ℂ)
       else if AgreeOff e y z then (1 : ℂ) - 4 / (2 ^ k : ℂ)
       else 1) =
      ((if y = z then (3 : ℝ) - 4 / (2 ^ k : ℝ)
        else if AgreeOff e y z then (1 : ℝ) - 4 / (2 ^ k : ℝ)
        else 1 : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hcast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), div_eq_mul_inv]
  split_ifs <;> ring

/-! ### General two-block `D_2([k₁, k₂])` analysis (`def:Drzewker`, `fig:drzewker`) -/

/-- First block embedding `Fin k₁ ↪ Fin [k₁, k₂].sum` for a two-block partition `[k₁, k₂]`. -/
def twoBlockEmb1 (k₁ k₂ : ℕ) : Fin k₁ ↪ Fin [k₁, k₂].sum :=
  blockEmbOfPartition [k₁, k₂] 0 (by simp)

/-- Second block embedding `Fin k₂ ↪ Fin [k₁, k₂].sum` for a two-block partition `[k₁, k₂]`. -/
def twoBlockEmb2 (k₁ k₂ : ℕ) : Fin k₂ ↪ Fin [k₁, k₂].sum :=
  blockEmbOfPartition [k₁, k₂] 1 (by simp)

/-- 1-step prefix of `D_2([k₁, k₂])`: `(G_{k₁} ⊗ Id_{k₂}) O_z`. -/
noncomputable def twoBlockStep1 (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) : Gate [k₁, k₂].sum :=
  evalSearchSchedule (singlePhaseOracle z) ((drzewkerSchedule [k₁, k₂] 2 (by simp)).take 1)

/-- 2-step prefix of `D_2([k₁, k₂])`: `(Id_{k₁} ⊗ G_{k₂}) O_z (G_{k₁} ⊗ Id_{k₂}) O_z`. -/
noncomputable def twoBlockStep2 (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) : Gate [k₁, k₂].sum :=
  evalSearchSchedule (singlePhaseOracle z) ((drzewkerSchedule [k₁, k₂] 2 (by simp)).take 2)

/-- Full 3-step `D_2([k₁, k₂])` unitary from Definition 1 (`def:Drzewker`). -/
noncomputable def twoBlockStep3 (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) : Gate [k₁, k₂].sum :=
  drzewkerUnitary [k₁, k₂] (singlePhaseOracle z) 2 (by simp)

private theorem twoBlockEmb1_val (k₁ k₂ : ℕ) (i : Fin k₁) :
    (twoBlockEmb1 k₁ k₂ i : ℕ) = i.val := by
  unfold twoBlockEmb1
  simpa using blockEmbOfPartition_apply_val [k₁, k₂] 0 (by simp) i

private theorem twoBlockEmb2_val (k₁ k₂ : ℕ) (i : Fin k₂) :
    (twoBlockEmb2 k₁ k₂ i : ℕ) = i.val + k₁ := by
  unfold twoBlockEmb2
  simpa using blockEmbOfPartition_apply_val [k₁, k₂] 1 (by simp) i

private theorem twoBlock_disjoint_range (k₁ k₂ : ℕ) (j : Fin [k₁, k₂].sum) :
    (∃ i : Fin k₁, twoBlockEmb1 k₁ k₂ i = j) ↔ ¬ ∃ i : Fin k₂, twoBlockEmb2 k₁ k₂ i = j := by
  have hsum : [k₁, k₂].sum = k₁ + k₂ := by simp
  constructor
  · rintro ⟨i₁, rfl⟩ ⟨i₂, hi₂⟩
    have hv := congrArg Fin.val hi₂
    rw [twoBlockEmb1_val, twoBlockEmb2_val] at hv
    omega
  · intro hnot
    by_cases hlt : j.val < k₁
    · refine ⟨⟨j.val, hlt⟩, Fin.ext ?_⟩
      rw [twoBlockEmb1_val]
    · exfalso
      have hlt2 : j.val - k₁ < k₂ := by
        have := j.isLt
        omega
      apply hnot
      refine ⟨⟨j.val - k₁, hlt2⟩, Fin.ext ?_⟩
      rw [twoBlockEmb2_val]
      dsimp only
      omega

private theorem agreeOff_twoBlockEmb1_iff (k₁ k₂ : ℕ) (y z : Fin [k₁, k₂].sum → Bool) :
    AgreeOff (twoBlockEmb1 k₁ k₂) y z ↔ y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ := by
  constructor
  · intro h
    funext i
    apply h (twoBlockEmb2 k₁ k₂ i)
    intro i₁ hi₁
    exact (twoBlock_disjoint_range k₁ k₂ (twoBlockEmb2 k₁ k₂ i)).mp ⟨i₁, hi₁⟩ ⟨i, rfl⟩
  · intro h j hj
    have hex : ∃ i : Fin k₂, twoBlockEmb2 k₁ k₂ i = j := by
      by_contra hnot
      obtain ⟨i₁, hi₁⟩ := (twoBlock_disjoint_range k₁ k₂ j).mpr hnot
      exact hj i₁ hi₁
    obtain ⟨i, rfl⟩ := hex
    exact congrFun h i

private theorem agreeOff_twoBlockEmb2_iff (k₁ k₂ : ℕ) (y z : Fin [k₁, k₂].sum → Bool) :
    AgreeOff (twoBlockEmb2 k₁ k₂) y z ↔ y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ := by
  constructor
  · intro h
    funext i
    apply h (twoBlockEmb1 k₁ k₂ i)
    intro i₂ hi₂
    exact (twoBlock_disjoint_range k₁ k₂ (twoBlockEmb1 k₁ k₂ i)).mp ⟨i, rfl⟩ ⟨i₂, hi₂⟩
  · intro h j hj
    have hex : ∃ i : Fin k₁, twoBlockEmb1 k₁ k₂ i = j :=
      (twoBlock_disjoint_range k₁ k₂ j).mpr (by rintro ⟨i₂, hi₂⟩; exact hj i₂ hi₂)
    obtain ⟨i, rfl⟩ := hex
    exact congrFun h i

private theorem twoBlock_eq_iff (k₁ k₂ : ℕ) (y z : Fin [k₁, k₂].sum → Bool) :
    y = z ↔ y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ ∧
      y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases h : ∃ i : Fin k₁, twoBlockEmb1 k₁ k₂ i = j
    · obtain ⟨i, rfl⟩ := h; exact congrFun h1 i
    · have h' : ∃ i : Fin k₂, twoBlockEmb2 k₁ k₂ i = j := by
        by_contra hnot
        exact h ((twoBlock_disjoint_range k₁ k₂ j).mpr hnot)
      obtain ⟨i, rfl⟩ := h'; exact congrFun h2 i

private theorem glue_twoBlockEmb1_comp2 (k₁ k₂ : ℕ) (b : Fin k₁ → Bool)
    (y : Fin [k₁, k₂].sum → Bool) :
    glue (twoBlockEmb1 k₁ k₂) b y ∘ twoBlockEmb2 k₁ k₂ = y ∘ twoBlockEmb2 k₁ k₂ :=
  (agreeOff_twoBlockEmb1_iff k₁ k₂ _ _).mp (agreeOff_glue _ _ _)

private theorem glue_twoBlockEmb2_comp1 (k₁ k₂ : ℕ) (b : Fin k₂ → Bool)
    (y : Fin [k₁, k₂].sum → Bool) :
    glue (twoBlockEmb2 k₁ k₂) b y ∘ twoBlockEmb1 k₁ k₂ = y ∘ twoBlockEmb1 k₁ k₂ :=
  (agreeOff_twoBlockEmb2_iff k₁ k₂ _ _).mp (agreeOff_glue _ _ _)

private theorem drzewkerSchedule_twoBlock (k₁ k₂ : ℕ) :
    drzewkerSchedule [k₁, k₂] 2 (by simp) =
      [⟨k₁, twoBlockEmb1 k₁ k₂⟩, ⟨k₂, twoBlockEmb2 k₁ k₂⟩, ⟨k₁, twoBlockEmb1 k₁ k₂⟩] := by
  rw [drzewkerSchedule_succ, drzewkerSchedule_succ, drzewkerSchedule_zero]
  rfl

/-- Exact step-1 factorization of `twoBlockStep1`. -/
theorem twoBlockStep1_eq (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) :
    twoBlockStep1 k₁ k₂ z =
      place (twoBlockEmb1 k₁ k₂) (diffusionGate k₁) * singlePhaseOracle z := by
  rw [twoBlockStep1, drzewkerSchedule_twoBlock]
  simp only [List.take_succ_cons, List.take_zero, evalSearchSchedule_cons, evalSearchSchedule_nil,
    one_mul]

/-- Exact step-2 factorization of `twoBlockStep2`. -/
theorem twoBlockStep2_eq (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) :
    twoBlockStep2 k₁ k₂ z =
      place (twoBlockEmb2 k₁ k₂) (diffusionGate k₂) * singlePhaseOracle z *
        twoBlockStep1 k₁ k₂ z := by
  rw [twoBlockStep2, twoBlockStep1_eq, drzewkerSchedule_twoBlock]
  simp only [List.take_succ_cons, List.take_zero, evalSearchSchedule_cons, evalSearchSchedule_nil,
    one_mul, mul_assoc]

/-- Exact step-3 factorization of `twoBlockStep3 = D_2([k₁, k₂])`. -/
theorem twoBlockStep3_eq (k₁ k₂ : ℕ) (z : Fin [k₁, k₂].sum → Bool) :
    twoBlockStep3 k₁ k₂ z =
      place (twoBlockEmb1 k₁ k₂) (diffusionGate k₁) * singlePhaseOracle z *
        twoBlockStep2 k₁ k₂ z := by
  rw [twoBlockStep3, ← evalSearchSchedule_drzewkerSchedule, drzewkerSchedule_twoBlock,
    twoBlockStep2_eq, twoBlockStep1_eq]
  simp only [evalSearchSchedule_cons, evalSearchSchedule_nil, one_mul, mul_assoc]

/-- Exact amplitude after step 1 of `D_2([k₁, k₂])` (`twoBlockStep1`). -/
theorem twoBlockStep1_apply (k₁ k₂ : ℕ) (z y : Fin [k₁, k₂].sum → Bool) :
    (unitaryEquiv (twoBlockStep1 k₁ k₂ z) (uniformState [k₁, k₂].sum)).ofLp y =
      (if y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ then
        if y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ then (3 : ℂ) - 4 / (2 ^ k₁ : ℂ)
        else (1 : ℂ) - 4 / (2 ^ k₁ : ℂ)
       else 1) * (((Real.sqrt (2 ^ [k₁, k₂].sum : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [twoBlockStep1_eq, singleStepPartialDiffuser_apply]
  have hA := agreeOff_twoBlockEmb1_iff k₁ k₂ y z
  have hE := twoBlock_eq_iff k₁ k₂ y z
  by_cases h1 : y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ <;>
    by_cases h2 : y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂
  · have hyz : y = z := hE.mpr ⟨h1, h2⟩
    simp only [hyz, ↓reduceIte]
  · have hyz : y ≠ z := fun h ↦ h2 (hE.mp h).2
    have hnA : ¬ AgreeOff (twoBlockEmb1 k₁ k₂) y z := fun h ↦ h2 (hA.mp h)
    simp only [hyz, hnA, h2, ↓reduceIte]
  · have hyz : y ≠ z := fun h ↦ h1 (hE.mp h).1
    have hyA : AgreeOff (twoBlockEmb1 k₁ k₂) y z := hA.mpr h2
    simp only [hyz, hyA, h1, h2, ↓reduceIte]
  · have hyz : y ≠ z := fun h ↦ h1 (hE.mp h).1
    have hnA : ¬ AgreeOff (twoBlockEmb1 k₁ k₂) y z := fun h ↦ h2 (hA.mp h)
    simp only [hyz, hnA, h2, ↓reduceIte]

/-- Exact amplitude after 2 steps (prefix of `D_2([k₁, k₂])`, `twoBlockStep2`). -/
theorem twoBlockStep2_apply (k₁ k₂ : ℕ) (z y : Fin [k₁, k₂].sum → Bool) :
    (unitaryEquiv (twoBlockStep2 k₁ k₂ z) (uniformState [k₁, k₂].sum)).ofLp y =
      (if y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ then
        if y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ then
          (5 : ℂ) - 4 / (2 ^ k₁ : ℂ) - 8 / (2 ^ k₂ : ℂ) + 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))
        else
          (1 : ℂ) - 8 / (2 ^ k₂ : ℂ) + 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))
       else
        if y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ then
          (1 : ℂ) + 4 / (2 ^ k₁ : ℂ) - 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))
        else
          (1 : ℂ) - 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))) *
      (((Real.sqrt (2 ^ [k₁, k₂].sum : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [twoBlockStep2_eq, mul_assoc, unitaryEquiv_mul, unitaryEquiv_place_diffusionGate_apply]
  simp_rw [unitaryEquiv_mul, unitaryEquiv_singlePhaseOracle_apply, twoBlockStep1_apply,
    twoBlock_eq_iff, glue_comp, glue_twoBlockEmb2_comp1]
  set K₁ : ℂ := (2 ^ k₁ : ℂ)
  set K₂ : ℂ := (2 ^ k₂ : ℂ)
  set c : ℂ := (((Real.sqrt (2 ^ [k₁, k₂].sum : ℕ))⁻¹ : ℝ) : ℂ)
  have hK₁ : K₁ ≠ 0 := pow_ne_zero k₁ (by norm_num)
  have hK₂ : K₂ ≠ 0 := pow_ne_zero k₂ (by norm_num)
  have hcard2 : (Fintype.card (Fin k₂ → Bool) : ℂ) = K₂ := by simp [K₂]
  have hsum_single (a d : ℂ) (b₀ : Fin k₂ → Bool) :
      (∑ b : Fin k₂ → Bool, (if b = b₀ then a else d) * c) = (a + (K₂ - 1) * d) * c := by
    have hsplit (b : Fin k₂ → Bool) :
        (if b = b₀ then a else d) * c = (d + if b = b₀ then a - d else 0) * c := by
      by_cases hb : b = b₀ <;> simp [hb]
    simp_rw [hsplit]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  by_cases h1 : y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂
  · simp only [h1, true_and, ↓reduceIte]
    have hterm (b : Fin k₂ → Bool) :
        (if b = z ∘ twoBlockEmb2 k₁ k₂ then (-1 : ℂ) else 1) *
          ((if b = z ∘ twoBlockEmb2 k₁ k₂ then (3 : ℂ) - 4 / K₁ else 1) * c) =
        (if b = z ∘ twoBlockEmb2 k₁ k₂ then -(3 - 4 / K₁) else 1) * c := by
      by_cases hb : b = z ∘ twoBlockEmb2 k₁ k₂
      · simp only [hb, ↓reduceIte]; ring
      · simp only [hb, ↓reduceIte, one_mul]
    simp_rw [hterm]
    rw [hsum_single]
    by_cases h2 : y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂
    · simp only [h2, ↓reduceIte]
      field_simp
      ring
    · simp only [h2, ↓reduceIte, one_mul]
      field_simp
      ring
  · simp only [h1, false_and, ↓reduceIte, one_mul]
    rw [hsum_single]
    by_cases h2 : y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂
    · simp only [h2, ↓reduceIte]
      field_simp
      ring
    · simp only [h2, ↓reduceIte]
      field_simp
      ring

/-- Exact amplitude after the full 3-step `D_2([k₁, k₂])` circuit (`def:Drzewker`,
`fig:drzewker`). -/
theorem twoBlockStep3_apply (k₁ k₂ : ℕ) (z y : Fin [k₁, k₂].sum → Bool) :
    (unitaryEquiv (twoBlockStep3 k₁ k₂ z) (uniformState [k₁, k₂].sum)).ofLp y =
      (if y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂ then
        if y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ then
          (7 : ℂ) - 8 / (2 ^ k₁ : ℂ) - 8 / (2 ^ k₂ : ℂ) + 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))
        else
          (1 : ℂ) - 8 / (2 ^ k₁ : ℂ) + 8 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ))
       else
        if y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂ then
          (1 : ℂ) + 8 / (2 ^ k₂ : ℂ) - 40 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ)) +
            32 / ((2 ^ k₁ : ℂ) ^ 2 * (2 ^ k₂ : ℂ))
        else
          (1 : ℂ) - 24 / ((2 ^ k₁ : ℂ) * (2 ^ k₂ : ℂ)) +
            32 / ((2 ^ k₁ : ℂ) ^ 2 * (2 ^ k₂ : ℂ))) *
      (((Real.sqrt (2 ^ [k₁, k₂].sum : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [twoBlockStep3_eq, mul_assoc, unitaryEquiv_mul, unitaryEquiv_place_diffusionGate_apply]
  simp_rw [unitaryEquiv_mul, unitaryEquiv_singlePhaseOracle_apply, twoBlockStep2_apply,
    twoBlock_eq_iff, glue_comp, glue_twoBlockEmb1_comp2]
  set K₁ : ℂ := (2 ^ k₁ : ℂ)
  set K₂ : ℂ := (2 ^ k₂ : ℂ)
  set c : ℂ := (((Real.sqrt (2 ^ [k₁, k₂].sum : ℕ))⁻¹ : ℝ) : ℂ)
  have hK₁ : K₁ ≠ 0 := pow_ne_zero k₁ (by norm_num)
  have hK₂ : K₂ ≠ 0 := pow_ne_zero k₂ (by norm_num)
  have hcard1 : (Fintype.card (Fin k₁ → Bool) : ℂ) = K₁ := by simp [K₁]
  have hsum_single (a d : ℂ) (b₀ : Fin k₁ → Bool) :
      (∑ b : Fin k₁ → Bool, (if b = b₀ then a else d) * c) = (a + (K₁ - 1) * d) * c := by
    have hsplit (b : Fin k₁ → Bool) :
        (if b = b₀ then a else d) * c = (d + if b = b₀ then a - d else 0) * c := by
      by_cases hb : b = b₀ <;> simp [hb]
    simp_rw [hsplit]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  by_cases h2 : y ∘ twoBlockEmb2 k₁ k₂ = z ∘ twoBlockEmb2 k₁ k₂
  · simp only [h2, and_true, ↓reduceIte]
    have hterm (b : Fin k₁ → Bool) :
        (if b = z ∘ twoBlockEmb1 k₁ k₂ then (-1 : ℂ) else 1) *
          ((if b = z ∘ twoBlockEmb1 k₁ k₂ then
              (5 : ℂ) - 4 / K₁ - 8 / K₂ + 8 / (K₁ * K₂)
            else
              (1 : ℂ) + 4 / K₁ - 8 / (K₁ * K₂)) * c) =
        (if b = z ∘ twoBlockEmb1 k₁ k₂ then
            -(5 - 4 / K₁ - 8 / K₂ + 8 / (K₁ * K₂))
          else
            1 + 4 / K₁ - 8 / (K₁ * K₂)) * c := by
      by_cases hb : b = z ∘ twoBlockEmb1 k₁ k₂
      · simp only [hb, ↓reduceIte]; ring
      · simp only [hb, ↓reduceIte, one_mul]
    simp_rw [hterm]
    rw [hsum_single]
    by_cases h1 : y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂
    · simp only [h1, ↓reduceIte]
      field_simp
      ring
    · simp only [h1, ↓reduceIte]
      field_simp
      ring
  · simp only [h2, and_false, ↓reduceIte, one_mul]
    rw [hsum_single]
    by_cases h1 : y ∘ twoBlockEmb1 k₁ k₂ = z ∘ twoBlockEmb1 k₁ k₂
    · simp only [h1, ↓reduceIte]
      field_simp
      ring
    · simp only [h1, ↓reduceIte]
      field_simp
      ring

/-- For `D_2` with `k̄ = (4, 3)` (`fig:drzewker`, `main.tex:869-883`), the circuit acts on `7`
qubits, makes `3` oracle queries, and amplifies the marked state to exact probability
`7921 / 32768`. -/
theorem drzewker43_query_count_and_prob (z : Fin [4, 3].sum → Bool) :
    [4, 3].sum = 7 ∧
    (drzewkerSchedule [4, 3] 2 (by decide)).length = 3 ∧
    ‖(unitaryEquiv (drzewkerUnitary [4, 3] (singlePhaseOracle z) 2 (by decide))
        (uniformState [4, 3].sum)).ofLp z‖ ^ 2 = 7921 / 32768 := by
  refine ⟨by decide, by rw [length_drzewkerSchedule]; decide, ?_⟩
  change ‖(unitaryEquiv (twoBlockStep3 4 3 z) (uniformState [4, 3].sum)).ofLp z‖ ^ 2 = _
  rw [twoBlockStep3_apply]
  simp only [↓reduceIte]
  have hsum : ([4, 3].sum : ℕ) = 7 := by decide
  have hval :
      ((7 : ℂ) - 8 / (2 ^ 4 : ℂ) - 8 / (2 ^ 3 : ℂ) + 8 / ((2 ^ 4 : ℂ) * (2 ^ 3 : ℂ))) =
        ((89 / 16 : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hval, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), hsum]
  norm_num

/-! ### Exact 16-element (`n = 4`) benchmark distributions (`fig:grover 4qubit`, `Fig:various`) -/

/-- Full 4-qubit embedding `Fin 4 ↪ Fin 4` (identity). -/
def fullEmb4 : Fin 4 ↪ Fin 4 :=
  Function.Embedding.refl (Fin 4)

/-- Leading 3-qubit embedding `Fin 3 ↪ Fin 4` (`q_0, q_1, q_2`). -/
def prefixEmb3 : Fin 3 ↪ Fin 4 :=
  blockEmb 0 (by omega)

/-- Leading 2-qubit embedding `Fin 2 ↪ Fin 4` (`q_0, q_1`). -/
def prefixEmb2 : Fin 2 ↪ Fin 4 :=
  blockEmb 0 (by omega)

/-- Trailing 2-qubit embedding `Fin 2 ↪ Fin 4` (`q_2, q_3`). -/
def suffixEmb2 : Fin 2 ↪ Fin 4 :=
  blockEmb 2 (by omega)

/-- State after 1 iteration of 4-qubit Grover's algorithm (`G_4 O_z |s⟩`). -/
noncomputable def grover4State (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place fullEmb4 (diffusionGate 4) * singlePhaseOracle z) (uniformState 4)

/-- State after 1 iteration of 3-qubit partial search (`(G_3 ⊗ I_1) O_z |s⟩`). -/
noncomputable def partial3State (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place prefixEmb3 (diffusionGate 3) * singlePhaseOracle z) (uniformState 4)

/-- State after 1 iteration of 2-qubit partial search (`(G_2 ⊗ I_2) O_z |s⟩`, 1-step prefix of
`D_2(2, 2)`). -/
noncomputable def partial2State (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (place prefixEmb2 (diffusionGate 2) * singlePhaseOracle z) (uniformState 4)

/-- State after 2 steps of `D_2(2, 2)` (`(I_2 ⊗ G_2) O_z (G_2 ⊗ I_2) O_z |s⟩`). -/
noncomputable def twoStepD2State (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (twoBlockStep2 2 2 z) (uniformState 4)

/-- State after full 3-step `D_2(2, 2)`. -/
noncomputable def fullD2State (z : Fin 4 → Bool) : Qubits 4 :=
  unitaryEquiv (twoBlockStep3 2 2 z) (uniformState 4)

private theorem sqrt_two_pow_four : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
  rw [show ((2 ^ 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **4-qubit Grover (1 iteration) theoretical distribution** (`fig:grover 4qubit`, `Fig:various`
bottom-left, `main.tex:197-199, 322, 555-558`): `121 / 256` (`484 / 1024`) on the marked state
and `9 / 256` (`36 / 1024`) on each of the 15 unmarked states. -/
theorem grover4State_prob (z y : Fin 4 → Bool) :
    ‖(grover4State z).ofLp y‖ ^ 2 = if y = z then 121 / 256 else 9 / 256 := by
  rw [grover4State, singleStepPartialDiffuser_prob]
  have hA : AgreeOff fullEmb4 y z := fun j hj ↦ absurd (hj j) (by simp [fullEmb4])
  by_cases hyz : y = z <;> simp [hyz, hA] <;> norm_num

/-- **4-qubit Grover (1 iteration) amplitude** (`11 / 16` marked, `3 / 16` unmarked). -/
theorem grover4State_apply (z y : Fin 4 → Bool) :
    (grover4State z).ofLp y = if y = z then (11 / 16 : ℂ) else (3 / 16 : ℂ) := by
  rw [grover4State, singleStepPartialDiffuser_apply]
  have hA : AgreeOff fullEmb4 y z := fun j hj ↦ absurd (hj j) (by simp [fullEmb4])
  rw [sqrt_two_pow_four]
  by_cases hyz : y = z <;> simp [hyz, hA] <;> norm_num

/-- Theoretical success percentage of 1-iteration 4-qubit Grover is `47.265625%`, matching
`47.27%` (`main.tex:322`) and `484` expected counts per `1024` shots (`main.tex:197, 555`). -/
theorem grover4State_marked_counts (z : Fin 4 → Bool) :
    1024 * ‖(grover4State z).ofLp z‖ ^ 2 = 484 ∧
    (4726 / 10000 : ℝ) < ‖(grover4State z).ofLp z‖ ^ 2 ∧
    ‖(grover4State z).ofLp z‖ ^ 2 < 4727 / 10000 := by
  rw [grover4State_prob]
  norm_num

/-- **3-qubit partial diffuser (1 iteration) theoretical distribution** (`Fig:various`
bottom-right, `main.tex:605-621, 733, 783`): `25 / 64` (`400 / 1024`) on the marked state,
`1 / 64` (`16 / 1024`) on the 7 other states sharing the trailing bit `y 3 = z 3`, and
`1 / 16` (`64 / 1024`) on the 8 states with `y 3 ≠ z 3`. -/
theorem partial3State_prob (z y : Fin 4 → Bool) :
    ‖(partial3State z).ofLp y‖ ^ 2 =
      if y = z then 25 / 64 else if y 3 = z 3 then 1 / 64 else 1 / 16 := by
  rw [partial3State, singleStepPartialDiffuser_prob]
  have hA : AgreeOff prefixEmb3 y z ↔ y 3 = z 3 := by
    constructor
    · intro h
      apply h 3
      intro i hi
      have hv := congrArg Fin.val hi
      simp [prefixEmb3, blockEmb_apply_val] at hv
      omega
    · intro h j hj
      fin_cases j
      · exact absurd (Fin.ext (by simp [prefixEmb3, blockEmb_apply_val])) (hj 0)
      · exact absurd (Fin.ext (by simp [prefixEmb3, blockEmb_apply_val])) (hj 1)
      · exact absurd (Fin.ext (by simp [prefixEmb3, blockEmb_apply_val])) (hj 2)
      · exact h
  rw [if_congr hA rfl rfl]
  by_cases hyz : y = z
  · simp [hyz]; norm_num
  · by_cases h3 : y 3 = z 3
    · simp [hyz, h3]; norm_num
    · simp [hyz, h3]

/-- **2-qubit partial diffuser (1-step `D_2(2, 2)`) theoretical distribution** (`Fig:various`
top-right, `main.tex:451-470, 733`): `1 / 4` (`256 / 1024`) on the marked state, `0` on the
3 other states sharing `(y 2, y 3) = (z 2, z 3)`, and `1 / 16` (`64 / 1024`) on the remaining
12 states. -/
theorem partial2State_prob (z y : Fin 4 → Bool) :
    ‖(partial2State z).ofLp y‖ ^ 2 =
      if y = z then 1 / 4 else if y 2 = z 2 ∧ y 3 = z 3 then 0 else 1 / 16 := by
  rw [partial2State, singleStepPartialDiffuser_prob]
  have hA : AgreeOff prefixEmb2 y z ↔ y 2 = z 2 ∧ y 3 = z 3 := by
    constructor
    · intro h
      refine ⟨h 2 fun i hi ↦ ?_, h 3 fun i hi ↦ ?_⟩
      · have hv := congrArg Fin.val hi; simp [prefixEmb2, blockEmb_apply_val] at hv; omega
      · have hv := congrArg Fin.val hi; simp [prefixEmb2, blockEmb_apply_val] at hv; omega
    · rintro ⟨h2, h3⟩ j hj
      fin_cases j
      · exact absurd (Fin.ext (by simp [prefixEmb2, blockEmb_apply_val])) (hj 0)
      · exact absurd (Fin.ext (by simp [prefixEmb2, blockEmb_apply_val])) (hj 1)
      · exact h2
      · exact h3
  rw [if_congr hA rfl rfl]
  by_cases hyz : y = z
  · simp [hyz]; norm_num
  · by_cases h23 : y 2 = z 2 ∧ y 3 = z 3
    · simp [hyz, h23]; norm_num
    · simp [hyz, h23]

private theorem twoBlock22_comp1_iff (y z : Fin 4 → Bool) (y' z' : Fin [2, 2].sum → Bool)
    (hy : ∀ i : Fin [2, 2].sum, y' i = y ⟨i.val, i.isLt⟩)
    (hz : ∀ i : Fin [2, 2].sum, z' i = z ⟨i.val, i.isLt⟩) :
    y' ∘ twoBlockEmb1 2 2 = z' ∘ twoBlockEmb1 2 2 ↔ y 0 = z 0 ∧ y 1 = z 1 := by
  have hv0 : (twoBlockEmb1 2 2 0).val = 0 := twoBlockEmb1_val 2 2 0
  have hv1 : (twoBlockEmb1 2 2 1).val = 1 := twoBlockEmb1_val 2 2 1
  constructor
  · intro h
    have c0 : y' (twoBlockEmb1 2 2 0) = z' (twoBlockEmb1 2 2 0) := congrFun h 0
    have c1 : y' (twoBlockEmb1 2 2 1) = z' (twoBlockEmb1 2 2 1) := congrFun h 1
    rw [hy, hz] at c0 c1
    have h0 : (⟨(twoBlockEmb1 2 2 0).val, (twoBlockEmb1 2 2 0).isLt⟩ : Fin 4) = 0 := Fin.ext hv0
    have h1 : (⟨(twoBlockEmb1 2 2 1).val, (twoBlockEmb1 2 2 1).isLt⟩ : Fin 4) = 1 := Fin.ext hv1
    rw [h0] at c0; rw [h1] at c1
    exact ⟨c0, c1⟩
  · rintro ⟨ha, hb⟩
    funext i
    simp only [Function.comp_apply, hy, hz]
    fin_cases i
    · have h0 : (⟨(twoBlockEmb1 2 2 0).val, (twoBlockEmb1 2 2 0).isLt⟩ : Fin 4) = 0 := Fin.ext hv0
      change y ⟨(twoBlockEmb1 2 2 0).val, (twoBlockEmb1 2 2 0).isLt⟩ =
        z ⟨(twoBlockEmb1 2 2 0).val, (twoBlockEmb1 2 2 0).isLt⟩
      rw [h0]; exact ha
    · have h1 : (⟨(twoBlockEmb1 2 2 1).val, (twoBlockEmb1 2 2 1).isLt⟩ : Fin 4) = 1 := Fin.ext hv1
      change y ⟨(twoBlockEmb1 2 2 1).val, (twoBlockEmb1 2 2 1).isLt⟩ =
        z ⟨(twoBlockEmb1 2 2 1).val, (twoBlockEmb1 2 2 1).isLt⟩
      rw [h1]; exact hb

private theorem twoBlock22_comp2_iff (y z : Fin 4 → Bool) (y' z' : Fin [2, 2].sum → Bool)
    (hy : ∀ i : Fin [2, 2].sum, y' i = y ⟨i.val, i.isLt⟩)
    (hz : ∀ i : Fin [2, 2].sum, z' i = z ⟨i.val, i.isLt⟩) :
    y' ∘ twoBlockEmb2 2 2 = z' ∘ twoBlockEmb2 2 2 ↔ y 2 = z 2 ∧ y 3 = z 3 := by
  have hv0 : (twoBlockEmb2 2 2 0).val = 2 := twoBlockEmb2_val 2 2 0
  have hv1 : (twoBlockEmb2 2 2 1).val = 3 := twoBlockEmb2_val 2 2 1
  constructor
  · intro h
    have c0 : y' (twoBlockEmb2 2 2 0) = z' (twoBlockEmb2 2 2 0) := congrFun h 0
    have c1 : y' (twoBlockEmb2 2 2 1) = z' (twoBlockEmb2 2 2 1) := congrFun h 1
    rw [hy, hz] at c0 c1
    have h0 : (⟨(twoBlockEmb2 2 2 0).val, (twoBlockEmb2 2 2 0).isLt⟩ : Fin 4) = 2 := Fin.ext hv0
    have h1 : (⟨(twoBlockEmb2 2 2 1).val, (twoBlockEmb2 2 2 1).isLt⟩ : Fin 4) = 3 := Fin.ext hv1
    rw [h0] at c0; rw [h1] at c1
    exact ⟨c0, c1⟩
  · rintro ⟨ha, hb⟩
    funext i
    simp only [Function.comp_apply, hy, hz]
    fin_cases i
    · have h0 : (⟨(twoBlockEmb2 2 2 0).val, (twoBlockEmb2 2 2 0).isLt⟩ : Fin 4) = 2 := Fin.ext hv0
      change y ⟨(twoBlockEmb2 2 2 0).val, (twoBlockEmb2 2 2 0).isLt⟩ =
        z ⟨(twoBlockEmb2 2 2 0).val, (twoBlockEmb2 2 2 0).isLt⟩
      rw [h0]; exact ha
    · have h1 : (⟨(twoBlockEmb2 2 2 1).val, (twoBlockEmb2 2 2 1).isLt⟩ : Fin 4) = 3 := Fin.ext hv1
      change y ⟨(twoBlockEmb2 2 2 1).val, (twoBlockEmb2 2 2 1).isLt⟩ =
        z ⟨(twoBlockEmb2 2 2 1).val, (twoBlockEmb2 2 2 1).isLt⟩
      rw [h1]; exact hb

/-- **2-step prefix of `D_2(2, 2)` exact amplitudes** (`5/8`, `-1/8`, `3/8`, `1/8`). -/
theorem twoStepD2State_apply (z y : Fin 4 → Bool) :
    (twoStepD2State z).ofLp y =
      if y 0 = z 0 ∧ y 1 = z 1 then
        if y 2 = z 2 ∧ y 3 = z 3 then (5 / 8 : ℂ) else (-1 / 8 : ℂ)
      else
        if y 2 = z 2 ∧ y 3 = z 3 then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
  let z' : Fin [2, 2].sum → Bool := z
  let y' : Fin [2, 2].sum → Bool := y
  have hmain := twoBlockStep2_apply 2 2 z' y'
  have hsqrt : Real.sqrt ((2 ^ [2, 2].sum : ℕ) : ℝ) = 4 := sqrt_two_pow_four
  change (unitaryEquiv (twoBlockStep2 2 2 z') (uniformState [2, 2].sum)).ofLp y' = _
  rw [hmain, hsqrt]
  have hc1 := twoBlock22_comp1_iff y z y' z' (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc2 := twoBlock22_comp2_iff y z y' z' (fun _ ↦ rfl) (fun _ ↦ rfl)
  split_ifs <;> first | (norm_num; done) | simp_all

/-- **2-step prefix of `D_2(2, 2)` theoretical distribution** (`Fig:various` top-left,
`main.tex:336-353, 733, 783`): `25 / 64` (`400 / 1024`) on the marked state, `9 / 64`
(`144 / 1024`) on the 3 states with `(y 0, y 1) ≠ (z 0, z 1)` and `(y 2, y 3) = (z 2, z 3)`
(offsets `4, 8, 12`), and `1 / 64` (`16 / 1024`) on all 12 remaining states. -/
theorem twoStepD2State_prob (z y : Fin 4 → Bool) :
    ‖(twoStepD2State z).ofLp y‖ ^ 2 =
      if y = z then 25 / 64 else if y 2 = z 2 ∧ y 3 = z 3 then 9 / 64 else 1 / 64 := by
  rw [twoStepD2State_apply]
  have heq : y = z ↔ (y 0 = z 0 ∧ y 1 = z 1) ∧ (y 2 = z 2 ∧ y 3 = z 3) := by
    constructor
    · rintro rfl; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩; funext i; fin_cases i <;> assumption
  rw [if_congr heq rfl rfl]
  by_cases h1 : y 0 = z 0 ∧ y 1 = z 1 <;> by_cases h2 : y 2 = z 2 ∧ y 3 = z 3 <;>
    simp [h1, h2] <;> norm_num

/-- **Full 3-step `D_2(2, 2)` exact amplitudes** (`7/8`, `-1/8`, `1/4`, `0`). -/
theorem fullD2State_apply (z y : Fin 4 → Bool) :
    (fullD2State z).ofLp y =
      if y 2 = z 2 ∧ y 3 = z 3 then
        if y 0 = z 0 ∧ y 1 = z 1 then (7 / 8 : ℂ) else (-1 / 8 : ℂ)
      else
        if y 0 = z 0 ∧ y 1 = z 1 then (1 / 4 : ℂ) else 0 := by
  let z' : Fin [2, 2].sum → Bool := z
  let y' : Fin [2, 2].sum → Bool := y
  have hmain := twoBlockStep3_apply 2 2 z' y'
  have hsqrt : Real.sqrt ((2 ^ [2, 2].sum : ℕ) : ℝ) = 4 := sqrt_two_pow_four
  change (unitaryEquiv (twoBlockStep3 2 2 z') (uniformState [2, 2].sum)).ofLp y' = _
  rw [hmain, hsqrt]
  have hc1 := twoBlock22_comp1_iff y z y' z' (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc2 := twoBlock22_comp2_iff y z y' z' (fun _ ↦ rfl) (fun _ ↦ rfl)
  split_ifs <;> first | (norm_num; done) | simp_all

/-- **Full 3-step `D_2(2, 2)` theoretical distribution**: `49 / 64` (`76.5625%`) on the marked
state, `1 / 64` on offsets `{4, 8, 12}`, `1 / 16` on offsets `{1, 2, 3}`, and `0` on the
remaining 9 states. -/
theorem fullD2State_prob (z y : Fin 4 → Bool) :
    ‖(fullD2State z).ofLp y‖ ^ 2 =
      if y 2 = z 2 ∧ y 3 = z 3 then
        if y 0 = z 0 ∧ y 1 = z 1 then 49 / 64 else 1 / 64
      else
        if y 0 = z 0 ∧ y 1 = z 1 then 1 / 16 else 0 := by
  rw [fullD2State_apply]
  split_ifs <;> norm_num

/-! ### Theoretical success-probability comparison hierarchy (`main.tex:169, 733, 783`) -/

/-- Two steps of `D_2(2, 2)` attain the exact same theoretical success probability (`25 / 64`)
as 1-step 3-qubit partial search (`main.tex:783`), and strictly higher than a single application
of a 2-qubit diffusor (`1 / 4`). -/
theorem twoStepD2_eq_partial3_gt_partial2 (z : Fin 4 → Bool) :
    ‖(twoStepD2State z).ofLp z‖ ^ 2 = ‖(partial3State z).ofLp z‖ ^ 2 ∧
    ‖(partial2State z).ofLp z‖ ^ 2 < ‖(twoStepD2State z).ofLp z‖ ^ 2 := by
  rw [twoStepD2State_prob, partial3State_prob, partial2State_prob]
  norm_num

/-- Strict theoretical success-probability hierarchy across all 16-element algorithms:
classical (`1/16`) `<` 1-step `G_2` (`1/4`) `<` 2-step `D_2(2,2)` = 1-step `G_3` (`25/64`)
`<` 1-step `G_4` (`121/256`) `<` full 3-step `D_2(2,2)` (`49/64`). -/
theorem search_successProb_hierarchy (z : Fin 4 → Bool) :
    classicalRandomProb 4 < ‖(partial2State z).ofLp z‖ ^ 2 ∧
    ‖(partial2State z).ofLp z‖ ^ 2 < ‖(twoStepD2State z).ofLp z‖ ^ 2 ∧
    ‖(twoStepD2State z).ofLp z‖ ^ 2 = ‖(partial3State z).ofLp z‖ ^ 2 ∧
    ‖(partial3State z).ofLp z‖ ^ 2 < ‖(grover4State z).ofLp z‖ ^ 2 ∧
    ‖(grover4State z).ofLp z‖ ^ 2 < ‖(fullD2State z).ofLp z‖ ^ 2 := by
  rw [classicalRandomProb_four, partial2State_prob, twoStepD2State_prob, partial3State_prob,
    grover4State_prob, fullD2State_prob]
  norm_num

/-! ### Modified-state fractions & full search-space entanglement (`main.tex:786`) -/

/-- A computational basis state `y` is modified from the uniform distribution when its measurement
probability differs from `1 / 2^n`. -/
def IsModifiedFromUniform {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) : Prop :=
  ‖ψ.ofLp y‖ ^ 2 ≠ (1 : ℝ) / (2 ^ n : ℕ)

/-- Exact fraction of search-space states modified from uniform (`main.tex:786`, `Fig:various`):
- 1-step 2-qubit diffusor modifies `4 / 16 = 1 / 4` of states;
- 1-step 3-qubit diffusor modifies `8 / 16 = 1 / 2` of states;
- 1-step 4-qubit diffusor modifies all `16 / 16 = 1` of states;
- 2-step `D_2(2, 2)` modifies all `16 / 16 = 1` of states. -/
theorem modified_state_counts (z : Fin 4 → Bool) :
    (Finset.univ.filter fun y ↦ ‖(partial2State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)).card = 4 ∧
    (Finset.univ.filter fun y ↦ ‖(partial3State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)).card = 8 ∧
    (Finset.univ.filter fun y ↦ ‖(grover4State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)).card = 16 ∧
    (Finset.univ.filter fun y ↦ ‖(twoStepD2State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)).card = 16 := by
  classical
  have h2 :
      (Finset.univ.filter fun y : Fin 4 → Bool ↦ ‖(partial2State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)) =
        Finset.univ.filter fun y : Fin 4 → Bool ↦ y 2 = z 2 ∧ y 3 = z 3 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partial2State_prob]
    by_cases hyz : y = z
    · subst hyz; simp
    · by_cases h23 : y 2 = z 2 ∧ y 3 = z 3
      · simp [hyz, h23]
      · simp [hyz, h23]
  have h3 :
      (Finset.univ.filter fun y : Fin 4 → Bool ↦ ‖(partial3State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)) =
        Finset.univ.filter fun y : Fin 4 → Bool ↦ y 3 = z 3 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partial3State_prob]
    by_cases hyz : y = z
    · subst hyz; simp; norm_num
    · by_cases h3' : y 3 = z 3
      · simp [hyz, h3']
      · simp [hyz, h3']
  have h4 :
      (Finset.univ.filter fun y : Fin 4 → Bool ↦ ‖(grover4State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)) =
        Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, grover4State_prob]
    split_ifs <;> norm_num
  have hd2 :
      (Finset.univ.filter fun y : Fin 4 → Bool ↦ ‖(twoStepD2State z).ofLp y‖ ^ 2 ≠ (1 / 16 : ℝ)) =
        Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, twoStepD2State_prob]
    split_ifs <;> norm_num
  have hcard2 :
      (Finset.univ.filter fun y : Fin 4 → Bool ↦ y 2 = z 2 ∧ y 3 = z 3).card = 4 := by
    let e : (Bool × Bool) ≃ {y : Fin 4 → Bool // y 2 = z 2 ∧ y 3 = z 3} :=
      { toFun := fun p ↦ ⟨fun i ↦ match i with | 0 => p.1 | 1 => p.2 | 2 => z 2 | 3 => z 3,
          ⟨rfl, rfl⟩⟩
        invFun := fun y ↦ (y.1 0, y.1 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨y, hy2, hy3⟩ ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i <;> simp [hy2, hy3] }
    rw [← Fintype.card_subtype]
    simpa using (Fintype.card_congr e).symm
  have hcard3 : (Finset.univ.filter fun y : Fin 4 → Bool ↦ y 3 = z 3).card = 8 := by
    let e : (Bool × Bool × Bool) ≃ {y : Fin 4 → Bool // y 3 = z 3} :=
      { toFun := fun p ↦ ⟨fun i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2 | 3 => z 3,
          rfl⟩
        invFun := fun y ↦ (y.1 0, y.1 1, y.1 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨y, hy3⟩ ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i <;> simp [hy3] }
    rw [← Fintype.card_subtype]
    simpa using (Fintype.card_congr e).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2, hcard2]
  · rw [h3, hcard3]
  · rw [h4, Finset.card_univ]; decide
  · rw [hd2, Finset.card_univ]; decide

/-- An `n`-qubit pure state `ψ` is separable across a bipartition `(S, Sᶜ)` if its amplitudes
factor as `ψ(y) = ψ_A(y|_S) · ψ_B(y|_{Sᶜ})`. -/
def IsSeparableAcross {n : ℕ} (S : Finset (Fin n)) (ψ : Qubits n) : Prop :=
  ∃ (ψA : ({i : Fin n // i ∈ S} → Bool) → ℂ) (ψB : ({i : Fin n // i ∉ S} → Bool) → ℂ),
    ∀ y : Fin n → Bool, ψ.ofLp y = ψA (fun i ↦ y i.1) * ψB (fun i ↦ y i.1)

private theorem separable_minor_eq {n : ℕ} {S : Finset (Fin n)} {ψ : Qubits n}
    (hsep : IsSeparableAcross S ψ) {a b : Fin n} (ha : a ∈ S) (hb : b ∉ S) (z : Fin n → Bool) :
    ψ.ofLp z * ψ.ofLp (Function.update (Function.update z a (!z a)) b (!z b)) =
      ψ.ofLp (Function.update z a (!z a)) * ψ.ofLp (Function.update z b (!z b)) := by
  obtain ⟨ψA, ψB, hψ⟩ := hsep
  have hA1 : (fun i : {i : Fin n // i ∈ S} ↦ Function.update z b (!z b) i.1) =
      (fun i : {i : Fin n // i ∈ S} ↦ z i.1) := by
    funext ⟨i, hi⟩
    exact Function.update_of_ne (fun (h : i = b) ↦ hb (h ▸ hi)) _ _
  have hA2 :
      (fun i : {i : Fin n // i ∈ S} ↦
        Function.update (Function.update z a (!z a)) b (!z b) i.1) =
      (fun i : {i : Fin n // i ∈ S} ↦ Function.update z a (!z a) i.1) := by
    funext ⟨i, hi⟩
    exact Function.update_of_ne (fun (h : i = b) ↦ hb (h ▸ hi)) _ _
  have hB1 : (fun i : {i : Fin n // i ∉ S} ↦ Function.update z a (!z a) i.1) =
      (fun i : {i : Fin n // i ∉ S} ↦ z i.1) := by
    funext ⟨i, hi⟩
    exact Function.update_of_ne (fun (h : i = a) ↦ hi (h ▸ ha)) _ _
  have hB2 :
      (fun i : {i : Fin n // i ∉ S} ↦
        Function.update (Function.update z a (!z a)) b (!z b) i.1) =
      (fun i : {i : Fin n // i ∉ S} ↦ Function.update z b (!z b) i.1) := by
    funext ⟨i, hi⟩
    by_cases hib : i = b
    · subst hib; simp
    · rw [Function.update_of_ne hib, Function.update_of_ne hib,
        Function.update_of_ne (fun (h : i = a) ↦ hi (h ▸ ha))]
  rw [hψ z, hψ _, hψ _, hψ _, hA1, hA2, hB1, hB2]
  ring

/-- **Full search-space entanglement of 1-iteration 4-qubit Grover** (`main.tex:786`): for every
marked element `z`, `grover4State z` is genuinely entangled (non-separable) across every
nontrivial bipartition of the 4 search qubits. -/
theorem grover4State_entangled_all_bipartitions (z : Fin 4 → Bool) (S : Finset (Fin 4))
    (hS : S.Nonempty) (hSc : S ≠ Finset.univ) : ¬ IsSeparableAcross S (grover4State z) := by
  intro hsep
  obtain ⟨a, ha⟩ := hS
  have hex_b : ∃ b : Fin 4, b ∉ S := by
    by_contra hall
    push Not at hall
    exact hSc (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hex_b
  have hminor := separable_minor_eq hsep ha hb z
  have hne_a : Function.update z a (!z a) ≠ z := fun h ↦ by
    have := congrFun h a; simp at this
  have hne_b : Function.update z b (!z b) ≠ z := fun h ↦ by
    have := congrFun h b; simp at this
  have hne_ab : Function.update (Function.update z a (!z a)) b (!z b) ≠ z := fun h ↦ by
    have := congrFun h b; simp at this
  rw [grover4State_apply, grover4State_apply, grover4State_apply, grover4State_apply] at hminor
  simp only [↓reduceIte, hne_a, hne_b, hne_ab] at hminor
  norm_num at hminor

/-- **Full search-space entanglement of 2-step `D_2(2, 2)`** (`main.tex:786`): for every marked
element `z`, `twoStepD2State z` is genuinely entangled (non-separable) across every nontrivial
bipartition of the 4 search qubits. -/
theorem twoStepD2State_entangled_all_bipartitions (z : Fin 4 → Bool) (S : Finset (Fin 4))
    (hS : S.Nonempty) (hSc : S ≠ Finset.univ) : ¬ IsSeparableAcross S (twoStepD2State z) := by
  intro hsep
  obtain ⟨a, ha⟩ := hS
  have hex_b : ∃ b : Fin 4, b ∉ S := by
    by_contra hall
    push Not at hall
    exact hSc (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hex_b
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have hminor := separable_minor_eq hsep ha hb z
  rw [twoStepD2State_apply, twoStepD2State_apply, twoStepD2State_apply,
    twoStepD2State_apply] at hminor
  fin_cases a <;> fin_cases b <;> simp_all <;> norm_num at hminor

end Papers.arxiv_2007_06539
