module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Relations among Open-loop
   Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time
   Systems", arXiv:2004.05619 (v1), https://arxiv.org/abs/2004.05619v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_05619.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Defs.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Open-Loop Control Ability, Control Strategy Space, and Closed-Loop Performance (§5)

This module formalizes Section 5 of Mingwang Zhao, *"Relations among Open-loop Control Ability,
Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems"*
(`arXiv:2004.05619v1`):

1. **Property 3 (`pr:p0303`, `eq:a0227`, `paper03v3.tex:393–400`)**:
   If $x_0 \in R(N) \setminus R(N-1)$, the minimum control time (fewest control sampling steps)
   required to stabilize $x_0$ to the origin (for $R^c$) or reach $x_0$ from the origin (for
   $R = R^d$) under the unit input amplitude constraint is $N$.
2. **Theorem 1, Conclusion 1 (`th:t0301`, `eq:a0228`–`eq:a0231`, `paper03v3.tex:405–436`)**:
   If two LDT systems $\Sigma_1$ and $\Sigma_2$ satisfy $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all
   $i \le N$, then for every state $x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$, the time-optimal control
   steps satisfy $T^*_2(x_0) \le T^*_1(x_0)$, together with the paper's intermediate layer
   decomposition $x_0 \in (R^{(1)}(k_1) \setminus R^{(1)}(k_1 - 1)) \cap R^{(2)}(k_2)$ with
   $k_2 \le k_1 \le N$ (`eq:a0230`–`eq:a0231`).
3. **Theorem 1, Conclusion 2 & Solution Space Analysis (`th:t0301`, `eq:a0232a`–`eq:a0241`,
   `paper03v3.tex:416–418, 438–488`)**:
   - The interior shell region $\widetilde{R}(k) = (R(k) \setminus \partial R(k)) \setminus R(k-1)$,
     the 6 layer cases `(a1)`–`(b3)` (`eq:a0232a`–`eq:a0232f`), and the admissible control
     strategy solution spaces $U^{(i)}_N(x_0)$ (`eq:a0236`).
   - The true affine-dimension bound $\dim U^{(i)}_N(x_0) \le \dim \ker P^{(i)}_N$, where
     $\dim \ker P^{(i)}_N = N \cdot |r| - |n|$ for controllable systems with $N \ge |n|$
     (in particular $0$ whenever $N = |n|$ and $|r| = 1$).
   - Formal disproof of the literal dimension formulas $\dim U^{(i)}_N(x_0) = N - k$ / $N - k + 1$
     in Eqs. (`eq:a0237a`–`eq:a0237f`) and formal counterexamples to the literal inequality
     $\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0)$ in Eq. (`eq:a0241`) at shared boundary states
     under $R^{(1)}(i) \subseteq R^{(2)}(i)$ ($\forall i \le N$), for both reachability ($R$,
     $U_N$) and stabilizing ($R^c$, $U^c_N$, `eq:a0236`) control problems via the duality
     involution $\Sigma \mapsto \Sigma(A^{-1}, A^{-1} B)$.
   - Sharp repaired Theorem 1, Conclusion 2: (a) whenever $R^{(1)}(N) \subseteq R^{(2)}(N)$ with
     $\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ (so
     $R^{(1)}(N) \subseteq \mathrm{int}(R^{(2)}(N))$), every $x_0 \in R^{(1)}(N)$ admits a strict
     box-interior control for $\Sigma_2$, yielding full kernel dimension
     $\dim U^{(2)}_N(x_0) = N |r| - |n| \ge \dim U^{(1)}_N(x_0)$; and (b) the post-optimal horizon
     slack $N - T^*_i(x_0)$ satisfies $N - T^*_1(x_0) \le N - T^*_2(x_0)$.
-/

public section

namespace Papers.arxiv_2004_05619

open Matrix BigOperators Set

variable {n r : Type*}

/-! ## §5.1 Time-Optimal Control Steps and Property 3 (`pr:p0303`) -/

/-- Monotonicity of the unit-input controllability region $R(N)$ with respect to the horizon $N$:
extending any horizon-$N_1$ input sequence by zeros yields a horizon-$N_2$ input sequence with the
same state sum (`paper03v3.tex:326, 332`). -/
theorem unitControllabilityRegion_subset_of_le [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    unitControllabilityRegion sys N₁ ⊆ unitControllabilityRegion sys N₂ := by
  intro x hx
  rw [mem_unitControllabilityRegion_iff] at hx ⊢
  rcases hx with ⟨z, hz, rfl⟩
  let z' : Fin N₂ → r → ℝ := fun k ↦ if h : (k : ℕ) < N₁ then z ⟨k, h⟩ else 0
  refine ⟨z', fun k j ↦ ?_, ?_⟩
  · dsimp [z']
    split_ifs with h
    · exact hz ⟨k, h⟩ j
    · simp
  · have h1 : ∑ k : Fin N₁, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k =
        ∑ k ∈ Finset.range N₁,
          ((sys.A ^ k) * sys.B) *ᵥ (if h : k < N₁ then z ⟨k, h⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ((sys.A ^ k) * sys.B) *ᵥ (if h : k < N₁ then z ⟨k, h⟩ else 0)) N₂]
    exact Finset.sum_subset (Finset.range_mono hN) fun k _ hk₁ ↦ by
      simp [Finset.mem_range.not.mp hk₁]

/-- Monotonicity of the narrow controllability region $R^c(N)$ under the unit input constraint
with respect to the horizon $N$. -/
theorem narrowControllabilityRegion_unit_subset_of_le [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    narrowControllabilityRegion sys N₁ (unitInputConstraint N₁) ⊆
      narrowControllabilityRegion sys N₂ (unitInputConstraint N₂) := by
  have hneg : ∀ (M : ℕ) (u : Fin M → r → ℝ),
      u ∈ unitInputConstraint (r := r) M ↔ -u ∈ unitInputConstraint (r := r) M := fun M u ↦ by
    simp [mem_unitInputConstraint_iff]
  rw [narrowControllabilityRegion_eq_image_inv_controllabilityRegion sys N₁ (hneg N₁),
    narrowControllabilityRegion_eq_image_inv_controllabilityRegion sys N₂ (hneg N₂),
    ← unitControllabilityRegion_def, ← unitControllabilityRegion_def]
  exact image_mono (unitControllabilityRegion_subset_of_le ⟨sys.A⁻¹, sys.B⟩ hN)

/-- The minimum control time (time waste / fewest sampling steps) required for a state $x_0$ to
enter a horizon-indexed family of controllability regions `R_seq : ℕ → Set (n → ℝ)`
(`paper03v3.tex:399, 414`). -/
noncomputable def minControlSteps (R_seq : ℕ → Set (n → ℝ)) (x₀ : n → ℝ) : ℕ :=
  sInf {k : ℕ | x₀ ∈ R_seq k}

theorem minControlSteps_def (R_seq : ℕ → Set (n → ℝ)) (x₀ : n → ℝ) :
    minControlSteps R_seq x₀ = sInf {k : ℕ | x₀ ∈ R_seq k} := by rfl

/-- The minimum control time $T^*(x_0)$ for the reachability / broad controllability region
$R(N) = R_{a,\infty}(N)$ (`paper03v3.tex:399`). -/
noncomputable def minReachabilitySteps [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (x₀ : n → ℝ) : ℕ :=
  minControlSteps (unitControllabilityRegion sys) x₀

/-- The minimum control time $T^c(x_0)$ for the stabilizing narrow controllability region
$R^c(N) = R^c_{a,\infty}(N)$ (`paper03v3.tex:399`). -/
noncomputable def minStabilizingSteps [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (x₀ : n → ℝ) : ℕ :=
  minControlSteps (fun N ↦ narrowControllabilityRegion sys N (unitInputConstraint N)) x₀

theorem minControlSteps_le_of_mem {R_seq : ℕ → Set (n → ℝ)} {x₀ : n → ℝ} {N : ℕ}
    (hx₀ : x₀ ∈ R_seq N) : minControlSteps R_seq x₀ ≤ N := Nat.sInf_le hx₀

theorem mem_of_minControlSteps {R_seq : ℕ → Set (n → ℝ)} {x₀ : n → ℝ} {N : ℕ}
    (hx₀ : x₀ ∈ R_seq N) : x₀ ∈ R_seq (minControlSteps R_seq x₀) :=
  Nat.sInf_mem (s := {k : ℕ | x₀ ∈ R_seq k}) ⟨N, hx₀⟩

/-- **Property 3** (`pr:p0303`, `eq:a0227`, `paper03v3.tex:393–400`):
For any monotone sequence of controllability regions $R(0) \subseteq R(1) \subseteq \dots$, if a
state $x_0$ satisfies $x_0 \in R(N) \setminus R(N-1)$ (`eq:a0227`), then $x_0$ cannot be
controlled in fewer than $N$ steps and the minimum control time (time waste) is exactly $N$. -/
theorem property3_minControlSteps_eq {R_seq : ℕ → Set (n → ℝ)}
    (h_mono : Monotone R_seq) {N : ℕ} (hN : 0 < N) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ R_seq N \ R_seq (N - 1)) :
    (∀ k < N, x₀ ∉ R_seq k) ∧ minControlSteps R_seq x₀ = N := by
  rcases hx₀ with ⟨hmem, hnotmem⟩
  have hnot : ∀ k < N, x₀ ∉ R_seq k := fun k hk hmem_k ↦
    hnotmem (h_mono (Nat.lt_succ_iff.mp
      (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hN]; exact hk)) hmem_k)
  refine ⟨hnot, le_antisymm (minControlSteps_le_of_mem hmem) ?_⟩
  by_contra hlt; push Not at hlt
  exact hnot (minControlSteps R_seq x₀) hlt (mem_of_minControlSteps hmem)

/-- **Property 3 for the unit controllability region $R(N)$** (`pr:p0303`, `eq:a0227`):
if $x_0 \in R(N) \setminus R(N-1)$ with $N > 0$, the minimum reachability control time is $N$. -/
theorem property3_minReachabilitySteps_eq [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {N : ℕ} (hN : 0 < N) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ unitControllabilityRegion sys N \ unitControllabilityRegion sys (N - 1)) :
    minReachabilitySteps sys x₀ = N :=
  (property3_minControlSteps_eq (fun _ _ h ↦ unitControllabilityRegion_subset_of_le sys h)
    hN hx₀).2

/-- **Property 3 for the stabilizing narrow controllability region $R^c(N)$** (`pr:p0303`,
`eq:a0227`): assuming nonsingularity (`IsUnit sys.A.det`) so that $R^c(N)$ characterizes
initial states stabilizable to the origin in $N$ steps (`eq:a0218`), if
$x_0 \in R^c(N) \setminus R^c(N-1)$ with $N > 0$, then the minimum stabilizing control time is
$N$, $x_0$ can be steered to the origin in $N$ admissible steps, and no admissible input
stabilizes $x_0$ in fewer than $N$ steps. -/
theorem property3_minStabilizingSteps_eq [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) {N : ℕ} (hN : 0 < N) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ narrowControllabilityRegion sys N (unitInputConstraint N) \
      narrowControllabilityRegion sys (N - 1) (unitInputConstraint (N - 1))) :
    minStabilizingSteps sys x₀ = N ∧
      (∃ u ∈ unitInputConstraint N, sys.trajectory x₀ (extendFinInput u) N = 0) ∧
      (∀ k < N, ∀ u ∈ unitInputConstraint k, sys.trajectory x₀ (extendFinInput u) k ≠ 0) := by
  have hprop := property3_minControlSteps_eq
    (fun _ _ h ↦ narrowControllabilityRegion_unit_subset_of_le sys h) hN hx₀
  refine ⟨hprop.2, ?_, ?_⟩
  · exact (mem_narrowControllabilityRegion_iff_trajectory_eq_zero sys hA N
      (unitInputConstraint N) x₀).mp hx₀.1
  · intro k hk u hu htraj
    exact hprop.1 k hk ((mem_narrowControllabilityRegion_iff_trajectory_eq_zero sys hA k
      (unitInputConstraint k) x₀).mpr ⟨u, hu, htraj⟩)

/-! ## §5.2 Theorem 1, Conclusion 1: Open-Loop Control Ability and Time-Optimal Performance -/

/-- Intermediate layer decomposition in the proof of Theorem 1, Conclusion 1 (`eq:a0230`,
`eq:a0231`, `paper03v3.tex:426–433`): if $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le N$ and
$x_0 \in R^{(1)}(N) \setminus R^{(1)}(1)$, then there exist positive integers $k_1 = T^*_1(x_0)$
and $k_2 = T^*_2(x_0)$ with $k_2 \le k_1 \le N$ such that
$x_0 \in (R^{(1)}(k_1) \setminus R^{(1)}(k_1 - 1)) \cap R^{(2)}(k_2)$ and
$R^{(1)}(k_1) \subseteq R^{(2)}(k_1)$. -/
theorem theorem1_part1_layer_decomposition {R₁ R₂ : ℕ → Set (n → ℝ)}
    (h_mono₁ : Monotone R₁) {N : ℕ} (h_sub : ∀ i ≤ N, R₁ i ⊆ R₂ i) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ R₁ N \ R₁ 1) :
    ∃ k₁ k₂ : ℕ, 1 < k₁ ∧ k₂ ≤ k₁ ∧ k₁ ≤ N ∧
      k₁ = minControlSteps R₁ x₀ ∧ k₂ = minControlSteps R₂ x₀ ∧
      x₀ ∈ (R₁ k₁ \ R₁ (k₁ - 1)) ∩ R₂ k₂ ∧ R₁ k₁ ⊆ R₂ k₁ := by
  rcases hx₀ with ⟨hmemN, hnot1⟩
  let k₁ := minControlSteps R₁ x₀
  let k₂ := minControlSteps R₂ x₀
  have hk₁_le_N : k₁ ≤ N := minControlSteps_le_of_mem hmemN
  have hk₁_mem : x₀ ∈ R₁ k₁ := mem_of_minControlSteps hmemN
  have hk₁_gt_one : 1 < k₁ := by
    by_contra hle; push Not at hle; exact hnot1 (h_mono₁ hle hk₁_mem)
  have hk₁_not_prev : x₀ ∉ R₁ (k₁ - 1) := fun hprev ↦ by
    have hle : k₁ ≤ k₁ - 1 := minControlSteps_le_of_mem hprev; omega
  have hR₁_sub_R₂ : R₁ k₁ ⊆ R₂ k₁ := h_sub k₁ hk₁_le_N
  have hx₀_R₂_k₁ : x₀ ∈ R₂ k₁ := hR₁_sub_R₂ hk₁_mem
  exact ⟨k₁, k₂, hk₁_gt_one, minControlSteps_le_of_mem hx₀_R₂_k₁, hk₁_le_N, rfl, rfl,
    ⟨⟨hk₁_mem, hk₁_not_prev⟩, mem_of_minControlSteps hx₀_R₂_k₁⟩, hR₁_sub_R₂⟩

/-- **Theorem 1, Conclusion 1** (`th:t0301`, `eq:a0228`, `paper03v3.tex:405–415, 420–436`):
If $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le N$, then for every state
$x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$, the time waste (minimum control steps) of time-optimal
control for system $\Sigma_2$ is not more than that of system $\Sigma_1$:
$T^*_2(x_0) \le T^*_1(x_0)$. -/
theorem theorem1_part1_minControlSteps_le {R₁ R₂ : ℕ → Set (n → ℝ)} {N : ℕ}
    (h_sub : ∀ i ≤ N, R₁ i ⊆ R₂ i) {x₀ : n → ℝ} (hx₀ : x₀ ∈ R₁ N ∩ R₂ N) :
    minControlSteps R₂ x₀ ≤ minControlSteps R₁ x₀ :=
  minControlSteps_le_of_mem
    (h_sub _ (minControlSteps_le_of_mem hx₀.1) (mem_of_minControlSteps hx₀.1))

/-- **Theorem 1, Conclusion 1 for the broad/reachability region $R(N)$** (`th:t0301`):
under $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le N$, every state
$x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$ satisfies
`minReachabilitySteps sys₂ x₀ ≤ minReachabilitySteps sys₁ x₀`. -/
theorem theorem1_part1_minReachabilitySteps_le [Fintype n] [DecidableEq n] [Fintype r]
    (sys₁ sys₂ : LDTSystem n r) {N : ℕ}
    (h_sub : ∀ i ≤ N, unitControllabilityRegion sys₁ i ⊆ unitControllabilityRegion sys₂ i)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ unitControllabilityRegion sys₁ N ∩ unitControllabilityRegion sys₂ N) :
    minReachabilitySteps sys₂ x₀ ≤ minReachabilitySteps sys₁ x₀ :=
  theorem1_part1_minControlSteps_le h_sub hx₀

/-- **Theorem 1, Conclusion 1 for the stabilizing narrow controllability region $R^c(N)$**
(`th:t0301`): assuming nonsingularity (`IsUnit sys₁.A.det`, `IsUnit sys₂.A.det`) so that
$R^{c,(i)}$ characterizes true stabilizing states (`eq:a0218`), under
$R^{c,(1)}(i) \subseteq R^{c,(2)}(i)$ for all $i \le N$, every state
$x_0 \in R^{c,(1)}(N) \cap R^{c,(2)}(N)$ satisfies
`minStabilizingSteps sys₂ x₀ ≤ minStabilizingSteps sys₁ x₀` and is stabilized to the origin by
each system in its respective minimum step count. -/
theorem theorem1_part1_minStabilizingSteps_le [Fintype n] [DecidableEq n] [Fintype r]
    (sys₁ sys₂ : LDTSystem n r) (hA₁ : IsUnit sys₁.A.det) (hA₂ : IsUnit sys₂.A.det)
    {N : ℕ}
    (h_sub : ∀ i ≤ N,
      narrowControllabilityRegion sys₁ i (unitInputConstraint i) ⊆
        narrowControllabilityRegion sys₂ i (unitInputConstraint i))
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ narrowControllabilityRegion sys₁ N (unitInputConstraint N) ∩
      narrowControllabilityRegion sys₂ N (unitInputConstraint N)) :
    minStabilizingSteps sys₂ x₀ ≤ minStabilizingSteps sys₁ x₀ ∧
      (∃ u ∈ unitInputConstraint (minStabilizingSteps sys₁ x₀),
        sys₁.trajectory x₀ (extendFinInput u) (minStabilizingSteps sys₁ x₀) = 0) ∧
      (∃ u ∈ unitInputConstraint (minStabilizingSteps sys₂ x₀),
        sys₂.trajectory x₀ (extendFinInput u) (minStabilizingSteps sys₂ x₀) = 0) := by
  refine ⟨theorem1_part1_minControlSteps_le h_sub hx₀, ?_, ?_⟩
  · exact (mem_narrowControllabilityRegion_iff_trajectory_eq_zero sys₁ hA₁ _
      (unitInputConstraint _) x₀).mp
      (mem_of_minControlSteps (R_seq := fun k ↦
        narrowControllabilityRegion sys₁ k (unitInputConstraint k)) hx₀.1)
  · exact (mem_narrowControllabilityRegion_iff_trajectory_eq_zero sys₂ hA₂ _
      (unitInputConstraint _) x₀).mp
      (mem_of_minControlSteps (R_seq := fun k ↦
        narrowControllabilityRegion sys₂ k (unitInputConstraint k)) hx₀.2)

/-! ## §5.3 Theorem 1, Conclusion 2: Control Strategy Solution Space $U^{(i)}_N(x_0)$ -/

/-- The shell interior region $\widetilde{R}(k) = (R(k) \setminus \partial R(k)) \setminus R(k-1)$
used in the 6-case decomposition of Theorem 1, Conclusion 2 (`paper03v3.tex:452`). -/
def shellInteriorRegion [TopologicalSpace (n → ℝ)] (R_seq : ℕ → Set (n → ℝ)) (k : ℕ) :
    Set (n → ℝ) :=
  (R_seq k \ frontier (R_seq k)) \ R_seq (k - 1)

/-- Layer case `(a1)` (`eq:a0232a`): $x_0 \in \partial R^{(1)}(k) \cap \partial R^{(2)}(k)$. -/
def LayerCaseA1 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ frontier (R₁ k) ∩ frontier (R₂ k)

/-- Layer case `(a2)` (`eq:a0232b`):
$x_0 \in \partial R^{(1)}(k) \cap \widetilde{R}^{(2)}(k)$. -/
def LayerCaseA2 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ frontier (R₁ k) ∩ shellInteriorRegion R₂ k

/-- Layer case `(a3)` (`eq:a0232c`):
$x_0 \in \widetilde{R}^{(1)}(k) \cap \widetilde{R}^{(2)}(k)$. -/
def LayerCaseA3 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ shellInteriorRegion R₁ k ∩ shellInteriorRegion R₂ k

/-- Layer case `(b1)` (`eq:a0232d`):
$x_0 \in \partial R^{(1)}(k_1) \cap \partial R^{(2)}(k_2)$. -/
def LayerCaseB1 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k₁ k₂ : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ frontier (R₁ k₁) ∩ frontier (R₂ k₂)

/-- Layer case `(b2)` (`eq:a0232e`):
$x_0 \in \partial R^{(1)}(k_1) \cap \widetilde{R}^{(2)}(k_2)$. -/
def LayerCaseB2 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k₁ k₂ : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ frontier (R₁ k₁) ∩ shellInteriorRegion R₂ k₂

/-- Layer case `(b3)` (`eq:a0232f`):
$x_0 \in \widetilde{R}^{(1)}(k_1) \cap \widetilde{R}^{(2)}(k_2)$. -/
def LayerCaseB3 [TopologicalSpace (n → ℝ)] (R₁ R₂ : ℕ → Set (n → ℝ)) (k₁ k₂ : ℕ) (x₀ : n → ℝ) :
    Prop :=
  x₀ ∈ shellInteriorRegion R₁ k₁ ∩ shellInteriorRegion R₂ k₂

/-- Under strict boundary-disjoint inclusion $R^{(1)}(k) \subset R^{(2)}(k)$ and
$\partial R^{(1)}(k) \cap \partial R^{(2)}(k) = \emptyset$ (`eq:a0228b`, `paper03v3.tex:478–481`),
case `(a1)` ($x_0 \in \partial R^{(1)}(k) \cap \partial R^{(2)}(k)$) is impossible. -/
theorem not_layerCaseA1_of_boundary_disjoint [TopologicalSpace (n → ℝ)]
    {R₁ R₂ : ℕ → Set (n → ℝ)} {k : ℕ}
    (h_disj : frontier (R₁ k) ∩ frontier (R₂ k) = ∅) (x₀ : n → ℝ) :
    ¬ LayerCaseA1 R₁ R₂ k x₀ := by
  intro h
  rw [LayerCaseA1, h_disj] at h
  exact h

/-- The admissible control strategy solution space $U^{(i)}_N(x_0) \subseteq U_{a,\infty}(N)$ for
the broad / reachability state equation $\sum_{k=0}^{N-1} A^k B u_k = x_0$ (`paper03v3.tex:438`). -/
def reachabilitySolutionSpace [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) : Set (Fin N → r → ℝ) :=
  {u ∈ unitInputConstraint N | horizonControllabilityLinearMap sys N u = x₀}

@[simp]
theorem mem_reachabilitySolutionSpace_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) (u : Fin N → r → ℝ) :
    u ∈ reachabilitySolutionSpace sys N x₀ ↔
      (∀ k j, |u k j| ≤ 1) ∧ ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ u k = x₀ := by
  simp [reachabilitySolutionSpace, mem_unitInputConstraint_iff,
    horizonControllabilityLinearMap_apply]

/-- The admissible control strategy solution space $U^{c,(i)}_N(x_0) \subseteq U_{a,\infty}(N)$ for
the stabilizing state equation $x_0 = -\sum_{k=0}^{N-1} A^{-(k+1)} B u_k$ (`eq:a0236`,
`paper03v3.tex:454`). -/
noncomputable def stabilizingSolutionSpace [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) : Set (Fin N → r → ℝ) :=
  {u ∈ unitInputConstraint N |
    -∑ k : Fin N, ((sys.A⁻¹ ^ ((k : ℕ) + 1)) * sys.B) *ᵥ u k = x₀}

@[simp]
theorem mem_stabilizingSolutionSpace_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) (u : Fin N → r → ℝ) :
    u ∈ stabilizingSolutionSpace sys N x₀ ↔
      (∀ k j, |u k j| ≤ 1) ∧
        -∑ k : Fin N, ((sys.A⁻¹ ^ ((k : ℕ) + 1)) * sys.B) *ᵥ u k = x₀ := by
  simp [stabilizingSolutionSpace, mem_unitInputConstraint_iff]

/-- Nonemptiness of the control strategy solution space $U^{(i)}_N(x_0)$ is equivalent to
$x_0 \in R^{(i)}(N)$. -/
theorem reachabilitySolutionSpace_nonempty_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) :
    (reachabilitySolutionSpace sys N x₀).Nonempty ↔ x₀ ∈ unitControllabilityRegion sys N := by
  simp [reachabilitySolutionSpace, mem_unitControllabilityRegion_iff, Set.Nonempty, eq_comm]

/-- Nonemptiness of the stabilizing control strategy solution space $U^{c,(i)}_N(x_0)$ is
equivalent to $x_0 \in R^{c,(i)}(N)$. -/
theorem stabilizingSolutionSpace_nonempty_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) :
    (stabilizingSolutionSpace sys N x₀).Nonempty ↔
      x₀ ∈ narrowControllabilityRegion sys N (unitInputConstraint N) := by
  simp [stabilizingSolutionSpace, mem_narrowControllabilityRegion_iff, Set.Nonempty, eq_comm]

/-- The control strategy solution space $U^{(i)}_N(x_0)$ is a convex polytope in
$[-1, 1]^{N \times r}$. -/
theorem convex_reachabilitySolutionSpace [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) :
    Convex ℝ (reachabilitySolutionSpace sys N x₀) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨convex_unitInputConstraint N hu₁.1 hu₂.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hu₁.2, hu₂.2, ← add_smul, hab, one_smul]

/-- The affine dimension $\dim U^{(i)}_N(x_0)$ of a control strategy solution space
$S \subseteq \mathbb{R}^{N \times r}$, defined as the `finrank` of the direction submodule of its
affine span (`paper03v3.tex:456–485`). -/
noncomputable def solutionSpaceDim {N : ℕ} (S : Set (Fin N → r → ℝ)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

theorem solutionSpaceDim_def {N : ℕ} (S : Set (Fin N → r → ℝ)) :
    solutionSpaceDim S = Module.finrank ℝ (affineSpan ℝ S).direction := by rfl

/-- The direction submodule of the affine span of $U^{(i)}_N(x_0)$ is contained in the kernel of
the horizon controllability linear map $P_N : \mathbb{R}^{N \times r} \to \mathbb{R}^n$. -/
theorem direction_reachabilitySolutionSpace_le_ker [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) :
    (affineSpan ℝ (reachabilitySolutionSpace sys N x₀)).direction ≤
      LinearMap.ker (horizonControllabilityLinearMap sys N) := by
  rw [direction_affineSpan]
  refine Submodule.span_le.mpr ?_
  rintro w ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, vsub_eq_sub]
  exact hu₁.2.trans hu₂.2.symm

/-- Universal upper bound on the solution space dimension:
$\dim U^{(i)}_N(x_0) \le \dim \ker P^{(i)}_N$. -/
theorem solutionSpaceDim_reachability_le_finrank_ker [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) :
    solutionSpaceDim (reachabilitySolutionSpace sys N x₀) ≤
      Module.finrank ℝ (LinearMap.ker (horizonControllabilityLinearMap sys N)) :=
  Submodule.finrank_mono (direction_reachabilitySolutionSpace_le_ker sys N x₀)

/-- Whenever a solution $u^* \in (-1, 1)^{N \times r}$ lies strictly inside the open unit box,
every kernel direction $w \in \ker P_N$ can be scaled into $U_N(x_0)$, so the direction of the
affine span of $U_N(x_0)$ equals the full kernel $\ker P_N$ and
$\dim U_N(x_0) = \dim \ker P_N$. -/
theorem direction_reachabilitySolutionSpace_eq_ker_of_strict_interior
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ) {u₀ : Fin N → r → ℝ}
    (hu₀_eq : horizonControllabilityLinearMap sys N u₀ = x₀)
    {δ : ℝ} (hδ : 0 < δ) (hu₀_bnd : ∀ k j, |u₀ k j| ≤ 1 - δ) :
    (affineSpan ℝ (reachabilitySolutionSpace sys N x₀)).direction =
      LinearMap.ker (horizonControllabilityLinearMap sys N) := by
  apply le_antisymm (direction_reachabilitySolutionSpace_le_ker sys N x₀)
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hu₀_mem : u₀ ∈ reachabilitySolutionSpace sys N x₀ :=
    ⟨(mem_unitInputConstraint_iff N u₀).mpr fun k j ↦ (hu₀_bnd k j).trans (by linarith), hu₀_eq⟩
  let M : ℝ := 1 + ∑ k : Fin N, ∑ j : r, |w k j|
  have hsum_nn : 0 ≤ ∑ k : Fin N, ∑ j : r, |w k j| :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (w k j)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let ε : ℝ := δ / M
  have hε_pos : 0 < ε := div_pos hδ hM_pos
  have hw_le : ∀ k j, |ε * w k j| ≤ δ := by
    intro k j
    rw [abs_mul, abs_of_pos hε_pos]
    have h1 : |w k j| ≤ ∑ k' : Fin N, ∑ j' : r, |w k' j'| :=
      (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (w k j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (w k' j'))
          (Finset.mem_univ k))
    have h2 : |w k j| ≤ M := by dsimp [M]; linarith
    exact (mul_le_mul_of_nonneg_left h2 hε_pos.le).trans_eq (div_mul_cancel₀ δ hM_pos.ne')
  have hu_plus : u₀ + ε • w ∈ reachabilitySolutionSpace sys N x₀ := by
    refine ⟨(mem_unitInputConstraint_iff N _).mpr fun k j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans ((add_le_add (hu₀_bnd k j) (hw_le k j)).trans_eq
        (sub_add_cancel 1 δ))
    · rw [map_add, map_smul, hu₀_eq, hw, smul_zero, add_zero]
  have hmem_dir : (u₀ + ε • w) -ᵥ u₀ ∈
      (affineSpan ℝ (reachabilitySolutionSpace sys N x₀)).direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hu_plus) (mem_affineSpan ℝ hu₀_mem)
  simp only [vsub_eq_sub, add_sub_cancel_left] at hmem_dir
  rw [← inv_smul_smul₀ hε_pos.ne' w]
  exact Submodule.smul_mem _ ε⁻¹ hmem_dir

/-- Every state $x_0$ in the topological interior of $R(N)$ admits a strictly interior control
strategy $u_0 \in [-(1 - \delta), 1 - \delta]^{N \times r}$ with $\delta > 0$. -/
theorem exists_strict_interior_control_of_mem_interior
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ interior (unitControllabilityRegion sys N)) :
    ∃ (u₀ : Fin N → r → ℝ) (δ : ℝ), 0 < δ ∧ (∀ k j, |u₀ k j| ≤ 1 - δ) ∧
      horizonControllabilityLinearMap sys N u₀ = x₀ := by
  have hcont : Continuous (fun t : ℝ ↦ t • x₀) := continuous_id.smul continuous_const
  have htend : Filter.Tendsto (fun t : ℝ ↦ t • x₀) (nhds (1 : ℝ)) (nhds x₀) := by
    simpa [one_smul] using (hcont.continuousAt (x := (1 : ℝ))).tendsto
  rcases Metric.eventually_nhds_iff.mp (htend.eventually (mem_interior_iff_mem_nhds.mp hx₀)) with
    ⟨r₀, hr₀, hball⟩
  let ε : ℝ := r₀ / 2
  have hε : 0 < ε := half_pos hr₀
  have hmem_scaled : (1 + ε) • x₀ ∈ unitControllabilityRegion sys N := by
    apply hball
    rw [Real.dist_eq, show (1 + ε) - 1 = ε by ring, abs_of_pos hε]
    dsimp [ε]; linarith
  rw [mem_unitControllabilityRegion_iff] at hmem_scaled
  rcases hmem_scaled with ⟨z, hz, hz_eq⟩
  have hpos : 0 < 1 + ε := by linarith
  refine ⟨(1 + ε)⁻¹ • z, ε / (1 + ε), div_pos hε hpos, fun k j ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hle := mul_le_mul_of_nonneg_left (hz k j) (inv_nonneg.mpr hpos.le)
    have heq : (1 + ε)⁻¹ * 1 = 1 - ε / (1 + ε) := by field_simp [hpos.ne']; ring
    linarith
  · rw [map_smul, horizonControllabilityLinearMap_apply, ← hz_eq, inv_smul_smul₀ hpos.ne']

/-- For a controllable LDT system $\Sigma(A, B)$ and horizon $N \ge \mathrm{card}(n)$, the kernel
of `horizonControllabilityLinearMap sys N` has exact dimension
$N \cdot \mathrm{card}(r) - \mathrm{card}(n)$. -/
theorem finrank_ker_horizonControllabilityLinearMap_of_isControllable
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hctrl : sys.IsControllable) {N : ℕ} (hN : Fintype.card n ≤ N) :
    Module.finrank ℝ (LinearMap.ker (horizonControllabilityLinearMap sys N)) =
      N * Fintype.card r - Fintype.card n := by
  have hrange : LinearMap.range (horizonControllabilityLinearMap sys N) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (surjective_horizonControllabilityLinearMap_of_isControllable sys hctrl hN)
  have hrk := LinearMap.finrank_range_add_finrank_ker (horizonControllabilityLinearMap sys N)
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi_fintype] at hrk
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hrk
  omega

private lemma mem_interior_of_subset_of_frontier_disjoint [TopologicalSpace (n → ℝ)]
    {R₁ R₂ : Set (n → ℝ)} (hsub : R₁ ⊆ R₂) (hdisj : frontier R₁ ∩ frontier R₂ = ∅)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ R₁) :
    x₀ ∈ interior R₂ := by
  by_contra hnot
  have hmem : x₀ ∈ frontier R₁ ∩ frontier R₂ :=
    ⟨⟨subset_closure hx₀, fun h₁ ↦ hnot (interior_mono hsub h₁)⟩,
      ⟨subset_closure (hsub hx₀), hnot⟩⟩
  rw [hdisj] at hmem
  exact hmem

/-- **Sharp Repaired Theorem 1, Conclusion 2 (Strict Interior Solution-Space Dimension Bound)**:
If $\dim \ker P^{(1)}_N \le \dim \ker P^{(2)}_N$ (for example, both equal $N |r| - |n|$ for
controllable systems) and $x_0$ admits a strictly interior control strategy
$u_0 \in (-1, 1)^{N \times r}$ for $\Sigma_2$, then
$\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0)$ (`eq:a0241`). -/
theorem repaired_theorem1_part2_solutionSpaceDim_le [Fintype n] [DecidableEq n] [Fintype r]
    (sys₁ sys₂ : LDTSystem n r) (N : ℕ) (x₀ : n → ℝ)
    (hker : Module.finrank ℝ (LinearMap.ker (horizonControllabilityLinearMap sys₁ N)) ≤
      Module.finrank ℝ (LinearMap.ker (horizonControllabilityLinearMap sys₂ N)))
    {u₀ : Fin N → r → ℝ} (hu₀_eq : horizonControllabilityLinearMap sys₂ N u₀ = x₀)
    {δ : ℝ} (hδ : 0 < δ) (hu₀_bnd : ∀ k j, |u₀ k j| ≤ 1 - δ) :
    solutionSpaceDim (reachabilitySolutionSpace sys₁ N x₀) ≤
      solutionSpaceDim (reachabilitySolutionSpace sys₂ N x₀) := by
  rw [solutionSpaceDim_def (reachabilitySolutionSpace sys₂ N x₀),
    direction_reachabilitySolutionSpace_eq_ker_of_strict_interior sys₂ N x₀ hu₀_eq hδ hu₀_bnd]
  exact (solutionSpaceDim_reachability_le_finrank_ker sys₁ N x₀).trans hker

/-- **Sharp Repaired Theorem 1, Conclusion 2 (Under Boundary-Disjoint Region Inclusion)**:
If $\Sigma_1$ and $\Sigma_2$ are controllable with $N \ge \mathrm{card}(n)$,
$R^{(1)}(N) \subseteq R^{(2)}(N)$, and
$\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ (`eq:a0228b`), then every
$x_0 \in R^{(1)}(N)$ lies in $\mathrm{int}(R^{(2)}(N))$, admits a strict box-interior control for
$\Sigma_2$, and satisfies both $\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0)$ and
$\dim U^{(2)}_N(x_0) = N \cdot \mathrm{card}(r) - \mathrm{card}(n)$. -/
theorem repaired_theorem1_part2_of_interior_inclusion
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys₁ sys₂ : LDTSystem n r) {N : ℕ}
    (hctrl₁ : sys₁.IsControllable) (hctrl₂ : sys₂.IsControllable)
    (hN : Fintype.card n ≤ N)
    (hsub : unitControllabilityRegion sys₁ N ⊆ unitControllabilityRegion sys₂ N)
    (hdisj : frontier (unitControllabilityRegion sys₁ N) ∩
      frontier (unitControllabilityRegion sys₂ N) = ∅)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ unitControllabilityRegion sys₁ N) :
    solutionSpaceDim (reachabilitySolutionSpace sys₁ N x₀) ≤
      solutionSpaceDim (reachabilitySolutionSpace sys₂ N x₀) ∧
    solutionSpaceDim (reachabilitySolutionSpace sys₂ N x₀) =
      N * Fintype.card r - Fintype.card n := by
  rcases exists_strict_interior_control_of_mem_interior sys₂ N
      (mem_interior_of_subset_of_frontier_disjoint hsub hdisj hx₀) with
    ⟨u₀, δ, hδ, hu₀_bnd, hu₀_eq⟩
  have hker₁ := finrank_ker_horizonControllabilityLinearMap_of_isControllable sys₁ hctrl₁ hN
  have hker₂ := finrank_ker_horizonControllabilityLinearMap_of_isControllable sys₂ hctrl₂ hN
  refine ⟨repaired_theorem1_part2_solutionSpaceDim_le sys₁ sys₂ N x₀
    (by rw [hker₁, hker₂]) hu₀_eq hδ hu₀_bnd, ?_⟩
  rw [solutionSpaceDim_def,
    direction_reachabilitySolutionSpace_eq_ker_of_strict_interior sys₂ N x₀ hu₀_eq hδ hu₀_bnd,
    hker₂]

/-- **Sharp Repaired Theorem 1, Conclusion 2 (Post-Optimal Horizon Slack)**:
In a control horizon of length $N$, the post-optimal horizon slack $N - T^*_i(x_0)$ (the number of
sampling steps remaining in $[0, N-1]$ after minimum-time control in $T^*_i(x_0)$ steps, matching
$N - k_1 \le N - k_2$ in Eqs. `eq:a0237a`–`eq:a0237f`) satisfies
$N - T^*_1(x_0) \le N - T^*_2(x_0)$ for every $x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$ under
$R^{(1)}(i) \subseteq R^{(2)}(i)$ ($\forall i \le N$). -/
theorem repaired_theorem1_part2_postOptimalSlack_le {R₁ R₂ : ℕ → Set (n → ℝ)} {N : ℕ}
    (h_sub : ∀ i ≤ N, R₁ i ⊆ R₂ i) {x₀ : n → ℝ} (hx₀ : x₀ ∈ R₁ N ∩ R₂ N) :
    N - minControlSteps R₁ x₀ ≤ N - minControlSteps R₂ x₀ :=
  Nat.sub_le_sub_left (theorem1_part1_minControlSteps_le h_sub hx₀) N

/-! ## §5.4 Formal Counterexamples to Literal Eqs. (`eq:a0237a`–`eq:a0237f`) and (`eq:a0241`) -/

/-- The 2D single-input controllable, invertible LDT system $\Sigma_1$ with
$A_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and
$B_1 = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$. -/
def counterexampleSystem1 : LDTSystem (Fin 2) (Fin 1) where
  A := !![(0 : ℝ), 1; 1, 0]
  B := !![(1 : ℝ); 0]

/-- The 2D single-input controllable, invertible LDT system $\Sigma_2$ with
$A_2 = \begin{pmatrix} 0 & 2 \\ 1/8 & 1/2 \end{pmatrix}$ and
$B_2 = \begin{pmatrix} 8 \\ 0 \end{pmatrix}$. -/
noncomputable def counterexampleSystem2 : LDTSystem (Fin 2) (Fin 1) where
  A := !![(0 : ℝ), 2; 1 / 8, 1 / 2]
  B := !![(8 : ℝ); 0]

theorem isUnit_det_counterexampleSystem1 : IsUnit counterexampleSystem1.A.det := by
  rw [isUnit_iff_ne_zero]
  simp [counterexampleSystem1, Matrix.det_fin_two]

theorem isUnit_det_counterexampleSystem2 : IsUnit counterexampleSystem2.A.det := by
  rw [isUnit_iff_ne_zero]
  simp [counterexampleSystem2, Matrix.det_fin_two]

private lemma generator_counterexampleSystem1 :
    ((counterexampleSystem1.A ^ 0) * counterexampleSystem1.B) *ᵥ ![1] = ![(1 : ℝ), 0] ∧
    ((counterexampleSystem1.A ^ 1) * counterexampleSystem1.B) *ᵥ ![1] = ![(0 : ℝ), 1] ∧
    ((counterexampleSystem1.A ^ 2) * counterexampleSystem1.B) *ᵥ ![1] = ![(1 : ℝ), 0] ∧
    ((counterexampleSystem1.A ^ 3) * counterexampleSystem1.B) *ᵥ ![1] = ![(0 : ℝ), 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [counterexampleSystem1, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]

private lemma generator_counterexampleSystem2 :
    ((counterexampleSystem2.A ^ 0) * counterexampleSystem2.B) *ᵥ ![1] = ![(8 : ℝ), 0] ∧
    ((counterexampleSystem2.A ^ 1) * counterexampleSystem2.B) *ᵥ ![1] = ![(0 : ℝ), 1] ∧
    ((counterexampleSystem2.A ^ 2) * counterexampleSystem2.B) *ᵥ ![1] = ![(2 : ℝ), 1 / 2] ∧
    ((counterexampleSystem2.A ^ 3) * counterexampleSystem2.B) *ᵥ ![1] = ![(1 : ℝ), 1 / 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [counterexampleSystem2, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;>
      simp [counterexampleSystem2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [counterexampleSystem2, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · ext i; fin_cases i
    · simp [counterexampleSystem2, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · simp [counterexampleSystem2, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num

theorem isControllable_counterexampleSystem1 : counterexampleSystem1.IsControllable := by
  rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have h0 : ![(1 : ℝ), 0] ∈ Matrix.reachableSubmodule counterexampleSystem1.A
      counterexampleSystem1.B := by
    rw [← generator_counterexampleSystem1.1]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]
  have h1 : ![(0 : ℝ), 1] ∈ Matrix.reachableSubmodule counterexampleSystem1.A
      counterexampleSystem1.B := by
    rw [← generator_counterexampleSystem1.2.1]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![1]
  have hx : x = x 0 • ![(1 : ℝ), 0] + x 1 • ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

theorem isControllable_counterexampleSystem2 : counterexampleSystem2.IsControllable := by
  rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have h0 : ![(8 : ℝ), 0] ∈ Matrix.reachableSubmodule counterexampleSystem2.A
      counterexampleSystem2.B := by
    rw [← generator_counterexampleSystem2.1]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]
  have h1 : ![(0 : ℝ), 1] ∈ Matrix.reachableSubmodule counterexampleSystem2.A
      counterexampleSystem2.B := by
    rw [← generator_counterexampleSystem2.2.1]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![1]
  have hx : x = (x 0 / 8) • ![(8 : ℝ), 0] + x 1 • ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private lemma mulVec_singleInput_eq_smul {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 1) ℝ} (k : ℕ) (v : Fin 1 → ℝ) :
    ((A ^ k) * B) *ᵥ v = v 0 • (((A ^ k) * B) *ᵥ ![1]) := by
  have hv : v = v 0 • ![1] := by ext j; fin_cases j; simp
  conv_lhs => rw [hv]
  rw [mulVec_smul]

private lemma sum_fin4_ce1 (u : Fin 4 → Fin 1 → ℝ) :
    ∑ k : Fin 4, ((counterexampleSystem1.A ^ (k : ℕ)) * counterexampleSystem1.B) *ᵥ u k =
      ![u 0 0 + u 2 0, u 1 0 + u 3 0] := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  rw [mulVec_singleInput_eq_smul 0 (u 0), mulVec_singleInput_eq_smul 1 (u 1),
    mulVec_singleInput_eq_smul 2 (u 2), mulVec_singleInput_eq_smul 3 (u 3),
    generator_counterexampleSystem1.1, generator_counterexampleSystem1.2.1,
    generator_counterexampleSystem1.2.2.1, generator_counterexampleSystem1.2.2.2]
  ext idx; fin_cases idx <;> simp

private lemma sum_fin4_ce2 (u : Fin 4 → Fin 1 → ℝ) :
    ∑ k : Fin 4, ((counterexampleSystem2.A ^ (k : ℕ)) * counterexampleSystem2.B) *ᵥ u k =
      ![8 * u 0 0 + 2 * u 2 0 + u 3 0, u 1 0 + (1 / 2) * u 2 0 + (1 / 2) * u 3 0] := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  rw [mulVec_singleInput_eq_smul 0 (u 0), mulVec_singleInput_eq_smul 1 (u 1),
    mulVec_singleInput_eq_smul 2 (u 2), mulVec_singleInput_eq_smul 3 (u 3),
    generator_counterexampleSystem2.1, generator_counterexampleSystem2.2.1,
    generator_counterexampleSystem2.2.2.1, generator_counterexampleSystem2.2.2.2]
  ext idx; fin_cases idx <;> simp <;> ring

private lemma mem_ce1_four_02 :
    ![(0 : ℝ), 2] ∈ unitControllabilityRegion counterexampleSystem1 4 := by
  rw [mem_unitControllabilityRegion_iff]
  refine ⟨![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1], fun k j ↦ ?_, ?_⟩
  · fin_cases j; fin_cases k <;> simp
  · rw [sum_fin4_ce1]
    ext idx; fin_cases idx
    · simp
    · simp; norm_num

/-- At horizon $N = 2 = n$, `horizonControllabilityLinearMap counterexampleSystem1 2` is injective,
so for every state $x_0 \in \mathbb{R}^2$, the solution space
`reachabilitySolutionSpace counterexampleSystem1 2 x₀` has at most one element and affine
dimension `0`. -/
theorem solutionSpaceDim_counterexampleSystem1_two_eq_zero (x₀ : Fin 2 → ℝ) :
    solutionSpaceDim (reachabilitySolutionSpace counterexampleSystem1 2 x₀) = 0 := by
  have hker : LinearMap.ker (horizonControllabilityLinearMap counterexampleSystem1 2) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, horizonControllabilityLinearMap_apply, Fin.sum_univ_two] at hu
    simp only [Fin.val_zero, Fin.val_one] at hu
    rw [mulVec_singleInput_eq_smul 0 (u 0), mulVec_singleInput_eq_smul 1 (u 1),
      generator_counterexampleSystem1.1, generator_counterexampleSystem1.2.1] at hu
    ext k j; fin_cases j; fin_cases k
    · simpa using congrFun hu 0
    · simpa using congrFun hu 1
  have hle := solutionSpaceDim_reachability_le_finrank_ker counterexampleSystem1 2 x₀
  rw [hker, finrank_bot] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- **Refutation of Literal Dimension Formulas Eqs. (`eq:a0237a`–`eq:a0237f`)**
(`paper03v3.tex:458–475`):
At horizon $N = 2$ and layer $k = 1$, for the controllable invertible 2D single-input system
$\Sigma_1 = \Sigma_2 = \mathrm{counterexampleSystem1}$ and state
$x_0 = (1, 0)^T \in R^{(1)}(1) \subseteq R^{(1)}(2)$, the solution space
$U^{(1)}_2(x_0)$ is nonempty (`x₀ ∈ unitControllabilityRegion counterexampleSystem1 2`) and has
actual affine dimension $\dim U^{(1)}_2(x_0) = 0$, refuting the paper's claimed formula
$\dim U^{(1)}_N(x_0) = N - k = 2 - 1 = 1$ (and $N - k + 1 = 2$). -/
theorem refuted_theorem1_eq_a0237_dim_formula :
    ∃ (sys : LDTSystem (Fin 2) (Fin 1)) (N k : ℕ) (x₀ : Fin 2 → ℝ),
      sys.IsControllable ∧ IsUnit sys.A.det ∧ k = 1 ∧ N = 2 ∧
      x₀ ∈ unitControllabilityRegion sys k ∧
      x₀ ∈ unitControllabilityRegion sys N ∧
      solutionSpaceDim (reachabilitySolutionSpace sys N x₀) = 0 ∧
      solutionSpaceDim (reachabilitySolutionSpace sys N x₀) ≠ N - k ∧
      solutionSpaceDim (reachabilitySolutionSpace sys N x₀) ≠ N - k + 1 := by
  have hdim := solutionSpaceDim_counterexampleSystem1_two_eq_zero ![(1 : ℝ), 0]
  have hmem1 : ![(1 : ℝ), 0] ∈ unitControllabilityRegion counterexampleSystem1 1 := by
    rw [mem_unitControllabilityRegion_iff]
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ by norm_num, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero]
    rw [mulVec_singleInput_eq_smul 0 (fun _ ↦ 1), generator_counterexampleSystem1.1, one_smul]
  refine ⟨counterexampleSystem1, 2, 1, ![(1 : ℝ), 0], isControllable_counterexampleSystem1,
    isUnit_det_counterexampleSystem1, rfl, rfl, hmem1,
    unitControllabilityRegion_subset_of_le counterexampleSystem1 (by decide : 1 ≤ 2) hmem1,
    hdim, by rw [hdim]; decide, by rw [hdim]; decide⟩

/-- Region inclusion $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le 4$ (`eq:a0228`) between
`counterexampleSystem1` and `counterexampleSystem2`. -/
theorem unitControllabilityRegion_counterexample1_subset_counterexample2 :
    ∀ i ≤ 4,
      unitControllabilityRegion counterexampleSystem1 i ⊆
        unitControllabilityRegion counterexampleSystem2 i := by
  intro i hi x hx
  rw [mem_unitControllabilityRegion_iff] at hx ⊢
  rcases hx with ⟨z, hz, rfl⟩
  interval_cases i
  · refine ⟨0, fun k j ↦ Fin.elim0 k, by simp⟩
  · refine ⟨fun _ _ ↦ z 0 0 / 8, fun k j ↦ ?_, ?_⟩
    · have h := hz 0 0
      linarith [abs_div (z 0 0) (8 : ℝ), show |(8 : ℝ)| = 8 by norm_num]
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Fin.val_zero]
      rw [mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 0 (z 0),
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 0 (fun _ ↦ z 0 0 / 8),
        generator_counterexampleSystem1.1, generator_counterexampleSystem2.1]
      ext idx; fin_cases idx <;> simp
  · refine ⟨![fun _ ↦ z 0 0 / 8, fun _ ↦ z 1 0], fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k
      · have h := hz 0 0
        change |z 0 0 / 8| ≤ 1
        rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]; linarith
      · simpa using hz 1 0
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      rw [mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 0 (z 0),
        mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 1 (z 1),
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 0,
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 1,
        generator_counterexampleSystem1.1, generator_counterexampleSystem1.2.1,
        generator_counterexampleSystem2.1, generator_counterexampleSystem2.2.1]
      ext idx; fin_cases idx <;> simp
  · refine ⟨![fun _ ↦ (z 0 0 + z 2 0) / 8, fun _ ↦ z 1 0, fun _ ↦ 0], fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k
      · have habs : |z 0 0 + z 2 0| ≤ 2 := (abs_add_le _ _).trans (by linarith [hz 0 0, hz 2 0])
        change |(z 0 0 + z 2 0) / 8| ≤ 1
        rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]; linarith
      · simpa using hz 1 0
      · simp
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 0 (z 0),
        mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 1 (z 1),
        mulVec_singleInput_eq_smul (A := counterexampleSystem1.A) 2 (z 2),
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 0,
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 1,
        mulVec_singleInput_eq_smul (A := counterexampleSystem2.A) 2,
        generator_counterexampleSystem1.1, generator_counterexampleSystem1.2.1,
        generator_counterexampleSystem1.2.2.1, generator_counterexampleSystem2.1,
        generator_counterexampleSystem2.2.1, generator_counterexampleSystem2.2.2.1]
      ext idx; fin_cases idx <;> simp
  · let X : ℝ := z 0 0 + z 2 0
    let Y : ℝ := z 1 0 + z 3 0
    have hX : |X| ≤ 2 := (abs_add_le (z 0 0) (z 2 0)).trans (by linarith [hz 0 0, hz 2 0])
    have hY : |Y| ≤ 2 := (abs_add_le (z 1 0) (z 3 0)).trans (by linarith [hz 1 0, hz 3 0])
    refine ⟨![fun _ ↦ (X - (3 / 2) * Y) / 8, fun _ ↦ Y / 2, fun _ ↦ Y / 2, fun _ ↦ Y / 2],
      fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k
      · have hXY : |X - (3 / 2) * Y| ≤ 5 := by
          have := abs_sub X ((3 / 2) * Y)
          rw [abs_mul, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num] at this
          linarith
        change |(X - (3 / 2) * Y) / 8| ≤ 1
        rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]; linarith
      · change |Y / 2| ≤ 1; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
      · change |Y / 2| ≤ 1; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
      · change |Y / 2| ≤ 1; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    · rw [sum_fin4_ce1, sum_fin4_ce2]
      ext idx; fin_cases idx <;> simp [X, Y] <;> ring

/-- At state $x_0 = (0, 2)^T$, the solution space of $\Sigma_1$ at horizon $N = 4$ contains the
entire line segment $t \mapsto (t, 1, -t, 1)$ for $t \in [-1, 1]$ and has affine dimension at
least $1$. -/
theorem one_le_solutionSpaceDim_counterexampleSystem1 :
    1 ≤ solutionSpaceDim (reachabilitySolutionSpace counterexampleSystem1 4 ![(0 : ℝ), 2]) := by
  let u₀ : Fin 4 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1]
  let u₁ : Fin 4 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1]
  have hu₀ : u₀ ∈ reachabilitySolutionSpace counterexampleSystem1 4 ![(0 : ℝ), 2] := by
    rw [mem_reachabilitySolutionSpace_iff]
    refine ⟨fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k <;> simp [u₀]
    · rw [sum_fin4_ce1]; ext idx; fin_cases idx
      · simp [u₀]
      · simp [u₀]; norm_num
  have hu₁ : u₁ ∈ reachabilitySolutionSpace counterexampleSystem1 4 ![(0 : ℝ), 2] := by
    rw [mem_reachabilitySolutionSpace_iff]
    refine ⟨fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k <;> simp [u₁]
    · rw [sum_fin4_ce1]; ext idx; fin_cases idx
      · simp [u₁]
      · simp [u₁]; norm_num
  have hmem : u₁ -ᵥ u₀ ∈
      (affineSpan ℝ (reachabilitySolutionSpace counterexampleSystem1 4 ![(0 : ℝ), 2])).direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hu₁) (mem_affineSpan ℝ hu₀)
  have hne : u₁ -ᵥ u₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [u₀, u₁] at h0
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u₁ -ᵥ u₀, hmem⟩, Subtype.coe_ne_coe.mp hne⟩

/-- At the same state $x_0 = (0, 2)^T$, the solution space of $\Sigma_2$ at horizon $N = 4$ is a
singleton $\{(-3/8, 1, 1, 1)\}$ and therefore has affine dimension $0$. -/
theorem solutionSpaceDim_counterexampleSystem2_eq_zero :
    solutionSpaceDim (reachabilitySolutionSpace counterexampleSystem2 4 ![(0 : ℝ), 2]) = 0 := by
  have hsub :
      (reachabilitySolutionSpace counterexampleSystem2 4 ![(0 : ℝ), 2]).Subsingleton := by
    intro u hu v hv
    rw [mem_reachabilitySolutionSpace_iff] at hu hv
    rcases hu with ⟨hu_bnd, hu_eq⟩
    rcases hv with ⟨hv_bnd, hv_eq⟩
    rw [sum_fin4_ce2] at hu_eq hv_eq
    have hu_x := congrFun hu_eq 0
    have hu_y := congrFun hu_eq 1
    have hv_x := congrFun hv_eq 0
    have hv_y := congrFun hv_eq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu_x hu_y hv_x hv_y
    have hu1 : u 1 0 ≤ 1 := (le_abs_self _).trans (hu_bnd 1 0)
    have hu2 : u 2 0 ≤ 1 := (le_abs_self _).trans (hu_bnd 2 0)
    have hu3 : u 3 0 ≤ 1 := (le_abs_self _).trans (hu_bnd 3 0)
    have hv1 : v 1 0 ≤ 1 := (le_abs_self _).trans (hv_bnd 1 0)
    have hv2 : v 2 0 ≤ 1 := (le_abs_self _).trans (hv_bnd 2 0)
    have hv3 : v 3 0 ≤ 1 := (le_abs_self _).trans (hv_bnd 3 0)
    ext k j; fin_cases j; fin_cases k
    · change u 0 0 = v 0 0; linarith
    · change u 1 0 = v 1 0; linarith
    · change u 2 0 = v 2 0; linarith
    · change u 3 0 = v 3 0; linarith
  have hdir :
      (affineSpan ℝ (reachabilitySolutionSpace counterexampleSystem2 4 ![(0 : ℝ), 2])).direction =
        ⊥ := by
    rw [direction_affineSpan, vectorSpan_def, ← le_bot_iff, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp [hsub hu hv]
  rw [solutionSpaceDim_def, hdir, finrank_bot]

/-- **Refutation of Literal Eq. (`eq:a0241`) at Shared Boundary States**
(`th:t0301`, `paper03v3.tex:416–418, 484`):
There exist two controllable, nonsingular single-input LDT systems $\Sigma_1$ and $\Sigma_2$ on
$\mathbb{R}^2$, horizon $N = 4 \ge n$, and state $x_0 = (0, 2)^T$ satisfying all standing and
theorem hypotheses of Theorem 1 ($R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le N$ and
$x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$) such that
$\dim U^{(1)}_N(x_0) \ge 1 > 0 = \dim U^{(2)}_N(x_0)$, i.e.,
$\neg (\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0))$. -/
theorem refuted_theorem1_eq_a0241_boundary_solutionSpaceDim :
    ¬ (∀ (sys₁ sys₂ : LDTSystem (Fin 2) (Fin 1)) (N : ℕ) (x₀ : Fin 2 → ℝ),
      sys₁.IsControllable → sys₂.IsControllable →
      IsUnit sys₁.A.det → IsUnit sys₂.A.det →
      Fintype.card (Fin 2) ≤ N →
      (∀ i ≤ N, unitControllabilityRegion sys₁ i ⊆ unitControllabilityRegion sys₂ i) →
      x₀ ∈ unitControllabilityRegion sys₁ N ∩ unitControllabilityRegion sys₂ N →
      solutionSpaceDim (reachabilitySolutionSpace sys₁ N x₀) ≤
        solutionSpaceDim (reachabilitySolutionSpace sys₂ N x₀)) := by
  intro h
  have hle := h counterexampleSystem1 counterexampleSystem2 4 ![(0 : ℝ), 2]
    isControllable_counterexampleSystem1 isControllable_counterexampleSystem2
    isUnit_det_counterexampleSystem1 isUnit_det_counterexampleSystem2
    (by decide) unitControllabilityRegion_counterexample1_subset_counterexample2
    ⟨mem_ce1_four_02,
      unitControllabilityRegion_counterexample1_subset_counterexample2 4 le_rfl mem_ce1_four_02⟩
  have h1 := one_le_solutionSpaceDim_counterexampleSystem1
  have h2 := solutionSpaceDim_counterexampleSystem2_eq_zero
  omega

/-- Public non-vacuity witness showing that all standing and local hypotheses of Theorem 1 are
jointly inhabited on genuine controllable, nonsingular 2D LDT systems. -/
theorem theorem1_hypotheses_nonvacuous :
    ∃ (sys₁ sys₂ : LDTSystem (Fin 2) (Fin 1)) (N : ℕ) (x₀ : Fin 2 → ℝ),
      sys₁.IsControllable ∧ sys₂.IsControllable ∧
      IsUnit sys₁.A.det ∧ IsUnit sys₂.A.det ∧
      Fintype.card (Fin 2) ≤ N ∧
      x₀ ≠ 0 ∧
      (∀ i ≤ N, unitControllabilityRegion sys₁ i ⊆ unitControllabilityRegion sys₂ i) ∧
      x₀ ∈ unitControllabilityRegion sys₁ N ∩ unitControllabilityRegion sys₂ N :=
  ⟨counterexampleSystem1, counterexampleSystem2, 4, ![(0 : ℝ), 2],
    isControllable_counterexampleSystem1, isControllable_counterexampleSystem2,
    isUnit_det_counterexampleSystem1, isUnit_det_counterexampleSystem2,
    by decide, fun h ↦ by have h1 := congrFun h 1; norm_num at h1,
    unitControllabilityRegion_counterexample1_subset_counterexample2,
    ⟨mem_ce1_four_02,
      unitControllabilityRegion_counterexample1_subset_counterexample2 4 le_rfl
        mem_ce1_four_02⟩⟩

/-! ## §5.5 Stabilizing-Problem Duality and Counterexample to Eq. (`eq:a0241`) for `eq:a0236` -/

/-- The dual LDT system $\Sigma^\vee = (A^{-1}, A^{-1} B)$ translating between the stabilizing
problem (`eq:a0236`, $R^c(N)$) and the broad/reachability problem ($R(N)$). -/
noncomputable def dualSystem [Fintype n] [DecidableEq n] (sys : LDTSystem n r) :
    LDTSystem n r where
  A := sys.A⁻¹
  B := sys.A⁻¹ * sys.B

@[simp]
theorem dualSystem_A [Fintype n] [DecidableEq n] (sys : LDTSystem n r) :
    (dualSystem sys).A = sys.A⁻¹ := by rfl

@[simp]
theorem dualSystem_B [Fintype n] [DecidableEq n] (sys : LDTSystem n r) :
    (dualSystem sys).B = sys.A⁻¹ * sys.B := by rfl

theorem isUnit_det_dualSystem [Fintype n] [DecidableEq n] (sys : LDTSystem n r)
    (hA : IsUnit sys.A.det) :
    IsUnit (dualSystem sys).A.det := by
  rw [dualSystem_A, isUnit_iff_exists_inv]
  exact ⟨sys.A.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hA, Matrix.det_one]⟩

theorem dualSystem_dualSystem [Fintype n] [DecidableEq n] (sys : LDTSystem n r)
    (hA : IsUnit sys.A.det) :
    dualSystem (dualSystem sys) = sys := by
  ext i j
  · simp [dualSystem_A, Matrix.nonsing_inv_nonsing_inv _ hA]
  · simp [dualSystem_A, dualSystem_B, Matrix.nonsing_inv_nonsing_inv _ hA,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA]

private lemma dualSystem_inv_pow_mul_B [Fintype n] [DecidableEq n] (sys : LDTSystem n r)
    (hA : IsUnit sys.A.det) (k : ℕ) :
    ((dualSystem sys).A⁻¹ ^ (k + 1)) * (dualSystem sys).B = (sys.A ^ k) * sys.B := by
  rw [dualSystem_A, dualSystem_B, Matrix.nonsing_inv_nonsing_inv _ hA, pow_succ,
    Matrix.mul_assoc, ← Matrix.mul_assoc sys.A sys.A⁻¹ sys.B,
    Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

private lemma reachableSubmodule_le_dualSystem [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) :
    Matrix.reachableSubmodule sys.A sys.B ≤
      Matrix.reachableSubmodule (dualSystem sys).A (dualSystem sys).B := by
  set W := Matrix.reachableSubmodule (dualSystem sys).A (dualSystem sys).B
  let f : W →ₗ[ℝ] W := (dualSystem sys).A.mulVecLin.restrict fun x hx ↦
    Matrix.map_mulVecLin_reachableSubmodule_le (dualSystem sys).A (dualSystem sys).B ⟨x, hx, rfl⟩
  have hfinj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have heq : sys.A⁻¹ *ᵥ x = sys.A⁻¹ *ᵥ y := by
      simpa [f, dualSystem_A] using congrArg Subtype.val hxy
    have hmul := congrArg (fun v ↦ sys.A *ᵥ v) heq
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec] at hmul
    exact Subtype.ext hmul
  have hA_mem : ∀ x ∈ W, sys.A *ᵥ x ∈ W := by
    intro x hx
    rcases LinearMap.surjective_of_injective hfinj ⟨x, hx⟩ with ⟨⟨y, hy⟩, hfy⟩
    have hyx : sys.A⁻¹ *ᵥ y = x := by simpa [f, dualSystem_A] using congrArg Subtype.val hfy
    have hAx : sys.A *ᵥ x = y := by
      rw [← hyx, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
    rwa [hAx]
  have hpow : ∀ (k : ℕ) (v : r → ℝ), (sys.A ^ k * sys.B) *ᵥ v ∈ W := by
    intro k
    induction k with
    | zero =>
      intro v
      have hAv := hA_mem _ (Matrix.mulVec_mem_reachableSubmodule
        (dualSystem sys).A (dualSystem sys).B v)
      rw [dualSystem_B, mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hA, Matrix.one_mul] at hAv
      simpa using hAv
    | succ k ih =>
      intro v
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
      exact hA_mem _ (ih v)
  rw [Matrix.reachableSubmodule_def]
  exact iSup_le fun k _ ⟨v, hv⟩ ↦ hv ▸ hpow k v

/-- The duality involution $\Sigma \mapsto \Sigma^\vee = (A^{-1}, A^{-1} B)$ preserves state
controllability for every nonsingular LDT system. -/
theorem isControllable_dualSystem_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) :
    (dualSystem sys).IsControllable ↔ sys.IsControllable := by
  have heq : Matrix.reachableSubmodule (dualSystem sys).A (dualSystem sys).B =
      Matrix.reachableSubmodule sys.A sys.B := by
    refine le_antisymm ?_ (reachableSubmodule_le_dualSystem sys hA)
    have hle := reachableSubmodule_le_dualSystem (dualSystem sys) (isUnit_det_dualSystem sys hA)
    rwa [dualSystem_dualSystem sys hA] at hle
  rw [LDTSystem.isControllable_iff, LDTSystem.isControllable_iff,
    Matrix.isControllable_iff, Matrix.isControllable_iff, heq]

/-- Under $\Sigma^\vee = (A^{-1}, A^{-1} B)$, the stabilizing narrow controllability region
$R^c(N)$ equals the broad unit controllability region $R(N)$ of $\Sigma$. -/
theorem narrowControllabilityRegion_dualSystem_unit [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) (N : ℕ) :
    narrowControllabilityRegion (dualSystem sys) N (unitInputConstraint N) =
      unitControllabilityRegion sys N := by
  ext x
  rw [mem_narrowControllabilityRegion_iff, mem_unitControllabilityRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_unitInputConstraint_iff] at hu
    refine ⟨-u, fun k j ↦ by simp [hu k j], ?_⟩
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [dualSystem_inv_pow_mul_B sys hA])
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, (mem_unitInputConstraint_iff N (-z)).mpr fun k j ↦ by simp [hz k j], ?_⟩
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dualSystem_inv_pow_mul_B sys hA]

/-- Under $\Sigma^\vee = (A^{-1}, A^{-1} B)$, the stabilizing solution space (`eq:a0236`) is the
negated image of the reachability solution space of $\Sigma$. -/
theorem stabilizingSolutionSpace_dualSystem [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) (N : ℕ) (x₀ : n → ℝ) :
    stabilizingSolutionSpace (dualSystem sys) N x₀ =
      (fun u ↦ -u) '' reachabilitySolutionSpace sys N x₀ := by
  ext u
  rw [mem_stabilizingSolutionSpace_iff, mem_image]
  constructor
  · rintro ⟨hu, heq⟩
    refine ⟨-u, (mem_reachabilitySolutionSpace_iff _ _ _ _).mpr
      ⟨fun k j ↦ by simp [hu k j], ?_⟩, neg_neg u⟩
    rw [← heq]
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [dualSystem_inv_pow_mul_B sys hA])
  · rintro ⟨v, hv, rfl⟩
    rw [mem_reachabilitySolutionSpace_iff] at hv
    refine ⟨fun k j ↦ by simp [hv.1 k j], ?_⟩
    rw [← hv.2]
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dualSystem_inv_pow_mul_B sys hA]

open scoped Pointwise in
/-- Negating every point of a set preserves its affine solution-space dimension. -/
theorem solutionSpaceDim_neg_image {N : ℕ} (S : Set (Fin N → r → ℝ)) :
    solutionSpaceDim ((fun u ↦ -u) '' S) = solutionSpaceDim S := by
  have hdir : (affineSpan ℝ ((fun u ↦ -u) '' S)).direction = (affineSpan ℝ S).direction := by
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
      have h : (-u₁) -ᵥ (-u₂) = -(u₁ -ᵥ u₂) := by simp [vsub_eq_sub, sub_eq_add_neg, add_comm]
      change (-u₁) -ᵥ (-u₂) ∈ Submodule.span ℝ (S -ᵥ S)
      rw [h]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨u₁, hu₁, u₂, hu₂, rfl⟩)
    · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have h : u₁ -ᵥ u₂ = -((-u₁) -ᵥ (-u₂)) := by simp [vsub_eq_sub, sub_eq_add_neg, add_comm]
      change u₁ -ᵥ u₂ ∈ Submodule.span ℝ (((fun u ↦ -u) '' S) -ᵥ ((fun u ↦ -u) '' S))
      rw [h]
      exact Submodule.neg_mem _
        (Submodule.subset_span ⟨-u₁, ⟨u₁, hu₁, rfl⟩, -u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩)
  rw [solutionSpaceDim_def, solutionSpaceDim_def, hdir]

theorem solutionSpaceDim_stabilizing_dualSystem [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) (N : ℕ) (x₀ : n → ℝ) :
    solutionSpaceDim (stabilizingSolutionSpace (dualSystem sys) N x₀) =
      solutionSpaceDim (reachabilitySolutionSpace sys N x₀) := by
  rw [stabilizingSolutionSpace_dualSystem sys hA N x₀, solutionSpaceDim_neg_image]

/-- **Sharp Repaired Theorem 1, Conclusion 2 (Stabilizing Problem under Boundary-Disjoint
Inclusion)**: if $\Sigma_1$ and $\Sigma_2$ are controllable with nonsingular state matrices,
$N \ge \mathrm{card}(n)$, $R^{c,(1)}(N) \subseteq R^{c,(2)}(N)$, and
$\partial R^{c,(1)}(N) \cap \partial R^{c,(2)}(N) = \emptyset$, then every
$x_0 \in R^{c,(1)}(N)$ satisfies both
$\dim U^{c,(1)}_N(x_0) \le \dim U^{c,(2)}_N(x_0)$ and
$\dim U^{c,(2)}_N(x_0) = N \cdot \mathrm{card}(r) - \mathrm{card}(n)$. -/
theorem repaired_theorem1_part2_stabilizing_of_interior_inclusion
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys₁ sys₂ : LDTSystem n r) {N : ℕ}
    (hctrl₁ : sys₁.IsControllable) (hctrl₂ : sys₂.IsControllable)
    (hA₁ : IsUnit sys₁.A.det) (hA₂ : IsUnit sys₂.A.det)
    (hN : Fintype.card n ≤ N)
    (hsub : narrowControllabilityRegion sys₁ N (unitInputConstraint N) ⊆
      narrowControllabilityRegion sys₂ N (unitInputConstraint N))
    (hdisj : frontier (narrowControllabilityRegion sys₁ N (unitInputConstraint N)) ∩
      frontier (narrowControllabilityRegion sys₂ N (unitInputConstraint N)) = ∅)
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ narrowControllabilityRegion sys₁ N (unitInputConstraint N)) :
    solutionSpaceDim (stabilizingSolutionSpace sys₁ N x₀) ≤
      solutionSpaceDim (stabilizingSolutionSpace sys₂ N x₀) ∧
    solutionSpaceDim (stabilizingSolutionSpace sys₂ N x₀) =
      N * Fintype.card r - Fintype.card n := by
  let d₁ := dualSystem sys₁
  let d₂ := dualSystem sys₂
  have hdd₁ : dualSystem d₁ = sys₁ := dualSystem_dualSystem sys₁ hA₁
  have hdd₂ : dualSystem d₂ = sys₂ := dualSystem_dualSystem sys₂ hA₂
  have hdet₁ : IsUnit d₁.A.det := isUnit_det_dualSystem sys₁ hA₁
  have hdet₂ : IsUnit d₂.A.det := isUnit_det_dualSystem sys₂ hA₂
  have hreg₁ : narrowControllabilityRegion sys₁ N (unitInputConstraint N) =
      unitControllabilityRegion d₁ N := by
    rw [← hdd₁, narrowControllabilityRegion_dualSystem_unit d₁ hdet₁ N]
  have hreg₂ : narrowControllabilityRegion sys₂ N (unitInputConstraint N) =
      unitControllabilityRegion d₂ N := by
    rw [← hdd₂, narrowControllabilityRegion_dualSystem_unit d₂ hdet₂ N]
  rw [hreg₁, hreg₂] at hsub hdisj
  rw [hreg₁] at hx₀
  have hrep := repaired_theorem1_part2_of_interior_inclusion d₁ d₂
    ((isControllable_dualSystem_iff sys₁ hA₁).mpr hctrl₁)
    ((isControllable_dualSystem_iff sys₂ hA₂).mpr hctrl₂) hN hsub hdisj hx₀
  rw [← hdd₁, ← hdd₂, solutionSpaceDim_stabilizing_dualSystem d₁ hdet₁ N x₀,
    solutionSpaceDim_stabilizing_dualSystem d₂ hdet₂ N x₀]
  exact hrep

/-- **Refutation of Literal Eq. (`eq:a0241`) for the Stabilizing Control Problem (`eq:a0236`)**
(`th:t0301`, `paper03v3.tex:416–418, 454, 484`):
Applying the duality involution $\Sigma \mapsto (A^{-1}, A^{-1} B)$ to `counterexampleSystem1` and
`counterexampleSystem2` produces two controllable, nonsingular 2D single-input LDT systems
satisfying $R^{c,(1)}(i) \subseteq R^{c,(2)}(i)$ for all $i \le 4$ and a shared boundary state
$x_0 = (0, 2)^T \in R^{c,(1)}(4) \cap R^{c,(2)}(4)$ with
$\dim U^{c,(1)}_4(x_0) \ge 1 > 0 = \dim U^{c,(2)}_4(x_0)$. -/
theorem refuted_theorem1_eq_a0241_stabilizing_solutionSpaceDim :
    ¬ (∀ (sys₁ sys₂ : LDTSystem (Fin 2) (Fin 1)) (N : ℕ) (x₀ : Fin 2 → ℝ),
      sys₁.IsControllable → sys₂.IsControllable →
      IsUnit sys₁.A.det → IsUnit sys₂.A.det →
      Fintype.card (Fin 2) ≤ N →
      (∀ i ≤ N,
        narrowControllabilityRegion sys₁ i (unitInputConstraint i) ⊆
          narrowControllabilityRegion sys₂ i (unitInputConstraint i)) →
      x₀ ∈ narrowControllabilityRegion sys₁ N (unitInputConstraint N) ∩
        narrowControllabilityRegion sys₂ N (unitInputConstraint N) →
      solutionSpaceDim (stabilizingSolutionSpace sys₁ N x₀) ≤
        solutionSpaceDim (stabilizingSolutionSpace sys₂ N x₀)) := by
  intro h
  let d₁ := dualSystem counterexampleSystem1
  let d₂ := dualSystem counterexampleSystem2
  have hsub : ∀ i ≤ 4,
      narrowControllabilityRegion d₁ i (unitInputConstraint i) ⊆
        narrowControllabilityRegion d₂ i (unitInputConstraint i) := fun i hi ↦ by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1,
      narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem2]
    exact unitControllabilityRegion_counterexample1_subset_counterexample2 i hi
  have hx₀_d1 : ![(0 : ℝ), 2] ∈ narrowControllabilityRegion d₁ 4 (unitInputConstraint 4) := by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1]
    exact mem_ce1_four_02
  have hle := h d₁ d₂ 4 ![(0 : ℝ), 2]
    ((isControllable_dualSystem_iff _ isUnit_det_counterexampleSystem1).mpr
      isControllable_counterexampleSystem1)
    ((isControllable_dualSystem_iff _ isUnit_det_counterexampleSystem2).mpr
      isControllable_counterexampleSystem2)
    (isUnit_det_dualSystem _ isUnit_det_counterexampleSystem1)
    (isUnit_det_dualSystem _ isUnit_det_counterexampleSystem2)
    (by decide) hsub ⟨hx₀_d1, hsub 4 le_rfl hx₀_d1⟩
  rw [solutionSpaceDim_stabilizing_dualSystem _ isUnit_det_counterexampleSystem1,
    solutionSpaceDim_stabilizing_dualSystem _ isUnit_det_counterexampleSystem2] at hle
  have h1 := one_le_solutionSpaceDim_counterexampleSystem1
  have h2 := solutionSpaceDim_counterexampleSystem2_eq_zero
  omega

/-- Public non-vacuity witness showing that the hypotheses of `property3_minStabilizingSteps_eq`
are jointly inhabited on a nonsingular 2D LDT system and nonzero initial state. -/
theorem property3_stabilizing_hypotheses_nonvacuous :
    ∃ (sys : LDTSystem (Fin 2) (Fin 1)) (N : ℕ) (x₀ : Fin 2 → ℝ),
      IsUnit sys.A.det ∧ 0 < N ∧ x₀ ≠ 0 ∧
      x₀ ∈ narrowControllabilityRegion sys N (unitInputConstraint N) \
        narrowControllabilityRegion sys (N - 1) (unitInputConstraint (N - 1)) := by
  let d₁ := dualSystem counterexampleSystem1
  have hmem2 : ![(0 : ℝ), 1] ∈ narrowControllabilityRegion d₁ 2 (unitInputConstraint 2) := by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1,
      mem_unitControllabilityRegion_iff]
    refine ⟨![fun _ ↦ 0, fun _ ↦ 1], fun k j ↦ ?_, ?_⟩
    · fin_cases j; fin_cases k <;> simp
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      rw [mulVec_singleInput_eq_smul 0, mulVec_singleInput_eq_smul 1,
        generator_counterexampleSystem1.1, generator_counterexampleSystem1.2.1]
      ext idx; fin_cases idx <;> simp
  have hnot1 : ![(0 : ℝ), 1] ∉ narrowControllabilityRegion d₁ 1 (unitInputConstraint 1) := by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1,
      mem_unitControllabilityRegion_iff]
    rintro ⟨z, -, hz⟩
    rw [Fin.sum_univ_one] at hz
    simp only [Fin.val_zero] at hz
    rw [mulVec_singleInput_eq_smul 0 (z 0), generator_counterexampleSystem1.1] at hz
    have h1 := congrFun hz 1
    simp at h1
  exact ⟨d₁, 2, ![(0 : ℝ), 1], isUnit_det_dualSystem _ isUnit_det_counterexampleSystem1,
    by decide, fun h ↦ by have h1 := congrFun h 1; norm_num at h1, ⟨hmem2, hnot1⟩⟩

/-- Public non-vacuity witness showing that the standing and local hypotheses of
`theorem1_part1_minStabilizingSteps_le` are jointly inhabited on controllable, nonsingular 2D LDT
systems and a nonzero initial state. -/
theorem theorem1_stabilizing_hypotheses_nonvacuous :
    ∃ (sys₁ sys₂ : LDTSystem (Fin 2) (Fin 1)) (N : ℕ) (x₀ : Fin 2 → ℝ),
      sys₁.IsControllable ∧ sys₂.IsControllable ∧
      IsUnit sys₁.A.det ∧ IsUnit sys₂.A.det ∧
      Fintype.card (Fin 2) ≤ N ∧
      x₀ ≠ 0 ∧
      (∀ i ≤ N,
        narrowControllabilityRegion sys₁ i (unitInputConstraint i) ⊆
          narrowControllabilityRegion sys₂ i (unitInputConstraint i)) ∧
      x₀ ∈ narrowControllabilityRegion sys₁ N (unitInputConstraint N) ∩
        narrowControllabilityRegion sys₂ N (unitInputConstraint N) := by
  let d₁ := dualSystem counterexampleSystem1
  let d₂ := dualSystem counterexampleSystem2
  have hsub : ∀ i ≤ 4,
      narrowControllabilityRegion d₁ i (unitInputConstraint i) ⊆
        narrowControllabilityRegion d₂ i (unitInputConstraint i) := fun i hi ↦ by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1,
      narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem2]
    exact unitControllabilityRegion_counterexample1_subset_counterexample2 i hi
  have hx₀_d1 : ![(0 : ℝ), 2] ∈ narrowControllabilityRegion d₁ 4 (unitInputConstraint 4) := by
    rw [narrowControllabilityRegion_dualSystem_unit _ isUnit_det_counterexampleSystem1]
    exact mem_ce1_four_02
  exact ⟨d₁, d₂, 4, ![(0 : ℝ), 2],
    (isControllable_dualSystem_iff _ isUnit_det_counterexampleSystem1).mpr
      isControllable_counterexampleSystem1,
    (isControllable_dualSystem_iff _ isUnit_det_counterexampleSystem2).mpr
      isControllable_counterexampleSystem2,
    isUnit_det_dualSystem _ isUnit_det_counterexampleSystem1,
    isUnit_det_dualSystem _ isUnit_det_counterexampleSystem2,
    by decide, fun h ↦ by have h1 := congrFun h 1; norm_num at h1,
    hsub, ⟨hx₀_d1, hsub 4 le_rfl hx₀_d1⟩⟩

end Papers.arxiv_2004_05619
