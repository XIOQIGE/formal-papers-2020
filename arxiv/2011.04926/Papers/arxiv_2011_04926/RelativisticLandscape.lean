module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Sun, Tiantian Fang, Alex Schwing,
   "Towards a Better Global Loss Landscape of GANs", arXiv:2011.04926 (v1),
   https://arxiv.org/abs/2011.04926. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2011_04926.SeparableLandscape

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Real

/-!
# Relativistic-Pairing GAN (RpGAN) Function-Space Loss Landscape

Formalization of the general `n`-sample function-space loss landscape for Relativistic-Pairing
GANs (Section 4.1 and Appendix J of Sun, Fang, and Schwing, *Towards a Better Global Loss
Landscape of GANs*, `arXiv:2011.04926v1`) under standard Lean axioms.

## Main declarations

- `IsGlobalMin`, `IsGlobalMinReachable`, `IsGlobalMin.isGlobalMinReachable`,
  `isGlobalMinReachable_trans`, `not_isGlobalMinReachable_of_isStrictLocalMin`,
  `not_isGlobalMinReachable_empSepLoss_of_mem_modeCollapsedSet`: global-min-reachability predicate,
  path concatenation, topological obstruction at sub-optimal strict local minima, and unreachability
  of mode-collapsed configurations for Separable-GANs.
- `RpAssumption1`, `RpAssumption2`, `zeroSumSet`, `sum_le_mul_apply_zero_of_sum_eq_zero`,
  `sSup_sum_zeroSumSet_eq`: standing zero-supremum and concavity assumptions on the relativistic
  scalar loss `h : ℝ → ℝ` and the zero-sum concave supremum identity `\xi_{\mathrm{R}}(m) = m h(0)`.
- `funcWalk`, `IsCycleVertex`, `cycleVertices`, `cyclePerm`, `exists_iterate_mem_cycleVertices`,
  `cycleVertices_nonempty`, `treeDepth`, `treeRoot`, `treeRoot_mem_cycleVertices`,
  `treeDepth_eq_zero_iff`, `treeDepth_of_not_mem_cycleVertices`,
  `sum_cycleVertices_sub_apply_eq_zero`, `sum_cycleVertices_apply_sub_le`: decomposition of any
  finite out-degree-1 functional directed graph into disjoint cycles and cycle-rooted trees.
- `empRpDiscObj`, `empRpLoss`, `rpNext`, `rpCycleIndices`, `empRpLoss_eq_card_rpCycleIndices`:
  empirical function-space RpGAN objective, augmented pairing graph on `Option (Fin n)`, and exact
  loss formula `g_{\mathrm{R}}(Y) = \frac{|V_c(X, Y)|}{n} h(0)`.
- `apply_zero_le_empRpLoss`, `empRpLoss_nonpos`, `rpCycleIndices_eq_univ_iff`,
  `empRpLoss_eq_apply_zero_iff`: global minimum `h(0)` achieved if and only if
  `{y_1, \dots, y_n} = {x_1, \dots, x_n}`.
- `exists_antitone_path_card_rpCycleIndices_succ`, `isGlobalMinReachable_empRpLoss`: incremental
  cycle-creation path lemma and global-min-reachability of every configuration `Y` for `empRpLoss`.
- `rpAssumption1_jsScalarLoss`, `rpAssumption2_jsScalarLoss`,
  `empRpLoss_jsScalarLoss_eq_neg_log_two_iff`, `isGlobalMinReachable_empRpLoss_jsScalarLoss`,
  `rpHingeScalarLoss`, `rpLsScalarLoss`: concrete realizations for RS-GAN, Rp-Hinge-GAN, and
  Rp-LS-GAN.

## Source correspondence

- `sec3_main_resut.tex:58-68`, `append4_d_param.tex:375-380`: `empRpDiscObj`, `empRpLoss`,
  `IsGlobalMin`, `IsGlobalMinReachable`, `not_isGlobalMinReachable_of_isStrictLocalMin`.
- `sec3_main_resut.tex:72-79`, `append4_c_Thm2_proof.tex:625-631`: `RpAssumption1`,
  `RpAssumption2`, `zeroSumSet`, `sum_le_mul_apply_zero_of_sum_eq_zero`, `sSup_sum_zeroSumSet_eq`.
- `append4_c_Thm2_proof.tex:162-174, 441-539`: `funcWalk`, `IsCycleVertex`, `cycleVertices`,
  `cyclePerm`, `treeDepth`, `treeRoot`, `treeDepth_of_not_mem_cycleVertices`.
- `sec3_main_resut.tex:88-95`, `append4_c_Thm2_proof.tex:15-22, 130-434, 546-698`:
  `empRpLoss_eq_card_rpCycleIndices`, `empRpLoss_eq_apply_zero_iff`,
  `exists_antitone_path_card_rpCycleIndices_succ`, `isGlobalMinReachable_empRpLoss`.
- `sec3_main_resut.tex:101-105`, `append4_c_Thm2_proof.tex:15-22`: `rpAssumption1_jsScalarLoss`,
  `rpAssumption2_jsScalarLoss`, `rpHingeScalarLoss`, `rpLsScalarLoss`, and their landscape
  specializations.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2011_04926

/-! ### Section 1: Global-min-reachability and strict local minimum obstruction -/

/-- `IsGlobalMin F wStar` means that `wStar` achieves the global minimum of `F : α → ℝ`. -/
def IsGlobalMin {α : Type*} (F : α → ℝ) (wStar : α) : Prop :=
  ∀ w : α, F wStar ≤ F w

lemma isGlobalMin_def {α : Type*} (F : α → ℝ) (wStar : α) :
    IsGlobalMin F wStar = (∀ w : α, F wStar ≤ F w) := by rfl

@[simp]
theorem isGlobalMin_iff {α : Type*} {F : α → ℝ} {wStar : α} :
    IsGlobalMin F wStar ↔ ∀ w : α, F wStar ≤ F w := by rfl

/-- A point `w : α` is global-min-reachable for `F : α → ℝ` if there exists a global minimizer
`wStar` and a continuous path `γ : C(ℝ, α)` from `γ 0 = w` to `γ 1 = wStar` along which `F ∘ γ`
is non-increasing on `[0, 1]`. -/
def IsGlobalMinReachable {α : Type*} [TopologicalSpace α] (F : α → ℝ) (w : α) : Prop :=
  ∃ (wStar : α) (γ : C(ℝ, α)),
    IsGlobalMin F wStar ∧ γ 0 = w ∧ γ 1 = wStar ∧ AntitoneOn (F ∘ γ) (Set.Icc (0 : ℝ) 1)

lemma isGlobalMinReachable_def {α : Type*} [TopologicalSpace α] (F : α → ℝ) (w : α) :
    IsGlobalMinReachable F w =
      (∃ (wStar : α) (γ : C(ℝ, α)),
        IsGlobalMin F wStar ∧ γ 0 = w ∧ γ 1 = wStar ∧ AntitoneOn (F ∘ γ) (Set.Icc (0 : ℝ) 1)) := by
  rfl

/-- Every global minimum of `F` is global-min-reachable via the constant path. -/
theorem IsGlobalMin.isGlobalMinReachable {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {wStar : α} (h : IsGlobalMin F wStar) :
    IsGlobalMinReachable F wStar :=
  ⟨wStar, ContinuousMap.const ℝ wStar, h, rfl, rfl, fun _ _ _ _ _ ↦ le_rfl⟩

/-- Transitivity of global-min-reachability along a non-increasing continuous path on `[0, 1]`. -/
theorem isGlobalMinReachable_trans {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {w₁ w₂ : α} (γ₁ : C(ℝ, α))
    (hγ₁0 : γ₁ 0 = w₁) (hγ₁1 : γ₁ 1 = w₂)
    (hanti₁ : AntitoneOn (F ∘ γ₁) (Set.Icc (0 : ℝ) 1))
    (hreach : IsGlobalMinReachable F w₂) :
    IsGlobalMinReachable F w₁ := by
  rcases hreach with ⟨wStar, γ₂, hmin, hγ₂0, hγ₂1, hanti₂⟩
  let γ : C(ℝ, α) :=
    ⟨fun t ↦ if t ≤ (1 / 2 : ℝ) then γ₁ (2 * t) else γ₂ (2 * t - 1), by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro t ht
      subst ht
      norm_num [hγ₁1, hγ₂0]⟩
  refine ⟨wStar, γ, hmin, ?_, ?_, ?_⟩
  · change (if (0 : ℝ) ≤ 1 / 2 then γ₁ (2 * 0) else γ₂ (2 * 0 - 1)) = w₁
    norm_num [hγ₁0]
  · change (if (1 : ℝ) ≤ 1 / 2 then γ₁ (2 * 1) else γ₂ (2 * 1 - 1)) = wStar
    norm_num [hγ₂1]
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    change F (if t₂ ≤ (1 / 2 : ℝ) then γ₁ (2 * t₂) else γ₂ (2 * t₂ - 1)) ≤
      F (if t₁ ≤ (1 / 2 : ℝ) then γ₁ (2 * t₁) else γ₂ (2 * t₁ - 1))
    rcases ht₁ with ⟨ht₁0, ht₁1⟩
    rcases ht₂ with ⟨ht₂0, ht₂1⟩
    split_ifs with h₂ h₁ h₁
    · exact hanti₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · linarith
    · have hstep1 : F (γ₂ (2 * t₂ - 1)) ≤ F (γ₂ 0) :=
        hanti₂ ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hstep2 : F (γ₁ 1) ≤ F (γ₁ (2 * t₁)) :=
        hanti₁ ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
      have hmid : F (γ₂ 0) = F (γ₁ 1) := by rw [hγ₂0, hγ₁1]
      linarith
    · exact hanti₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- A sub-optimal strict local minimum in a `T₁` topological space is never global-min-reachable:
any continuous non-increasing path starting at a strict local minimum `w` cannot leave `w` and
therefore cannot reach a point with strictly lower objective value. -/
theorem not_isGlobalMinReachable_of_isStrictLocalMin {α : Type*} [TopologicalSpace α] [T1Space α]
    {F : α → ℝ} {w wStar : α} (hstrict : IsStrictLocalMin F w) (hsub : F wStar < F w) :
    ¬IsGlobalMinReachable F w := by
  rintro ⟨w₁, γ, hmin, hγ0, hγ1, hanti⟩
  rcases mem_nhds_iff.mp (isStrictLocalMin_iff.mp hstrict) with ⟨U, hU_sub, hU_open, hwU⟩
  have hle_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) ≤ F w := by
    intro t ht
    simpa [Function.comp_apply, hγ0] using hanti ⟨le_rfl, zero_le_one⟩ ht ht.1
  let A : Set ℝ := γ ⁻¹' U
  let B : Set ℝ := (γ ⁻¹' ({w} : Set α))ᶜ
  have hA_open : IsOpen A := hU_open.preimage γ.continuous
  have hB_open : IsOpen B := (isClosed_singleton.preimage γ.continuous).isOpen_compl
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t _
    by_cases htw : γ t = w
    · exact Or.inl (by change γ t ∈ U; rwa [htw])
    · exact Or.inr htw
  have hA_nonempty : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by change γ 0 ∈ U; rwa [hγ0]⟩
  have hB_nonempty : (Set.Icc (0 : ℝ) 1 ∩ B).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    change γ 1 ≠ w
    intro h1w
    have hlt : F (γ 1) < F w := by
      rw [hγ1]
      exact (hmin wStar).trans_lt hsub
    rw [h1w] at hlt
    exact lt_irrefl (F w) hlt
  rcases isPreconnected_Icc A B hA_open hB_open hcov hA_nonempty hB_nonempty with
    ⟨t, htIcc, htA, htB⟩
  have hlt : F w < F (γ t) := hU_sub htA htB
  linarith [hle_on t htIcc]

/-- In Separable-GANs satisfying Assumptions 4.1–4.3, no mode-collapsed configuration
`Y ∈ modeCollapsedSet X` is global-min-reachable for `empSepLoss h₁ h₂ X`. -/
theorem not_isGlobalMinReachable_empSepLoss_of_mem_modeCollapsedSet {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y ∈ modeCollapsedSet X) :
    ¬IsGlobalMinReachable (empSepLoss h₁ h₂ X) Y := by
  have hstrict_sub := isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet hX hA1 hA2 hA3 hY
  have hY_not_inj : ¬Function.Injective Y := (mem_modeCollapsedSet_iff.mp hY).2
  have hn : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    exact hY_not_inj (Function.injective_of_subsingleton Y)
  have hX_min : empSepLoss h₁ h₂ X X = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 :=
    (empSepLoss_eq_half_sepXi_one_iff hn hX hA1 hA2 hA3 X).mpr rfl
  exact not_isGlobalMinReachable_of_isStrictLocalMin hstrict_sub.1 (hX_min ▸ hstrict_sub.2)

/-! ### Section 2: Assumptions 4.4–4.5 and Claim J.2 (zero-sum concave maximization) -/

/-- Assumption 4.4 on the relativistic scalar loss `h : ℝ → ℝ`: `h` is bounded above with supremum
`0`, and `h 0 < 0`. -/
def RpAssumption1 (h : ℝ → ℝ) : Prop :=
  BddAbove (Set.range h) ∧ sSup (Set.range h) = 0 ∧ h 0 < 0

lemma rpAssumption1_def (h : ℝ → ℝ) :
    RpAssumption1 h = (BddAbove (Set.range h) ∧ sSup (Set.range h) = 0 ∧ h 0 < 0) := by rfl

/-- Assumption 4.5 on the relativistic scalar loss `h : ℝ → ℝ`: `h` is concave on `ℝ`. -/
def RpAssumption2 (h : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ Set.univ h

lemma rpAssumption2_def (h : ℝ → ℝ) :
    RpAssumption2 h = ConcaveOn ℝ Set.univ h := by rfl

theorem le_zero_of_rpAssumption1 {h : ℝ → ℝ} (hA1 : RpAssumption1 h) (t : ℝ) :
    h t ≤ 0 :=
  (le_csSup hA1.1 (Set.mem_range_self t)).trans_eq hA1.2.1

theorem rpAssumption1_of_le_zero {h : ℝ → ℝ}
    (hle : ∀ t : ℝ, h t ≤ 0) (hsup : sSup (Set.range h) = 0) (h0 : h 0 < 0) :
    RpAssumption1 h :=
  ⟨⟨0, by rintro _ ⟨t, rfl⟩; exact hle t⟩, hsup, h0⟩

/-- The zero-sum hyperplane `ZO(m) = \{t \in \mathbb{R}^m : \sum_{i=1}^m t_i = 0\}`. -/
def zeroSumSet (m : ℕ) : Set (Fin m → ℝ) :=
  {t | ∑ i : Fin m, t i = 0}

lemma zeroSumSet_def (m : ℕ) :
    zeroSumSet m = {t | ∑ i : Fin m, t i = 0} := by rfl

@[simp]
theorem mem_zeroSumSet_iff {m : ℕ} {t : Fin m → ℝ} :
    t ∈ zeroSumSet m ↔ ∑ i : Fin m, t i = 0 := by rfl

/-- Claim J.2 (inequality form): if `h : ℝ → ℝ` is concave on `ℝ` and `\sum_{i=1}^m t_i = 0`, then
`\sum_{i=1}^m h(t_i) \le m h(0)`. -/
theorem sum_le_mul_apply_zero_of_sum_eq_zero {m : ℕ} {h : ℝ → ℝ}
    (hA2 : RpAssumption2 h) {t : Fin m → ℝ} (ht : ∑ i : Fin m, t i = 0) :
    ∑ i : Fin m, h (t i) ≤ (m : ℝ) * h 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ 1 / (m : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 / (m : ℝ)) = 1 := by
      simp [hm_pos.ne']
    have hjensen := hA2.le_map_sum hw_nonneg hw_sum (fun i _ ↦ Set.mem_univ (t i))
    simp only [smul_eq_mul, ← Finset.mul_sum, ht, mul_zero] at hjensen
    exact (div_le_iff₀' hm_pos).mp (by simpa [one_div, inv_mul_eq_div] using hjensen)

/-- Claim J.2 (`\xi_{\mathrm{R}}(m) = m h(0)`): for any concave function `h : ℝ → ℝ`,
`\sup_{t \in ZO(m)} \sum_{i=1}^m h(t_i) = m h(0)`. -/
theorem sSup_sum_zeroSumSet_eq {m : ℕ} {h : ℝ → ℝ} (hA2 : RpAssumption2 h) :
    sSup ((fun t : Fin m → ℝ ↦ ∑ i : Fin m, h (t i)) '' zeroSumSet m) = (m : ℝ) * h 0 := by
  have h0_mem : (0 : Fin m → ℝ) ∈ zeroSumSet m := by simp [zeroSumSet]
  have hupper : ∀ v ∈ (fun t : Fin m → ℝ ↦ ∑ i : Fin m, h (t i)) '' zeroSumSet m,
      v ≤ (m : ℝ) * h 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact sum_le_mul_apply_zero_of_sum_eq_zero hA2 ht
  refine le_antisymm (csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ hupper) ?_
  have h0_val : (∑ _i : Fin m, h ((0 : Fin m → ℝ) _i)) = (m : ℝ) * h 0 := by simp
  exact h0_val ▸ le_csSup ⟨(m : ℝ) * h 0, hupper⟩ ⟨0, h0_mem, rfl⟩

/-! ### Section 3: Functional directed graph decomposition into disjoint cycles and rooted trees -/

/-- Infinite directed walk starting at `v` in the out-degree-1 functional directed graph defined by
`φ : V → V` (Observation 1 of Appendix J). -/
def funcWalk {V : Type*} (φ : V → V) (v : V) (k : ℕ) : V :=
  (φ^[k]) v

lemma funcWalk_def {V : Type*} (φ : V → V) (v : V) (k : ℕ) :
    funcWalk φ v k = (φ^[k]) v := by rfl

@[simp]
theorem funcWalk_zero {V : Type*} (φ : V → V) (v : V) :
    funcWalk φ v 0 = v := by rfl

@[simp]
theorem funcWalk_succ {V : Type*} (φ : V → V) (v : V) (k : ℕ) :
    funcWalk φ v (k + 1) = φ (funcWalk φ v k) :=
  Function.iterate_succ_apply' φ k v

/-- A vertex `v : V` belongs to a directed cycle of `φ : V → V` if `(φ^[m]) v = v` for some
`m ≥ 1`. -/
def IsCycleVertex {V : Type*} (φ : V → V) (v : V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (φ^[m]) v = v

lemma isCycleVertex_def {V : Type*} (φ : V → V) (v : V) :
    IsCycleVertex φ v = (∃ m : ℕ, 1 ≤ m ∧ (φ^[m]) v = v) := by rfl

/-- The finite set `V_c` of cycle vertices of a functional directed graph `φ : V → V` on a finite
vertex type `V`. -/
def cycleVertices {V : Type*} [Fintype V] (φ : V → V) : Finset V :=
  by classical exact Finset.univ.filter (IsCycleVertex φ)

@[simp]
theorem mem_cycleVertices_iff {V : Type*} [Fintype V] {φ : V → V} {v : V} :
    v ∈ cycleVertices φ ↔ IsCycleVertex φ v := by
  classical
  simp [cycleVertices]

theorem IsCycleVertex.apply {V : Type*} {φ : V → V} {v : V} (hv : IsCycleVertex φ v) :
    IsCycleVertex φ (φ v) := by
  rcases hv with ⟨m, hm, hmv⟩
  refine ⟨m, hm, ?_⟩
  have hstep : (φ^[m]) (φ v) = φ ((φ^[m]) v) := by
    rw [← Function.iterate_succ_apply φ m v, Function.iterate_succ_apply' φ m v]
  rw [hstep, hmv]

theorem apply_mem_cycleVertices {V : Type*} [Fintype V] {φ : V → V} {v : V}
    (hv : v ∈ cycleVertices φ) :
    φ v ∈ cycleVertices φ :=
  mem_cycleVertices_iff.mpr (mem_cycleVertices_iff.mp hv).apply

theorem isCycleVertex_of_fixed {V : Type*} {φ : V → V} {v : V} (hv : φ v = v) :
    IsCycleVertex φ v :=
  ⟨1, le_rfl, hv⟩

/-- The restriction of `φ` to `cycleVertices φ` is a permutation (bijection) of `cycleVertices φ`,
whose orbits partition `cycleVertices φ` into disjoint directed cycles (Lemma 1(a)). -/
def cyclePerm {V : Type*} [Fintype V] (φ : V → V) : Equiv.Perm (cycleVertices φ) := by
  classical
  refine Equiv.ofBijective (fun x : cycleVertices φ ↦ ⟨φ x.1, apply_mem_cycleVertices x.2⟩) ?_
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, rfl⟩
  rintro ⟨v, hv⟩
  rcases mem_cycleVertices_iff.mp hv with ⟨m, hm, hmv⟩
  have hpred_mem : (φ^[m - 1]) v ∈ cycleVertices φ := by
    rw [mem_cycleVertices_iff]
    refine ⟨m, hm, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmv]
  refine ⟨⟨(φ^[m - 1]) v, hpred_mem⟩, Subtype.ext ?_⟩
  change φ ((φ^[m - 1]) v) = v
  have hstep : φ ((φ^[m - 1]) v) = (φ^[m - 1 + 1]) v :=
    (Function.iterate_succ_apply' φ (m - 1) v).symm
  rw [hstep, Nat.sub_add_cancel hm, hmv]

@[simp]
theorem cyclePerm_apply_coe {V : Type*} [Fintype V] (φ : V → V) (x : cycleVertices φ) :
    ((cyclePerm φ x : cycleVertices φ) : V) = φ x.1 := by rfl

/-- For any function `g : V → ℝ`, summing `g (φ v)` over `v ∈ cycleVertices φ` equals summing
`g v` over `v ∈ cycleVertices φ`. -/
theorem sum_cycleVertices_apply {V : Type*} [Fintype V] (φ : V → V) (g : V → ℝ) :
    ∑ v ∈ cycleVertices φ, g (φ v) = ∑ v ∈ cycleVertices φ, g v := by
  classical
  rw [← Finset.sum_coe_sort (cycleVertices φ) (fun v ↦ g (φ v)),
    ← Finset.sum_coe_sort (cycleVertices φ) g]
  exact Equiv.sum_comp (cyclePerm φ) (fun x : cycleVertices φ ↦ g x.1)

/-- Telescoping sum over all cycle vertices: `\sum_{v \in V_c} (g(v) - g(\varphi(v))) = 0`. -/
theorem sum_cycleVertices_sub_apply_eq_zero {V : Type*} [Fintype V] (φ : V → V) (g : V → ℝ) :
    ∑ v ∈ cycleVertices φ, (g v - g (φ v)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_cycleVertices_apply, sub_self]

/-- Concave cycle bound: if `h : ℝ → ℝ` is concave on `ℝ`, then for any `g : V → ℝ`,
`\sum_{v \in V_c} h(g(v) - g(\varphi(v))) \le |V_c| h(0)`. -/
theorem sum_cycleVertices_apply_sub_le {V : Type*} [Fintype V] (φ : V → V)
    {h : ℝ → ℝ} (hA2 : RpAssumption2 h) (g : V → ℝ) :
    ∑ v ∈ cycleVertices φ, h (g v - g (φ v)) ≤ ((cycleVertices φ).card : ℝ) * h 0 := by
  classical
  rcases Finset.eq_empty_or_nonempty (cycleVertices φ) with hemp | hne
  · simp [hemp]
  · have hcard_pos : (0 : ℝ) < ((cycleVertices φ).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hw_nonneg : ∀ v ∈ cycleVertices φ, (0 : ℝ) ≤ 1 / ((cycleVertices φ).card : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _v ∈ cycleVertices φ, (1 / ((cycleVertices φ).card : ℝ)) = 1 := by
      simp [hcard_pos.ne']
    have hjensen := hA2.le_map_sum hw_nonneg hw_sum
      (fun v _ ↦ Set.mem_univ (g v - g (φ v)))
    simp only [smul_eq_mul, ← Finset.mul_sum, sum_cycleVertices_sub_apply_eq_zero,
      mul_zero] at hjensen
    exact (div_le_iff₀' hcard_pos).mp (by simpa [one_div, inv_mul_eq_div] using hjensen)

/-- Observation 2 of Appendix J: from any vertex `v : V` in a finite out-degree-1 directed graph,
the forward walk `(φ^[k]) v` reaches `cycleVertices φ` within `Fintype.card V` steps. -/
theorem exists_iterate_mem_cycleVertices {V : Type*} [Fintype V] (φ : V → V) (v : V) :
    ∃ k : ℕ, (φ^[k]) v ∈ cycleVertices φ := by
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) ↦ (φ^[i.1]) v) hlt
    with ⟨i, j, hij, heq⟩
  have hne_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  rcases lt_or_gt_of_ne hne_val with hlt_ij | hgt_ij
  · refine ⟨i.1, mem_cycleVertices_iff.mpr ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt_ij, ?_⟩⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt_ij.le, ← heq]
  · refine ⟨j.1, mem_cycleVertices_iff.mpr ⟨i.1 - j.1, Nat.sub_pos_of_lt hgt_ij, ?_⟩⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt_ij.le, heq]

/-- Lemma 1(c): every nonempty finite out-degree-1 functional directed graph contains at least
one cycle vertex. -/
theorem cycleVertices_nonempty {V : Type*} [Fintype V] [Nonempty V] (φ : V → V) :
    (cycleVertices φ).Nonempty := by
  rcases exists_iterate_mem_cycleVertices φ (Classical.arbitrary V) with ⟨k, hk⟩
  exact ⟨(φ^[k]) (Classical.arbitrary V), hk⟩

/-- The tree depth of a vertex `v : V` (Definition J.2 and Observation 2): the length of the unique
simple path `W_1(v)` from `v` to its first-touch cycle vertex in `cycleVertices φ`. -/
def treeDepth {V : Type*} [Fintype V] (φ : V → V) (v : V) : ℕ :=
  by classical exact Nat.find (exists_iterate_mem_cycleVertices φ v)

/-- The first-touch cycle root `u = \varphi^{\mathrm{treeDepth}(\varphi, v)}(v) \in V_c` of vertex
`v` (Observation 2 and Lemma 1(b)). -/
def treeRoot {V : Type*} [Fintype V] (φ : V → V) (v : V) : V :=
  (φ^[treeDepth φ v]) v

lemma treeRoot_def {V : Type*} [Fintype V] (φ : V → V) (v : V) :
    treeRoot φ v = (φ^[treeDepth φ v]) v := by rfl

theorem treeRoot_mem_cycleVertices {V : Type*} [Fintype V] (φ : V → V) (v : V) :
    treeRoot φ v ∈ cycleVertices φ := by
  classical
  exact Nat.find_spec (exists_iterate_mem_cycleVertices φ v)

theorem iterate_not_mem_cycleVertices_of_lt_treeDepth {V : Type*} [Fintype V] (φ : V → V) (v : V)
    {k : ℕ} (hk : k < treeDepth φ v) :
    (φ^[k]) v ∉ cycleVertices φ := by
  classical
  exact Nat.find_min (exists_iterate_mem_cycleVertices φ v) hk

/-- Observation 2 (simple path property of `W_1(v)`): the vertices `(φ^[0]) v, ..., (φ^[d]) v`
along the path from `v` to `treeRoot φ v` (where `d = treeDepth φ v`) are pairwise distinct. -/
theorem iterate_injOn_Iic_treeDepth {V : Type*} [Fintype V] (φ : V → V) (v : V) :
    Set.InjOn (fun k : ℕ ↦ (φ^[k]) v) (Set.Iic (treeDepth φ v)) := by
  intro i hi j hj heq
  dsimp only at heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    have hmem : (φ^[i]) v ∈ cycleVertices φ := by
      rw [mem_cycleVertices_iff]
      refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]
    exact iterate_not_mem_cycleVertices_of_lt_treeDepth φ v (hij.trans_le hj) hmem
  · rfl
  · exfalso
    have hmem : (φ^[j]) v ∈ cycleVertices φ := by
      rw [mem_cycleVertices_iff]
      refine ⟨i - j, Nat.sub_pos_of_lt hji, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hji.le, heq]
    exact iterate_not_mem_cycleVertices_of_lt_treeDepth φ v (hji.trans_le hi) hmem

@[simp]
theorem treeDepth_eq_zero_iff {V : Type*} [Fintype V] (φ : V → V) (v : V) :
    treeDepth φ v = 0 ↔ v ∈ cycleVertices φ := by
  classical
  simp [treeDepth]

@[simp]
theorem treeRoot_eq_self_of_mem_cycleVertices {V : Type*} [Fintype V] {φ : V → V} {v : V}
    (hv : v ∈ cycleVertices φ) :
    treeRoot φ v = v := by
  rw [treeRoot, (treeDepth_eq_zero_iff φ v).mpr hv, Function.iterate_zero_apply]

/-- Key tree step recurrence (Appendix J.1, Step 1.3): for any non-cycle vertex
`v ∉ cycleVertices φ`, `treeDepth φ v = treeDepth φ (φ v) + 1`. -/
theorem treeDepth_of_not_mem_cycleVertices {V : Type*} [Fintype V] {φ : V → V} {v : V}
    (hv : v ∉ cycleVertices φ) :
    treeDepth φ v = treeDepth φ (φ v) + 1 := by
  classical
  have hne0 : treeDepth φ v ≠ 0 := by
    rwa [ne_eq, treeDepth_eq_zero_iff]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, treeDepth φ v = k + 1 := Nat.exists_eq_succ_of_ne_zero hne0
  have hmem_k : (φ^[k]) (φ v) ∈ cycleVertices φ := by
    have hstep : (φ^[k]) (φ v) = (φ^[k + 1]) v :=
      (Function.iterate_succ_apply φ k v).symm
    rw [hstep, ← hk]
    exact treeRoot_mem_cycleVertices φ v
  have hle1 : treeDepth φ (φ v) ≤ k :=
    Nat.find_min' (exists_iterate_mem_cycleVertices φ (φ v)) hmem_k
  have hmem_succ : (φ^[treeDepth φ (φ v) + 1]) v ∈ cycleVertices φ := by
    rw [Function.iterate_succ_apply]
    exact treeRoot_mem_cycleVertices φ (φ v)
  have hle2 : k + 1 ≤ treeDepth φ (φ v) + 1 := by
    rw [← hk]
    exact Nat.find_min' (exists_iterate_mem_cycleVertices φ v) hmem_succ
  omega

theorem treeRoot_of_not_mem_cycleVertices {V : Type*} [Fintype V] {φ : V → V} {v : V}
    (hv : v ∉ cycleVertices φ) :
    treeRoot φ v = treeRoot φ (φ v) := by
  rw [treeRoot, treeDepth_of_not_mem_cycleVertices hv, Function.iterate_succ_apply, ← treeRoot]

/-! ### Section 4: RpGAN loss, augmented pairing graph, and exact cycle-count value formula -/

/-- Empirical function-space RpGAN inner objective for discriminator `f`:
`\frac{1}{n} \sum_{i=1}^n h(f(x_i) - f(y_i))`. -/
def empRpDiscObj {n d : ℕ} (h : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, h (f (X i) - f (Y i))

lemma empRpDiscObj_def {n d : ℕ} (h : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) :
    empRpDiscObj h X Y f = (1 / (n : ℝ)) * ∑ i : Fin n, h (f (X i) - f (Y i)) := by rfl

/-- Empirical function-space RpGAN outer loss `g_{\mathrm{R}}(Y)`:
`\sup_{f \in C(\mathbb{R}^d, \mathbb{R})} \frac{1}{n} \sum_{i=1}^n h(f(x_i) - f(y_i))`. -/
def empRpLoss {n d : ℕ} (h : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range (empRpDiscObj h X Y))

lemma empRpLoss_def {n d : ℕ} (h : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss h X Y = sSup (Set.range (empRpDiscObj h X Y)) := by rfl

/-- Continuous interpolation on any finite subset of a metric space: given a finite set `S` and any
target function `g : E → ℝ`, there is a continuous map `f : C(E, ℝ)` agreeing with `g` on `S`. -/
private theorem exists_continuousMap_eq_on_finset {E : Type*} [MetricSpace E]
    (S : Finset E) (g : E → ℝ) :
    ∃ f : C(E, ℝ), ∀ z ∈ S, f z = g z := by
  classical
  refine ⟨⟨fun x ↦ ∑ u ∈ S, g u * ∏ w ∈ S.erase u, (dist x w / dist u w), by fun_prop⟩, ?_⟩
  intro z hz
  change (∑ u ∈ S, g u * ∏ w ∈ S.erase u, (dist z w / dist u w)) = g z
  rw [Finset.sum_eq_single z]
  · have hprod : (∏ w ∈ S.erase z, (dist z w / dist z w)) = 1 :=
      Finset.prod_eq_one fun w hw ↦ div_self (dist_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)
    rw [hprod, mul_one]
  · intro u _ huz
    have hprod : (∏ w ∈ S.erase u, (dist z w / dist u w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huz.symm, hz⟩) (by simp)
    rw [hprod, mul_zero]
  · exact fun hz_not ↦ (hz_not hz).elim

/-- Successor map of the augmented out-degree-1 pairing graph `\hat{G}` on `Option (Fin n)`
(Step 2 of Appendix J.1): `some i` maps to `some j` if `Y i = X j`, and to the outside sink `none`
(which has a self-loop `none ↦ none`) if `Y i ∉ Set.range X`. -/
def rpNext {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Option (Fin n) → Option (Fin n)
  | none => none
  | some i => by
      classical
      exact if h : ∃ j : Fin n, Y i = X j then some (Classical.choose h) else none

@[simp]
theorem rpNext_none {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rpNext X Y none = none := by rfl

theorem rpNext_some_eq_some_iff {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    rpNext X Y (some i) = some j ↔ Y i = X j := by
  classical
  dsimp [rpNext]
  split_ifs with hex
  · simp only [Option.some.injEq]
    exact ⟨fun hEq ↦ hEq ▸ Classical.choose_spec hex,
      fun hEq ↦ hX ((Classical.choose_spec hex).symm.trans hEq)⟩
  · simp only [false_iff]
    exact fun hEq ↦ hex ⟨j, hEq⟩

theorem rpNext_some_eq_none_iff {n d : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    rpNext X Y (some i) = none ↔ ∀ j : Fin n, Y i ≠ X j := by
  classical
  dsimp [rpNext]
  split_ifs with hex
  · simp only [false_iff, not_forall, not_ne_iff]
    exact hex
  · simp only [true_iff]
    exact forall_not_of_not_exists hex

@[simp]
theorem iterate_rpNext_none {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ((rpNext X Y)^[k]) none = none :=
  Function.iterate_fixed (rpNext_none X Y) k

theorem none_mem_cycleVertices_rpNext {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (none : Option (Fin n)) ∈ cycleVertices (rpNext X Y) :=
  mem_cycleVertices_iff.mpr (isCycleVertex_of_fixed (rpNext_none X Y))

@[simp]
theorem treeDepth_rpNext_none {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    treeDepth (rpNext X Y) none = 0 :=
  (treeDepth_eq_zero_iff (rpNext X Y) none).mpr (none_mem_cycleVertices_rpNext X Y)

/-- The finite set of sample indices `i : Fin n` belonging to directed cycles of the pairing graph
`G(X, Y)`. -/
def rpCycleIndices {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ some i ∈ cycleVertices (rpNext X Y))

lemma rpCycleIndices_def {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rpCycleIndices X Y =
      Finset.univ.filter (fun i : Fin n ↦ some i ∈ cycleVertices (rpNext X Y)) := by rfl

@[simp]
theorem mem_rpCycleIndices_iff {n d : ℕ} {X Y : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ rpCycleIndices X Y ↔ some i ∈ cycleVertices (rpNext X Y) := by
  simp [rpCycleIndices]

theorem card_rpCycleIndices_le {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (rpCycleIndices X Y).card ≤ n := by
  simpa [rpCycleIndices] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ some i ∈ cycleVertices (rpNext X Y))

/-- Every cycle index `i ∈ rpCycleIndices X Y` has its generated sample `Y i` matched to some real
sample `X j` whose index `j` is also in `rpCycleIndices X Y`. -/
theorem exists_eq_and_mem_rpCycleIndices_of_mem {n d : ℕ}
    {X Y : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} (hi : i ∈ rpCycleIndices X Y) :
    ∃ j ∈ rpCycleIndices X Y, rpNext X Y (some i) = some j ∧ Y i = X j := by
  have hmem : some i ∈ cycleVertices (rpNext X Y) := mem_rpCycleIndices_iff.mp hi
  have hnext_mem : rpNext X Y (some i) ∈ cycleVertices (rpNext X Y) :=
    apply_mem_cycleVertices hmem
  rcases h : rpNext X Y (some i) with _ | j
  · rcases mem_cycleVertices_iff.mp hmem with ⟨m, hm, hmv⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Function.iterate_succ_apply, h, iterate_rpNext_none] at hmv
    nomatch hmv
  · refine ⟨j, mem_rpCycleIndices_iff.mpr (h ▸ hnext_mem), rfl, ?_⟩
    classical
    dsimp [rpNext] at h
    split_ifs at h with hex
    injection h with hj
    rw [← hj]
    exact Classical.choose_spec hex

/-- The cycle vertices of the augmented pairing graph on `Option (Fin n)` are precisely `none`
together with `some '' rpCycleIndices X Y`. -/
theorem cycleVertices_rpNext_eq {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    cycleVertices (rpNext X Y) =
      insert none ((rpCycleIndices X Y).map ⟨some, Option.some_injective _⟩) := by
  ext o
  rcases o with _ | i
  · simp only [Finset.mem_insert_self, iff_true]
    exact none_mem_cycleVertices_rpNext X Y
  · simp [mem_rpCycleIndices_iff]

/-- For any function `f : EuclideanSpace ℝ (Fin d) → ℝ`, the differences `f (X i) - f (Y i)` sum
to zero over `i ∈ rpCycleIndices X Y`. -/
theorem sum_rpCycleIndices_sub_eq_zero {n d : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i ∈ rpCycleIndices X Y, (f (X i) - f (Y i)) = 0 := by
  let g : Option (Fin n) → ℝ := fun o ↦ Option.casesOn o 0 (fun i ↦ f (X i))
  have hzero := sum_cycleVertices_sub_apply_eq_zero (rpNext X Y) g
  have hnone_not_mem :
      (none : Option (Fin n)) ∉ (rpCycleIndices X Y).map ⟨some, Option.some_injective _⟩ := by
    simp
  rw [cycleVertices_rpNext_eq, Finset.sum_insert hnone_not_mem] at hzero
  have hnone_term : g none - g (rpNext X Y none) = 0 := by simp [g]
  rw [hnone_term, zero_add, Finset.sum_map] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases exists_eq_and_mem_rpCycleIndices_of_mem hi with ⟨j, _, hnext, hYX⟩
  simp [g, hnext, hYX]

/-- Under Assumption 4.5 (`ConcaveOn ℝ Set.univ h`), the cycle contribution satisfies
`\sum_{i \in V_c(X, Y)} h(f(x_i) - f(y_i)) \le |V_c(X, Y)| h(0)`. -/
theorem sum_rpCycleIndices_apply_sub_le {n d : ℕ} {h : ℝ → ℝ} (hA2 : RpAssumption2 h)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i ∈ rpCycleIndices X Y, h (f (X i) - f (Y i)) ≤
      ((rpCycleIndices X Y).card : ℝ) * h 0 := by
  let g : Option (Fin n) → ℝ := fun o ↦ Option.casesOn o 0 (fun i ↦ f (X i))
  rcases Finset.eq_empty_or_nonempty (rpCycleIndices X Y) with hemp | hne
  · simp [hemp]
  · have hcard_pos : (0 : ℝ) < ((rpCycleIndices X Y).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hw_nonneg : ∀ i ∈ rpCycleIndices X Y, (0 : ℝ) ≤ 1 / ((rpCycleIndices X Y).card : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ rpCycleIndices X Y, (1 / ((rpCycleIndices X Y).card : ℝ)) = 1 := by
      simp [hcard_pos.ne']
    have hjensen := hA2.le_map_sum hw_nonneg hw_sum
      (fun i _ ↦ Set.mem_univ (f (X i) - f (Y i)))
    simp only [smul_eq_mul, ← Finset.mul_sum, sum_rpCycleIndices_sub_eq_zero,
      mul_zero] at hjensen
    exact (div_le_iff₀' hcard_pos).mp (by simpa [one_div, inv_mul_eq_div] using hjensen)

/-- Exact cycle-count value formula for the empirical function-space RpGAN loss (Equation (31) of
Appendix J.2): under Assumptions 4.4 and 4.5, for `n` distinct data samples `X_1, \dots, X_n`,
`g_{\mathrm{R}}(Y) = \frac{|V_c(X, Y)|}{n} h(0)`. -/
theorem empRpLoss_eq_card_rpCycleIndices {n d : ℕ} {h : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss h X Y = ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hrange : Set.range (empRpDiscObj h X Y) = {0} := by
      ext v; simp [empRpDiscObj, eq_comm]
    simp [empRpLoss, hrange]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hcoeff_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hupper : ∀ f : C(EuclideanSpace ℝ (Fin d), ℝ),
        empRpDiscObj h X Y f ≤ ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 := by
      intro f
      rw [empRpDiscObj,
        ← Finset.sum_sdiff (Finset.subset_univ (rpCycleIndices X Y))]
      have h1 := sum_rpCycleIndices_apply_sub_le hA2 X Y f
      have h2 : ∑ i ∈ Finset.univ \ rpCycleIndices X Y, h (f (X i) - f (Y i)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ le_zero_of_rpAssumption1 hA1 (f (X i) - f (Y i))
      have hsum : (∑ i ∈ Finset.univ \ rpCycleIndices X Y, h (f (X i) - f (Y i))) +
          (∑ i ∈ rpCycleIndices X Y, h (f (X i) - f (Y i))) ≤
          ((rpCycleIndices X Y).card : ℝ) * h 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hcoeff_pos.le
      linarith [show (1 / (n : ℝ)) * (((rpCycleIndices X Y).card : ℝ) * h 0) =
        ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 by ring]
    have hbdd : BddAbove (Set.range (empRpDiscObj h X Y)) :=
      ⟨_, by rintro _ ⟨f, rfl⟩; exact hupper f⟩
    have hle : empRpLoss h X Y ≤ ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨f, rfl⟩; exact hupper f)
    refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hlt_sup : -ε < sSup (Set.range h) := by rw [hA1.2.1]; linarith
    rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sup with ⟨_, ⟨α, rfl⟩, hα⟩
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X ∪ Finset.univ.image Y
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if hex : ∃ i : Fin n, X i = z then
        α * (treeDepth (rpNext X Y) (some (Classical.choose hex)) : ℝ)
      else 0
    rcases exists_continuousMap_eq_on_finset S g with ⟨f, hf⟩
    have hfX : ∀ i : Fin n,
        f (X i) = α * (treeDepth (rpNext X Y) (some i) : ℝ) := by
      intro i
      rw [hf (X i) (Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i)))]
      dsimp only [g]
      split_ifs with hex
      · rw [hX (Classical.choose_spec hex)]
      · exact (hex ⟨i, rfl⟩).elim
    have hfY : ∀ i : Fin n,
        f (Y i) = α * (treeDepth (rpNext X Y) (rpNext X Y (some i)) : ℝ) := by
      intro i
      rw [hf (Y i) (Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ i)))]
      dsimp only [g]
      split_ifs with hex
      · have hchoose : Y i = X (Classical.choose hex) := (Classical.choose_spec hex).symm
        have hnext : rpNext X Y (some i) = some (Classical.choose hex) :=
          (rpNext_some_eq_some_iff hX Y i _).mpr hchoose
        rw [hnext]
      · have hnext : rpNext X Y (some i) = none :=
          (rpNext_some_eq_none_iff X Y i).mpr fun j hj ↦ hex ⟨j, hj.symm⟩
        rw [hnext, treeDepth_rpNext_none, Nat.cast_zero, mul_zero]
    have hdiff_cyc : ∀ i ∈ rpCycleIndices X Y, f (X i) - f (Y i) = 0 := by
      intro i hi
      have hmem : some i ∈ cycleVertices (rpNext X Y) := mem_rpCycleIndices_iff.mp hi
      have hnext_mem : rpNext X Y (some i) ∈ cycleVertices (rpNext X Y) :=
        apply_mem_cycleVertices hmem
      rw [hfX i, hfY i, (treeDepth_eq_zero_iff _ _).mpr hmem,
        (treeDepth_eq_zero_iff _ _).mpr hnext_mem]
      ring
    have hdiff_tree : ∀ i ∈ Finset.univ \ rpCycleIndices X Y, f (X i) - f (Y i) = α := by
      intro i hi
      have hnot_mem : some i ∉ cycleVertices (rpNext X Y) := by
        simpa [mem_rpCycleIndices_iff] using (Finset.mem_sdiff.mp hi).2
      rw [hfX i, hfY i, treeDepth_of_not_mem_cycleVertices hnot_mem, Nat.cast_add, Nat.cast_one]
      ring
    have hsum_cyc :
        ∑ i ∈ rpCycleIndices X Y, h (f (X i) - f (Y i)) =
          ((rpCycleIndices X Y).card : ℝ) * h 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hdiff_cyc i hi]]
      simp
    have hcard_tree : ((Finset.univ \ rpCycleIndices X Y).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ \ rpCycleIndices X Y)).trans (by simp)
    have hsum_tree :
        -(n : ℝ) * ε ≤ ∑ i ∈ Finset.univ \ rpCycleIndices X Y, h (f (X i) - f (Y i)) := by
      have hstep : ∑ _i ∈ Finset.univ \ rpCycleIndices X Y, (-ε) ≤
          ∑ i ∈ Finset.univ \ rpCycleIndices X Y, h (f (X i) - f (Y i)) :=
        Finset.sum_le_sum fun i hi ↦ by rw [hdiff_tree i hi]; exact hα.le
      simp only [Finset.sum_const, nsmul_eq_mul] at hstep
      nlinarith
    have hobj_lower :
        ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 - ε ≤ empRpDiscObj h X Y f := by
      rw [empRpDiscObj,
        ← Finset.sum_sdiff (Finset.subset_univ (rpCycleIndices X Y)), hsum_cyc]
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add_left hsum_tree (((rpCycleIndices X Y).card : ℝ) * h 0)) hcoeff_pos.le
      have hsimpl : (1 / (n : ℝ)) * (-(n : ℝ) * ε + ((rpCycleIndices X Y).card : ℝ) * h 0) =
          ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) * h 0 - ε := by
        field_simp [hn_pos.ne']; ring
      linarith
    have hsup : empRpDiscObj h X Y f ≤ empRpLoss h X Y :=
      le_csSup hbdd (Set.mem_range_self f)
    linarith

/-! ### Section 5: Theorem 2(i) — Global minimum characterization -/

/-- Under Assumptions 4.4 and 4.5, `empRpLoss h X Y ≤ 0` for all `Y`. -/
theorem empRpLoss_nonpos {n d : ℕ} {h : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss h X Y ≤ 0 := by
  rw [empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 Y]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hA1.2.2.le

/-- Global lower bound of Theorem 2(i): `h 0 ≤ empRpLoss h X Y` for all `Y`. -/
theorem apply_zero_le_empRpLoss {n d : ℕ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    h 0 ≤ empRpLoss h X Y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 Y]
  have hdiv_le : ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast card_rpCycleIndices_le X Y
  have hmul := mul_le_mul_of_nonpos_right hdiv_le hA1.2.2.le
  linarith

/-- Every vertex belongs to a cycle of the pairing graph (`rpCycleIndices X Y = Finset.univ`) if and
only if `\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem rpCycleIndices_eq_univ_iff {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rpCycleIndices X Y = Finset.univ ↔ Set.range Y = Set.range X := by
  classical
  constructor
  · intro huniv
    have hY_sub : Set.range Y ⊆ Set.range X := by
      rintro _ ⟨i, rfl⟩
      have hi : i ∈ rpCycleIndices X Y := huniv ▸ Finset.mem_univ i
      rcases exists_eq_and_mem_rpCycleIndices_of_mem hi with ⟨j, _, _, hYX⟩
      exact ⟨j, hYX.symm⟩
    have hX_sub : Set.range X ⊆ Set.range Y := by
      rintro _ ⟨j, rfl⟩
      have hj : some j ∈ cycleVertices (rpNext X Y) :=
        mem_rpCycleIndices_iff.mp (huniv ▸ Finset.mem_univ j)
      obtain ⟨⟨o, ho⟩, hperm⟩ := (cyclePerm (rpNext X Y)).surjective ⟨some j, hj⟩
      have hnext : rpNext X Y o = some j := by
        simpa using congrArg Subtype.val hperm
      rcases o with _ | i
      · simp at hnext
      · exact ⟨i, (rpNext_some_eq_some_iff hX Y i j).mp hnext⟩
    exact Set.Subset.antisymm hY_sub hX_sub
  · intro hrange
    have hY_mem : ∀ i : Fin n, ∃ j : Fin n, Y i = X j := by
      intro i
      have : Y i ∈ Set.range X := hrange ▸ Set.mem_range_self i
      rcases this with ⟨j, hj⟩
      exact ⟨j, hj.symm⟩
    choose σ hσ using hY_mem
    have hσ_surj : Function.Surjective σ := by
      intro j
      have : X j ∈ Set.range Y := hrange.symm ▸ Set.mem_range_self j
      rcases this with ⟨i, hi⟩
      exact ⟨i, hX ((hσ i).symm.trans hi)⟩
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_surjective_and_card σ).mpr ⟨hσ_surj, rfl⟩
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ hσ_bij
    have hnext_eq : ∀ i : Fin n, rpNext X Y (some i) = some (e i) := fun i ↦
      (rpNext_some_eq_some_iff hX Y i (e i)).mpr (hσ i)
    have hiter_eq : ∀ (k : ℕ) (i : Fin n), ((rpNext X Y)^[k]) (some i) = some ((e^[k]) i) := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
          intro i
          rw [Function.iterate_succ_apply, hnext_eq, ih, ← Function.iterate_succ_apply]
    ext i
    simp only [Finset.mem_univ, iff_true, mem_rpCycleIndices_iff]
    rcases exists_iterate_mem_cycleVertices e i with ⟨k, hk⟩
    rcases mem_cycleVertices_iff.mp hk with ⟨m, hm, hme⟩
    have hm_i : (e^[m]) i = i := by
      refine (e.injective.iterate k) ?_
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hme]
    exact mem_cycleVertices_iff.mpr ⟨m, hm, by rw [hiter_eq m i, hm_i]⟩

/-- Theorem 2(i): Under Assumptions 4.4 and 4.5, the global minimal value of `empRpLoss h X` is
`h 0`, achieved if and only if `\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empRpLoss_eq_apply_zero_iff {n d : ℕ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss h X Y = h 0 ↔ Set.range Y = Set.range X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ ← rpCycleIndices_eq_univ_iff hX Y, empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 Y]
  constructor
  · intro hEq
    have hdiv : ((rpCycleIndices X Y).card : ℝ) / (n : ℝ) = 1 :=
      mul_right_cancel₀ hA1.2.2.ne (by linarith)
    have hcard_cast : ((rpCycleIndices X Y).card : ℝ) = (n : ℝ) :=
      (div_eq_one_iff_eq hn_pos.ne').mp hdiv
    have hcard : (rpCycleIndices X Y).card = n := by exact_mod_cast hcard_cast
    exact Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin n).symm)
  · intro huniv
    rw [huniv, Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne', one_mul]

theorem isGlobalMin_empRpLoss_iff {n d : ℕ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGlobalMin (empRpLoss h X) Y ↔ Set.range Y = Set.range X := by
  rw [ ← empRpLoss_eq_apply_zero_iff hn hX hA1 hA2 Y]
  constructor
  · intro hmin
    have hX_val : empRpLoss h X X = h 0 :=
      (empRpLoss_eq_apply_zero_iff hn hX hA1 hA2 X).mpr rfl
    exact le_antisymm (hX_val ▸ hmin X) (apply_zero_le_empRpLoss hn hX hA1 hA2 Y)
  · intro hEq Y'
    rw [hEq]
    exact apply_zero_le_empRpLoss hn hX hA1 hA2 Y'

/-! ### Section 6: Claim J.1 and Theorem 2(ii) — Global-min-reachability of RpGAN -/

/-- If `φ₁ φ₂ : α → α` agree and avoid `a` on all elements `x ≠ a`, then all forward orbits starting
at `x ≠ a` agree and avoid `a`. -/
private theorem iterate_eq_and_ne_of_forall_ne {α : Type*} {φ₁ φ₂ : α → α} {a : α}
    (hφ : ∀ x : α, x ≠ a → φ₁ x = φ₂ x ∧ φ₁ x ≠ a) :
    ∀ (k : ℕ) {x : α}, x ≠ a → (φ₁^[k]) x = (φ₂^[k]) x ∧ (φ₁^[k]) x ≠ a := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
      intro x hx
      rcases ih hx with ⟨heq, hne⟩
      rcases hφ ((φ₁^[k]) x) hne with ⟨hstep, hstep_ne⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq]
      exact ⟨hstep, hstep_ne⟩

/-- Updating a configuration `Y` at an index `v` with in-degree `0` (i.e., `∀ w, Y w ≠ X v`)
preserves all existing cycle indices `w ≠ v`, keeps `v` out of `rpCycleIndices` whenever the new
value `z ≠ X v`, and adds `v` to `rpCycleIndices` when `z = X v`. -/
private theorem rpCycleIndices_update_of_forall_ne {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} {v : Fin n}
    (hv_in : ∀ w : Fin n, Y w ≠ X v) (z : EuclideanSpace ℝ (Fin d)) :
    rpCycleIndices X (Function.update Y v z) =
      if z = X v then insert v (rpCycleIndices X Y) else rpCycleIndices X Y := by
  classical
  have h_not_v : v ∉ rpCycleIndices X Y := by
    intro hv_mem
    rcases mem_cycleVertices_iff.mp (mem_rpCycleIndices_iff.mp hv_mem) with ⟨m, hm, hmv⟩
    have hall_ne : ∀ o : Option (Fin n), rpNext X Y o ≠ some v := by
      rintro (_ | w)
      · simp
      · exact (rpNext_some_eq_some_iff hX Y w v).not.mpr (hv_in w)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Function.iterate_succ_apply'] at hmv
    exact hall_ne (((rpNext X Y)^[k]) (some v)) hmv
  have hagree : ∀ o : Option (Fin n), o ≠ some v →
      rpNext X (Function.update Y v z) o = rpNext X Y o ∧
        rpNext X (Function.update Y v z) o ≠ some v := by
    rintro (_ | w) ho
    · simp
    · have hwv : w ≠ v := fun hEq ↦ ho (congrArg some hEq)
      have hupd : rpNext X (Function.update Y v z) (some w) = rpNext X Y (some w) := by
        dsimp [rpNext]
        simp [Function.update_of_ne hwv]
      refine ⟨hupd, ?_⟩
      rw [hupd]
      exact (rpNext_some_eq_some_iff hX Y w v).not.mpr (hv_in w)
  have hother : ∀ w : Fin n, w ≠ v →
      (w ∈ rpCycleIndices X (Function.update Y v z) ↔ w ∈ rpCycleIndices X Y) := by
    intro w hwv
    have hsome_ne : (some w : Option (Fin n)) ≠ some v := fun hEq ↦ hwv (Option.some.inj hEq)
    simp only [mem_rpCycleIndices_iff, mem_cycleVertices_iff, IsCycleVertex]
    refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
    rw [(iterate_eq_and_ne_of_forall_ne hagree m hsome_ne).1]
  ext w
  rcases eq_or_ne w v with hwv | hwv
  · subst hwv
    split_ifs with hz
    · simp only [Finset.mem_insert_self, iff_true, mem_rpCycleIndices_iff, mem_cycleVertices_iff]
      refine isCycleVertex_of_fixed ?_
      rw [rpNext_some_eq_some_iff hX, Function.update_self, hz]
    · simp only [h_not_v, iff_false, mem_rpCycleIndices_iff, mem_cycleVertices_iff]
      rintro ⟨m, hm, hmv⟩
      have hall_ne : ∀ o : Option (Fin n), rpNext X (Function.update Y w z) o ≠ some w := by
        rintro (_ | u)
        · simp
        · rcases eq_or_ne u w with rfl | huw
          · rw [ne_eq, rpNext_some_eq_some_iff hX, Function.update_self]
            exact hz
          · exact (hagree (some u) (fun hEq ↦ huw (Option.some.inj hEq))).2
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [Function.iterate_succ_apply'] at hmv
      exact hall_ne (((rpNext X (Function.update Y w z))^[k]) (some w)) hmv
  · rw [hother w hwv]
    split_ifs <;> simp [hwv]

/-- Claim J.1 (Incremental cycle-creation path lemma): if `Y` is not a global minimum of
`empRpLoss h X` (equivalently `(rpCycleIndices X Y).card < n`), there exists a configuration `Yhat`
and a continuous path `γ : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))` from `Y` to `Yhat` along which
`empRpLoss h X ∘ γ` is non-increasing on `[0, 1]` and
`(rpCycleIndices X Yhat).card = (rpCycleIndices X Y).card + 1` (so
`empRpLoss h X Yhat = empRpLoss h X Y + h 0 / (n : ℝ)`). -/
theorem exists_antitone_path_card_rpCycleIndices_succ {n d : ℕ} {h : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hcard : (rpCycleIndices X Y).card < n) :
    ∃ (Yhat : Fin n → EuclideanSpace ℝ (Fin d))
      (γ : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))),
      γ 0 = Y ∧ γ 1 = Yhat ∧
      AntitoneOn (empRpLoss h X ∘ γ) (Set.Icc (0 : ℝ) 1) ∧
      (rpCycleIndices X Yhat).card = (rpCycleIndices X Y).card + 1 ∧
      empRpLoss h X Yhat = empRpLoss h X Y + h 0 / (n : ℝ) := by
  classical
  have hU_nonempty : (Finset.univ \ rpCycleIndices X Y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    have heq : rpCycleIndices X Y = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (Finset.mem_univ i)
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl n hcard
  rcases Finset.exists_max_image (Finset.univ \ rpCycleIndices X Y)
      (fun i : Fin n ↦ treeDepth (rpNext X Y) (some i)) hU_nonempty with ⟨v, hvU, hv_max⟩
  have hv_not_cyc : v ∉ rpCycleIndices X Y := (Finset.mem_sdiff.mp hvU).2
  have hv_in : ∀ w : Fin n, Y w ≠ X v := by
    intro w hYw
    have hnext : rpNext X Y (some w) = some v := (rpNext_some_eq_some_iff hX Y w v).mpr hYw
    by_cases hw_cyc : w ∈ rpCycleIndices X Y
    · have hnext_mem := apply_mem_cycleVertices (mem_rpCycleIndices_iff.mp hw_cyc)
      rw [hnext] at hnext_mem
      exact hv_not_cyc (mem_rpCycleIndices_iff.mpr hnext_mem)
    · have hwU : w ∈ Finset.univ \ rpCycleIndices X Y :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_cyc⟩
      have hdepth_eq : treeDepth (rpNext X Y) (some w) = treeDepth (rpNext X Y) (some v) + 1 := by
        rw [treeDepth_of_not_mem_cycleVertices (mt mem_rpCycleIndices_iff.mpr hw_cyc), hnext]
      have hle := hv_max w hwU
      omega
  let γ : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) :=
    ⟨fun t ↦ Function.update Y v ((1 - t) • Y v + t • X v), by
      refine continuous_pi fun i ↦ ?_
      rcases eq_or_ne i v with rfl | hiv
      · simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hiv]
        exact continuous_const⟩
  have hγ0 : γ 0 = Y := by
    funext i
    change Function.update Y v ((1 - (0 : ℝ)) • Y v + (0 : ℝ) • X v) i = Y i
    rcases eq_or_ne i v with rfl | hiv <;> simp [*]
  have hγ1 : γ 1 = Function.update Y v (X v) := by
    funext i
    change Function.update Y v ((1 - (1 : ℝ)) • Y v + (1 : ℝ) • X v) i =
      Function.update Y v (X v) i
    rcases eq_or_ne i v with rfl | hiv <;> simp [*]
  have hcyc_t : ∀ t : ℝ,
      rpCycleIndices X (γ t) =
        if t = 1 then insert v (rpCycleIndices X Y) else rpCycleIndices X Y := by
    intro t
    change rpCycleIndices X (Function.update Y v ((1 - t) • Y v + t • X v)) = _
    rw [rpCycleIndices_update_of_forall_ne hX hv_in]
    have hiff : (1 - t) • Y v + t • X v = X v ↔ t = 1 := by
      constructor
      · intro hEq
        have hsmul : (1 - t) • (Y v - X v) = 0 := by
          have h1 : (1 - t) • (Y v - X v) = (1 - t) • Y v + t • X v - X v := by
            rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
            abel
          rw [h1, sub_eq_zero.mpr hEq]
        rcases smul_eq_zero.mp hsmul with ht1 | hYX
        · linarith
        · exact (hv_in v (sub_eq_zero.mp hYX)).elim
      · rintro rfl; simp
    simp [hiff]
  have hcard_1 : (rpCycleIndices X (γ 1)).card = (rpCycleIndices X Y).card + 1 := by
    simp [hcyc_t 1, Finset.card_insert_of_notMem hv_not_cyc]
  have hloss_1 : empRpLoss h X (γ 1) = empRpLoss h X Y + h 0 / (n : ℝ) := by
    rw [empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 (γ 1),
      empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 Y, hcard_1, Nat.cast_add, Nat.cast_one]
    ring
  have hloss_lt_1 : ∀ t : ℝ, t ≠ 1 → empRpLoss h X (γ t) = empRpLoss h X Y := by
    intro t ht1
    rw [empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 (γ t),
      empRpLoss_eq_card_rpCycleIndices hX hA1 hA2 Y, hcyc_t t]
    simp [ht1]
  refine ⟨γ 1, γ, hγ0, rfl, ?_, hcard_1, hloss_1⟩
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  change empRpLoss h X (γ t₂) ≤ empRpLoss h X (γ t₁)
  by_cases ht₂1 : t₂ = 1
  · subst ht₂1
    by_cases ht₁1 : t₁ = 1
    · subst ht₁1; exact le_rfl
    · rw [hloss_1, hloss_lt_1 t₁ ht₁1]
      have hdiv_nonpos : h 0 / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hA1.2.2.le (Nat.cast_nonneg n)
      linarith
  · have ht₁1 : t₁ ≠ 1 := fun h1 ↦ ht₂1 (le_antisymm ht₂.2 (h1 ▸ ht₁₂))
    rw [hloss_lt_1 t₂ ht₂1, hloss_lt_1 t₁ ht₁1]

/-- Auxiliary induction on the number of non-cycle indices `k = n - (rpCycleIndices X Y).card`. -/
private theorem isGlobalMinReachable_empRpLoss_aux {n d : ℕ} {h : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h) :
    ∀ (k : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin d)),
      n - (rpCycleIndices X Y).card ≤ k → IsGlobalMinReachable (empRpLoss h X) Y := by
  intro k
  induction k with
  | zero =>
      intro Y hk
      have hcard_ge : n ≤ (rpCycleIndices X Y).card :=
        Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hk)
      have hcard_eq : (rpCycleIndices X Y).card = n :=
        le_antisymm (card_rpCycleIndices_le X Y) hcard_ge
      have huniv : rpCycleIndices X Y = Finset.univ :=
        Finset.eq_univ_of_card _ (hcard_eq.trans (Fintype.card_fin n).symm)
      have hmin : IsGlobalMin (empRpLoss h X) Y := by
        intro Y'
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [empRpLoss_eq_card_rpCycleIndices hX hA1 hA2]
        · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hY_val : empRpLoss h X Y = h 0 :=
            (empRpLoss_eq_apply_zero_iff hn hX hA1 hA2 Y).mpr
              ((rpCycleIndices_eq_univ_iff hX Y).mp huniv)
          rw [hY_val]
          exact apply_zero_le_empRpLoss hn hX hA1 hA2 Y'
      exact hmin.isGlobalMinReachable
  | succ k ih =>
      intro Y hk
      by_cases hlt : (rpCycleIndices X Y).card < n
      · rcases exists_antitone_path_card_rpCycleIndices_succ hX hA1 hA2 hlt with
          ⟨Yhat, γ, hγ0, hγ1, hanti, hcard_hat, _⟩
        have hk_hat : n - (rpCycleIndices X Yhat).card ≤ k := by omega
        exact isGlobalMinReachable_trans γ hγ0 hγ1 hanti (ih Yhat hk_hat)
      · exact ih Y (by omega)

/-- Theorem 2(ii): Under Assumptions 4.4 and 4.5, for any `n` distinct real samples
`X_1, \dots, X_n \in \mathbb{R}^d`, every configuration `Y` is global-min-reachable for the
function-space RpGAN loss `empRpLoss h X`. -/
theorem isGlobalMinReachable_empRpLoss {n d : ℕ} {h : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGlobalMinReachable (empRpLoss h X) Y :=
  isGlobalMinReachable_empRpLoss_aux hX hA1 hA2 (n - (rpCycleIndices X Y).card) Y le_rfl

/-! ### Section 7: Remark 1 — Concrete RpGAN realizations (RS-GAN, Rp-Hinge-GAN, Rp-LS-GAN) -/

/-! #### 7.1 RS-GAN (`h(t) = -\log(1 + e^{-t})`) -/

@[simp]
theorem jsScalarLoss_zero : jsScalarLoss 0 = -Real.log 2 := by
  rw [jsScalarLoss_def]; norm_num

/-- RS-GAN (`jsScalarLoss (t) = -\log(1 + e^{-t})`) satisfies Assumption 4.4. -/
theorem rpAssumption1_jsScalarLoss : RpAssumption1 jsScalarLoss := by
  have hsep := (sepAssumption1_def jsScalarLoss jsScalarLoss).mp sepAssumption1_jsScalarLoss
  exact ⟨hsep.1.1, hsep.1.2, jsScalarLoss_lt_zero 0⟩

/-- Elementary convexity of `\exp` on `ℝ` proved directly from `1 + u \le e^u`. -/
private theorem exp_combo_le {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (a * A + b * B) ≤ a * Real.exp A + b * Real.exp B := by
  set C : ℝ := a * A + b * B
  have h1 : 1 + (A - C) ≤ Real.exp (A - C) := by
    simpa [add_comm] using Real.add_one_le_exp (A - C)
  have h2 : 1 + (B - C) ≤ Real.exp (B - C) := by
    simpa [add_comm] using Real.add_one_le_exp (B - C)
  have hcomb : 1 ≤ a * Real.exp (A - C) + b * Real.exp (B - C) := by
    have ha1 := mul_le_mul_of_nonneg_left h1 ha
    have hb2 := mul_le_mul_of_nonneg_left h2 hb
    have hsum : a * (1 + (A - C)) + b * (1 + (B - C)) = 1 := by
      dsimp [C]; linear_combination (1 - C) * hab
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos C).le
  rw [one_mul, add_mul, mul_assoc, ← Real.exp_add, sub_add_cancel,
    mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul
  exact hmul

/-- RS-GAN (`jsScalarLoss (t) = -\log(1 + e^{-t})`) satisfies Assumption 4.5 (concavity on `ℝ`). -/
theorem rpAssumption2_jsScalarLoss : RpAssumption2 jsScalarLoss := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, jsScalarLoss_def]
  have hx_pos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have hy_pos : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
  have hxy_pos : 0 < 1 + Real.exp (-(a * x + b * y)) := by
    linarith [Real.exp_pos (-(a * x + b * y))]
  set Lx : ℝ := Real.log (1 + Real.exp (-x))
  set Ly : ℝ := Real.log (1 + Real.exp (-y))
  set S : ℝ := a * Lx + b * Ly
  have hexp_Lx : Real.exp (-Lx) = (1 + Real.exp (-x))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hx_pos]
  have hexp_Ly : Real.exp (-Ly) = (1 + Real.exp (-y))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hy_pos]
  have h1 : Real.exp (-S) ≤ a / (1 + Real.exp (-x)) + b / (1 + Real.exp (-y)) := by
    have hrew : -S = a * (-Lx) + b * (-Ly) := by dsimp [S]; ring
    rw [hrew]
    have hle := exp_combo_le ha hb hab (A := -Lx) (B := -Ly)
    rwa [hexp_Lx, hexp_Ly, ← div_eq_mul_inv, ← div_eq_mul_inv] at hle
  have h2 : Real.exp (-(a * x + b * y) - S) ≤
      a * Real.exp (-x) / (1 + Real.exp (-x)) + b * Real.exp (-y) / (1 + Real.exp (-y)) := by
    have hrew : -(a * x + b * y) - S = a * (-x - Lx) + b * (-y - Ly) := by dsimp [S]; ring
    rw [hrew]
    have hle := exp_combo_le ha hb hab (A := -x - Lx) (B := -y - Ly)
    rwa [Real.exp_sub, Real.exp_log hx_pos, Real.exp_sub, Real.exp_log hy_pos,
      mul_div_assoc', mul_div_assoc'] at hle
  have hsum_le : Real.exp (-S) + Real.exp (-(a * x + b * y) - S) ≤ 1 := by
    have h3 := add_le_add h1 h2
    have h4 : a / (1 + Real.exp (-x)) + b / (1 + Real.exp (-y)) +
        (a * Real.exp (-x) / (1 + Real.exp (-x)) + b * Real.exp (-y) / (1 + Real.exp (-y))) =
        a + b := by
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    linarith
  have hexp_le : 1 + Real.exp (-(a * x + b * y)) ≤ Real.exp S := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos S).le
    rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ← Real.exp_add, sub_add_cancel, one_mul] at hmul
    exact hmul
  have hlog_le : Real.log (1 + Real.exp (-(a * x + b * y))) ≤ S := by
    simpa [Real.log_exp] using Real.log_le_log hxy_pos hexp_le
  dsimp [S, Lx, Ly] at hlog_le
  linarith

/-- Theorem J.1(i): For RS-GAN, the global minimum of `empRpLoss jsScalarLoss X` is `-\log 2`,
achieved if and only if `\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empRpLoss_jsScalarLoss_eq_neg_log_two_iff {n d : ℕ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss jsScalarLoss X Y = -Real.log 2 ↔ Set.range Y = Set.range X := by
  simpa [jsScalarLoss_zero] using
    empRpLoss_eq_apply_zero_iff hn hX rpAssumption1_jsScalarLoss rpAssumption2_jsScalarLoss Y

/-- Theorem J.1(ii): For RS-GAN, every configuration `Y` is global-min-reachable for
`empRpLoss jsScalarLoss X`. -/
theorem isGlobalMinReachable_empRpLoss_jsScalarLoss {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGlobalMinReachable (empRpLoss jsScalarLoss X) Y :=
  isGlobalMinReachable_empRpLoss hX rpAssumption1_jsScalarLoss rpAssumption2_jsScalarLoss Y

/-! #### 7.2 Rp-Hinge-GAN (`h(t) = -\max\{0, a - t\}` for `a > 0`) -/

/-- Relativistic hinge scalar loss `h_a(t) = -\max\{0, a - t\}` with margin parameter `a : ℝ`. -/
def rpHingeScalarLoss (a t : ℝ) : ℝ :=
  -max 0 (a - t)

lemma rpHingeScalarLoss_def (a t : ℝ) :
    rpHingeScalarLoss a t = -max 0 (a - t) := by rfl

@[simp]
theorem rpHingeScalarLoss_one : rpHingeScalarLoss 1 = hingeScalarLoss := by
  ext t
  rw [rpHingeScalarLoss_def, hingeScalarLoss_def]

theorem rpHingeScalarLoss_le_zero (a t : ℝ) : rpHingeScalarLoss a t ≤ 0 := by
  dsimp [rpHingeScalarLoss]; linarith [le_max_left (0 : ℝ) (a - t)]

@[simp]
theorem rpHingeScalarLoss_zero_of_pos {a : ℝ} (ha : 0 < a) :
    rpHingeScalarLoss a 0 = -a := by
  dsimp [rpHingeScalarLoss]
  rw [sub_zero, max_eq_right ha.le]

/-- For any margin `a > 0`, `rpHingeScalarLoss a` satisfies Assumption 4.4. -/
theorem rpAssumption1_rpHingeScalarLoss {a : ℝ} (ha : 0 < a) :
    RpAssumption1 (rpHingeScalarLoss a) := by
  refine rpAssumption1_of_le_zero (rpHingeScalarLoss_le_zero a) ?_ ?_
  · refine le_antisymm
      (csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨t, rfl⟩; exact rpHingeScalarLoss_le_zero a t)) ?_
    have ha_eq : rpHingeScalarLoss a a = 0 := by simp [rpHingeScalarLoss]
    exact ha_eq ▸ le_csSup ⟨0, by rintro _ ⟨t, rfl⟩; exact rpHingeScalarLoss_le_zero a t⟩
      (Set.mem_range_self a)
  · rw [rpHingeScalarLoss_zero_of_pos ha]; linarith

/-- For any margin `a : ℝ`, `rpHingeScalarLoss a` satisfies Assumption 4.5 (concavity on `ℝ`). -/
theorem rpAssumption2_rpHingeScalarLoss (a : ℝ) :
    RpAssumption2 (rpHingeScalarLoss a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  simp only [smul_eq_mul, rpHingeScalarLoss_def]
  have h1 : 0 ≤ p * max 0 (a - x) + q * max 0 (a - y) :=
    add_nonneg (mul_nonneg hp (le_max_left 0 (a - x))) (mul_nonneg hq (le_max_left 0 (a - y)))
  have h2 : a - (p * x + q * y) ≤ p * max 0 (a - x) + q * max 0 (a - y) := by
    have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (a - x)) hp
    have hy := mul_le_mul_of_nonneg_left (le_max_right 0 (a - y)) hq
    have hrew : a - (p * x + q * y) = p * (a - x) + q * (a - y) := by
      linear_combination -a * hpq
    linarith
  have hmax := max_le h1 h2
  linarith

/-- Theorem 2(i) for Rp-Hinge-GAN (`a > 0`): the global minimum is `-a`, achieved if and only if
`\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empRpLoss_rpHingeScalarLoss_eq_neg_iff {n d : ℕ} {a : ℝ} (ha : 0 < a)
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss (rpHingeScalarLoss a) X Y = -a ↔ Set.range Y = Set.range X := by
  simpa [rpHingeScalarLoss_zero_of_pos ha] using
    empRpLoss_eq_apply_zero_iff hn hX (rpAssumption1_rpHingeScalarLoss ha)
      (rpAssumption2_rpHingeScalarLoss a) Y

/-- Theorem 2(ii) for Rp-Hinge-GAN (`a > 0`): every configuration `Y` is global-min-reachable for
`empRpLoss (rpHingeScalarLoss a) X`. -/
theorem isGlobalMinReachable_empRpLoss_rpHingeScalarLoss {n d : ℕ} {a : ℝ} (ha : 0 < a)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGlobalMinReachable (empRpLoss (rpHingeScalarLoss a) X) Y :=
  isGlobalMinReachable_empRpLoss hX (rpAssumption1_rpHingeScalarLoss ha)
    (rpAssumption2_rpHingeScalarLoss a) Y

/-! #### 7.3 Rp-LS-GAN (`h(t) = -(a - t)^2` for `a > 0`) -/

/-- Relativistic least-squares scalar loss `h_a(t) = -(a - t)^2` with target parameter `a : ℝ`. -/
def rpLsScalarLoss (a t : ℝ) : ℝ :=
  -(a - t) ^ 2

lemma rpLsScalarLoss_def (a t : ℝ) :
    rpLsScalarLoss a t = -(a - t) ^ 2 := by rfl

@[simp]
theorem rpLsScalarLoss_one : rpLsScalarLoss 1 = lsRealScalarLoss := by
  ext t
  rw [rpLsScalarLoss_def, lsRealScalarLoss_def]

theorem rpLsScalarLoss_le_zero (a t : ℝ) : rpLsScalarLoss a t ≤ 0 := by
  dsimp [rpLsScalarLoss]; linarith [sq_nonneg (a - t)]

@[simp]
theorem rpLsScalarLoss_zero (a : ℝ) : rpLsScalarLoss a 0 = -a ^ 2 := by
  simp [rpLsScalarLoss]

/-- For any `a > 0`, `rpLsScalarLoss a` satisfies Assumption 4.4. -/
theorem rpAssumption1_rpLsScalarLoss {a : ℝ} (ha : 0 < a) :
    RpAssumption1 (rpLsScalarLoss a) := by
  refine rpAssumption1_of_le_zero (rpLsScalarLoss_le_zero a) ?_ ?_
  · refine le_antisymm
      (csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨t, rfl⟩; exact rpLsScalarLoss_le_zero a t)) ?_
    have ha_eq : rpLsScalarLoss a a = 0 := by simp [rpLsScalarLoss]
    exact ha_eq ▸ le_csSup ⟨0, by rintro _ ⟨t, rfl⟩; exact rpLsScalarLoss_le_zero a t⟩
      (Set.mem_range_self a)
  · rw [rpLsScalarLoss_zero]; linarith [sq_pos_of_pos ha]

/-- For any `a : ℝ`, `rpLsScalarLoss a` satisfies Assumption 4.5 (concavity on `ℝ`). -/
theorem rpAssumption2_rpLsScalarLoss (a : ℝ) :
    RpAssumption2 (rpLsScalarLoss a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  simp only [smul_eq_mul, rpLsScalarLoss_def]
  have hq_eq : q = 1 - p := by linarith
  subst hq_eq
  have hident : -(a - (p * x + (1 - p) * y)) ^ 2 -
      (p * -(a - x) ^ 2 + (1 - p) * -(a - y) ^ 2) =
      p * (1 - p) * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ p * (1 - p) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x - y))
  linarith

/-- Theorem 2(i) for Rp-LS-GAN (`a > 0`): the global minimum is `-a^2`, achieved if and only if
`\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empRpLoss_rpLsScalarLoss_eq_neg_sq_iff {n d : ℕ} {a : ℝ} (ha : 0 < a)
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRpLoss (rpLsScalarLoss a) X Y = -a ^ 2 ↔ Set.range Y = Set.range X := by
  simpa [rpLsScalarLoss_zero] using
    empRpLoss_eq_apply_zero_iff hn hX (rpAssumption1_rpLsScalarLoss ha)
      (rpAssumption2_rpLsScalarLoss a) Y

/-- Theorem 2(ii) for Rp-LS-GAN (`a > 0`): every configuration `Y` is global-min-reachable for
`empRpLoss (rpLsScalarLoss a) X`. -/
theorem isGlobalMinReachable_empRpLoss_rpLsScalarLoss {n d : ℕ} {a : ℝ} (ha : 0 < a)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGlobalMinReachable (empRpLoss (rpLsScalarLoss a) X) Y :=
  isGlobalMinReachable_empRpLoss hX (rpAssumption1_rpLsScalarLoss ha)
    (rpAssumption2_rpLsScalarLoss a) Y

end Papers.arxiv_2011_04926

end
