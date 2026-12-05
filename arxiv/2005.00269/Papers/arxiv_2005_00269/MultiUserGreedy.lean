module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei
   Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui, "Energy-Efficient Wireless
   Communications with Distributed Reconfigurable Intelligent Surfaces", arXiv:2005.00269 (v1),
   https://arxiv.org/abs/2005.00269. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_00269.MultiUserBeamforming
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Greedy RIS On-Off Optimization and Multi-User Alternating Optimization Convergence

This module formalizes Subsections IV-C and IV-D (Algorithms 4 and 5) of Yang et al.,
*Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
(`arXiv:2005.00269v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.activeIndicator`, `activeSetOfBinary`,
  `activeIndicator_activeSetOfBinary`, `candidateEE`: binary on-off indicator vector of an active
  RIS subset $\mathcal{A} \subseteq \mathcal{L}$, inverse active-set extraction, and
  feasibility-guarded energy efficiency evaluation.
- `Papers.arxiv_2005_00269.improvingRemovals`, `greedyOnOffStep`, `greedyOnOffRun`,
  `greedyOnOffActiveSet`, `greedyOnOffVec`, `algo5GreedyOnOffUpdate`,
  `algo5GreedyOnOffUpdate_spec`: greedy single-RIS deactivation procedure with bounded step count
  ($\le L$), monotonic objective improvement, feasibility preservation, and 1-opt single-RIS
  deactivation optimality.
- `Papers.arxiv_2005_00269.muChannelNormBound`, `multiUserEEUpperBound`,
  `tendsto_energyEfficiency_alternating`, `tendsto_energyEfficiency_algo5_concrete`: universal
  finite upper bound on multi-user energy efficiency across all feasible
  $(\boldsymbol{\theta}, \boldsymbol{w}, \boldsymbol{x})$ and monotone convergence of abstract and
  concrete phase-beamforming-greedy multi-user alternating optimization iterates.
- `Papers.arxiv_2005_00269.exists_multiUser_greedyOnOff_strict_improvement`: concrete
  $K = 2, L = 2, M = 2$ multi-user witness where greedy deactivation strictly increases energy
  efficiency by deactivating a zero-gain RIS while keeping a productive RIS active.

## Source correspondence
- Subsection IV-C (`RIS_EE_version3.tex:1096–1139`): Algorithm 4.
- Subsection IV-D (`RIS_EE_version3.tex:1140–1180`): complexity bound ($\le L$ outer removals) and
  Algorithm 5.
-/

public section

namespace Papers.arxiv_2005_00269

open Matrix Finset

section GreedyAndAlternating

variable {K L M : ℕ} {N : Fin L → ℕ}

/-! ### Subsection IV-C: Active-Set Indicator and Greedy RIS On-Off Optimization -/

/-- Binary RIS on-off vector $x_l = \mathbf{1}_{l \in \mathcal{A}}$ associated with an active RIS
subset $\mathcal{A} \subseteq \mathcal{L}$. -/
def activeIndicator (A : Finset (Fin L)) (l : Fin L) : ℝ :=
  if l ∈ A then 1 else 0

theorem activeIndicator_def (A : Finset (Fin L)) :
    activeIndicator A = fun l ↦ if l ∈ A then 1 else 0 := by rfl

@[simp, grind =] theorem activeIndicator_apply (A : Finset (Fin L)) (l : Fin L) :
    activeIndicator A l = if l ∈ A then 1 else 0 := by rfl

/-- Every active-set indicator vector `activeIndicator A` takes binary values in $\{0, 1\}^L$. -/
theorem binaryOnOff_activeIndicator (A : Finset (Fin L)) : BinaryOnOff (activeIndicator A) := by
  rw [binaryOnOff_iff]
  intro l
  by_cases hl : l ∈ A <;> simp [hl]

/-- Feasibility-guarded energy efficiency evaluation of an active RIS set $\mathcal{A}$, returning
$0$ when deactivating $\mathcal{L} \setminus \mathcal{A}$ violates feasibility. -/
noncomputable def candidateEE (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) : ℝ :=
  @ite ℝ (FeasibleMultiUser net θ w (activeIndicator A)) (Classical.propDecidable _)
    (energyEfficiency net θ w (activeIndicator A)) 0

theorem candidateEE_def (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    candidateEE net θ w = fun A ↦
      @ite ℝ (FeasibleMultiUser net θ w (activeIndicator A)) (Classical.propDecidable _)
        (energyEfficiency net θ w (activeIndicator A)) 0 := by rfl

@[simp, grind =] theorem candidateEE_apply (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) :
    candidateEE net θ w A =
      @ite ℝ (FeasibleMultiUser net θ w (activeIndicator A)) (Classical.propDecidable _)
        (energyEfficiency net θ w (activeIndicator A)) 0 := by rfl

/-- When `activeIndicator A` satisfies `FeasibleMultiUser`, `candidateEE` equals the true
`energyEfficiency` of `activeIndicator A`. -/
theorem candidateEE_of_feasible {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    {A : Finset (Fin L)} (hfeas : FeasibleMultiUser net θ w (activeIndicator A)) :
    candidateEE net θ w A = energyEfficiency net θ w (activeIndicator A) := by
  classical
  rw [candidateEE_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfeas h

/-- When `activeIndicator A` violates `FeasibleMultiUser`, `candidateEE` evaluates to $0$. -/
theorem candidateEE_of_not_feasible {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    {A : Finset (Fin L)} (hinf : ¬ FeasibleMultiUser net θ w (activeIndicator A)) :
    candidateEE net θ w A = 0 := by
  classical
  rw [candidateEE_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hinf

/-- Nonnegativity of `candidateEE` under nonnegative bandwidth, amplifier slope, RIS element power,
and positive circuit power. -/
theorem candidateEE_nonneg (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ)
    (hcircuit : 0 < net.P_B + ∑ k, net.P_user k) (hPR : 0 ≤ net.P_R) :
    0 ≤ candidateEE net θ w A := by
  classical
  by_cases hfeas : FeasibleMultiUser net θ w (activeIndicator A)
  · rw [candidateEE_of_feasible hfeas, energyEfficiency_apply, sumRate_eq_sum_userRate]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ userRate_nonneg net θ _ w k hB)
      (totalPower_pos net w _ hμ hcircuit hPR (binaryOnOff_activeIndicator A).nonneg).le
  · rw [candidateEE_of_not_feasible hfeas]

/-- Subset of active RIS indices $l \in \mathcal{A}$ whose individual deactivation strictly
improves `candidateEE`. -/
noncomputable def improvingRemovals (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) : Finset (Fin L) :=
  @Finset.filter (Fin L) (fun l ↦ candidateEE net θ w A < candidateEE net θ w (A.erase l))
    (fun _ ↦ Classical.propDecidable _) A

theorem improvingRemovals_def (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    improvingRemovals net θ w = fun A ↦
      @Finset.filter (Fin L) (fun l ↦ candidateEE net θ w A < candidateEE net θ w (A.erase l))
        (fun _ ↦ Classical.propDecidable _) A := by rfl

theorem improvingRemovals_apply (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) :
    improvingRemovals net θ w A =
      @Finset.filter (Fin L) (fun l ↦ candidateEE net θ w A < candidateEE net θ w (A.erase l))
        (fun _ ↦ Classical.propDecidable _) A := by rfl

@[simp, grind =] theorem mem_improvingRemovals_iff (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) (l : Fin L) :
    l ∈ improvingRemovals net θ w A ↔
      l ∈ A ∧ candidateEE net θ w A < candidateEE net θ w (A.erase l) := by
  rw [improvingRemovals_apply, Finset.mem_filter]

/-- Single greedy RIS deactivation test: selects an active RIS $k \in \mathcal{A}$ maximizing
`candidateEE net θ w (A.erase k)` whenever a strictly improving removal exists, or `none`
otherwise. -/
noncomputable def greedyOnOffStep (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) : Option (Fin L) :=
  if h : (improvingRemovals net θ w A).Nonempty then
    some (Classical.choose
      (Finset.exists_max_image (improvingRemovals net θ w A)
        (fun l ↦ candidateEE net θ w (A.erase l)) h))
  else none

theorem greedyOnOffStep_def (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    greedyOnOffStep net θ w = fun A ↦
      if h : (improvingRemovals net θ w A).Nonempty then
        some (Classical.choose
          (Finset.exists_max_image (improvingRemovals net θ w A)
            (fun l ↦ candidateEE net θ w (A.erase l)) h))
      else none := by rfl

@[simp, grind =] theorem greedyOnOffStep_apply (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) :
    greedyOnOffStep net θ w A =
      if h : (improvingRemovals net θ w A).Nonempty then
        some (Classical.choose
          (Finset.exists_max_image (improvingRemovals net θ w A)
            (fun l ↦ candidateEE net θ w (A.erase l)) h))
      else none := by rfl

/-- Properties of a successful greedy deactivation step: membership in $\mathcal{A}$, strict
increase of `candidateEE`, and optimality among all single-RIS removals from $\mathcal{A}$. -/
theorem greedyOnOffStep_eq_some_iff_spec {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    {A : Finset (Fin L)} {k : Fin L} (hstep : greedyOnOffStep net θ w A = some k) :
    k ∈ A ∧ candidateEE net θ w A < candidateEE net θ w (A.erase k) ∧
      ∀ l ∈ A, candidateEE net θ w (A.erase l) ≤ candidateEE net θ w (A.erase k) := by
  rw [greedyOnOffStep_apply] at hstep
  split_ifs at hstep with hne
  have hk_eq : Classical.choose
      (Finset.exists_max_image (improvingRemovals net θ w A)
        (fun l ↦ candidateEE net θ w (A.erase l)) hne) = k := Option.some.inj hstep
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (improvingRemovals net θ w A)
      (fun l ↦ candidateEE net θ w (A.erase l)) hne)
  rw [hk_eq] at hspec
  rcases hspec with ⟨hk_mem, hk_max⟩
  rw [mem_improvingRemovals_iff] at hk_mem
  refine ⟨hk_mem.1, hk_mem.2, fun l hl ↦ ?_⟩
  by_cases hlimpr : candidateEE net θ w A < candidateEE net θ w (A.erase l)
  · exact hk_max l ((mem_improvingRemovals_iff net θ w A l).mpr ⟨hl, hlimpr⟩)
  · push Not at hlimpr
    exact hlimpr.trans hk_mem.2.le

/-- When `greedyOnOffStep` returns `none`, no single-RIS removal strictly increases
`candidateEE`. -/
theorem greedyOnOffStep_eq_none_imp_stationary {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    {A : Finset (Fin L)} (hstep : greedyOnOffStep net θ w A = none) :
    ∀ l ∈ A, candidateEE net θ w (A.erase l) ≤ candidateEE net θ w A := by
  rw [greedyOnOffStep_apply] at hstep
  split_ifs at hstep with hne
  intro l hl
  by_contra hlt
  push Not at hlt
  exact hne ⟨l, (mem_improvingRemovals_iff net θ w A l).mpr ⟨hl, hlt⟩⟩

/-- Bounded-fuel execution of greedy RIS deactivation from active set $\mathcal{A}$. -/
noncomputable def greedyOnOffRun (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    ℕ → Finset (Fin L) → Finset (Fin L)
  | 0, A => A
  | fuel + 1, A =>
    match greedyOnOffStep net θ w A with
    | none => A
    | some k => greedyOnOffRun net θ w fuel (A.erase k)

theorem greedyOnOffRun_def (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    greedyOnOffRun net θ w = fun fuel A ↦
      match fuel with
      | 0 => A
      | fuel + 1 =>
        match greedyOnOffStep net θ w A with
        | none => A
        | some k => greedyOnOffRun net θ w fuel (A.erase k) := by
  ext fuel A
  cases fuel <;> rfl

@[simp, grind =] theorem greedyOnOffRun_zero (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (A : Finset (Fin L)) :
    greedyOnOffRun net θ w 0 A = A := by rfl

@[simp, grind =] theorem greedyOnOffRun_succ (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (fuel : ℕ) (A : Finset (Fin L)) :
    greedyOnOffRun net θ w (fuel + 1) A =
      match greedyOnOffStep net θ w A with
      | none => A
      | some k => greedyOnOffRun net θ w fuel (A.erase k) := by rfl

/-- Every execution of `greedyOnOffRun` returns a subset of the initial active RIS set
$\mathcal{A}$. -/
theorem greedyOnOffRun_subset (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (fuel : ℕ) (A : Finset (Fin L)) :
    greedyOnOffRun net θ w fuel A ⊆ A := by
  induction fuel generalizing A with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    rw [greedyOnOffRun_succ]
    cases h : greedyOnOffStep net θ w A with
    | none => exact Subset.rfl
    | some k => exact (ih (A.erase k)).trans (Finset.erase_subset k A)

/-- Running `greedyOnOffRun` for any fuel budget monotonically improves `candidateEE`. -/
theorem candidateEE_le_greedyOnOffRun (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (fuel : ℕ) (A : Finset (Fin L)) :
    candidateEE net θ w A ≤ candidateEE net θ w (greedyOnOffRun net θ w fuel A) := by
  induction fuel generalizing A with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [greedyOnOffRun_succ]
    cases h : greedyOnOffStep net θ w A with
    | none => exact le_rfl
    | some k =>
      exact (greedyOnOffStep_eq_some_iff_spec h).2.1.le.trans (ih (A.erase k))

/-- When `fuel` is at least $|\mathcal{A}|$, `greedyOnOffRun` terminates at a 1-opt stationary
active RIS set under single-RIS deactivations. -/
theorem greedyOnOffRun_stationary {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    {fuel : ℕ} {A : Finset (Fin L)} (hcard : A.card ≤ fuel) :
    ∀ l ∈ greedyOnOffRun net θ w fuel A,
      candidateEE net θ w ((greedyOnOffRun net θ w fuel A).erase l) ≤
        candidateEE net θ w (greedyOnOffRun net θ w fuel A) := by
  induction fuel generalizing A with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hA; simp
  | succ fuel ih =>
    rw [greedyOnOffRun_succ]
    cases h : greedyOnOffStep net θ w A with
    | none => exact greedyOnOffStep_eq_none_imp_stationary h
    | some k =>
      have hk := (greedyOnOffStep_eq_some_iff_spec h).1
      have hcard' : (A.erase k).card ≤ fuel := by
        rw [Finset.card_erase_of_mem hk]
        exact Nat.sub_le_of_le_add (by omega)
      exact ih hcard'

/-- Starting from any feasible active RIS set $\mathcal{A}$, `greedyOnOffRun` preserves
`FeasibleMultiUser` across any number of deactivation steps. -/
theorem feasibleMultiUser_greedyOnOffRun {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ) (hcircuit : 0 < net.P_B + ∑ k, net.P_user k)
    (hPR : 0 ≤ net.P_R) (fuel : ℕ) {A : Finset (Fin L)}
    (hfeas : FeasibleMultiUser net θ w (activeIndicator A)) :
    FeasibleMultiUser net θ w (activeIndicator (greedyOnOffRun net θ w fuel A)) := by
  induction fuel generalizing A with
  | zero => exact hfeas
  | succ fuel ih =>
    rw [greedyOnOffRun_succ]
    cases h : greedyOnOffStep net θ w A with
    | none => exact hfeas
    | some k =>
      have hlt := (greedyOnOffStep_eq_some_iff_spec h).2.1
      have h0 := candidateEE_nonneg net θ w A hB hμ hcircuit hPR
      have hpos : 0 < candidateEE net θ w (A.erase k) := lt_of_le_of_lt h0 hlt
      have hfeas' : FeasibleMultiUser net θ w (activeIndicator (A.erase k)) := by
        by_contra hinf
        rw [candidateEE_of_not_feasible hinf] at hpos
        exact lt_irrefl 0 hpos
      exact ih hfeas'

/-- Output active RIS set of the greedy RIS deactivation method initialized at $\mathcal{A} =
\mathcal{L}$. -/
noncomputable def greedyOnOffActiveSet (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    Finset (Fin L) :=
  greedyOnOffRun net θ w L Finset.univ

theorem greedyOnOffActiveSet_def (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    greedyOnOffActiveSet net θ = fun w ↦ greedyOnOffRun net θ w L Finset.univ := by rfl

@[simp, grind =] theorem greedyOnOffActiveSet_apply (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    greedyOnOffActiveSet net θ w = greedyOnOffRun net θ w L Finset.univ := by rfl

/-- Output binary RIS on-off vector $\boldsymbol{x}$ of the greedy RIS deactivation method. -/
noncomputable def greedyOnOffVec (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    Fin L → ℝ :=
  activeIndicator (greedyOnOffActiveSet net θ w)

theorem greedyOnOffVec_def (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    greedyOnOffVec net θ = fun w ↦ activeIndicator (greedyOnOffActiveSet net θ w) := by rfl

@[simp, grind =] theorem greedyOnOffVec_apply (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (l : Fin L) :
    greedyOnOffVec net θ w l = activeIndicator (greedyOnOffActiveSet net θ w) l := by rfl

/-- Complete correctness of greedy RIS on-off optimization: binary output, termination in at most
$L$ RIS deactivations, monotonic increase of `candidateEE`, 1-opt single-RIS deactivation
stationarity, and preservation of `FeasibleMultiUser` with non-decreasing `energyEfficiency`. -/
theorem greedyOnOff_spec (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    BinaryOnOff (greedyOnOffVec net θ w) ∧
      L - (greedyOnOffActiveSet net θ w).card ≤ L ∧
      candidateEE net θ w Finset.univ ≤ candidateEE net θ w (greedyOnOffActiveSet net θ w) ∧
      (∀ l ∈ greedyOnOffActiveSet net θ w,
        candidateEE net θ w ((greedyOnOffActiveSet net θ w).erase l) ≤
          candidateEE net θ w (greedyOnOffActiveSet net θ w)) := by
  have heq : greedyOnOffVec net θ w = activeIndicator (greedyOnOffActiveSet net θ w) :=
    funext fun l ↦ greedyOnOffVec_apply net θ w l
  refine ⟨heq ▸ binaryOnOff_activeIndicator _, Nat.sub_le L _,
    candidateEE_le_greedyOnOffRun net θ w L Finset.univ, ?_⟩
  rw [greedyOnOffActiveSet_apply]
  exact greedyOnOffRun_stationary (by simp)

/-- When the all-active RIS configuration `activeIndicator Finset.univ` is feasible,
`greedyOnOffVec` preserves `FeasibleMultiUser` and does not decrease `energyEfficiency`. -/
theorem greedyOnOff_preserves_feasible_and_improves {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)}
    (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ) (hcircuit : 0 < net.P_B + ∑ k, net.P_user k)
    (hPR : 0 ≤ net.P_R)
    (hfeas : FeasibleMultiUser net θ w (activeIndicator Finset.univ)) :
    FeasibleMultiUser net θ w (greedyOnOffVec net θ w) ∧
      energyEfficiency net θ w (activeIndicator Finset.univ) ≤
        energyEfficiency net θ w (greedyOnOffVec net θ w) := by
  have heq : greedyOnOffVec net θ w = activeIndicator (greedyOnOffActiveSet net θ w) :=
    funext fun l ↦ greedyOnOffVec_apply net θ w l
  have hfeasOut : FeasibleMultiUser net θ w (activeIndicator (greedyOnOffActiveSet net θ w)) := by
    rw [greedyOnOffActiveSet_apply]
    exact feasibleMultiUser_greedyOnOffRun hB hμ hcircuit hPR L hfeas
  refine ⟨heq ▸ hfeasOut, ?_⟩
  rw [heq, ← candidateEE_of_feasible hfeas, ← candidateEE_of_feasible hfeasOut,
    greedyOnOffActiveSet_apply]
  exact candidateEE_le_greedyOnOffRun net θ w L Finset.univ

/-- Active RIS index set $\{l \in \mathcal{L} \mid x_l = 1\}$ extracted from a real activation
vector $\boldsymbol{x}$. -/
noncomputable def activeSetOfBinary (x : Fin L → ℝ) : Finset (Fin L) :=
  @Finset.filter (Fin L) (fun l ↦ x l = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ
theorem activeSetOfBinary_def :
    (activeSetOfBinary : (Fin L → ℝ) → Finset (Fin L)) = fun x ↦
      @Finset.filter (Fin L) (fun l ↦ x l = 1) (fun _ ↦ Classical.propDecidable _)
        Finset.univ := by rfl
theorem activeSetOfBinary_apply (x : Fin L → ℝ) :
    activeSetOfBinary x =
      @Finset.filter (Fin L) (fun l ↦ x l = 1) (fun _ ↦ Classical.propDecidable _)
        Finset.univ := by rfl
@[simp, grind =] theorem mem_activeSetOfBinary_iff (x : Fin L → ℝ) (l : Fin L) :
    l ∈ activeSetOfBinary x ↔ x l = 1 := by
  rw [activeSetOfBinary_apply, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ l, h⟩⟩
/-- Round-trip identity: for any binary RIS on-off vector $\boldsymbol{x} \in \{0, 1\}^L$, the
indicator of `activeSetOfBinary x` equals $\boldsymbol{x}$. -/
theorem activeIndicator_activeSetOfBinary {x : Fin L → ℝ} (hx : BinaryOnOff x) :
    activeIndicator (activeSetOfBinary x) = x := by
  ext l; rcases (binaryOnOff_iff x).mp hx l with h0 | h1 <;> simp [*]
@[simp, grind =] private theorem activeSetOfBinary_activeIndicator (A : Finset (Fin L)) :
    activeSetOfBinary (activeIndicator A) = A := by
  ext l; by_cases hl : l ∈ A <;> simp [hl]

/-- Feasibility-preserving greedy RIS on-off update for alternating optimization: returns
`greedyOnOffVec net θ w` whenever starting from $\mathcal{L}$ achieves at least the candidate
energy efficiency of `activeSetOfBinary xPrev`, and otherwise runs greedy single-RIS deactivation
from `activeSetOfBinary xPrev`. -/
noncomputable def algo5GreedyOnOffUpdate (net : RISNetwork K L M N)
    (θ : MUPhaseAngles L N) (w : MUBeamformer K M) (xPrev : Fin L → ℝ) : Fin L → ℝ :=
  @ite (Fin L → ℝ)
    (candidateEE net θ w (activeSetOfBinary xPrev) ≤
      candidateEE net θ w (greedyOnOffActiveSet net θ w))
    (Classical.propDecidable _)
    (greedyOnOffVec net θ w)
    (activeIndicator (greedyOnOffRun net θ w L (activeSetOfBinary xPrev)))
theorem algo5GreedyOnOffUpdate_def (net : RISNetwork K L M N)
    (θ : MUPhaseAngles L N) (w : MUBeamformer K M) :
    algo5GreedyOnOffUpdate net θ w = fun xPrev ↦
      @ite (Fin L → ℝ)
        (candidateEE net θ w (activeSetOfBinary xPrev) ≤
          candidateEE net θ w (greedyOnOffActiveSet net θ w))
        (Classical.propDecidable _)
        (greedyOnOffVec net θ w)
        (activeIndicator (greedyOnOffRun net θ w L (activeSetOfBinary xPrev))) := by rfl
@[simp, grind =] theorem algo5GreedyOnOffUpdate_apply (net : RISNetwork K L M N)
    (θ : MUPhaseAngles L N) (w : MUBeamformer K M) (xPrev : Fin L → ℝ) (l : Fin L) :
    algo5GreedyOnOffUpdate net θ w xPrev l =
      @ite ℝ
        (candidateEE net θ w (activeSetOfBinary xPrev) ≤
          candidateEE net θ w (greedyOnOffActiveSet net θ w))
        (Classical.propDecidable _)
        (greedyOnOffVec net θ w l)
        (activeIndicator (greedyOnOffRun net θ w L (activeSetOfBinary xPrev)) l) := by
  dsimp only [algo5GreedyOnOffUpdate]; split_ifs <;> rfl

/-- Unconditional correctness of `algo5GreedyOnOffUpdate`: preserves `FeasibleMultiUser`,
monotonically improves `energyEfficiency`, and outputs a 1-opt stationary active RIS set. -/
theorem algo5GreedyOnOffUpdate_spec {net : RISNetwork K L M N}
    {θ : MUPhaseAngles L N} {w : MUBeamformer K M} {xPrev : Fin L → ℝ}
    (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ) (hcircuit : 0 < net.P_B + ∑ k, net.P_user k)
    (hPR : 0 ≤ net.P_R) (hfeas : FeasibleMultiUser net θ w xPrev) :
    FeasibleMultiUser net θ w (algo5GreedyOnOffUpdate net θ w xPrev) ∧
      energyEfficiency net θ w xPrev ≤
        energyEfficiency net θ w (algo5GreedyOnOffUpdate net θ w xPrev) ∧
      (∀ l ∈ activeSetOfBinary (algo5GreedyOnOffUpdate net θ w xPrev),
        candidateEE net θ w ((activeSetOfBinary (algo5GreedyOnOffUpdate net θ w xPrev)).erase l) ≤
          candidateEE net θ w (activeSetOfBinary (algo5GreedyOnOffUpdate net θ w xPrev))) := by
  rcases (feasibleMultiUser_iff net θ w xPrev).mp hfeas with ⟨hr, hw, hθ, hx⟩
  let A0 := activeSetOfBinary xPrev
  have hA0_ind : activeIndicator A0 = xPrev := activeIndicator_activeSetOfBinary hx
  have hfeasA0 : FeasibleMultiUser net θ w (activeIndicator A0) := hA0_ind.symm ▸ hfeas
  have hcandA0 : candidateEE net θ w A0 = energyEfficiency net θ w xPrev := by
    rw [candidateEE_of_feasible hfeasA0, hA0_ind]
  dsimp only [algo5GreedyOnOffUpdate]
  split_ifs with hle
  · have hvec : greedyOnOffVec net θ w = activeIndicator (greedyOnOffActiveSet net θ w) :=
      funext fun l ↦ greedyOnOffVec_apply net θ w l
    have hfeasOut : FeasibleMultiUser net θ w (activeIndicator (greedyOnOffActiveSet net θ w)) := by
      by_cases hpos : 0 < candidateEE net θ w (greedyOnOffActiveSet net θ w)
      · by_contra hinf
        rw [candidateEE_of_not_feasible hinf] at hpos; exact lt_irrefl 0 hpos
      · have hcand0 : candidateEE net θ w A0 = 0 :=
          le_antisymm (hle.trans (not_lt.mp hpos))
            (candidateEE_nonneg net θ w A0 hB hμ hcircuit hPR)
        have hee0 : energyEfficiency net θ w xPrev = 0 := hcandA0.symm.trans hcand0
        have hPpos := totalPower_pos net w xPrev hμ hcircuit hPR hx.nonneg
        rw [energyEfficiency_apply, div_eq_zero_iff] at hee0
        have hsr0 : sumRate net θ xPrev w = 0 := hee0.resolve_right hPpos.ne'
        rw [sumRate_eq_sum_userRate] at hsr0
        have hur0 := (Finset.sum_eq_zero_iff_of_nonneg
          fun k _ ↦ userRate_nonneg net θ xPrev w k hB).mp hsr0
        refine (feasibleMultiUser_iff _ _ _ _).mpr ⟨fun k ↦ ?_, hw, hθ,
          binaryOnOff_activeIndicator _⟩
        exact (hr k).trans ((hur0 k (Finset.mem_univ k)).le.trans
          (userRate_nonneg net θ _ w k hB))
    refine ⟨hvec ▸ hfeasOut, ?_, ?_⟩
    · rw [hvec, ← hcandA0, ← candidateEE_of_feasible hfeasOut]; exact hle
    · rw [hvec, activeSetOfBinary_activeIndicator]; exact (greedyOnOff_spec net θ w).2.2.2
  · have hfeasRun := feasibleMultiUser_greedyOnOffRun hB hμ hcircuit hPR L hfeasA0
    refine ⟨hfeasRun, ?_, ?_⟩
    · rw [← hcandA0, ← candidateEE_of_feasible hfeasRun]
      exact candidateEE_le_greedyOnOffRun net θ w L A0
    · rw [activeSetOfBinary_activeIndicator]
      exact greedyOnOffRun_stationary (by simpa using Finset.card_le_univ A0)

/-! ### Subsection IV-D: Finite Energy-Efficiency Upper Bound & Alternating Convergence -/

/-- Channel-gain norm bound $\|\boldsymbol{g}_k\|_2 + \sum_{l=1}^L \sum_{m=1}^M \sum_{n=1}^{N_l}
|G_{l,nm}| |h_{kl,n}|$ uniform over all phase shifts $\boldsymbol{\theta}$ and binary RIS vectors
$\boldsymbol{x}$. -/
noncomputable def muChannelNormBound (net : RISNetwork K L M N) (k : Fin K) : ℝ :=
  ‖net.g k‖ + ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin (N l), ‖net.G l n m‖ * ‖net.h k l n‖

theorem muChannelNormBound_def (net : RISNetwork K L M N) :
    muChannelNormBound net = fun k ↦
      ‖net.g k‖ + ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin (N l), ‖net.G l n m‖ * ‖net.h k l n‖ := by rfl

@[simp, grind =] theorem muChannelNormBound_apply (net : RISNetwork K L M N) (k : Fin K) :
    muChannelNormBound net k =
      ‖net.g k‖ + ∑ l : Fin L, ∑ m : Fin M, ∑ n : Fin (N l), ‖net.G l n m‖ * ‖net.h k l n‖ := by rfl

private theorem norm_effectiveChannel_le_muChannelNormBound (net : RISNetwork K L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) {x : Fin L → ℝ} (hx : BinaryOnOff x) (k : Fin K) :
    ‖effectiveChannel net θ x k‖ ≤ muChannelNormBound net k := by
  rw [effectiveChannel_def, muChannelNormBound_apply]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hx_le : ‖(x l : ℂ) • cascadedRISChannel net θ k l‖ ≤ ‖cascadedRISChannel net θ k l‖ := by
    rcases (binaryOnOff_iff x).mp hx l with h0 | h1
    · simp [h0]
    · simp [h1]
  refine hx_le.trans ?_
  have hdecomp : cascadedRISChannel net θ k l =
      ∑ m : Fin M, EuclideanSpace.single m (cascadedRISChannel net θ k l m) := by
    ext i; simp
  refine (hdecomp ▸ norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [PiLp.norm_single, cascadedRISChannel_apply, conjTranspose_risPhaseMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hexp : ‖Complex.exp (-Complex.I * (θ l n : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ l n : ℂ) = Complex.I * ((-θ l n : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal (-θ l n)
  rw [norm_mul, norm_mul, norm_star, hexp, one_mul]

/-- Concrete finite upper bound on multi-user energy efficiency over the entire feasible set of
the multi-user MINLP. -/
noncomputable def multiUserEEUpperBound (net : RISNetwork K L M N) : ℝ :=
  (net.B * ∑ k, Real.logb 2 (1 + muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2)) /
    (net.P_B + ∑ k, net.P_user k)

theorem multiUserEEUpperBound_def :
    (multiUserEEUpperBound : RISNetwork K L M N → ℝ) = fun net ↦
      (net.B * ∑ k, Real.logb 2 (1 + muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2)) /
        (net.P_B + ∑ k, net.P_user k) := by rfl

@[simp, grind =] theorem multiUserEEUpperBound_apply (net : RISNetwork K L M N) :
    multiUserEEUpperBound net =
      (net.B * ∑ k, Real.logb 2 (1 + muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2)) /
        (net.P_B + ∑ k, net.P_user k) := by rfl

/-- Every feasible solution $(\boldsymbol{\theta}, \boldsymbol{w}, \boldsymbol{x})$ of the
multi-user MINLP has energy efficiency bounded above by `multiUserEEUpperBound net`. -/
theorem energyEfficiency_le_multiUserEEUpperBound {net : RISNetwork K L M N}
    {θ : ∀ l : Fin L, Fin (N l) → ℝ} {w : Fin K → EuclideanSpace ℂ (Fin M)} {x : Fin L → ℝ}
    (hB : 0 ≤ net.B) (hσ : 0 < net.σ) (hμ : 0 ≤ net.μ)
    (hcircuit : 0 < net.P_B + ∑ k, net.P_user k) (hPR : 0 ≤ net.P_R)
    (hfeas : FeasibleMultiUser net θ w x) :
    energyEfficiency net θ w x ≤ multiUserEEUpperBound net := by
  rcases (feasibleMultiUser_iff net θ w x).mp hfeas with ⟨_, hpow, _, hx⟩
  have hPmax : ∀ k, ‖w k‖ ^ 2 ≤ net.P_max := fun k ↦ by
    have hk : ‖w k‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ k)
    rw [totalTransmitPower_apply] at hpow; exact hk.trans hpow
  have hsinr_le : ∀ k,
      userSINR net θ x w k ≤ muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2 := fun k ↦ by
    rw [userSINR_apply]
    have hnum : ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 ≤
        muChannelNormBound net k ^ 2 * net.P_max := by
      have hcs1 : ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ≤
          ‖effectiveChannel net θ x k‖ * ‖w k‖ :=
        norm_inner_le_norm (effectiveChannel net θ x k) (w k)
      have hcs := pow_le_pow_left₀ (norm_nonneg _) hcs1 2
      rw [mul_pow] at hcs
      have hg_sq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_effectiveChannel_le_muChannelNormBound net θ hx k) 2
      exact hcs.trans (mul_le_mul hg_sq (hPmax k) (sq_nonneg _) (sq_nonneg _))
    have hden : net.σ ^ 2 ≤ interferencePlusNoise net θ x w k := by
      rw [interferencePlusNoise_apply]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hσ) hden).trans
      (div_le_div_of_nonneg_right hnum (sq_nonneg _))
  have hsum_le : sumRate net θ x w ≤
      net.B * ∑ k, Real.logb 2 (1 + muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2) := by
    rw [sumRate_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hB
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith [userSINR_nonneg net θ x w k]) (by linarith [hsinr_le k])
  have hP_ge : net.P_B + ∑ k, net.P_user k ≤ totalPower net w x := by
    rw [totalPower_apply]
    have htx : 0 ≤ net.μ * totalTransmitPower w := mul_nonneg hμ
      (by rw [totalTransmitPower_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hris : 0 ≤ risPowerConsumption net x := by
      rw [risPowerConsumption_apply]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (hx.nonneg l) (Nat.cast_nonneg _)) hPR
    linarith
  have hnum_ub_nonneg : 0 ≤
      net.B * ∑ k, Real.logb 2 (1 + muChannelNormBound net k ^ 2 * net.P_max / net.σ ^ 2) :=
    (Finset.sum_nonneg fun k _ ↦ userRate_nonneg net θ x w k hB).trans
      (by rw [← sumRate_eq_sum_userRate]; exact hsum_le)
  rw [energyEfficiency_apply, multiUserEEUpperBound_apply]
  exact (div_le_div_of_nonneg_right hsum_le (hcircuit.trans_le hP_ge).le).trans
    (div_le_div_of_nonneg_left hnum_ub_nonneg hcircuit hP_ge)

/-- Feasibility preservation, objective monotonicity, and convergence of the multi-user
alternating optimization sequence over $(\boldsymbol{\theta}^{(n)}, \boldsymbol{w}^{(n)},
\boldsymbol{x}^{(n)})$. -/
theorem tendsto_energyEfficiency_alternating {net : RISNetwork K L M N}
    (hB : 0 ≤ net.B) (hσ : 0 < net.σ) (hμ : 0 ≤ net.μ)
    (hcircuit : 0 < net.P_B + ∑ k, net.P_user k) (hPR : 0 ≤ net.P_R)
    {θSeq : ℕ → ∀ l : Fin L, Fin (N l) → ℝ}
    {wSeq : ℕ → Fin K → EuclideanSpace ℂ (Fin M)}
    {xSeq : ℕ → Fin L → ℝ}
    (hfeas0 : FeasibleMultiUser net (θSeq 0) (wSeq 0) (xSeq 0))
    (hθ_step : ∀ n, FeasibleMultiUser net (θSeq (n + 1)) (wSeq n) (xSeq n) ∧
      energyEfficiency net (θSeq n) (wSeq n) (xSeq n) ≤
        energyEfficiency net (θSeq (n + 1)) (wSeq n) (xSeq n))
    (hw_step : ∀ n, FeasibleMultiUser net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n) ∧
      energyEfficiency net (θSeq (n + 1)) (wSeq n) (xSeq n) ≤
        energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n))
    (hx_step : ∀ n, FeasibleMultiUser net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq (n + 1)) ∧
      energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n) ≤
        energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq (n + 1))) :
    (∀ n, FeasibleMultiUser net (θSeq n) (wSeq n) (xSeq n)) ∧
      Monotone (fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n)) ∧
      ∃ eeStar ≤ multiUserEEUpperBound net,
        Filter.Tendsto (fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n))
          Filter.atTop (nhds eeStar) := by
  have hfeas : ∀ n, FeasibleMultiUser net (θSeq n) (wSeq n) (xSeq n) := fun n ↦ by
    cases n with
    | zero => exact hfeas0
    | succ n => exact (hx_step n).1
  have hmono : Monotone (fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n)) :=
    monotone_nat_of_le_succ fun n ↦ (hθ_step n).2.trans ((hw_step n).2.trans (hx_step n).2)
  have hbdd : BddAbove (Set.range fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n)) := by
    refine ⟨multiUserEEUpperBound net, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact energyEfficiency_le_multiUserEEUpperBound hB hσ hμ hcircuit hPR (hfeas n)
  refine ⟨hfeas, hmono, ⨆ n, energyEfficiency net (θSeq n) (wSeq n) (xSeq n), ?_,
    tendsto_atTop_ciSup hmono hbdd⟩
  exact ciSup_le fun n ↦ energyEfficiency_le_multiUserEEUpperBound hB hσ hμ hcircuit hPR (hfeas n)

private theorem userSINR_pos_of_feasibleMultiUser {net : RISNetwork K L M N} {θ w x}
    (hR : ∀ k, 0 < net.R_req k) (hfeas : FeasibleMultiUser net θ w x) (k : Fin K) :
    0 < userSINR net θ x w k := by
  rcases (feasibleMultiUser_iff net θ w x).mp hfeas with ⟨hr, _, _, _⟩
  by_contra hle
  have h0 : userSINR net θ x w k = 0 := le_antisymm (not_lt.mp hle) (userSINR_nonneg net θ x w k)
  have hrk := hr k; rw [userRate_apply, h0] at hrk
  simp only [add_zero, Real.logb_one, mul_zero] at hrk; linarith [hR k]

/-- Concrete multi-user alternating optimization convergence: starting from a feasible triple
$(\boldsymbol{\theta}^{(0)}, \boldsymbol{w}^{(0)}, \boldsymbol{x}^{(0)})$, sequential updates via
slack phase optimization (`FeasibleMultiUserPhaseSlack`), fractional beamforming SCA
(`FeasibleBeamformingSCA`), and greedy RIS on-off selection (`algo5GreedyOnOffUpdate`) preserve
`FeasibleMultiUser` at every iteration, monotonically improve `energyEfficiency`, and converge to a
finite limit bounded above by `multiUserEEUpperBound net`. -/
theorem tendsto_energyEfficiency_algo5_concrete {net : RISNetwork K L M N}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hμ : 0 ≤ net.μ)
    (hcircuit : 0 < net.P_B + ∑ k, net.P_user k) (hPR : 0 ≤ net.P_R) (hR : ∀ k, 0 < net.R_req k)
    {θSeq : ℕ → MUPhaseAngles L N} {wSeq : ℕ → MUBeamformer K M} {xSeq : ℕ → Fin L → ℝ}
    {ηSeq ζSeq γSeq : ℕ → Fin K → ℝ}
    (hfeas0 : FeasibleMultiUser net (θSeq 0) (wSeq 0) (xSeq 0))
    (hθ_step : ∀ n,
      FeasibleMultiUserPhaseSlack net (wSeq n) (xSeq n) (θSeq (n + 1)) (ηSeq (n + 1)) ∧
      multiUserPhaseSlackObj (userSINR net (θSeq n) (xSeq n) (wSeq n)) ≤
        multiUserPhaseSlackObj (ηSeq (n + 1)))
    (hw_step : ∀ n, FeasibleBeamformingSCA net (θSeq (n + 1)) (xSeq n)
        (interferencePlusNoise net (θSeq (n + 1)) (xSeq n) (wSeq n))
        (userSINR net (θSeq (n + 1)) (xSeq n) (wSeq n))
        (wSeq (n + 1)) (ζSeq (n + 1)) (γSeq (n + 1)) ∧
      beamformingSlackEE net (xSeq n) (rotateBeamformer net (θSeq (n + 1)) (xSeq n) (wSeq n))
          (userSINR net (θSeq (n + 1)) (xSeq n) (wSeq n)) ≤
        beamformingSlackEE net (xSeq n) (wSeq (n + 1)) (ζSeq (n + 1)))
    (hx_step : ∀ n,
      xSeq (n + 1) = algo5GreedyOnOffUpdate net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n)) :
    (∀ n, FeasibleMultiUser net (θSeq n) (wSeq n) (xSeq n)) ∧
      Monotone (fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n)) ∧
      ∃ eeStar ≤ multiUserEEUpperBound net,
        Filter.Tendsto (fun n ↦ energyEfficiency net (θSeq n) (wSeq n) (xSeq n))
          Filter.atTop (nhds eeStar) := by
  have hstep_of (n : ℕ) (hfn : FeasibleMultiUser net (θSeq n) (wSeq n) (xSeq n)) :
      (FeasibleMultiUser net (θSeq (n + 1)) (wSeq n) (xSeq n) ∧
        energyEfficiency net (θSeq n) (wSeq n) (xSeq n) ≤
          energyEfficiency net (θSeq (n + 1)) (wSeq n) (xSeq n)) ∧
      (FeasibleMultiUser net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n) ∧
        energyEfficiency net (θSeq (n + 1)) (wSeq n) (xSeq n) ≤
          energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n)) ∧
      (FeasibleMultiUser net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq (n + 1)) ∧
        energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq n) ≤
          energyEfficiency net (θSeq (n + 1)) (wSeq (n + 1)) (xSeq (n + 1))) := by
    rcases (feasibleMultiUser_iff _ _ _ _).mp hfn with ⟨_, hwn, _, hxn⟩
    have hfθ := feasibleMultiUser_of_phaseSlack hB hwn hxn (hθ_step n).1
    have hmθ := energyEfficiency_mono_of_phaseSlack_step hB
      (totalPower_pos net (wSeq n) (xSeq n) hμ hcircuit hPR hxn.nonneg) (hθ_step n).1 (hθ_step n).2
    rcases (feasibleMultiUser_iff _ _ _ _).mp hfθ with ⟨_, _, hθNext, _⟩
    have hsinr_pos := userSINR_pos_of_feasibleMultiUser hR hfθ
    have hR0 : ∀ k, 0 ≤ net.R_req k := fun k ↦ (hR k).le
    have hfw := feasibleBeamformingSCA_imp_multiUser hσ hB hR0
      (fun k ↦ interferencePlusNoise_pos _ _ _ _ k hσ.ne') hsinr_pos hθNext hxn (hw_step n).1
    have hmw := energyEfficiency_mono_of_beamformingSCA_step hσ hB hR0
      (totalPower_pos net (wSeq (n + 1)) (xSeq n) hμ hcircuit hPR hxn.nonneg) hsinr_pos
      (hw_step n).1 (hw_step n).2
    rcases algo5GreedyOnOffUpdate_spec hB.le hμ hcircuit hPR hfw with ⟨hfx, hmx, _⟩
    exact ⟨⟨hfθ, hmθ⟩, ⟨hfw, hmw⟩, ⟨hx_step n ▸ hfx, hx_step n ▸ hmx⟩⟩
  have hfeas : ∀ n, FeasibleMultiUser net (θSeq n) (wSeq n) (xSeq n) := fun n ↦ by
    induction n with
    | zero => exact hfeas0
    | succ n ih => exact (hstep_of n ih).2.2.1
  exact tendsto_energyEfficiency_alternating hB.le hσ hμ hcircuit hPR hfeas0
    (fun n ↦ (hstep_of n (hfeas n)).1) (fun n ↦ (hstep_of n (hfeas n)).2.1)
    (fun n ↦ (hstep_of n (hfeas n)).2.2)

/-! ### Concrete Multi-User Greedy Deactivation Non-Vacuity Witness -/

private noncomputable def greedyWitnessNet : RISNetwork 2 2 2 (fun _ ↦ 2) :=
  { g := fun k ↦ EuclideanSpace.single k 1, G := fun l ↦ if l = 0 then 1 else 0
    h := fun k l ↦ if l = 0 then EuclideanSpace.single k 1 else 0
    B := 1, σ := 1, ν := 1, P_B := 1, P_user := fun _ ↦ 1, P_R := 2, R_req := fun _ ↦ 2
    P_max := 10 }
private noncomputable def greedyWitnessBeam : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun k ↦ EuclideanSpace.single k 1
private theorem greedyWitness_phase_zero :
    risPhaseMatrix (fun (_ : Fin 2) (_ : Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 1 := by
  ext l i j; simp [risPhaseMatrix_apply, Matrix.one_apply]

private theorem greedyWitness_effectiveChannel (A : Finset (Fin 2)) (k : Fin 2) :
    effectiveChannel greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) k =
      ((1 + if (0 : Fin 2) ∈ A then (1 : ℂ) else 0) : ℂ) • EuclideanSpace.single k 1 := by
  ext m
  fin_cases k <;> fin_cases m <;>
    simp [effectiveChannel_apply, cascadedRISChannel_apply, greedyWitnessNet,
      greedyWitness_phase_zero, activeIndicator_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    split_ifs <;> norm_num

private theorem greedyWitness_sinr_active0 {A : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ A)
    (k : Fin 2) :
    userSINR greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) greedyWitnessBeam k = 4 := by
  have heff : effectiveChannel greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) k =
      (2 : ℂ) • EuclideanSpace.single k 1 := by
    rw [greedyWitness_effectiveChannel, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; norm_num
  have hself : @inner ℂ _ _
      (effectiveChannel greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) k)
      (greedyWitnessBeam k) = 2 := by
    rw [heff]; simp [greedyWitnessBeam, inner_smul_left, map_ofNat]
  have hint : interferencePlusNoise greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A)
      greedyWitnessBeam k = 1 := by
    rw [interferencePlusNoise_apply, heff]
    fin_cases k <;> simp [greedyWitnessBeam, Fin.sum_univ_two, greedyWitnessNet, inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [userSINR_apply, hself, hint]; norm_num

private theorem greedyWitness_sinr_inactive0 {A : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ A)
    (k : Fin 2) :
    userSINR greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) greedyWitnessBeam k = 1 := by
  have heff : effectiveChannel greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) k =
      (1 : ℂ) • EuclideanSpace.single k 1 := by
    rw [greedyWitness_effectiveChannel, ite_eq_right_iff.mpr fun h ↦ absurd h h0]; norm_num
  have hself : @inner ℂ _ _
      (effectiveChannel greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A) k)
      (greedyWitnessBeam k) = 1 := by
    rw [heff]; simp [greedyWitnessBeam]
  have hint : interferencePlusNoise greedyWitnessNet (fun _ _ ↦ 0) (activeIndicator A)
      greedyWitnessBeam k = 1 := by
    rw [interferencePlusNoise_apply, heff]
    fin_cases k <;> simp [greedyWitnessBeam, Fin.sum_univ_two, greedyWitnessNet,
      EuclideanSpace.inner_single_left]
  rw [userSINR_apply, hself, hint]; norm_num

private theorem greedyWitness_feasible_iff (A : Finset (Fin 2)) :
    FeasibleMultiUser greedyWitnessNet (fun _ _ ↦ 0) greedyWitnessBeam (activeIndicator A) ↔
      (0 : Fin 2) ∈ A := by
  constructor
  · intro hfeas
    by_contra h0
    rcases (feasibleMultiUser_iff _ _ _ _).mp hfeas with ⟨hrate, _, _, _⟩
    have hr := hrate 0
    rw [userRate_apply, greedyWitness_sinr_inactive0 h0] at hr
    simp only [greedyWitnessNet, one_mul] at hr
    have hlog : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    linarith
  · intro h0
    refine (feasibleMultiUser_iff _ _ _ _).mpr ⟨fun k ↦ ?_, ?_, ?_, binaryOnOff_activeIndicator A⟩
    · rw [userRate_apply, greedyWitness_sinr_active0 h0]
      simp only [greedyWitnessNet, one_mul]
      have h4 : (2 : ℝ) = Real.logb 2 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      calc (2 : ℝ) = Real.logb 2 4 := h4
        _ ≤ Real.logb 2 (1 + 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    · simp [totalTransmitPower_apply, greedyWitnessBeam, PiLp.norm_single, greedyWitnessNet]
      norm_num
    · rw [phaseInRange_iff]
      intro _ _; exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩

/-- Genuine multi-user ($K = 2, L = 2, M = 2, N_1 = N_2 = 2$) witness in which greedy RIS
deactivation strictly improves energy efficiency by turning off a power-hungry zero-gain RIS
while retaining a productive RIS needed for user rate feasibility. -/
theorem exists_multiUser_greedyOnOff_strict_improvement :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 2))
      (θ : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      FeasibleMultiUser net θ w (activeIndicator Finset.univ) ∧
      FeasibleMultiUser net θ w (greedyOnOffVec net θ w) ∧
      greedyOnOffActiveSet net θ w = {0} ∧
      energyEfficiency net θ w (activeIndicator Finset.univ) <
        energyEfficiency net θ w (greedyOnOffVec net θ w) := by
  let θ0 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hlog5_pos : 0 < Real.logb 2 5 := Real.logb_pos (by norm_num) (by norm_num)
  have hee_univ : energyEfficiency greedyWitnessNet θ0 greedyWitnessBeam
      (activeIndicator Finset.univ) = 2 * Real.logb 2 5 / 13 := by
    rw [energyEfficiency_apply, sumRate_apply, Fin.sum_univ_two,
      greedyWitness_sinr_active0 (Finset.mem_univ 0),
      greedyWitness_sinr_active0 (Finset.mem_univ 0),
      totalPower_apply, totalTransmitPower_apply, risPowerConsumption_apply]
    simp only [Fin.sum_univ_two, greedyWitnessBeam, PiLp.norm_single, activeIndicator_apply,
      Finset.mem_univ, ↓reduceIte, greedyWitnessNet, RISNetwork.μ_apply]
    norm_num; ring
  have hee_zero : energyEfficiency greedyWitnessNet θ0 greedyWitnessBeam
      (activeIndicator ({0} : Finset (Fin 2))) = 2 * Real.logb 2 5 / 9 := by
    rw [energyEfficiency_apply, sumRate_apply, Fin.sum_univ_two,
      greedyWitness_sinr_active0 (Finset.mem_singleton_self 0),
      greedyWitness_sinr_active0 (Finset.mem_singleton_self 0),
      totalPower_apply, totalTransmitPower_apply, risPowerConsumption_apply]
    have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    simp only [Fin.sum_univ_two, greedyWitnessBeam, PiLp.norm_single, activeIndicator_apply,
      Finset.mem_singleton_self, h10, ↓reduceIte, greedyWitnessNet, RISNetwork.μ_apply]
    norm_num; ring
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hcand_univ : candidateEE greedyWitnessNet θ0 greedyWitnessBeam Finset.univ =
      2 * Real.logb 2 5 / 13 := by
    rw [candidateEE_of_feasible ((greedyWitness_feasible_iff Finset.univ).mpr (Finset.mem_univ 0)),
      hee_univ]
  have hcand_zero : candidateEE greedyWitnessNet θ0 greedyWitnessBeam {0} =
      2 * Real.logb 2 5 / 9 := by
    rw [candidateEE_of_feasible
      ((greedyWitness_feasible_iff {0}).mpr (Finset.mem_singleton_self 0)), hee_zero]
  have hcand_one : candidateEE greedyWitnessNet θ0 greedyWitnessBeam {1} = 0 := by
    refine candidateEE_of_not_feasible ?_
    rw [greedyWitness_feasible_iff]; decide
  have hcand_empty : candidateEE greedyWitnessNet θ0 greedyWitnessBeam ∅ = 0 := by
    refine candidateEE_of_not_feasible ?_
    rw [greedyWitness_feasible_iff]; decide
  have hstep1 : greedyOnOffStep greedyWitnessNet θ0 greedyWitnessBeam Finset.univ = some 1 := by
    cases h : greedyOnOffStep greedyWitnessNet θ0 greedyWitnessBeam Finset.univ with
    | none =>
      have hst := greedyOnOffStep_eq_none_imp_stationary h 1 (Finset.mem_univ 1)
      rw [herase1, hcand_zero, hcand_univ] at hst; linarith
    | some k =>
      have hlt := (greedyOnOffStep_eq_some_iff_spec h).2.1
      fin_cases k
      · rw [Fin.zero_eta, herase0, hcand_univ, hcand_one] at hlt; linarith
      · rfl
  have hstep2 : greedyOnOffStep greedyWitnessNet θ0 greedyWitnessBeam {0} = none := by
    have herase00 : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
    cases h : greedyOnOffStep greedyWitnessNet θ0 greedyWitnessBeam {0} with
    | none => rfl
    | some k =>
      rcases greedyOnOffStep_eq_some_iff_spec h with ⟨hk, hlt, _⟩
      rw [Finset.mem_singleton] at hk; subst hk
      rw [herase00, hcand_zero, hcand_empty] at hlt; linarith
  have hact : greedyOnOffActiveSet greedyWitnessNet θ0 greedyWitnessBeam = {0} := by
    rw [greedyOnOffActiveSet_apply, greedyOnOffRun_succ, hstep1]; dsimp only
    rw [herase1, greedyOnOffRun_succ, hstep2]
  have hvec : greedyOnOffVec greedyWitnessNet θ0 greedyWitnessBeam = activeIndicator {0} := by
    ext l; rw [greedyOnOffVec_apply, hact]
  refine ⟨greedyWitnessNet, θ0, greedyWitnessBeam,
    (greedyWitness_feasible_iff Finset.univ).mpr (Finset.mem_univ 0),
    hvec ▸ (greedyWitness_feasible_iff {0}).mpr (Finset.mem_singleton_self 0), hact, ?_⟩
  rw [hvec, hee_univ, hee_zero]; linarith

end GreedyAndAlternating
end Papers.arxiv_2005_00269
end
