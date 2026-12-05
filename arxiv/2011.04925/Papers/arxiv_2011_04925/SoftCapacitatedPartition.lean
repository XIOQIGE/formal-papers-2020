module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04925.FormulationProps
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Ball-Growth Partition for Soft-Capacitated Robust Facility Location

This module formalizes Procedure 1 and Lemma 1 from Section 3.2 of El Housni, Goyal, and Shmoys
(`arXiv:2011.04925v1`), partitioning all clients into three disjoint classes $C_1 \sqcup C_2
\sqcup C_3$ via concentric metric balls of radii $(2\ell - 1)r$, $2\ell r$, and $(2\ell + 1)r$.

## Main declarations

- `clientBallIn`, `facBallIn`, `ballSupply`: metric balls of radius $m r$ centered at a client
  restricted to active clients or facilities, and total fractional supply inside a ball.
- `IsValidSoftPartition`: structural invariants satisfied by the certified three-way partition
  `SoftClientPartition` produced by Procedure 1.
- `procedure1_partition`: termination and structural invariants of Procedure 1 (Lemma 1) with
  the uniform stopping-level bound $1 \le \ell \le \log_\alpha k + 2$.
- `procedure1_level_not_lt_logb_of_k_eq_one`, `procedure1_level_not_le_logb_of_k_eq_one`:
  sharpness witnesses at $k = 1$ refuting $\ell < \log_\alpha k$ and $\ell \le \log_\alpha k$.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 3.2 (lines 553–646): Procedure 1 and Lemma 1.

## Formalization notes

- Section 3.2 (Lemma 1, `samplepaper.tex` lines 559, 635, and 644): states $\ell < \log_\alpha k$
  and $\ell \le \log_\alpha k$, which do not hold for small $k$ (for example at $k = 1$, where
  $\log_\alpha 1 = 0$ while the initial stopping level is $\ell \ge 1$; witnessed by
  `procedure1_level_not_lt_logb_of_k_eq_one` and `procedure1_level_not_le_logb_of_k_eq_one`).
  Formalized with the uniform bound $1 \le \ell \le \log_\alpha k + 2$ (`procedure1_partition`);
  see `README.md`.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section BallsAndSteps

variable {F C X : Type*} [PseudoMetricSpace X]

/-- Active clients in `remC` within distance `m * r` of client `j`. -/
noncomputable def clientBallIn (remC : Finset C) (locC : C → X) (r : ℝ) (j : C) (m : ℕ) :
    Finset C := by
  classical exact remC.filter (fun j' => distCC locC j j' ≤ (m : ℝ) * r)

/-- Active facilities in `remF` within distance `m * r` of client `j`. -/
noncomputable def facBallIn (remF : Finset F) (locF : F → X) (locC : C → X) (r : ℝ) (j : C)
    (m : ℕ) : Finset F := by
  classical exact remF.filter (fun i => distFC locF locC i j ≤ (m : ℝ) * r)

/-- Total supply $\sum_{i \in F} \mathbf{1}(i \in B_j^m) x_i$ in `remF` within distance `m * r`
of client `j`. -/
noncomputable def ballSupply (x : F → ℝ) (remF : Finset F) (locF : F → X) (locC : C → X) (r : ℝ)
    (j : C) (m : ℕ) : ℝ :=
  ∑ i ∈ facBallIn remF locF locC r j m, x i

lemma clientBallIn_def (remC : Finset C) (locC : C → X) (r : ℝ) (j : C) (m : ℕ) :
    clientBallIn remC locC r j m =
      @Finset.filter C (fun j' => distCC locC j j' ≤ (m : ℝ) * r) (Classical.decPred _) remC := by
  unfold clientBallIn; rfl

lemma facBallIn_def (remF : Finset F) (locF : F → X) (locC : C → X) (r : ℝ) (j : C) (m : ℕ) :
    facBallIn remF locF locC r j m =
      @Finset.filter F (fun i => distFC locF locC i j ≤ (m : ℝ) * r)
        (Classical.decPred _) remF := by
  unfold facBallIn; rfl

lemma ballSupply_def (x : F → ℝ) (remF : Finset F) (locF : F → X) (locC : C → X) (r : ℝ) (j : C)
    (m : ℕ) :
    ballSupply x remF locF locC r j m = ∑ i ∈ facBallIn remF locF locC r j m, x i := by
  unfold ballSupply; rfl

private lemma mem_clientBallIn {remC : Finset C} {locC : C → X} {r : ℝ} {j j' : C} {m : ℕ} :
    j' ∈ clientBallIn remC locC r j m ↔ j' ∈ remC ∧ distCC locC j j' ≤ (m : ℝ) * r := by
  classical unfold clientBallIn; simp

private lemma clientBallIn_subset {remC : Finset C} {locC : C → X} {r : ℝ} {j : C} {m : ℕ} :
    clientBallIn remC locC r j m ⊆ remC := fun _ hj' => (mem_clientBallIn.1 hj').1

private lemma self_mem_clientBallIn {remC : Finset C} {locC : C → X} {r : ℝ} (hr : 0 ≤ r)
    {j : C} (hj : j ∈ remC) {m : ℕ} (hm : 1 ≤ m) :
    j ∈ clientBallIn remC locC r j m := by
  refine mem_clientBallIn.2 ⟨hj, ?_⟩
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h0 : distCC locC j j = 0 := by simp [distCC_def]
  rw [h0]; nlinarith

private lemma mem_facBallIn {remF : Finset F} {locF : F → X} {locC : C → X} {r : ℝ} {j : C}
    {m : ℕ} {i : F} :
    i ∈ facBallIn remF locF locC r j m ↔ i ∈ remF ∧ distFC locF locC i j ≤ (m : ℝ) * r := by
  classical unfold facBallIn; simp

private lemma facBallIn_subset {remF : Finset F} {locF : F → X} {locC : C → X} {r : ℝ} {j : C}
    {m : ℕ} :
    facBallIn remF locF locC r j m ⊆ remF := fun _ hi => (mem_facBallIn.1 hi).1

private def stepCondition (x : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) (α r : ℝ)
    (remC : Finset C) (remF : Finset F) (j : C) (ℓ : ℕ) : Prop :=
  k ≤ (clientBallIn remC locC r j (2 * ℓ - 1)).card ∨
  ballSupply x remF locF locC r j (2 * ℓ) <
    (1 / 2 : ℝ) * ((clientBallIn remC locC r j (2 * ℓ - 1)).card : ℝ) ∨
  (1 / (2 * α)) * ((clientBallIn remC locC r j (2 * ℓ + 1)).card : ℝ) ≤
    ballSupply x remF locF locC r j (2 * ℓ)

private lemma card_clientBallIn_ge_pow {x : F → ℝ} {locF : F → X} {locC : C → X} {k : ℕ}
    {α r : ℝ} (hα : 1 < α) (hr : 0 ≤ r) {remC : Finset C} {remF : Finset F} {j : C}
    (hj : j ∈ remC) {d : ℕ}
    (hfail : ∀ m, 1 ≤ m → m ≤ d → ¬ stepCondition x locF locC k α r remC remF j m) :
    α ^ d ≤ ((clientBallIn remC locC r j (2 * d + 1)).card : ℝ) := by
  induction d with
  | zero =>
    simp only [pow_zero, mul_zero, zero_add]
    exact_mod_cast Finset.card_pos.2 ⟨j, self_mem_clientBallIn hr hj le_rfl⟩
  | succ m ih =>
    have ih' := ih fun s hs1 hsm => hfail s hs1 (Nat.le_succ_of_le hsm)
    have hstep := hfail (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) le_rfl
    unfold stepCondition at hstep; push Not at hstep
    obtain ⟨_, h2, h3⟩ := hstep
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h2
    have h2' : α * ((clientBallIn remC locC r j (2 * m + 1)).card : ℝ) ≤
        2 * α * ballSupply x remF locF locC r j (2 * (m + 1)) := by nlinarith
    have h3' : 2 * α * ballSupply x remF locF locC r j (2 * (m + 1)) <
        ((clientBallIn remC locC r j (2 * (m + 1) + 1)).card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h3 (by positivity : (0 : ℝ) < 2 * α)
      convert hmul using 1; field_simp
    calc α ^ (m + 1) = α * α ^ m := by ring
      _ ≤ α * ((clientBallIn remC locC r j (2 * m + 1)).card : ℝ) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ ≤ ((clientBallIn remC locC r j (2 * (m + 1) + 1)).card : ℝ) :=
          le_of_lt (lt_of_le_of_lt h2' h3')

private lemma exists_stopping_level {x : F → ℝ} {locF : F → X} {locC : C → X} {k : ℕ}
    (hk : 1 ≤ k) {α r : ℝ} (hα : 1 < α) (hr : 0 ≤ r) {remC : Finset C} {remF : Finset F}
    {j : C} (hj : j ∈ remC) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
      stepCondition x locF locC k α r remC remF j ℓ := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hex : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ stepCondition x locF locC k α r remC remF j ℓ := by
    let D := Nat.floor (Real.logb α (k : ℝ)) + 1
    by_cases hprev : ∃ m, 1 ≤ m ∧ m ≤ D ∧ stepCondition x locF locC k α r remC remF j m
    · obtain ⟨m, hm1, _, hcond⟩ := hprev; exact ⟨m, hm1, hcond⟩
    · push Not at hprev
      refine ⟨D + 1, by omega, Or.inl ?_⟩
      have hpow := card_clientBallIn_ge_pow hα hr hj hprev
      have hD_gt : Real.logb α (k : ℝ) < (D : ℝ) := by
        dsimp [D]; push_cast; exact Nat.lt_floor_add_one _
      have hk_le_pow : (k : ℝ) ≤ α ^ D :=
        calc (k : ℝ) = α ^ Real.logb α (k : ℝ) :=
              (Real.rpow_logb (lt_trans zero_lt_one hα) (ne_of_gt hα) hkpos).symm
          _ ≤ α ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hα) (le_of_lt hD_gt)
          _ = α ^ D := Real.rpow_natCast α D
      rw [show 2 * (D + 1) - 1 = 2 * D + 1 by omega]
      exact_mod_cast le_trans hk_le_pow hpow
  let ℓ := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨ℓ, hspec.1, ?_, hspec.2⟩
  rcases Nat.eq_or_lt_of_le hspec.1 with h1 | hgt1
  · rw [show ℓ = 1 from h1.symm]
    have hnonneg : 0 ≤ Real.logb α (k : ℝ) := Real.logb_nonneg hα (by exact_mod_cast hk)
    push_cast; linarith
  · have hm_fail : ¬ stepCondition x locF locC k α r remC remF j (ℓ - 1) := fun hc =>
      Nat.find_min hex (by omega : ℓ - 1 < ℓ) ⟨by omega, hc⟩
    have hm1_card : (clientBallIn remC locC r j (2 * (ℓ - 1) - 1)).card < k := by
      by_contra hge; exact hm_fail (Or.inl (not_lt.1 hge))
    have hpow := card_clientBallIn_ge_pow (d := ℓ - 2) hα hr hj fun s hs1 hs2 hc =>
      Nat.find_min hex (by omega : s < ℓ) ⟨hs1, hc⟩
    rw [show 2 * (ℓ - 2) + 1 = 2 * (ℓ - 1) - 1 by omega] at hpow
    have hpow_lt : α ^ ((ℓ - 2 : ℕ) : ℝ) < (k : ℝ) := by
      rw [Real.rpow_natCast]; exact lt_of_le_of_lt hpow (by exact_mod_cast hm1_card)
    have hlog_lt := (Real.lt_logb_iff_rpow_lt hα hkpos).2 hpow_lt
    have hcast : (ℓ : ℝ) = ((ℓ - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : ℓ = (ℓ - 2) + 2)
    linarith

end BallsAndSteps

section ProcedurePartition

private def isPartitionGroups {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) (α r : ℝ)
    (part : SoftClientPartition F C) : Prop :=
  Disjoint part.c1 part.c2 ∧ Disjoint part.c1 part.c3 ∧ Disjoint part.c2 part.c3 ∧
  (∀ j ∈ part.c1, ∃ g ∈ part.groups1,
    j ∈ g.clients ∧ 1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
    k ≤ g.clients.card ∧
    g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level - 1)) ∧
  (part.c2 = (part.groups2.map (·.clients)).foldr (· ∪ ·) ∅) ∧
  part.groups2.Pairwise (fun g₁ g₂ => Disjoint g₁.clients g₂.clients) ∧
  (∀ g ∈ part.groups2,
    1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
    g.clients.Nonempty ∧ g.clients.card < k ∧
    g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level - 1) ∧
    ballSupply x g.remFacs locF locC r g.center (2 * g.level) <
      (1 / 2 : ℝ) * (g.clients.card : ℝ) ∧
    ∀ i : F, i ∉ g.remFacs → ∀ p ∈ g.clients, r < distFC locF locC i p) ∧
  (part.c3 = (part.groups3.map (·.clients)).foldr (· ∪ ·) ∅) ∧
  part.groups3.Pairwise (fun g₁ g₂ => Disjoint g₁.clients g₂.clients) ∧
  part.groups3.Pairwise (fun g₁ g₂ => Disjoint g₁.medFacs g₂.medFacs) ∧
  (∀ g ∈ part.groups3,
    1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
    g.clients.Nonempty ∧
    g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level + 1) ∧
    g.medFacs ⊆ facBallIn Finset.univ locF locC r g.center (2 * g.level) ∧
    (1 / (2 * α)) * (g.clients.card : ℝ) ≤ ∑ i ∈ g.medFacs, x i)

/-- Structural invariants satisfied by the iterative ball-growth partition. -/
def IsValidSoftPartition {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) (α r : ℝ)
    (part : SoftClientPartition F C) : Prop :=
  (part.c1 ∪ part.c2 ∪ part.c3 = Finset.univ) ∧ isPartitionGroups x locF locC k α r part

lemma isValidSoftPartition_iff {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) (α r : ℝ)
    (part : SoftClientPartition F C) :
    IsValidSoftPartition x locF locC k α r part ↔
      (part.c1 ∪ part.c2 ∪ part.c3 = Finset.univ) ∧
      Disjoint part.c1 part.c2 ∧ Disjoint part.c1 part.c3 ∧ Disjoint part.c2 part.c3 ∧
      (∀ j ∈ part.c1, ∃ g ∈ part.groups1,
        j ∈ g.clients ∧ 1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
        k ≤ g.clients.card ∧
        g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level - 1)) ∧
      (part.c2 = (part.groups2.map (·.clients)).foldr (· ∪ ·) ∅) ∧
      part.groups2.Pairwise (fun g₁ g₂ => Disjoint g₁.clients g₂.clients) ∧
      (∀ g ∈ part.groups2,
        1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
        g.clients.Nonempty ∧ g.clients.card < k ∧
        g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level - 1) ∧
        ballSupply x g.remFacs locF locC r g.center (2 * g.level) <
          (1 / 2 : ℝ) * (g.clients.card : ℝ) ∧
        ∀ i : F, i ∉ g.remFacs → ∀ p ∈ g.clients, r < distFC locF locC i p) ∧
      (part.c3 = (part.groups3.map (·.clients)).foldr (· ∪ ·) ∅) ∧
      part.groups3.Pairwise (fun g₁ g₂ => Disjoint g₁.clients g₂.clients) ∧
      part.groups3.Pairwise (fun g₁ g₂ => Disjoint g₁.medFacs g₂.medFacs) ∧
      (∀ g ∈ part.groups3,
        1 ≤ g.level ∧ (g.level : ℝ) ≤ Real.logb α (k : ℝ) + 2 ∧
        g.clients.Nonempty ∧
        g.clients ⊆ clientBallIn Finset.univ locC r g.center (2 * g.level + 1) ∧
        g.medFacs ⊆ facBallIn Finset.univ locF locC r g.center (2 * g.level) ∧
        (1 / (2 * α)) * (g.clients.card : ℝ) ≤ ∑ i ∈ g.medFacs, x i) := by
  unfold IsValidSoftPartition isPartitionGroups
  rfl

private lemma mem_foldr_union_of_mem {α : Type*} [DecidableEq α] {l : List (Finset α)}
    {s : Finset α} (hs : s ∈ l) : s ⊆ l.foldr (· ∪ ·) ∅ := by
  intro x hx; induction l with
  | nil => simp at hs
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.1 hs with rfl | ht
    · exact Or.inl hx
    · exact Or.inr (ih ht)

private lemma disjoint_sdiff_union {α : Type*} [DecidableEq α] {remC c G : Finset α}
    (hrc : Disjoint remC c) : Disjoint (remC \ G) (c ∪ G) :=
  Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hp1 hp2
    rcases hp2 with hc | hg
    · exact Finset.disjoint_left.1 hrc hp1.1 hc
    · exact hp1.2 hg

private lemma union_sdiff_eq_union {α : Type*} [DecidableEq α] {a b G : Finset α}
    (hG : G ⊆ a) : (a \ G) ∪ (b ∪ G) = a ∪ b := by
  ext p; simp only [Finset.mem_union, Finset.mem_sdiff]
  have hpG := @hG p; tauto

private lemma card_sdiff_lt_of_mem {α : Type*} [DecidableEq α] {s t : Finset α} {x : α}
    (hx : x ∈ s) (hxt : x ∈ t) : (s \ t).card < s.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub => (Finset.mem_sdiff.1 (hsub hx)).2 hxt⟩

private def loopInv {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) (α r : ℝ)
    (remC : Finset C) (remF : Finset F) (part : SoftClientPartition F C) : Prop :=
  (remC ∪ part.c1 ∪ part.c2 ∪ part.c3 = Finset.univ) ∧
  Disjoint remC part.c1 ∧ Disjoint remC part.c2 ∧ Disjoint remC part.c3 ∧
  (∀ i : F, i ∉ remF → ∀ j ∈ remC, r < distFC locF locC i j) ∧
  (∀ g ∈ part.groups3, Disjoint g.medFacs remF) ∧
  isPartitionGroups x locF locC k α r part

/-- Termination and structural invariants of the iterative ball-partitioning algorithm:
it partitions all clients into $C_1 \sqcup C_2 \sqcup C_3$ with stopping levels
$1 \le \ell \le \log_\alpha k + 2$. -/
theorem procedure1_partition {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X) (locC : C → X) {k : ℕ} (hk : 1 ≤ k) {α r : ℝ}
    (hα : 1 < α) (hr : 0 ≤ r) :
    ∃ part : SoftClientPartition F C, IsValidSoftPartition x locF locC k α r part := by
  classical
  suffices hloop : ∀ (n : ℕ) (remC : Finset C) (remF : Finset F)
      (part : SoftClientPartition F C), remC.card = n →
      loopInv x locF locC k α r remC remF part →
      ∃ out : SoftClientPartition F C, IsValidSoftPartition x locF locC k α r out by
    refine hloop (Finset.univ : Finset C).card Finset.univ Finset.univ ⟨∅, ∅, ∅, [], [], []⟩ rfl
      ⟨by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, rfl, List.Pairwise.nil, by simp,
      rfl, List.Pairwise.nil, List.Pairwise.nil, by simp⟩
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro remC remF part hcard hinv
    obtain ⟨huniv, hrc1, hrc2, hrc3, hfar, hg3_remF,
      hc12, hc13, hc23, hg1, hc2, hg2_pw, hg2, hc3, hg3_pw, hg3_fpw, hg3⟩ := hinv
    rcases remC.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp only [Finset.empty_union] at huniv
      exact ⟨part, huniv, hc12, hc13, hc23, hg1, hc2, hg2_pw, hg2, hc3, hg3_pw, hg3_fpw, hg3⟩
    · obtain ⟨ℓ, hℓ1, hℓ_ub, hcond⟩ := exists_stopping_level (x := x) (locF := locF) hk hα hr hj
      have h_sub_univ : ∀ {m : ℕ},
          clientBallIn remC locC r j m ⊆ clientBallIn Finset.univ locC r j m :=
        fun hp => mem_clientBallIn.2 ⟨Finset.mem_univ _, (mem_clientBallIn.1 hp).2⟩
      by_cases h1 : k ≤ (clientBallIn remC locC r j (2 * ℓ - 1)).card
      · let G := clientBallIn remC locC r j (2 * ℓ - 1)
        have hG_sub : G ⊆ remC := clientBallIn_subset
        have hjG : j ∈ G := self_mem_clientBallIn hr hj (by omega)
        let grp : SoftGroupC1 C := ⟨j, ℓ, G⟩
        refine ih (remC \ G).card (hcard ▸ card_sdiff_lt_of_mem hj hjG) (remC \ G) remF
          { part with c1 := part.c1 ∪ G, groups1 := grp :: part.groups1 } rfl
          ⟨by rw [union_sdiff_eq_union hG_sub, huniv],
          disjoint_sdiff_union hrc1, hrc2.mono_left Finset.sdiff_subset,
          hrc3.mono_left Finset.sdiff_subset,
          fun i hi p hp => hfar i hi p (Finset.sdiff_subset hp), hg3_remF,
          Finset.disjoint_union_left.2 ⟨hc12, hrc2.mono_left hG_sub⟩,
          Finset.disjoint_union_left.2 ⟨hc13, hrc3.mono_left hG_sub⟩, hc23, ?_,
          hc2, hg2_pw, hg2, hc3, hg3_pw, hg3_fpw, hg3⟩
        intro p hp; rcases Finset.mem_union.1 hp with hp1 | hpG
        · obtain ⟨g, hg, hpg, rest⟩ := hg1 p hp1
          exact ⟨g, List.mem_cons_of_mem _ hg, hpg, rest⟩
        · exact ⟨grp, List.mem_cons_self, hpG, hℓ1, hℓ_ub, h1, h_sub_univ⟩
      · by_cases h2 : ballSupply x remF locF locC r j (2 * ℓ) <
            (1 / 2 : ℝ) * ((clientBallIn remC locC r j (2 * ℓ - 1)).card : ℝ)
        · let G := clientBallIn remC locC r j (2 * ℓ - 1)
          have hG_sub : G ⊆ remC := clientBallIn_subset
          have hjG : j ∈ G := self_mem_clientBallIn hr hj (by omega)
          let grp : SoftGroupC2 F C := ⟨j, ℓ, G, remF⟩
          refine ih (remC \ G).card (hcard ▸ card_sdiff_lt_of_mem hj hjG) (remC \ G) remF
            { part with c2 := part.c2 ∪ G, groups2 := grp :: part.groups2 } rfl
            ⟨?_, hrc1.mono_left Finset.sdiff_subset,
            disjoint_sdiff_union hrc2, hrc3.mono_left Finset.sdiff_subset,
            fun i hi p hp => hfar i hi p (Finset.sdiff_subset hp), hg3_remF,
            Finset.disjoint_union_right.2 ⟨hc12, (hrc1.mono_left hG_sub).symm⟩, hc13,
            Finset.disjoint_union_left.2 ⟨hc23, hrc3.mono_left hG_sub⟩, hg1, ?_, ?_, ?_,
            hc3, hg3_pw, hg3_fpw, hg3⟩
          · calc (remC \ G) ∪ part.c1 ∪ (part.c2 ∪ G) ∪ part.c3
                = ((remC \ G) ∪ (part.c2 ∪ G)) ∪ part.c1 ∪ part.c3 := by ac_rfl
              _ = (remC ∪ part.c2) ∪ part.c1 ∪ part.c3 := by rw [union_sdiff_eq_union hG_sub]
              _ = remC ∪ part.c1 ∪ part.c2 ∪ part.c3 := by ac_rfl
              _ = Finset.univ := huniv
          · dsimp [grp]; simp only [List.map_cons, List.foldr_cons, ← hc2, Finset.union_comm]
          · exact List.Pairwise.cons (fun g' hg' =>
              hrc2.mono hG_sub (hc2 ▸ mem_foldr_union_of_mem (List.mem_map_of_mem hg'))) hg2_pw
          · intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
            · exact ⟨hℓ1, hℓ_ub, ⟨j, hjG⟩, not_le.1 h1, h_sub_univ, h2,
                fun i hi p hp => hfar i hi p (hG_sub hp)⟩
            · exact hg2 g hg'
        · have h3 : (1 / (2 * α)) * ((clientBallIn remC locC r j (2 * ℓ + 1)).card : ℝ) ≤
              ballSupply x remF locF locC r j (2 * ℓ) := by
            rcases hcond with c1' | c2' | c3'
            · exact absurd c1' h1
            · exact absurd c2' h2
            · exact c3'
          let G := clientBallIn remC locC r j (2 * ℓ + 1)
          let Fball := facBallIn remF locF locC r j (2 * ℓ)
          have hG_sub : G ⊆ remC := clientBallIn_subset
          have hF_sub : Fball ⊆ remF := facBallIn_subset
          have hjG : j ∈ G := self_mem_clientBallIn hr hj (by omega)
          let grp : SoftGroupC3 F C := ⟨j, ℓ, G, Fball⟩
          refine ih (remC \ G).card (hcard ▸ card_sdiff_lt_of_mem hj hjG) (remC \ G)
            (remF \ Fball) { part with c3 := part.c3 ∪ G, groups3 := grp :: part.groups3 } rfl
            ⟨?_, hrc1.mono_left Finset.sdiff_subset, hrc2.mono_left Finset.sdiff_subset,
            disjoint_sdiff_union hrc3, ?_, ?_, hc12,
            Finset.disjoint_union_right.2 ⟨hc13, (hrc1.mono_left hG_sub).symm⟩,
            Finset.disjoint_union_right.2 ⟨hc23, (hrc2.mono_left hG_sub).symm⟩,
            hg1, hc2, hg2_pw, hg2, ?_, ?_, ?_, ?_⟩
          · calc (remC \ G) ∪ part.c1 ∪ part.c2 ∪ (part.c3 ∪ G)
                = ((remC \ G) ∪ (part.c3 ∪ G)) ∪ part.c1 ∪ part.c2 := by ac_rfl
              _ = (remC ∪ part.c3) ∪ part.c1 ∪ part.c2 := by rw [union_sdiff_eq_union hG_sub]
              _ = remC ∪ part.c1 ∪ part.c2 ∪ part.c3 := by ac_rfl
              _ = Finset.univ := huniv
          · intro i hi p hp
            simp only [Finset.mem_sdiff, not_and, Classical.not_not] at hi hp
            by_cases hirem : i ∈ remF
            · have hdi := (mem_facBallIn.1 (hi hirem)).2
              have hdp : ¬ distCC locC j p ≤ ((2 * ℓ + 1 : ℕ) : ℝ) * r := fun hle =>
                hp.2 (mem_clientBallIn.2 ⟨hp.1, hle⟩)
              push Not at hdp
              by_contra hle; push Not at hle
              have hsub : ((2 * ℓ + 1 : ℕ) : ℝ) * r = ((2 * ℓ : ℕ) : ℝ) * r + r := by
                rw [Nat.cast_add, Nat.cast_one]; ring
              have htri : distCC locC j p ≤ distFC locF locC i j + distFC locF locC i p := by
                simp only [distCC_def, distFC_def, dist_comm (locF i) (locC j)]
                exact dist_triangle _ _ _
              have hsum_le : distCC locC j p ≤ ((2 * ℓ + 1 : ℕ) : ℝ) * r := by
                rw [hsub]; exact le_trans htri (add_le_add hdi hle)
              exact not_lt_of_ge hsum_le hdp
            · exact hfar i hirem p hp.1
          · intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
            · exact disjoint_sdiff_self_right
            · exact (hg3_remF g hg').mono_right Finset.sdiff_subset
          · dsimp [grp]; simp only [List.map_cons, List.foldr_cons, ← hc3, Finset.union_comm]
          · exact List.Pairwise.cons (fun g' hg' =>
              hrc3.mono hG_sub (hc3 ▸ mem_foldr_union_of_mem (List.mem_map_of_mem hg'))) hg3_pw
          · exact List.Pairwise.cons
              (fun g' hg' => (hg3_remF g' hg').symm.mono_left hF_sub) hg3_fpw
          · intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
            · refine ⟨hℓ1, hℓ_ub, ⟨j, hjG⟩, h_sub_univ, ?_, ?_⟩
              · intro i hi; exact mem_facBallIn.2 ⟨Finset.mem_univ i, (mem_facBallIn.1 hi).2⟩
              · simpa [ballSupply_def, G, Fball] using h3
            · exact hg3 g hg'

/-- Sharpness witness for the strict stopping-level bound: for $k = 1$ and any $\alpha > 1$,
every nonempty client set yields a stopping level $\ell \ge 1 > 0 = \log_\alpha 1$, so the strict
statement $\ell < \log_\alpha k$ fails at $k = 1$ while $\ell \le \log_\alpha k + 2$ holds
universally. -/
theorem procedure1_level_not_lt_logb_of_k_eq_one {F C X : Type*} [Fintype F] [Fintype C]
    [Nonempty C] [DecidableEq C] [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X)
    (locC : C → X) {α r : ℝ} (hα : 1 < α) (hr : 0 ≤ r) :
    ∃ part : SoftClientPartition F C, IsValidSoftPartition x locF locC 1 α r part ∧
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ¬ ((ℓ : ℝ) < Real.logb α (1 : ℕ)) ∧
        ((∃ g ∈ part.groups1, g.level = ℓ) ∨ (∃ g ∈ part.groups3, g.level = ℓ)) := by
  obtain ⟨part, hpart⟩ := procedure1_partition x locF locC (k := 1) le_rfl hα hr
  have hpart' := hpart
  obtain ⟨huniv, _, _, _, hg1, hc2_eq, _, hg2_all, hc3_eq, _, _, hg3_all⟩ := hpart'
  obtain ⟨j₀⟩ := ‹Nonempty C›
  have hmem : j₀ ∈ part.c1 ∪ part.c2 ∪ part.c3 := by
    rw [huniv]; exact Finset.mem_univ j₀
  have hc2_emp : part.groups2 = [] := by
    by_contra hne
    obtain ⟨g, hs⟩ := List.exists_mem_of_ne_nil _ hne
    have hpos := (hg2_all g hs).2.2.1.card_pos
    have hlt := (hg2_all g hs).2.2.2.1
    omega
  have hc2 : part.c2 = ∅ := by rw [hc2_eq, hc2_emp]; rfl
  have hc1_or_c3 : j₀ ∈ part.c1 ∨ j₀ ∈ part.c3 := by
    simp only [Finset.mem_union, hc2, Finset.notMem_empty, or_false] at hmem
    exact hmem
  rcases hc1_or_c3 with hj1 | hj3
  · obtain ⟨g, hg, _, hℓ1, _, _, _⟩ := hg1 j₀ hj1
    refine ⟨part, hpart, g.level, hℓ1, ?_, Or.inl ⟨g, hg, rfl⟩⟩
    simp only [Nat.cast_one, Real.logb_one, not_lt]
    positivity
  · rw [hc3_eq] at hj3
    have hmem_groups3 : ∀ l : List (SoftGroupC3 F C),
        j₀ ∈ (l.map (·.clients)).foldr (· ∪ ·) ∅ → ∃ g ∈ l, j₀ ∈ g.clients := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a t ih =>
        rw [List.map_cons, List.foldr_cons, Finset.mem_union] at hl
        rcases hl with ha | ht
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨g, hgt, hgj⟩ := ih ht; exact ⟨g, List.mem_cons_of_mem _ hgt, hgj⟩
    obtain ⟨g, hg, _⟩ := hmem_groups3 part.groups3 hj3
    obtain ⟨hℓ1, _, _, _, _, _⟩ := hg3_all g hg
    refine ⟨part, hpart, g.level, hℓ1, ?_, Or.inr ⟨g, hg, rfl⟩⟩
    simp only [Nat.cast_one, Real.logb_one, not_lt]
    positivity

/-- Sharpness witness for the non-strict stopping-level bound: for $k = 1$ and any $\alpha > 1$,
every nonempty client set yields a stopping level $\ell \ge 1 > 0 = \log_\alpha 1$, so the
non-strict statement $\ell \le \log_\alpha k$ also fails at $k = 1$ while
$\ell \le \log_\alpha k + 2$ holds universally. -/
theorem procedure1_level_not_le_logb_of_k_eq_one {F C X : Type*} [Fintype F] [Fintype C]
    [Nonempty C] [DecidableEq C] [PseudoMetricSpace X] (x : F → ℝ) (locF : F → X)
    (locC : C → X) {α r : ℝ} (hα : 1 < α) (hr : 0 ≤ r) :
    ∃ part : SoftClientPartition F C, IsValidSoftPartition x locF locC 1 α r part ∧
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ¬ ((ℓ : ℝ) ≤ Real.logb α (1 : ℕ)) ∧
        ((∃ g ∈ part.groups1, g.level = ℓ) ∨ (∃ g ∈ part.groups3, g.level = ℓ)) := by
  obtain ⟨part, hpart, ℓ, hℓ1, _, hgrp⟩ :=
    procedure1_level_not_lt_logb_of_k_eq_one x locF locC hα hr
  refine ⟨part, hpart, ℓ, hℓ1, ?_, hgrp⟩
  simp only [Nat.cast_one, Real.logb_one, not_le]
  exact_mod_cast hℓ1

end ProcedurePartition

end Papers.arxiv_2011_04925
end
