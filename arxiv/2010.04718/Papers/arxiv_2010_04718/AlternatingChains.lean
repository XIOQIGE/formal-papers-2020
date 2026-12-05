module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Knight, "Translation of
   Tschebotarow's \"The Resolvent Problem\"", arXiv:2010.04718 (v1),
   https://arxiv.org/abs/2010.04718v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Cycle-Refinement Chains in the Alternating Group

Formalizes the permutation cycle-partition refinement order, the total-cycle parity law for
even permutations, and the exact maximum length $\lfloor (n - 1) / 2 \rfloor$ of chains of
non-identity permutations in $A_n$ from N. G. Tschebotaröw's *The Resolvent Problem*
(`arXiv:2010.04718v1`, equations `(14)`–`(15)`, lines 187–234).

## Main declarations

- `cycleSetoid`, `totalCycleCount`: the orbit equivalence relation of a permutation $\sigma$ and
  its total number of cycles (including fixed points / $1$-cycles).
- `RefinesCycles`, `StrictRefinesCycles`: the cycle-partition refinement preorder $S_1 \le S_2$
  and strict coarsening relation $S_1 \subset S_2$.
- `totalCycleCount_eq`:
  $c(\sigma) = |\mathrm{cycleFactorsFinset}\,\sigma| + (|\alpha| - |\mathrm{supp}\,\sigma|)$.
- `mem_alternatingGroup_iff_totalCycleCount_mod_two`: $\sigma \in A_n$ if and only if
  $c(\sigma) \equiv n \pmod 2$.
- `totalCycleCount_add_two_le_of_strictRefinesCycles`: if $S_1, S_2 \in A_n$ satisfy
  $S_1 \subset S_2$, then $c(S_2) + 2 \le c(S_1)$.
- `IsAltCycleChain`, `alt_cycle_chain_length_le`: every strict chain
  $S_1 \subset S_2 \subset \dots \subset S_k$ in $A_n$ with $S_1 \ne 1$ has length
  $k \le \lfloor (n - 1) / 2 \rfloor$ (equation `(15)`).
- `oddPrefixCycle`, `chebotarevOddCycleChain`, `chebotarevOddCycleChain_isAltCycleChain`:
  the explicit nested odd-cycle chain $(1\,2\,3) \subset (1\,2\,3\,4\,5) \subset \dots$ of
  length $\lfloor (n - 1) / 2 \rfloor$ in $A_n$ for $n \ge 3$ (equation `(14)`).
- `chebotarev_chain_length_int_identity`, `chebotarev_table_values`: the integer floor identity
  $\lfloor n/2 \rfloor - \frac{1 + (-1)^n}{2} = \lfloor (n - 1)/2 \rfloor$ and numerical
  values $(2, 2, 3, 3, 4)$ for $5 \le n \le 9$.

## Source correspondence

- `Translation_of_Tschebotarow_Resolvent_Problem.tex`,
  equations `(14)`–`(15)` and lines 187–234 (`arXiv:2010.04718v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_04718

open Equiv.Perm

section CyclePreorder

variable {α : Type*}

/-- The equivalence relation on `α` partitioning `α` into the cycles (including $1$-cycles /
fixed points) of a permutation `σ : Equiv.Perm α`. -/
def cycleSetoid (σ : Equiv.Perm α) : Setoid α where
  r i j := σ.SameCycle i j
  iseqv := ⟨SameCycle.refl σ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two elements are related by `cycleSetoid σ` if and only if they lie in the same cycle of `σ`. -/
@[simp]
theorem cycleSetoid_r_iff (σ : Equiv.Perm α) (i j : α) :
    (cycleSetoid σ).r i j ↔ σ.SameCycle i j :=
  Iff.rfl

/-- The cycle-partition refinement preorder `S₁ ≤ S₂`: every cycle of `S₁` is contained in a
cycle of `S₂` (so the root-coincidence equalities of `S₂` contain those of `S₁`). -/
def RefinesCycles (σ τ : Equiv.Perm α) : Prop :=
  ∀ i j : α, σ.SameCycle i j → τ.SameCycle i j

/-- Strict cycle-partition coarsening `S₁ ⊂ S₂`: `S₁` refines `S₂` and has a strictly finer
cycle partition than `S₂`. -/
def StrictRefinesCycles (σ τ : Equiv.Perm α) : Prop :=
  RefinesCycles σ τ ∧ ¬ RefinesCycles τ σ

/-- `RefinesCycles` is reflexive. -/
theorem refinesCycles_refl (σ : Equiv.Perm α) : RefinesCycles σ σ :=
  fun _ _ h ↦ h

/-- `RefinesCycles` is transitive. -/
theorem refinesCycles_trans {σ τ ρ : Equiv.Perm α}
    (h₁ : RefinesCycles σ τ) (h₂ : RefinesCycles τ ρ) : RefinesCycles σ ρ :=
  fun i j hij ↦ h₂ i j (h₁ i j hij)

/-- `StrictRefinesCycles` is transitive. -/
theorem strictRefinesCycles_trans {σ τ ρ : Equiv.Perm α}
    (h₁ : StrictRefinesCycles σ τ) (h₂ : StrictRefinesCycles τ ρ) : StrictRefinesCycles σ ρ :=
  ⟨refinesCycles_trans h₁.1 h₂.1, fun hρσ ↦ h₁.2 (refinesCycles_trans h₂.1 hρσ)⟩

private lemma sameCycle_one_iff (i j : α) : (1 : Equiv.Perm α).SameCycle i j ↔ i = j := by
  constructor
  · rintro ⟨k, hk⟩
    simpa using hk
  · rintro rfl
    exact SameCycle.refl (1 : Equiv.Perm α) i

end CyclePreorder

section CycleCountDecidable

variable {α : Type*} [Fintype α]

/-- The total number of cycles of `σ` on `α`, counting both non-trivial cycles and fixed points
($1$-cycles). -/
noncomputable def totalCycleCount (σ : Equiv.Perm α) : ℕ := by
  classical
  exact Fintype.card (Quotient (cycleSetoid σ))

/-- Strict cycle-partition coarsening strictly decreases the total number of cycles. -/
theorem totalCycleCount_lt_of_strictRefinesCycles {σ τ : Equiv.Perm α}
    (h : StrictRefinesCycles σ τ) : totalCycleCount τ < totalCycleCount σ := by
  classical
  let π : Quotient (cycleSetoid σ) → Quotient (cycleSetoid τ) :=
    Quotient.map' id h.1
  have hsurj : Function.Surjective π := by
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (cycleSetoid σ) a, rfl⟩
  have hle : totalCycleCount τ ≤ totalCycleCount σ :=
    Fintype.card_le_of_surjective π hsurj
  refine lt_of_le_of_ne hle fun heq ↦ h.2 fun i j hij ↦ ?_
  have hbij : Function.Bijective π :=
    (Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, heq.symm⟩
  have hqeq : π (Quotient.mk (cycleSetoid σ) i) = π (Quotient.mk (cycleSetoid σ) j) :=
    Quotient.sound ((cycleSetoid_r_iff τ i j).mpr hij)
  exact (cycleSetoid_r_iff σ i j).mp (Quotient.exact (hbij.1 hqeq))

private lemma totalCycleCount_one : totalCycleCount (1 : Equiv.Perm α) = Fintype.card α := by
  classical
  unfold totalCycleCount
  exact Fintype.card_congr
    { toFun := Quotient.lift id fun _ _ h ↦
        (sameCycle_one_iff _ _).mp ((cycleSetoid_r_iff (1 : Equiv.Perm α) _ _).mp h)
      invFun := Quotient.mk (cycleSetoid 1)
      left_inv := fun q ↦ by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        rfl
      right_inv := fun _ ↦ rfl }

private lemma zpow_apply_eq_self_of_notMem_support [DecidableEq α] {τ : Equiv.Perm α} {x : α}
    (hx : x ∉ τ.support) (k : ℤ) : (τ ^ k) x = x := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, notMem_support.mp hx, ih]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.mpr (notMem_support.mp hx).symm, ih]

private lemma zpow_apply_mem_support_iff [DecidableEq α] (τ : Equiv.Perm α) (x : α) (k : ℤ) :
    (τ ^ k) x ∈ τ.support ↔ x ∈ τ.support := by
  have h : τ.SameCycle x ((τ ^ k) x) := ⟨k, rfl⟩
  exact h.mem_support_iff.symm

private lemma totalCycleCount_of_isCycle [DecidableEq α] {σ : Equiv.Perm α} (hσ : σ.IsCycle) :
    totalCycleCount σ + σ.support.card = 1 + Fintype.card α := by
  classical
  have ⟨x₀, hx₀, hsame₀⟩ := hσ
  have hx₀_mem : x₀ ∈ σ.support := mem_support.mpr hx₀
  let toOpt : Quotient (cycleSetoid σ) → Option {x : α // x ∉ σ.support} :=
    Quotient.lift
      (fun x ↦ if hx : x ∈ σ.support then none else some ⟨x, hx⟩)
      (fun a b hab ↦ by
        have hab' : σ.SameCycle a b := (cycleSetoid_r_iff σ a b).mp hab
        have hiff : a ∈ σ.support ↔ b ∈ σ.support := hab'.mem_support_iff
        by_cases ha : a ∈ σ.support
        · have hb : b ∈ σ.support := hiff.mp ha
          simp [ha, hb]
        · have hb : b ∉ σ.support := fun hb ↦ ha (hiff.mpr hb)
          have hab_eq : a = b := by
            obtain ⟨k, rfl⟩ := hab'
            exact (zpow_apply_eq_self_of_notMem_support ha k).symm
          subst hab_eq
          simp [ha])
  let ofOpt : Option {x : α // x ∉ σ.support} → Quotient (cycleSetoid σ)
    | none => Quotient.mk (cycleSetoid σ) x₀
    | some y => Quotient.mk (cycleSetoid σ) y.1
  have hcard : totalCycleCount σ = Fintype.card (Option {x : α // x ∉ σ.support}) := by
    unfold totalCycleCount
    exact Fintype.card_congr
      { toFun := toOpt
        invFun := ofOpt
        left_inv := fun q ↦ by
          obtain ⟨a, rfl⟩ := Quotient.exists_rep q
          dsimp only [toOpt]
          rw [Quotient.lift_mk]
          split_ifs with ha
          · dsimp only [ofOpt]
            exact Quotient.sound ((cycleSetoid_r_iff σ x₀ a).mpr (hsame₀ (mem_support.mp ha)))
          · rfl
        right_inv := fun o ↦ by
          cases o with
          | none =>
            dsimp only [ofOpt, toOpt]
            rw [Quotient.lift_mk]
            split_ifs
            rfl
          | some y =>
            dsimp only [ofOpt, toOpt]
            rw [Quotient.lift_mk]
            split_ifs with hy
            · exact False.elim (y.2 hy)
            · rfl }
  have hcard_opt : Fintype.card (Option {x : α // x ∉ σ.support}) =
      1 + (Fintype.card α - σ.support.card) := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, add_comm]
  have hle : σ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  omega

private lemma sameCycle_disjoint_cycle_mul [DecidableEq α] {σ τ : Equiv.Perm α}
    (hdisj : Equiv.Perm.Disjoint σ τ) (hσ : σ.IsCycle) (i j : α) :
    (σ * τ).SameCycle i j ↔ (i ∈ σ.support ∧ j ∈ σ.support) ∨ τ.SameCycle i j := by
  have ⟨_, _, hsame₀⟩ := hσ
  have hcomm : Commute σ τ := hdisj.commute
  have hpow : ∀ k : ℤ, (σ * τ) ^ k = σ ^ k * τ ^ k := fun k ↦ hcomm.mul_zpow k
  have hdisj_supp : Disjoint σ.support τ.support :=
    Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj
  constructor
  · rintro ⟨k, rfl⟩
    rw [hpow, Equiv.Perm.mul_apply]
    by_cases hi : i ∈ σ.support
    · left
      have hτi : i ∉ τ.support := Finset.disjoint_left.mp hdisj_supp hi
      rw [zpow_apply_eq_self_of_notMem_support hτi k]
      exact ⟨hi, (zpow_apply_mem_support_iff σ i k).mpr hi⟩
    · right
      have hτk_not : (τ ^ k) i ∉ σ.support := by
        intro hmem
        have hi_supp : i ∈ τ.support := by
          by_contra hnot
          have hfix := zpow_apply_eq_self_of_notMem_support hnot k
          exact hi (hfix ▸ hmem)
        exact Finset.disjoint_left.mp hdisj_supp hmem
          ((zpow_apply_mem_support_iff τ i k).mpr hi_supp)
      rw [zpow_apply_eq_self_of_notMem_support hτk_not k]
      exact ⟨k, rfl⟩
  · rintro (⟨hi, hj⟩ | ⟨k, rfl⟩)
    · have h1 : σ.SameCycle i j :=
        (hsame₀ (mem_support.mp hi)).symm.trans (hsame₀ (mem_support.mp hj))
      obtain ⟨k, rfl⟩ := h1
      refine ⟨k, ?_⟩
      rw [hpow, Equiv.Perm.mul_apply]
      have hτi : i ∉ τ.support := Finset.disjoint_left.mp hdisj_supp hi
      rw [zpow_apply_eq_self_of_notMem_support hτi k]
    · by_cases hi : i ∈ σ.support
      · have hτi : i ∉ τ.support := Finset.disjoint_left.mp hdisj_supp hi
        rw [zpow_apply_eq_self_of_notMem_support hτi k]
      · refine ⟨k, ?_⟩
        rw [hpow, Equiv.Perm.mul_apply]
        have hτk_not : (τ ^ k) i ∉ σ.support := by
          intro hmem
          have hi_supp : i ∈ τ.support := by
            by_contra hnot
            have hfix := zpow_apply_eq_self_of_notMem_support hnot k
            exact hi (hfix ▸ hmem)
          exact Finset.disjoint_left.mp hdisj_supp hmem
            ((zpow_apply_mem_support_iff τ i k).mpr hi_supp)
        rw [zpow_apply_eq_self_of_notMem_support hτk_not k]

private lemma totalCycleCount_disjoint_cycle_mul [DecidableEq α] {σ τ : Equiv.Perm α}
    (hdisj : Equiv.Perm.Disjoint σ τ) (hσ : σ.IsCycle) :
    totalCycleCount (σ * τ) + σ.support.card = totalCycleCount τ + 1 := by
  classical
  have hdisj_supp : Disjoint σ.support τ.support :=
    Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj
  have ⟨x₀, hx₀, _⟩ := hσ
  have hx₀_mem : x₀ ∈ σ.support := mem_support.mpr hx₀
  let toSum : Quotient (cycleSetoid τ) →
      Quotient (cycleSetoid (σ * τ)) ⊕ {x : α // x ∈ σ.support ∧ x ≠ x₀} :=
    Quotient.lift
      (fun x ↦
        if hx : x ∈ σ.support then
          if hne : x = x₀ then Sum.inl (Quotient.mk (cycleSetoid (σ * τ)) x₀)
          else Sum.inr ⟨x, hx, hne⟩
        else Sum.inl (Quotient.mk (cycleSetoid (σ * τ)) x))
      (fun a b hab ↦ by
        have hab' : τ.SameCycle a b := (cycleSetoid_r_iff τ a b).mp hab
        by_cases ha : a ∈ σ.support
        · have ha_not : a ∉ τ.support := Finset.disjoint_left.mp hdisj_supp ha
          have hab_eq : a = b := by
            obtain ⟨k, rfl⟩ := hab'
            exact (zpow_apply_eq_self_of_notMem_support ha_not k).symm
          subst hab_eq
          rfl
        · have hb : b ∉ σ.support := by
            obtain ⟨k, rfl⟩ := hab'
            intro hmem
            have ha_supp : a ∈ τ.support := by
              by_contra hnot
              have hfix := zpow_apply_eq_self_of_notMem_support hnot k
              exact ha (hfix ▸ hmem)
            exact Finset.disjoint_left.mp hdisj_supp hmem
              ((zpow_apply_mem_support_iff τ a k).mpr ha_supp)
          split_ifs
          exact congrArg Sum.inl
            (Quotient.sound
              ((cycleSetoid_r_iff (σ * τ) a b).mpr
                ((sameCycle_disjoint_cycle_mul hdisj hσ a b).mpr (Or.inr hab')))))
  let ofSum : Quotient (cycleSetoid (σ * τ)) ⊕ {x : α // x ∈ σ.support ∧ x ≠ x₀} →
      Quotient (cycleSetoid τ)
    | Sum.inl q =>
      Quotient.lift
        (fun x ↦ if x ∈ σ.support then Quotient.mk (cycleSetoid τ) x₀
          else Quotient.mk (cycleSetoid τ) x)
        (fun a b hab ↦ by
          have hab' : (σ * τ).SameCycle a b := (cycleSetoid_r_iff (σ * τ) a b).mp hab
          rcases (sameCycle_disjoint_cycle_mul hdisj hσ a b).mp hab' with
            ⟨ha, hb⟩ | habτ
          · split_ifs
            rfl
          · by_cases ha : a ∈ σ.support
            · have ha_not : a ∉ τ.support := Finset.disjoint_left.mp hdisj_supp ha
              have hab_eq : a = b := by
                obtain ⟨k, rfl⟩ := habτ
                exact (zpow_apply_eq_self_of_notMem_support ha_not k).symm
              subst hab_eq
              rfl
            · have hb : b ∉ σ.support := by
                obtain ⟨k, rfl⟩ := habτ
                intro hmem
                have ha_supp : a ∈ τ.support := by
                  by_contra hnot
                  have hfix := zpow_apply_eq_self_of_notMem_support hnot k
                  exact ha (hfix ▸ hmem)
                exact Finset.disjoint_left.mp hdisj_supp hmem
                  ((zpow_apply_mem_support_iff τ a k).mpr ha_supp)
              split_ifs
              exact Quotient.sound ((cycleSetoid_r_iff τ a b).mpr habτ))
        q
    | Sum.inr y => Quotient.mk (cycleSetoid τ) y.1
  have heq_card :
      totalCycleCount τ =
        totalCycleCount (σ * τ) + Fintype.card {x : α // x ∈ σ.support ∧ x ≠ x₀} := by
    unfold totalCycleCount
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := toSum
        invFun := ofSum
        left_inv := fun q ↦ by
          obtain ⟨a, rfl⟩ := Quotient.exists_rep q
          dsimp only [toSum]
          rw [Quotient.lift_mk]
          split_ifs with ha hne
          · subst hne
            dsimp only [ofSum]
            rw [Quotient.lift_mk]
            split_ifs
            rfl
          · rfl
          · dsimp only [ofSum]
            rw [Quotient.lift_mk]
            split_ifs
            rfl
        right_inv := fun s ↦ by
          cases s with
          | inl q =>
            obtain ⟨a, rfl⟩ := Quotient.exists_rep q
            dsimp only [ofSum]
            rw [Quotient.lift_mk]
            split_ifs with ha
            · dsimp only [toSum]
              rw [Quotient.lift_mk]
              split_ifs with h1
              · exact congrArg Sum.inl
                  (Quotient.sound
                    ((cycleSetoid_r_iff (σ * τ) x₀ a).mpr
                      ((sameCycle_disjoint_cycle_mul hdisj hσ x₀ a).mpr (Or.inl ⟨hx₀_mem, ha⟩))))
              · exact False.elim (h1 rfl)
            · dsimp only [toSum]
              rw [Quotient.lift_mk]
              split_ifs
              rfl
          | inr y =>
            dsimp only [ofSum, toSum]
            rw [Quotient.lift_mk]
            split_ifs with h1 h2
            · exact False.elim (y.2.2 h2)
            · rfl
            · exact False.elim (h1 y.2.1) }
  have hsub_card :
      Fintype.card {x : α // x ∈ σ.support ∧ x ≠ x₀} + 1 = σ.support.card := by
    have h1 : Fintype.card {x : α // x ∈ σ.support ∧ x ≠ x₀} =
        (σ.support.erase x₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2.2, y.2.1⟩⟩
          invFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).2, (Finset.mem_erase.mp y.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Finset.card_erase_add_one hx₀_mem]
  omega

private lemma totalCycleCount_add_support_eq [DecidableEq α] (σ : Equiv.Perm α) :
    totalCycleCount σ + σ.support.card = σ.cycleFactorsFinset.card + Fintype.card α := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    rw [totalCycleCount_one, Equiv.Perm.support_one, Finset.card_empty,
      cycleFactorsFinset_one, Finset.card_empty, add_zero, zero_add]
  | base_cycles σ hσ =>
    rw [hσ.cycleFactorsFinset_eq_singleton, Finset.card_singleton]
    exact totalCycleCount_of_isCycle hσ
  | induction_disjoint σ τ hdisj hσ _ ihτ =>
    have hdisj_supp : Disjoint σ.support τ.support :=
      Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj
    have hσ_card : σ.cycleFactorsFinset.card = 1 := by
      rw [hσ.cycleFactorsFinset_eq_singleton, Finset.card_singleton]
    rw [hdisj.cycleFactorsFinset_mul_eq_union,
      Finset.card_union_of_disjoint hdisj.disjoint_cycleFactorsFinset,
      hdisj.support_mul, Finset.card_union_of_disjoint hdisj_supp]
    have hstep := totalCycleCount_disjoint_cycle_mul hdisj hσ
    omega

/-- Exact decomposition of the total cycle count (including $1$-cycles / fixed points):
$$c(\sigma) = |\mathrm{cycleFactorsFinset}\,\sigma| + (|\alpha| - |\mathrm{supp}\,\sigma|).$$ -/
theorem totalCycleCount_eq [DecidableEq α] (σ : Equiv.Perm α) :
    totalCycleCount σ = σ.cycleFactorsFinset.card + (Fintype.card α - σ.support.card) := by
  have h1 := totalCycleCount_add_support_eq σ
  have h2 : σ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  omega

private lemma totalCycleCount_le_card (σ : Equiv.Perm α) :
    totalCycleCount σ ≤ Fintype.card α := by
  classical
  unfold totalCycleCount
  exact Fintype.card_le_of_surjective (Quotient.mk (cycleSetoid σ)) Quotient.mk_surjective

/-- Sign formula in terms of total cycle count:
$$\mathrm{sign}(\sigma) = (-1)^{|\alpha| - c(\sigma)}.$$ -/
theorem sign_eq_neg_one_pow_sub_totalCycleCount [DecidableEq α] (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h1 := totalCycleCount_add_support_eq σ
  have hle : totalCycleCount σ ≤ Fintype.card α := totalCycleCount_le_card σ
  have heven :
      (Fintype.card α - totalCycleCount σ) + (σ.support.card + σ.cycleType.card) =
        2 * σ.support.card := by
    have hcard : σ.cycleType.card = σ.cycleFactorsFinset.card := by
      simp [Equiv.Perm.cycleType_def]
    omega
  have hpow :
      ((-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ)) *
        ((-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card)) = 1 := by
    rw [← pow_add, heven, pow_mul, neg_one_sq, one_pow]
  have hinv : ((-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card)
      = 1 * (-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card) := (one_mul _).symm
    _ = (((-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ)) *
          ((-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card))) *
          ((-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card)) := by rw [hpow]
    _ = ((-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ)) *
          (((-1 : ℤˣ) ^ (σ.support.card + σ.cycleType.card)) ^ 2) := by
        rw [mul_assoc, sq]
    _ = (-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ) := by rw [hinv, mul_one]

/-- Parity characterization of even permutations (line 211): `σ ∈ alternatingGroup α` if and
only if its total number of cycles (including $1$-cycles) has the same parity as
`Fintype.card α`. -/
theorem mem_alternatingGroup_iff_totalCycleCount_mod_two [DecidableEq α] (σ : Equiv.Perm α) :
    σ ∈ alternatingGroup α ↔ totalCycleCount σ % 2 = Fintype.card α % 2 := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  rw [sign_eq_neg_one_pow_sub_totalCycleCount]
  have hle : totalCycleCount σ ≤ Fintype.card α := totalCycleCount_le_card σ
  have hneg : ((-1 : ℤˣ) ^ (Fintype.card α - totalCycleCount σ) = 1) ↔
      Even (Fintype.card α - totalCycleCount σ) := by
    rw [neg_one_pow_eq_one_iff_even]
    decide
  rw [hneg, Nat.even_iff]
  omega

/-- Along a strict cycle-refinement step `S₁ ⊂ S₂` in `alternatingGroup α`, the total cycle count
drops by at least `2` (line 213). -/
theorem totalCycleCount_add_two_le_of_strictRefinesCycles [DecidableEq α] {σ τ : Equiv.Perm α}
    (hσ : σ ∈ alternatingGroup α) (hτ : τ ∈ alternatingGroup α)
    (h : StrictRefinesCycles σ τ) :
    totalCycleCount τ + 2 ≤ totalCycleCount σ := by
  have hlt := totalCycleCount_lt_of_strictRefinesCycles h
  have hpσ := (mem_alternatingGroup_iff_totalCycleCount_mod_two σ).mp hσ
  have hpτ := (mem_alternatingGroup_iff_totalCycleCount_mod_two τ).mp hτ
  omega

/-- A non-identity even permutation is neither the identity ($c = n$) nor a transposition
($c = n - 1$), so it has at most `Fintype.card α - 2` total cycles (line 221). -/
theorem non_one_alternating_totalCycleCount_le [DecidableEq α] {σ : Equiv.Perm α}
    (hσ : σ ∈ alternatingGroup α) (hne : σ ≠ 1) :
    totalCycleCount σ ≤ Fintype.card α - 2 := by
  have hpos : 0 < σ.cycleFactorsFinset.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hemp)
  have hsupp : 2 * σ.cycleFactorsFinset.card ≤ σ.support.card := by
    have hsum : ∑ c ∈ σ.cycleFactorsFinset, c.support.card = σ.support.card := by
      have hct := Equiv.Perm.sum_cycleType σ
      rw [Equiv.Perm.cycleType_def] at hct
      simpa using hct
    rw [← hsum]
    have hge2 : ∀ c ∈ σ.cycleFactorsFinset, 2 ≤ c.support.card := by
      intro c hc
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    calc
      2 * σ.cycleFactorsFinset.card = ∑ _c ∈ σ.cycleFactorsFinset, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ σ.cycleFactorsFinset, c.support.card := Finset.sum_le_sum hge2
  have htot := totalCycleCount_add_support_eq σ
  have hle := totalCycleCount_le_card σ
  have hp := (mem_alternatingGroup_iff_totalCycleCount_mod_two σ).mp hσ
  omega

/-- A strict cycle-refinement chain $S_1 \subset S_2 \subset \dots \subset S_k$ in
`alternatingGroup α` starting from a non-identity element $S_1 \ne 1$. -/
def IsAltCycleChain [DecidableEq α] {k : ℕ} (s : Fin k → alternatingGroup α) : Prop :=
  ∃ hk : 1 ≤ k,
    (s ⟨0, hk⟩ : Equiv.Perm α) ≠ 1 ∧
    ∀ i : Fin (k - 1),
      StrictRefinesCycles (s ⟨i.1, by omega⟩ : Equiv.Perm α) (s ⟨i.1 + 1, by omega⟩ : Equiv.Perm α)

/-- Chebotarev's upper bound (equation `(15)`, lines 215–226): any strict cycle-refinement
chain $S_1 \subset S_2 \subset \dots \subset S_k$ in $A_n$ with $S_1 \ne 1$ has length
$$k \le \lfloor (n - 1) / 2 \rfloor.$$ -/
theorem alt_cycle_chain_length_le [DecidableEq α] {k : ℕ} {s : Fin k → alternatingGroup α}
    (hs : IsAltCycleChain s) :
    k ≤ (Fintype.card α - 1) / 2 := by
  obtain ⟨hk, hne0, hstep⟩ := hs
  have hnonempty : Nonempty α := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne0 (Subsingleton.elim _ _)
  have hlast_pos : 1 ≤ totalCycleCount (s ⟨k - 1, by omega⟩ : Equiv.Perm α) := by
    classical
    unfold totalCycleCount
    exact @Fintype.card_pos (Quotient (cycleSetoid _)) _ (Nonempty.map (Quotient.mk _) hnonempty)
  have hlower : ∀ d : ℕ, d < k →
      2 * d + 1 ≤ totalCycleCount (s ⟨k - 1 - d, by omega⟩ : Equiv.Perm α) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, mul_zero, zero_add]
      exact hlast_pos
    | succ d ih =>
      have hidx : k - 1 - (d + 1) + 1 = k - 1 - d := by omega
      have hdrop := totalCycleCount_add_two_le_of_strictRefinesCycles
        (s ⟨k - 1 - (d + 1), by omega⟩).2
        (s ⟨k - 1 - d, by omega⟩).2
        (by simpa [hidx] using hstep ⟨k - 1 - (d + 1), by omega⟩)
      have hih := ih (by omega)
      omega
  have h0_lower : 2 * (k - 1) + 1 ≤ totalCycleCount (s ⟨0, by omega⟩ : Equiv.Perm α) := by
    have h := hlower (k - 1) (by omega)
    have hidx : k - 1 - (k - 1) = 0 := by omega
    simpa [hidx] using h
  have h0_upper := non_one_alternating_totalCycleCount_le (s ⟨0, by omega⟩).2 hne0
  omega

end CycleCountDecidable

section ExplicitOddChain

/-- The list `[0, 1, ..., 2j]` in `Fin n` used to form the `(2j + 1)`-cycle `(1 2 ... 2j+1)`. -/
def oddPrefixList (n j : ℕ) (hj : 2 * j + 1 ≤ n) : List (Fin n) :=
  List.ofFn fun i : Fin (2 * j + 1) ↦ ⟨i.1, lt_of_lt_of_le i.2 hj⟩

private lemma oddPrefixList_nodup (n j : ℕ) (hj : 2 * j + 1 ≤ n) :
    (oddPrefixList n j hj).Nodup := by
  unfold oddPrefixList
  rw [List.nodup_ofFn]
  intro a b hab
  exact Fin.ext (Fin.mk.inj hab)

private lemma mem_oddPrefixList_iff (n j : ℕ) (hj : 2 * j + 1 ≤ n) (x : Fin n) :
    x ∈ oddPrefixList n j hj ↔ x.1 < 2 * j + 1 := by
  unfold oddPrefixList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.2
  · intro hx
    exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩

/-- The `(2j + 1)`-cycle `(0 1 ... 2j)` (`j ≥ 1`) as an element of `alternatingGroup (Fin n)`. -/
def oddPrefixCycle (n j : ℕ) (hj1 : 1 ≤ j) (hj : 2 * j + 1 ≤ n) : alternatingGroup (Fin n) :=
  ⟨(oddPrefixList n j hj).formPerm, by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hlen : (oddPrefixList n j hj).length = 2 * j + 1 := by
      simp [oddPrefixList]
    have hcyc : (oddPrefixList n j hj).formPerm.IsCycle :=
      List.isCycle_formPerm (oddPrefixList_nodup n j hj) (by omega)
    have hsupp : (oddPrefixList n j hj).formPerm.support = (oddPrefixList n j hj).toFinset := by
      refine List.support_formPerm_of_nodup _ (oddPrefixList_nodup n j hj) fun x hsingle ↦ ?_
      have hlen1 := congrArg List.length hsingle
      simp only [List.length_singleton] at hlen1
      omega
    rw [hcyc.sign, hsupp, List.toFinset_card_of_nodup (oddPrefixList_nodup n j hj), hlen]
    have hpow : (-1 : ℤˣ) ^ (2 * j + 1) = -1 :=
      (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤˣ) ≠ 1)).mpr (by simp)
    rw [hpow]
    decide⟩

private lemma oddPrefixCycle_isCycle {n j : ℕ} (hj1 : 1 ≤ j) (hj : 2 * j + 1 ≤ n) :
    (oddPrefixCycle n j hj1 hj : Equiv.Perm (Fin n)).IsCycle := by
  have hlen : (oddPrefixList n j hj).length = 2 * j + 1 := by simp [oddPrefixList]
  exact List.isCycle_formPerm (oddPrefixList_nodup n j hj) (by omega)

private lemma mem_support_oddPrefixCycle_iff {n j : ℕ} (hj1 : 1 ≤ j) (hj : 2 * j + 1 ≤ n)
    (x : Fin n) :
    x ∈ (oddPrefixCycle n j hj1 hj : Equiv.Perm (Fin n)).support ↔ x.1 < 2 * j + 1 := by
  have hlen : (oddPrefixList n j hj).length = 2 * j + 1 := by simp [oddPrefixList]
  have hsupp : (oddPrefixList n j hj).formPerm.support = (oddPrefixList n j hj).toFinset := by
    refine List.support_formPerm_of_nodup _ (oddPrefixList_nodup n j hj) fun y hsingle ↦ ?_
    have hlen1 := congrArg List.length hsingle
    simp only [List.length_singleton] at hlen1
    omega
  change x ∈ (oddPrefixList n j hj).formPerm.support ↔ _
  rw [hsupp, List.mem_toFinset]
  exact mem_oddPrefixList_iff n j hj x

private lemma strictRefinesCycles_oddPrefixCycle {n j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hbound₁ : 2 * j₁ + 1 ≤ n) (hbound₂ : 2 * j₂ + 1 ≤ n)
    (hlt : j₁ < j₂) :
    StrictRefinesCycles
      (oddPrefixCycle n j₁ hj1 hbound₁).1
      (oddPrefixCycle n j₂ hj2 hbound₂).1 := by
  obtain ⟨_, _, hsame₂⟩ := oddPrefixCycle_isCycle hj2 hbound₂
  constructor
  · intro x y hxy
    by_cases hx : x ∈ (oddPrefixCycle n j₁ hj1 hbound₁).1.support
    · have hy : y ∈ (oddPrefixCycle n j₁ hj1 hbound₁).1.support := hxy.mem_support_iff.mp hx
      have hx2 : x ∈ (oddPrefixCycle n j₂ hj2 hbound₂).1.support :=
        (mem_support_oddPrefixCycle_iff hj2 hbound₂ x).mpr
          (lt_trans ((mem_support_oddPrefixCycle_iff hj1 hbound₁ x).mp hx) (by omega))
      have hy2 : y ∈ (oddPrefixCycle n j₂ hj2 hbound₂).1.support :=
        (mem_support_oddPrefixCycle_iff hj2 hbound₂ y).mpr
          (lt_trans ((mem_support_oddPrefixCycle_iff hj1 hbound₁ y).mp hy) (by omega))
      exact (hsame₂ (mem_support.mp hx2)).symm.trans (hsame₂ (mem_support.mp hy2))
    · have hxeq : x = y := by
        obtain ⟨k, rfl⟩ := hxy
        exact (zpow_apply_eq_self_of_notMem_support hx k).symm
      subst hxeq
      exact SameCycle.refl _ x
  · intro hrev
    let x₀ : Fin n := ⟨0, by omega⟩
    let y₀ : Fin n := ⟨2 * j₂, by omega⟩
    have hx₀_supp2 : x₀ ∈ (oddPrefixCycle n j₂ hj2 hbound₂).1.support :=
      (mem_support_oddPrefixCycle_iff hj2 hbound₂ x₀).mpr (by simp [x₀])
    have hy₀_supp2 : y₀ ∈ (oddPrefixCycle n j₂ hj2 hbound₂).1.support :=
      (mem_support_oddPrefixCycle_iff hj2 hbound₂ y₀).mpr (by simp [y₀])
    have hsame2 : (oddPrefixCycle n j₂ hj2 hbound₂).1.SameCycle x₀ y₀ :=
      (hsame₂ (mem_support.mp hx₀_supp2)).symm.trans (hsame₂ (mem_support.mp hy₀_supp2))
    have hsame1 : (oddPrefixCycle n j₁ hj1 hbound₁).1.SameCycle x₀ y₀ := hrev x₀ y₀ hsame2
    have hx₀_supp1 : x₀ ∈ (oddPrefixCycle n j₁ hj1 hbound₁).1.support :=
      (mem_support_oddPrefixCycle_iff hj1 hbound₁ x₀).mpr (by simp [x₀])
    have hy₀_supp1 : y₀ ∈ (oddPrefixCycle n j₁ hj1 hbound₁).1.support :=
      hsame1.mem_support_iff.mp hx₀_supp1
    have hy₀_lt := (mem_support_oddPrefixCycle_iff hj1 hbound₁ y₀).mp hy₀_supp1
    simp only [y₀] at hy₀_lt
    omega

/-- Chebotarev's explicit chain of odd-length cycles in $A_n$ (lines 204–206):
$$(1\,2\,3) \subset (1\,2\,3\,4\,5) \subset \dots \subset
(1\,2\,\cdots\,2\lfloor n/2 \rfloor - (-1)^n)$$
of length $\lfloor (n - 1) / 2 \rfloor$. -/
def chebotarevOddCycleChain (n : ℕ) :
    Fin ((n - 1) / 2) → alternatingGroup (Fin n) :=
  fun i ↦ oddPrefixCycle n (i.1 + 1) (by omega) (by have := i.2; omega)

/-- Chebotarev's explicit odd-cycle chain is a valid strict cycle-refinement chain in
`alternatingGroup (Fin n)` of length `(n - 1) / 2` for every $n \ge 3$ (equation `(14)`). -/
theorem chebotarevOddCycleChain_isAltCycleChain (n : ℕ) (hn : 3 ≤ n) :
    IsAltCycleChain (chebotarevOddCycleChain n) := by
  have hlen_pos : 1 ≤ (n - 1) / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.le_sub_of_add_le hn)
  refine ⟨hlen_pos, ?_, ?_⟩
  · exact (oddPrefixCycle_isCycle (by omega) (by omega : 2 * (0 + 1) + 1 ≤ n)).ne_one
  · intro i
    have hi := i.2
    dsimp only [chebotarevOddCycleChain]
    exact strictRefinesCycles_oddPrefixCycle _ _ _ _ (by omega)

/-- Combined sharp characterization (equations `(14)` and `(15)`): for $n \ge 3$,
$\lfloor (n - 1) / 2 \rfloor$ is both the length of an explicit strict cycle-refinement chain
in $A_n$ and an upper bound on the length of every such chain. -/
theorem exists_and_forall_alt_cycle_chain_length (n : ℕ) (hn : 3 ≤ n) :
    (∃ s : Fin ((n - 1) / 2) → alternatingGroup (Fin n), IsAltCycleChain s) ∧
    (∀ (k : ℕ) (s : Fin k → alternatingGroup (Fin n)), IsAltCycleChain s → k ≤ (n - 1) / 2) := by
  refine ⟨⟨chebotarevOddCycleChain n, chebotarevOddCycleChain_isAltCycleChain n hn⟩, ?_⟩
  intro k s hs
  simpa using alt_cycle_chain_length_le hs

/-- Algebraic floor identity in equation `(14)` (line 209):
$$\lfloor n / 2 \rfloor - \frac{1 + (-1)^n}{2} = \lfloor (n - 1) / 2 \rfloor.$$ -/
theorem chebotarev_chain_length_int_identity (n : ℕ) :
    (n : ℤ) / 2 - (1 + (-1 : ℤ) ^ n) / 2 = ((n : ℤ) - 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ℤ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    push_cast
    rw [hpow]
    omega
  · have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    push_cast
    rw [hpow]
    omega

/-- Numerical values of Chebotarev's lower bound $S = \lfloor (n - 1) / 2 \rfloor$ for
$5 \le n \le 9$ tabulated on lines 230–234: $(2, 2, 3, 3, 4)$. -/
theorem chebotarev_table_values :
    (5 - 1) / 2 = 2 ∧
    (6 - 1) / 2 = 2 ∧
    (7 - 1) / 2 = 3 ∧
    (8 - 1) / 2 = 3 ∧
    (9 - 1) / 2 = 4 := by
  decide

end ExplicitOddChain

end Papers.arxiv_2010_04718
