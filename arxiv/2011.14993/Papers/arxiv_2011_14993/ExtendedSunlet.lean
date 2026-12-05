module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivakorn Sanguanmoo, "Domination broadcast:
   A case study on a combination of cycle graph and sunlet graph", arXiv:2011.14993,
   https://arxiv.org/abs/2011.14993v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14993.PathCycle
public import Papers.arxiv_2011_14993.SunletBroadcast

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Broadcast Domination Number of Extended Sunlet Graphs of Arbitrary Degree

This module formalizes the broadcast domination theory of extended sunlet graphs $S_m^n$
(`extSunletGraph m n`) for $m \ge 3$ and $n \ge 1$ from Section 5 of Sivakorn Sanguanmoo,
*Domination broadcast: A case study on a combination of cycle graph and sunlet graph*
(`arXiv:2011.14993v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_14993.IsBaseUniqueOptimal`,
  `Papers.arxiv_2011_14993.IsBaseStationOptimal`,
  `Papers.arxiv_2011_14993.HasBranchUniqueReception`,
  `Papers.arxiv_2011_14993.IsValidPhiState`,
  `Papers.arxiv_2011_14993.nonBaseBaseSenders`:
  optimal broadcast classes `B` and `A'`, branch-level unique signal reception, invariance `V`,
  and the count `f(x)` of base vertices receiving a signal from a pendant vertex.
- `Papers.arxiv_2011_14993.contractCycleIdx`,
  `Papers.arxiv_2011_14993.contractExtSunletBranch`,
  `Papers.arxiv_2011_14993.le_broadcastCost_of_nonBase_eq_baseDist`,
  `Papers.arxiv_2011_14993.not_exists_nonBase_eq_baseDist_of_two_lt`:
  1-Lipschitz branch contraction from `extSunletGraph m n` (`4 ≤ m`) onto
  `extSunletGraph (m - 1) n`, the path-plus-contraction cost lower bound
  `⌈(n + 1) / 3⌉ + γ_b(S_{m-1}^n) ≤ broadcastCost x`, and impossibility of boundary-strength
  pendant-to-base stations when `2 < n`.
- `Papers.arxiv_2011_14993.phiShiftBranch`,
  `Papers.arxiv_2011_14993.exists_phiShiftBranch_step`,
  `Papers.arxiv_2011_14993.exists_isValidPhiState_and_isBaseStationOptimal`,
  `Papers.arxiv_2011_14993.exists_isBaseStationOptimal`:
  the branch-shifting transformation `Φ` replacing an interior pendant station by a base station
  plus a standard path broadcast on the outer tail while preserving optimality and invariance `V`,
  together with nonemptiness of `A'`.
- `Papers.arxiv_2011_14993.apply_inl_lt_of_two_le_card_baseStations`:
  strict bound `x' (.inl i₀) < n` on every active base station when at least two base stations
  are active.
- `Papers.arxiv_2011_14993.intCeilDivThree`,
  `Papers.arxiv_2011_14993.sunletBranchAux`,
  `Papers.arxiv_2011_14993.sunletBranchAux_pair_le`,
  `Papers.arxiv_2011_14993.sunletBranchAux_one_add_le`,
  `Papers.arxiv_2011_14993.sunletExtremalG`,
  `Papers.arxiv_2011_14993.sunletExtremalG_le_add_two`:
  discrete convexity and parity-step monotonicity of the auxiliary ceiling sums `F` and `G` over
  `ℤ`.
- `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_eq_natRadius`,
  `Papers.arxiv_2011_14993.isOptimalBroadcast_extSunletGraph_single_inl`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_six_zero_ne`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_one_two_ne`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_six_three`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_seven_four`:
  exact evaluation `γ_b(S_m^n) = n + ⌊m / 2⌋ = rad(S_m^n)` for all `3 ≤ m` and `1 ≤ n`,
  single-station optimality at every base vertex, sharpness counterexamples for `1 ≤ n` and
  `3 ≤ m`, and concrete benchmarks on `S_6^3` and `S_7^4`.

## Source correspondence

- Section 5, Theorem 4 & Figures 23, 29–30 (lines 405–427, 636–664):
  `IsBaseUniqueOptimal`, `IsBaseStationOptimal`, `broadcastNumber_extSunletGraph`,
  `broadcastNumber_extSunletGraph_eq_natRadius`, `isOptimalBroadcast_extSunletGraph_single_inl`,
  `broadcastNumber_extSunletGraph_six_three`, and `broadcastNumber_extSunletGraph_seven_four`.
- Section 5, Claim 2 (lines 428–449): `contractCycleIdx`, `contractExtSunletBranch`,
  `le_broadcastCost_of_nonBase_eq_baseDist`, and `not_exists_nonBase_eq_baseDist_of_two_lt`.
- Section 5, Claim 3, algorithm `Φ`, invariance `V` & Figures 24–26 (lines 450–505):
  `HasBranchUniqueReception`, `IsValidPhiState`, `nonBaseBaseSenders`, `phiShiftBranch`,
  `exists_phiShiftBranch_step`, `exists_isValidPhiState_and_isBaseStationOptimal`, and
  `exists_isBaseStationOptimal`.
- Section 5, Claim 4 & Figures 27–28 (lines 511–536):
  `apply_inl_lt_of_two_le_card_baseStations`.
- Section 5, Claims 5–6 & Case 1 / Case 2 elimination (lines 538–652):
  `intCeilDivThree`, `sunletBranchAux`, `sunletBranchAux_pair_le`, `sunletBranchAux_one_add_le`,
  `sunletExtremalG`, and `sunletExtremalG_le_add_two`.

## Formalization Notes

None in the main theorem statement (`γ_b(S_m^n) = n + ⌊m / 2⌋` for `1 ≤ n` and `3 ≤ m`). Minor
notational slips inside the prose proof (such as writing `x = (m - 3k + 1) / 2` in place of
`x = (m - 3k + 2) / 2` on line 594 and `p_{i_0} > n` for the negation `p_{i_0} ≥ n` on line 527)
are formalized with their exact intended expressions (`(m - 3 * k + 2) / 2` and `n ≤ p_{i_0}`).
-/

@[expose] public section

namespace Papers.arxiv_2011_14993

/-! ### Optimal broadcast classes `B`, `A'`, invariance `V`, and pendant-to-base counter `f(x)` -/

section OptimalClassesAndInvariance

/-- Class `B` of optimal dominating broadcasts on `extSunletGraph m n` in which every base vertex
`.inl i` receives a signal from a unique broadcast station. -/
def IsBaseUniqueOptimal (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) : Prop :=
  IsOptimalBroadcast (extSunletGraph m n) x ∧
    ∀ i : Fin m, ∃! v, ReceivesSignal (extSunletGraph m n) x v (.inl i)

theorem isBaseUniqueOptimal_def (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    IsBaseUniqueOptimal m n x =
      (IsOptimalBroadcast (extSunletGraph m n) x ∧
        ∀ i : Fin m, ∃! v, ReceivesSignal (extSunletGraph m n) x v (.inl i)) := rfl

@[simp, grind =]
theorem isBaseUniqueOptimal_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} :
    IsBaseUniqueOptimal m n x ↔
      IsOptimalBroadcast (extSunletGraph m n) x ∧
        ∀ i : Fin m, ∃! v, ReceivesSignal (extSunletGraph m n) x v (.inl i) := Iff.rfl

theorem IsBaseUniqueOptimal.isOptimalBroadcast {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ}
    (hx : IsBaseUniqueOptimal m n x) : IsOptimalBroadcast (extSunletGraph m n) x := hx.1

theorem IsBaseUniqueOptimal.isDominatingBroadcast {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ}
    (hx : IsBaseUniqueOptimal m n x) : IsDominatingBroadcast (extSunletGraph m n) x :=
  hx.1.isDominatingBroadcast

theorem IsBaseUniqueOptimal.eq_of_receivesSignal_inl {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ}
    (hx : IsBaseUniqueOptimal m n x) {v₁ v₂ : Fin m ⊕ Fin m × Fin n} {i : Fin m}
    (h₁ : ReceivesSignal (extSunletGraph m n) x v₁ (.inl i))
    (h₂ : ReceivesSignal (extSunletGraph m n) x v₂ (.inl i)) : v₁ = v₂ :=
  (hx.2 i).unique h₁ h₂

/-- Class `A'` of optimal dominating broadcasts in `B` for which every station sending a signal to
any base vertex `.inl i` is itself a base vertex. -/
def IsBaseStationOptimal (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) : Prop :=
  IsBaseUniqueOptimal m n x ∧
    ∀ v (i : Fin m), ReceivesSignal (extSunletGraph m n) x v (.inl i) → ∃ j : Fin m, v = .inl j

theorem isBaseStationOptimal_def (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    IsBaseStationOptimal m n x =
      (IsBaseUniqueOptimal m n x ∧
        ∀ v (i : Fin m), ReceivesSignal (extSunletGraph m n) x v (.inl i) →
          ∃ j : Fin m, v = .inl j) := rfl

@[simp, grind =]
theorem isBaseStationOptimal_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} :
    IsBaseStationOptimal m n x ↔
      IsBaseUniqueOptimal m n x ∧
        ∀ v (i : Fin m), ReceivesSignal (extSunletGraph m n) x v (.inl i) →
          ∃ j : Fin m, v = .inl j := Iff.rfl

/-- Branch-level unique reception: every vertex `u` on branch `i` (`extSunletBranch u = i`)
receives a broadcast signal from a unique station. -/
def HasBranchUniqueReception (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) (i : Fin m) : Prop :=
  ∀ u, extSunletBranch u = i → ∃! v, ReceivesSignal (extSunletGraph m n) x v u

theorem hasBranchUniqueReception_def (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) (i : Fin m) :
    HasBranchUniqueReception m n x i =
      ∀ u, extSunletBranch u = i → ∃! v, ReceivesSignal (extSunletGraph m n) x v u := rfl

@[simp, grind =]
theorem hasBranchUniqueReception_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} {i : Fin m} :
    HasBranchUniqueReception m n x i ↔
      ∀ u, extSunletBranch u = i → ∃! v, ReceivesSignal (extSunletGraph m n) x v u := Iff.rfl

/-- Combined state `x ∈ B` plus invariance `V`: every branch `i` whose own vertices send no signal
to `.inl i` (i.e. `x (.inl i) = 0` and no pendant `.inr (i, j)` reaches `.inl i`) retains unique
signal reception at all of its vertices. -/
def IsValidPhiState (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) : Prop :=
  IsBaseUniqueOptimal m n x ∧
    ∀ i : Fin m, x (.inl i) = 0 →
      (∀ j : Fin n, ¬ReceivesSignal (extSunletGraph m n) x (.inr (i, j)) (.inl i)) →
      HasBranchUniqueReception m n x i

theorem isValidPhiState_def (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    IsValidPhiState m n x =
      (IsBaseUniqueOptimal m n x ∧
        ∀ i : Fin m, x (.inl i) = 0 →
          (∀ j : Fin n, ¬ReceivesSignal (extSunletGraph m n) x (.inr (i, j)) (.inl i)) →
          HasBranchUniqueReception m n x i) := rfl

@[simp, grind =]
theorem isValidPhiState_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} :
    IsValidPhiState m n x ↔
      IsBaseUniqueOptimal m n x ∧
        ∀ i : Fin m, x (.inl i) = 0 →
          (∀ j : Fin n, ¬ReceivesSignal (extSunletGraph m n) x (.inr (i, j)) (.inl i)) →
          HasBranchUniqueReception m n x i := Iff.rfl

/-- Every optimal and efficient broadcast on `extSunletGraph m n` belongs to `B` and satisfies
invariance `V`. -/
theorem isValidPhiState_of_isOptimalBroadcast_isEfficientBroadcast {m n : ℕ}
    {x : Fin m ⊕ Fin m × Fin n → ℕ}
    (hopt : IsOptimalBroadcast (extSunletGraph m n) x)
    (heff : IsEfficientBroadcast (extSunletGraph m n) x) : IsValidPhiState m n x :=
  ⟨⟨hopt, fun i ↦ heff (.inl i)⟩, fun _ _ _ u _ ↦ heff u⟩

/-- Every finite extended sunlet graph `extSunletGraph m n` admits an element of `B` satisfying
invariance `V`. -/
theorem exists_isValidPhiState (m n : ℕ) : ∃ x, IsValidPhiState m n x := by
  obtain ⟨x, hopt, heff⟩ := exists_isEfficientBroadcast_isOptimalBroadcast (extSunletGraph m n)
  exact ⟨x, isValidPhiState_of_isOptimalBroadcast_isEfficientBroadcast hopt heff⟩

/-- Every finite extended sunlet graph `extSunletGraph m n` admits an element of `B`. -/
theorem exists_isBaseUniqueOptimal (m n : ℕ) : ∃ x, IsBaseUniqueOptimal m n x :=
  let ⟨x, hx⟩ := exists_isValidPhiState m n; ⟨x, hx.1⟩

/-- The number `f(x)` of base vertices `.inl i` in `extSunletGraph m n` that receive a broadcast
signal from at least one pendant vertex `.inr p`. -/
noncomputable def nonBaseBaseSenders (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin m ↦
    ∃ p : Fin m × Fin n, ReceivesSignal (extSunletGraph m n) x (.inr p) (.inl i))).card

theorem nonBaseBaseSenders_eq_zero_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} :
    nonBaseBaseSenders m n x = 0 ↔
      ∀ (p : Fin m × Fin n) (i : Fin m),
        ¬ReceivesSignal (extSunletGraph m n) x (.inr p) (.inl i) := by
  classical
  simp only [nonBaseBaseSenders, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left, not_exists]
  exact forall_comm

/-- An element `x ∈ B` belongs to `A'` if and only if `nonBaseBaseSenders m n x = 0`. -/
theorem IsBaseUniqueOptimal.isBaseStationOptimal_iff_nonBaseBaseSenders_eq_zero {m n : ℕ}
    {x : Fin m ⊕ Fin m × Fin n → ℕ} (hx : IsBaseUniqueOptimal m n x) :
    IsBaseStationOptimal m n x ↔ nonBaseBaseSenders m n x = 0 := by
  rw [isBaseStationOptimal_iff, and_iff_right hx, nonBaseBaseSenders_eq_zero_iff]
  refine ⟨fun h p i hrec ↦ ?_, fun h v i hrec ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (.inr p) i hrec; cases hj
  · rcases v with j | p
    · exact ⟨j, rfl⟩
    · exact False.elim (h p i hrec)

end OptimalClassesAndInvariance

/-! ### Cycle and branch contraction (`4 ≤ m`) and boundary-strength pendant elimination -/

section BranchContraction

/-- Contraction of `Fin m \ {i₀}` onto `Fin (m - 1)` (`1 ≤ m`) obtained by deleting index `i₀`
and shifting larger indices down by `1`. -/
def contractCycleIdx {m : ℕ} (i₀ : Fin m) (i : {j : Fin m // j ≠ i₀}) : Fin (m - 1) :=
  ⟨if i.1.val < i₀.val then i.1.val else i.1.val - 1, by
    have := i.1.isLt; have := Fin.val_ne_of_ne i.2; split_ifs <;> omega⟩

/-- Inverse expansion of `Fin (m - 1)` into `{j : Fin m // j ≠ i₀}` (`1 ≤ m`). -/
def expandCycleIdx {m : ℕ} (i₀ : Fin m) (k : Fin (m - 1)) : {j : Fin m // j ≠ i₀} :=
  ⟨⟨if k.val < i₀.val then k.val else k.val + 1, by
    have := k.isLt; have := i₀.isLt; split_ifs <;> omega⟩, by
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; split_ifs at hval <;> omega⟩

/-- Equivalence `{j : Fin m // j ≠ i₀} ≃ Fin (m - 1)` deleting vertex `i₀` from the `m`-cycle. -/
def contractCycleEquiv {m : ℕ} (i₀ : Fin m) : {j : Fin m // j ≠ i₀} ≃ Fin (m - 1) where
  toFun := contractCycleIdx i₀
  invFun := expandCycleIdx i₀
  left_inv i := by
    ext; dsimp [contractCycleIdx, expandCycleIdx]
    have := Fin.val_ne_of_ne i.2; split_ifs <;> omega
  right_inv k := by ext; dsimp [contractCycleIdx, expandCycleIdx]; split_ifs <;> omega

/-- Deleting `i₀` from `Fin m` does not increase `cycleDist` between any two remaining vertices. -/
theorem cycleDist_contractCycleIdx_le {m : ℕ} (i₀ : Fin m) (i i' : {j : Fin m // j ≠ i₀}) :
    cycleDist (contractCycleIdx i₀ i) (contractCycleIdx i₀ i') ≤ cycleDist i.1 i'.1 := by
  have := i.1.isLt; have := i'.1.isLt
  have := Fin.val_ne_of_ne i.2; have := Fin.val_ne_of_ne i'.2
  rw [cycleDist_eq_min_pathDist, cycleDist_eq_min_pathDist, pathDist_def, pathDist_def]
  dsimp [contractCycleIdx]; split_ifs <;> omega

/-- Equivalence contracting the complement of `branchSet m n i₀` in `extSunletGraph m n` onto the
vertex type of `extSunletGraph (m - 1) n`. -/
def contractExtSunletBranch {m n : ℕ} (i₀ : Fin m) :
    {v : Fin m ⊕ Fin m × Fin n // extSunletBranch v ≠ i₀} ≃
      (Fin (m - 1) ⊕ Fin (m - 1) × Fin n) where
  toFun v :=
    match hv : v.1 with
    | .inl i => .inl (contractCycleEquiv i₀ ⟨i, by simpa [hv] using v.2⟩)
    | .inr (i, j) => .inr (contractCycleEquiv i₀ ⟨i, by simpa [hv] using v.2⟩, j)
  invFun
    | .inl k => ⟨.inl (contractCycleEquiv i₀ |>.symm k).1, (contractCycleEquiv i₀ |>.symm k).2⟩
    | .inr (k, j) =>
      ⟨.inr ((contractCycleEquiv i₀ |>.symm k).1, j), (contractCycleEquiv i₀ |>.symm k).2⟩
  left_inv v := by
    rcases v with ⟨i | ⟨i, j⟩, hv⟩ <;> ext
    · change (Sum.inl ((contractCycleEquiv i₀).symm (contractCycleEquiv i₀ ⟨i, hv⟩)).1 :
        Fin m ⊕ Fin m × Fin n) = Sum.inl i; simp
    · change (Sum.inr (((contractCycleEquiv i₀).symm (contractCycleEquiv i₀ ⟨i, hv⟩)).1, j) :
        Fin m ⊕ Fin m × Fin n) = Sum.inr (i, j); simp
  right_inv w := by rcases w with k | ⟨k, j⟩ <;> simp

/-- Branch contraction `contractExtSunletBranch i₀` is 1-Lipschitz with respect to `extSunletDist`.
-/
theorem extSunletDist_contractExtSunletBranch_le {m n : ℕ} (i₀ : Fin m)
    (u v : {w : Fin m ⊕ Fin m × Fin n // extSunletBranch w ≠ i₀}) :
    extSunletDist (contractExtSunletBranch i₀ u) (contractExtSunletBranch i₀ v) ≤
      extSunletDist u.1 v.1 := by
  rcases u with ⟨i | ⟨i, j⟩, hu⟩ <;> rcases v with ⟨i' | ⟨i', j'⟩, hv⟩
  · exact cycleDist_contractCycleIdx_le i₀ ⟨i, hu⟩ ⟨i', hv⟩
  · exact Nat.add_le_add_right (cycleDist_contractCycleIdx_le i₀ ⟨i, hu⟩ ⟨i', hv⟩) (j'.val + 1)
  · exact Nat.add_le_add_left (cycleDist_contractCycleIdx_le i₀ ⟨i, hu⟩ ⟨i', hv⟩) (j.val + 1)
  · change extSunletDist (.inr (contractCycleEquiv i₀ ⟨i, hu⟩, j))
        (.inr (contractCycleEquiv i₀ ⟨i', hv⟩, j')) ≤ extSunletDist (.inr (i, j)) (.inr (i', j'))
    simp only [extSunletDist_inr_inr]
    have heq_iff : contractCycleEquiv i₀ ⟨i, hu⟩ = contractCycleEquiv i₀ ⟨i', hv⟩ ↔ i = i' := by
      rw [(contractCycleEquiv i₀).apply_eq_iff_eq, Subtype.ext_iff]
    by_cases hii' : i = i'
    · simp [hii']
    · have hcne : contractCycleEquiv i₀ ⟨i, hu⟩ ≠ contractCycleEquiv i₀ ⟨i', hv⟩ :=
        mt heq_iff.mp hii'
      have hc : cycleDist (contractCycleEquiv i₀ ⟨i, hu⟩) (contractCycleEquiv i₀ ⟨i', hv⟩) ≤
          cycleDist i i' := cycleDist_contractCycleIdx_le i₀ ⟨i, hu⟩ ⟨i', hv⟩
      simp only [hii', hcne, ↓reduceIte]; omega

private def fullBranchEmb {m : ℕ} (n : ℕ) (i₀ : Fin m) (t : Fin (n + 1)) :
    Fin m ⊕ Fin m × Fin n :=
  if ht : t.val = 0 then .inl i₀ else .inr (i₀, ⟨t.val - 1, by omega⟩)

private lemma extSunletBranch_fullBranchEmb {m : ℕ} (n : ℕ) (i₀ : Fin m) (t : Fin (n + 1)) :
    extSunletBranch (fullBranchEmb n i₀ t) = i₀ := by dsimp [fullBranchEmb]; split_ifs <;> rfl

private lemma extSunletDist_fullBranchEmb {m n : ℕ} (i₀ : Fin m) (t₁ t₂ : Fin (n + 1)) :
    extSunletDist (fullBranchEmb n i₀ t₁) (fullBranchEmb n i₀ t₂) = pathDist t₁.val t₂.val := by
  dsimp [fullBranchEmb]; split_ifs <;>
    simp only [extSunletDist_inl_inl, extSunletDist_inl_inr, extSunletDist_inr_inl,
      extSunletDist_inr_inr, cycleDist_self, ↓reduceIte, pathDist_def] <;> omega

private lemma exists_fullBranchEmb_eq {m n : ℕ} (i₀ : Fin m) {v : Fin m ⊕ Fin m × Fin n}
    (hv : extSunletBranch v = i₀) : ∃ t₀ : Fin (n + 1), fullBranchEmb n i₀ t₀ = v := by
  rcases v with i | ⟨i, j⟩ <;> obtain rfl : i = i₀ := hv
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨j.val + 1, by omega⟩, by simp [fullBranchEmb]⟩

/-- Path-plus-contraction lower bound (`4 ≤ m`): if a dominating broadcast `x` on
`extSunletGraph m n` has unique base reception and contains a pendant station `M = .inr (i₀, jM)`
sending a signal to `.inl i₀` with boundary strength `x M = jM.val + 1`, then no signal crosses the
cycle edges incident to `.inl i₀`, forcing
`((n + 1) + 2) / 3 + broadcastNumber (extSunletGraph (m - 1) n) ≤ broadcastCost x`. -/
theorem le_broadcastCost_of_nonBase_eq_baseDist {m n : ℕ} (hm : 4 ≤ m)
    {x : Fin m ⊕ Fin m × Fin n → ℕ}
    (hdom : IsDominatingBroadcast (extSunletGraph m n) x)
    (huniq : ∀ i : Fin m, ∃! v, ReceivesSignal (extSunletGraph m n) x v (.inl i))
    {i₀ : Fin m} {jM : Fin n}
    (hrecM : ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) (.inl i₀))
    (hstrM : x (.inr (i₀, jM)) = jM.val + 1) :
    ((n + 1) + 2) / 3 + broadcastNumber (extSunletGraph (m - 1) n) ≤ broadcastCost x := by
  classical
  have hm3 : 3 ≤ m := by omega
  have hm1 : 3 ≤ m - 1 := by omega
  let S₀ := Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀)
  let S₁ := Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v ≠ i₀)
  have hpart : (∑ v ∈ S₀, x v) + (∑ v ∈ S₁, x v) = broadcastCost x := by
    rw [broadcastCost_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀)]
  have hS₀_dom : ∀ t : Fin (n + 1), ∃ v ∈ S₀,
      ReceivesSignal (extSunletGraph m n) x v (fullBranchEmb n i₀ t) := by
    intro t
    let w := fullBranchEmb n i₀ t
    obtain ⟨v, hvw⟩ := hdom w
    have hv_br : extSunletBranch v = i₀ := by
      by_contra hne
      have hne' : extSunletBranch v ≠ extSunletBranch w := by
        rw [extSunletBranch_fullBranchEmb]; exact hne
      have hv_i0 : ReceivesSignal (extSunletGraph m n) x v (.inl i₀) := by
        simpa [w, extSunletBranch_fullBranchEmb] using (hvw.inl_extSunletBranch_of_ne hm3 hne').2
      have hvM : v = .inr (i₀, jM) := (huniq i₀).unique hv_i0 hrecM
      exact hne (hvM ▸ rfl)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_br⟩, hvw⟩
  have hS₀_le : ((n + 1) + 2) / 3 ≤ ∑ v ∈ S₀, x v := by
    refine div_three_le_sum_of_pathDist_domination (fullBranchEmb n i₀) S₀ (fun v hv ↦ ?_) hS₀_dom
    obtain ⟨t₀, rfl⟩ := exists_fullBranchEmb_eq i₀ (Finset.mem_filter.mp hv).2
    exact ⟨t₀, fun t _ ↦ by rw [dist_extSunletGraph hm3, extSunletDist_fullBranchEmb]⟩
  let y : Fin (m - 1) ⊕ Fin (m - 1) × Fin n → ℕ :=
    fun w ↦ x ((contractExtSunletBranch i₀).symm w).1
  have hy_cost : broadcastCost y = ∑ v ∈ S₁, x v := by
    rw [broadcastCost_def, ← (contractExtSunletBranch i₀).sum_comp]
    dsimp [y]; simp only [Equiv.symm_apply_apply]
    refine Finset.sum_bij (fun (u : {v // extSunletBranch v ≠ i₀}) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hy_dom : IsDominatingBroadcast (extSunletGraph (m - 1) n) y := by
    rw [isDominatingBroadcast_iff]; intro w
    let u := (contractExtSunletBranch i₀).symm w
    obtain ⟨v, hvu⟩ := hdom u.1
    have hv_ne : extSunletBranch v ≠ i₀ := by
      intro hv0
      have hne_br : extSunletBranch v ≠ extSunletBranch u.1 := hv0 ▸ u.2.symm
      obtain ⟨hv_i0, hv_ubr⟩ := hvu.inl_extSunletBranch_of_ne hm3 hne_br
      rw [hv0] at hv_i0
      have hvM : v = .inr (i₀, jM) := (huniq i₀).unique hv_i0 hrecM
      rw [hvM] at hv_ubr
      have hd := hv_ubr.extSunletDist_le hm3
      rw [hstrM, extSunletDist_inl_inr] at hd; dsimp only at hd
      exact u.2 (cycleDist_eq_zero_iff.mp (by omega))
    let vSub : {z // extSunletBranch z ≠ i₀} := ⟨v, hv_ne⟩
    refine ⟨contractExtSunletBranch i₀ vSub, ?_⟩
    rw [receivesSignal_iff, edist_extSunletGraph hm1, Nat.cast_le]
    dsimp [y]; rw [Equiv.symm_apply_apply]
    have hlip := extSunletDist_contractExtSunletBranch_le i₀ u vSub
    rw [Equiv.apply_symm_apply _ w] at hlip
    exact ⟨hvu.pos, hlip.trans (hvu.extSunletDist_le hm3)⟩
  have hS₁_le : broadcastNumber (extSunletGraph (m - 1) n) ≤ ∑ v ∈ S₁, x v := by
    rw [← hy_cost]; exact broadcastNumber_le_of_isDominatingBroadcast hy_dom
  omega

/-- When `4 ≤ m`, `2 < n`, and `γ_b(S_{m-1}^n) = n + (m - 1) / 2`, no broadcast `x ∈ B` can have a
pendant station `.inr (i₀, jM)` sending a signal to `.inl i₀` with strength equal to its base
distance `jM.val + 1`. -/
theorem not_exists_nonBase_eq_baseDist_of_two_lt {m n : ℕ} (hm : 4 ≤ m) (hn : 2 < n)
    (hih : broadcastNumber (extSunletGraph (m - 1) n) = n + (m - 1) / 2)
    {x : Fin m ⊕ Fin m × Fin n → ℕ} (hx : IsBaseUniqueOptimal m n x) :
    ¬∃ (i₀ : Fin m) (jM : Fin n),
      ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) (.inl i₀) ∧
        x (.inr (i₀, jM)) = jM.val + 1 := by
  rintro ⟨i₀, jM, hrec, hstr⟩
  have hlow := le_broadcastCost_of_nonBase_eq_baseDist hm hx.isDominatingBroadcast hx.2 hrec hstr
  have hcost : broadcastCost x ≤ m / 2 + n :=
    hx.isOptimalBroadcast.broadcastCost_eq.le.trans (broadcastNumber_extSunletGraph_le (by omega))
  rw [hih] at hlow; omega

/-- Companion boundary-station bound (`4 ≤ m`): if some `x ∈ B` has a pendant station
`.inr (i₀, jM)` reaching `.inl i₀` with `x (.inr (i₀, jM)) = jM.val + 1` and
`γ_b(S_{m-1}^n) = n + (m - 1) / 2`, then `n + m / 2 ≤ broadcastNumber (extSunletGraph m n)`. -/
theorem le_broadcastNumber_of_exists_nonBase_eq_baseDist {m n : ℕ} (hm : 4 ≤ m)
    (hih : broadcastNumber (extSunletGraph (m - 1) n) = n + (m - 1) / 2)
    {x : Fin m ⊕ Fin m × Fin n → ℕ} (hx : IsBaseUniqueOptimal m n x)
    {i₀ : Fin m} {jM : Fin n}
    (hrec : ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) (.inl i₀))
    (hstr : x (.inr (i₀, jM)) = jM.val + 1) :
    n + m / 2 ≤ broadcastNumber (extSunletGraph m n) := by
  have hlow := le_broadcastCost_of_nonBase_eq_baseDist hm hx.isDominatingBroadcast hx.2 hrec hstr
  rw [hih, hx.isOptimalBroadcast.broadcastCost_eq] at hlow; omega

end BranchContraction

/-! ### Branch-shifting transformation `Φ`, invariance `V`, and nonemptiness of `A'` -/

section PhiAlgorithm

/-- Single-branch transformation `Φ`: replaces all stations on branch `i₀` of `extSunletGraph m n`
by a base station at `.inl i₀` of strength `d` together with `standardPathBroadcast (n - d)` on the
outer `n - d` pendant vertices `{.inr (i₀, j) | d ≤ j.val}`, leaving all other branches unchanged.
-/
def phiShiftBranch {m n : ℕ} (i₀ : Fin m) (d : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    Fin m ⊕ Fin m × Fin n → ℕ
  | .inl i => if i = i₀ then d else x (.inl i)
  | .inr (i, j) =>
    if i = i₀ then
      if h : d ≤ j.val then standardPathBroadcast (n - d) ⟨j.val - d, by have := j.isLt; omega⟩
      else 0
    else x (.inr (i, j))

@[simp, grind =]
theorem phiShiftBranch_inl_same {m n : ℕ} (i₀ : Fin m) (d : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    phiShiftBranch i₀ d x (.inl i₀) = d := by simp [phiShiftBranch]

theorem phiShiftBranch_of_ne {m n : ℕ} {i₀ : Fin m} (d : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ)
    {v : Fin m ⊕ Fin m × Fin n} (hv : extSunletBranch v ≠ i₀) :
    phiShiftBranch i₀ d x v = x v := by
  rcases v with i | ⟨i, j⟩ <;> { have hne : i ≠ i₀ := hv; simp [phiShiftBranch, hne] }

private lemma phiShiftBranch_inr_same_le_val {m n : ℕ} (i₀ : Fin m) {d : ℕ} (hd : 1 ≤ d)
    (x : Fin m ⊕ Fin m × Fin n → ℕ) (j : Fin n) :
    phiShiftBranch i₀ d x (.inr (i₀, j)) ≤ j.val := by
  have hj := j.isLt; dsimp [phiShiftBranch]; simp only [↓reduceIte]
  split_ifs with hdj
  · rcases Nat.eq_zero_or_pos (standardPathBroadcast (n - d) ⟨j.val - d, by omega⟩) with hz | hpos
    · omega
    · have hle := standardPathBroadcast_le_val_add_one hpos; dsimp only at hle; omega
  · exact Nat.zero_le _

private lemma not_receivesSignal_phiShiftBranch_inr_same_inl {m n : ℕ} (hm : 3 ≤ m)
    (i₀ : Fin m) {d : ℕ} (hd : 1 ≤ d) (x : Fin m ⊕ Fin m × Fin n → ℕ) (j : Fin n) :
    ¬ReceivesSignal (extSunletGraph m n) (phiShiftBranch i₀ d x) (.inr (i₀, j)) (.inl i₀) := by
  intro hrec
  have hd_le := hrec.extSunletDist_le hm
  have hval := phiShiftBranch_inr_same_le_val i₀ hd x j
  rw [extSunletDist_inl_inr, cycleDist_self] at hd_le; dsimp only at hd_le; omega

private lemma not_receivesSignal_phiShiftBranch_inr_same_other_branch {m n : ℕ} (hm : 3 ≤ m)
    (i₀ : Fin m) {d : ℕ} (hd : 1 ≤ d) (x : Fin m ⊕ Fin m × Fin n → ℕ) (j : Fin n)
    {u : Fin m ⊕ Fin m × Fin n} (hu : extSunletBranch u ≠ i₀) :
    ¬ReceivesSignal (extSunletGraph m n) (phiShiftBranch i₀ d x) (.inr (i₀, j)) u := by
  intro hrec
  have hne : extSunletBranch (.inr (i₀, j)) ≠ extSunletBranch u := hu.symm
  exact not_receivesSignal_phiShiftBranch_inr_same_inl hm i₀ hd x j
    ((hrec.inl_extSunletBranch_of_ne hm hne).1)

private lemma receivesSignal_phiShiftBranch_inl_iff_inr_of_ne {m n : ℕ} (hm : 3 ≤ m)
    {x : Fin m ⊕ Fin m × Fin n → ℕ} {i₀ : Fin m} {jM : Fin n}
    (hgt : jM.val + 1 < x (.inr (i₀, jM)))
    {u : Fin m ⊕ Fin m × Fin n} (hu : extSunletBranch u ≠ i₀) :
    ReceivesSignal (extSunletGraph m n)
        (phiShiftBranch i₀ (x (.inr (i₀, jM)) - (jM.val + 1)) x) (.inl i₀) u ↔
      ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) u := by
  rw [receivesSignal_iff, receivesSignal_iff, edist_extSunletGraph hm, edist_extSunletGraph hm,
    Nat.cast_le, Nat.cast_le, phiShiftBranch_inl_same]
  rcases u with i | ⟨i, j⟩
  · simp only [extSunletDist_inl_inl, extSunletDist_inl_inr]; omega
  · have hne : i ≠ i₀ := hu
    simp only [extSunletDist_inr_inl, extSunletDist_inr_inr, hne, ↓reduceIte]; omega

private lemma sum_branch_phiShiftBranch {m n : ℕ} (i₀ : Fin m) (d : ℕ)
    (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀),
      phiShiftBranch i₀ d x v) = d + ((n - d) + 2) / 3 := by
  let inrMap : Fin n → Fin m ⊕ Fin m × Fin n := fun j ↦ .inr (i₀, j)
  have hfilter :
      Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀) =
        insert (.inl i₀) (Finset.univ.image inrMap) := by
    ext (i | ⟨i, j⟩)
    · simp [inrMap]
    · simp only [inrMap, Finset.mem_filter, Finset.mem_univ, true_and, extSunletBranch_inr,
        Finset.mem_insert, reduceCtorEq, Finset.mem_image, Sum.inr.injEq, Prod.mk.injEq, false_or]
      exact ⟨fun h ↦ ⟨j, h.symm, rfl⟩, fun ⟨j', hi, hj⟩ ↦ by subst hi hj; rfl⟩
  have hnotmem : (.inl i₀ : Fin m ⊕ Fin m × Fin n) ∉ Finset.univ.image inrMap := by simp [inrMap]
  have hinj : Function.Injective inrMap := fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  rw [hfilter, Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    phiShiftBranch_inl_same]
  congr 1
  rw [← ceil_div_three_eq, ← broadcastCost_standardPathBroadcast (n - d), broadcastCost_def]
  let J := Finset.univ.filter (fun j : Fin n ↦ d ≤ j.val)
  have hsub : (∑ j : Fin n, phiShiftBranch i₀ d x (.inr (i₀, j))) =
      ∑ j ∈ J, phiShiftBranch i₀ d x (.inr (i₀, j)) := by
    refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_).symm
    have hlt : ¬(d ≤ j.val) := fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
    dsimp [phiShiftBranch]; simp [hlt]
  have hsplit :
      (∑ j : Fin n, phiShiftBranch i₀ d x (.inr (i₀, j))) =
        ∑ j ∈ J.attach, standardPathBroadcast (n - d)
          ⟨j.1.val - d, by have := j.1.isLt; have := (Finset.mem_filter.mp j.2).2; omega⟩ := by
    rw [hsub, ← Finset.sum_attach (s := J) (f := fun j ↦ phiShiftBranch i₀ d x (.inr (i₀, j)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : d ≤ j.1.val := (Finset.mem_filter.mp j.2).2
    dsimp [phiShiftBranch]; simp [hdj]
  rw [hsplit]
  refine Finset.sum_bij
    (fun j _ ↦ (⟨j.1.val - d, by
      have := j.1.isLt; have := (Finset.mem_filter.mp j.2).2; omega⟩ : Fin (n - d)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ by
      have := (Finset.mem_filter.mp j₁.2).2; have := (Finset.mem_filter.mp j₂.2).2
      have hv := congrArg Fin.val h; dsimp only at hv; exact Subtype.ext (Fin.ext (by omega)))
    (fun r _ ↦ ⟨⟨⟨d + r.val, by have := r.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
      Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩) (fun _ _ ↦ rfl)

/-- Single-step `Φ` reduction lemma (`3 ≤ m`): if `x` satisfies `IsValidPhiState m n x` and has a
pendant station `M = .inr (i₀, jM)` sending a signal to `.inl i₀` with strict excess strength
`jM.val + 1 < x M`, then `x' := phiShiftBranch i₀ (x M - (jM.val + 1)) x` also satisfies
`IsValidPhiState m n x'` and strictly decreases `nonBaseBaseSenders m n`. -/
theorem exists_phiShiftBranch_step {m n : ℕ} (hm : 3 ≤ m)
    {x : Fin m ⊕ Fin m × Fin n → ℕ} (hx : IsValidPhiState m n x)
    {i₀ : Fin m} {jM : Fin n}
    (hrecM : ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) (.inl i₀))
    (hgt : jM.val + 1 < x (.inr (i₀, jM))) :
    let d := x (.inr (i₀, jM)) - (jM.val + 1)
    IsValidPhiState m n (phiShiftBranch i₀ d x) ∧
      nonBaseBaseSenders m n (phiShiftBranch i₀ d x) < nonBaseBaseSenders m n x := by
  classical
  let M : Fin m ⊕ Fin m × Fin n := .inr (i₀, jM)
  let k : ℕ := jM.val + 1
  let s : ℕ := x M
  let d : ℕ := s - k
  have hd : 1 ≤ d := by dsimp [d, s, k, M]; omega
  let x' := phiShiftBranch i₀ d x
  change IsValidPhiState m n x' ∧ nonBaseBaseSenders m n x' < nonBaseBaseSenders m n x
  have honly_M_inl_i0 : ∀ v, ReceivesSignal (extSunletGraph m n) x v (.inl i₀) → v = M :=
    fun v hv ↦ hx.1.eq_of_receivesSignal_inl hv hrecM
  have hno_cross_into_i0 : ∀ {v u : Fin m ⊕ Fin m × Fin n},
      extSunletBranch v ≠ i₀ → extSunletBranch u = i₀ →
        ¬ReceivesSignal (extSunletGraph m n) x v u := by
    intro v u hv hu hrec
    have hv_i0 : ReceivesSignal (extSunletGraph m n) x v (.inl i₀) := by
      simpa [hu] using (hrec.inl_extSunletBranch_of_ne hm (hu ▸ hv)).2
    exact hv ((honly_M_inl_i0 v hv_i0) ▸ rfl)
  have honly_M_out_i0 : ∀ {v u : Fin m ⊕ Fin m × Fin n},
      extSunletBranch v = i₀ → extSunletBranch u ≠ i₀ →
        ReceivesSignal (extSunletGraph m n) x v u → v = M := by
    intro v u hv hu hrec
    have hv_i0 : ReceivesSignal (extSunletGraph m n) x v (.inl i₀) := by
      simpa [hv] using (hrec.inl_extSunletBranch_of_ne hm (hv.symm ▸ hu).symm).1
    exact honly_M_inl_i0 v hv_i0
  have hsenders_inl : ∀ {u : Fin m ⊕ Fin m × Fin n}, extSunletBranch u ≠ i₀ →
      (ReceivesSignal (extSunletGraph m n) x' (.inl i₀) u ↔
        ReceivesSignal (extSunletGraph m n) x M u) :=
    fun hu ↦ receivesSignal_phiShiftBranch_inl_iff_inr_of_ne hm hgt hu
  have hsenders_ne : ∀ {v u : Fin m ⊕ Fin m × Fin n}, extSunletBranch v ≠ i₀ →
      (ReceivesSignal (extSunletGraph m n) x' v u ↔
        ReceivesSignal (extSunletGraph m n) x v u) := by
    intro v u hv; dsimp [x']
    rw [receivesSignal_iff, receivesSignal_iff, phiShiftBranch_of_ne d x hv]
  have hsenders_other : ∀ {v u : Fin m ⊕ Fin m × Fin n}, extSunletBranch u ≠ i₀ →
      (ReceivesSignal (extSunletGraph m n) x' v u ↔
        if extSunletBranch v = i₀ then v = .inl i₀ ∧ ReceivesSignal (extSunletGraph m n) x M u
        else ReceivesSignal (extSunletGraph m n) x v u) := by
    intro v u hu
    by_cases hv : extSunletBranch v = i₀
    · simp only [hv, ↓reduceIte]
      rcases v with i | ⟨i, j⟩
      · have hi : i = i₀ := hv; subst hi; simp only [true_and]; exact hsenders_inl hu
      · have hi : i = i₀ := hv; subst hi; simp only [reduceCtorEq, false_and, iff_false]
        exact not_receivesSignal_phiShiftBranch_inr_same_other_branch hm i hd x j hu
    · simp only [hv, ↓reduceIte]; exact hsenders_ne hv
  have huniq_lift : ∀ {u : Fin m ⊕ Fin m × Fin n}, extSunletBranch u ≠ i₀ →
      (∃! v, ReceivesSignal (extSunletGraph m n) x v u) →
      (∃! v, ReceivesSignal (extSunletGraph m n) x' v u) := by
    intro u hu ⟨v₀, hv₀, hv₀_uniq⟩
    dsimp only at hv₀ hv₀_uniq
    by_cases hv₀_br : extSunletBranch v₀ = i₀
    · have hv₀M : v₀ = M := honly_M_out_i0 hv₀_br hu hv₀
      refine ⟨.inl i₀, (hsenders_inl hu).mpr (hv₀M ▸ hv₀), fun w hw ↦ ?_⟩
      have hw' := (hsenders_other hu).mp hw
      split_ifs at hw' with hw_br
      · exact hw'.1
      · exact False.elim (hw_br (((hv₀_uniq w hw').trans hv₀M) ▸ rfl))
    · refine ⟨v₀, (hsenders_ne hv₀_br).mpr hv₀, fun w hw ↦ ?_⟩
      have hw' := (hsenders_other hu).mp hw
      split_ifs at hw' with hw_br
      · exact False.elim (hv₀_br ((hv₀_uniq M hw'.2) ▸ rfl))
      · exact hv₀_uniq w hw'
  have hx'_self_i0 : ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inl i₀) := by
    rw [receivesSignal_self_iff]; dsimp [x']; rw [phiShiftBranch_inl_same]; omega
  have hdom' : IsDominatingBroadcast (extSunletGraph m n) x' := by
    rw [isDominatingBroadcast_iff]; intro u
    by_cases hu : extSunletBranch u = i₀
    · rcases u with i | ⟨i, j⟩
      · have hi : i = i₀ := hu; subst hi; exact ⟨.inl i, hx'_self_i0⟩
      · have hi : i = i₀ := hu; subst hi
        by_cases hdj : j.val < d
        · refine ⟨.inl i, ?_⟩
          rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inr_inl,
            cycleDist_self]
          dsimp [x']; rw [phiShiftBranch_inl_same]; omega
        · have hj_lt := j.isLt
          obtain ⟨r₀, hr₀⟩ := isDominatingBroadcast_standardPathBroadcast (n - d)
            ⟨j.val - d, by omega⟩
          have hr₀_lt := r₀.isLt
          let j₀ : Fin n := ⟨d + r₀.val, by omega⟩
          refine ⟨.inr (i, j₀), ?_⟩
          rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inr_inr]
          have hx'j₀ : x' (.inr (i, j₀)) = standardPathBroadcast (n - d) r₀ := by
            dsimp [x', phiShiftBranch, j₀]
            split_ifs with h1 h2
            · congr 1; ext; dsimp; omega
            · omega
            · exact False.elim (h1 rfl)
          rw [hx'j₀]; rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le] at hr₀
          refine ⟨hr₀.1, ?_⟩; simp only [↓reduceIte]
          have hp : pathDist j.val j₀.val = pathDist (j.val - d) r₀.val := by
            dsimp [j₀]; rw [pathDist_def, pathDist_def]; omega
          rw [hp]; exact hr₀.2
    · obtain ⟨v, hv⟩ := hx.1.isDominatingBroadcast u
      by_cases hv_br : extSunletBranch v = i₀
      · exact ⟨.inl i₀, (hsenders_inl hu).mpr ((honly_M_out_i0 hv_br hu hv) ▸ hv)⟩
      · exact ⟨v, (hsenders_ne hv_br).mpr hv⟩
  have hcost_le : broadcastCost x' ≤ broadcastCost x := by
    let S₀ := Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀)
    let S₁ := Finset.univ.filter (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v ≠ i₀)
    have hpart' : (∑ v ∈ S₀, x' v) + (∑ v ∈ S₁, x' v) = broadcastCost x' := by
      rw [broadcastCost_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀)]
    have hpart : (∑ v ∈ S₀, x v) + (∑ v ∈ S₁, x v) = broadcastCost x := by
      rw [broadcastCost_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin m ⊕ Fin m × Fin n ↦ extSunletBranch v = i₀)]
    have hS₁_eq : ∑ v ∈ S₁, x' v = ∑ v ∈ S₁, x v :=
      Finset.sum_congr rfl fun v hv ↦ phiShiftBranch_of_ne d x (Finset.mem_filter.mp hv).2
    have hS₀' : ∑ v ∈ S₀, x' v = d + ((n - d) + 2) / 3 := sum_branch_phiShiftBranch i₀ d x
    let S_rem := S₀.erase M
    have hM_mem : M ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ M, rfl⟩
    have hS₀_split : ∑ v ∈ S₀, x v = s + ∑ v ∈ S_rem, x v := by
      rw [← Finset.add_sum_erase S₀ x hM_mem]
    have htail_dom : ∀ r : Fin (n - (s + k)), ∃ v ∈ S_rem,
        ReceivesSignal (extSunletGraph m n) x v (extSunletTailEmb n i₀ (s + k) r) := by
      intro r
      let w := extSunletTailEmb n i₀ (s + k) r
      obtain ⟨v, hvw⟩ := hx.1.isDominatingBroadcast w
      have hv_br : extSunletBranch v = i₀ := by
        by_contra hne
        exact hno_cross_into_i0 hne (extSunletBranch_extSunletTailEmb n i₀ (s + k) r) hvw
      have hv_ne_M : v ≠ M := by
        intro hvM; rw [hvM] at hvw
        have hd_le : extSunletDist w M ≤ s := hvw.extSunletDist_le hm
        simp only [w, M, extSunletTailEmb_def, extSunletDist_inr_inr, ↓reduceIte,
          pathDist_def] at hd_le
        omega
      exact ⟨v, Finset.mem_erase.mpr ⟨hv_ne_M, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_br⟩⟩,
        hvw⟩
    have hrem_le := div_three_le_sum_of_extSunletTail_domination hm i₀ (s + k) S_rem htail_dom
    have hbranch_le : d + ((n - d) + 2) / 3 ≤ s + ((n - (s + k)) + 2) / 3 := by dsimp [d]; omega
    omega
  have hopt' : IsOptimalBroadcast (extSunletGraph m n) x' :=
    ⟨hdom', le_antisymm (hcost_le.trans hx.1.isOptimalBroadcast.broadcastCost_eq.le)
      (broadcastNumber_le_of_isDominatingBroadcast hdom')⟩
  have hbase_uniq' : ∀ i : Fin m, ∃! v, ReceivesSignal (extSunletGraph m n) x' v (.inl i) := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      refine ⟨.inl i₀, hx'_self_i0, fun v hv ↦ ?_⟩
      dsimp only at hv
      by_cases hv_br : extSunletBranch v = i₀
      · rcases v with i' | ⟨i', j⟩
        · exact congrArg Sum.inl hv_br
        · have hi' : i' = i₀ := hv_br; rw [hi'] at hv
          exact False.elim (not_receivesSignal_phiShiftBranch_inr_same_inl hm i₀ hd x j hv)
      · exact False.elim (hno_cross_into_i0 hv_br rfl ((hsenders_ne hv_br).mp hv))
    · exact huniq_lift (u := .inl i) hi (hx.1.2 i)
  have hvalid' : IsValidPhiState m n x' := by
    refine ⟨⟨hopt', hbase_uniq'⟩, fun i hi_zero hi_nopend u hu_br ↦ ?_⟩
    have hi_ne : i ≠ i₀ := by rintro rfl; simp [x'] at hi_zero; omega
    have hx_zero : x (.inl i) = 0 := by
      simpa [x', phiShiftBranch_of_ne (v := .inl i) d x hi_ne] using hi_zero
    have hx_nopend : ∀ j : Fin n, ¬ReceivesSignal (extSunletGraph m n) x (.inr (i, j)) (.inl i) :=
      fun j hrec ↦ hi_nopend j ((hsenders_ne (v := .inr (i, j)) hi_ne).mpr hrec)
    exact huniq_lift (hu_br ▸ hi_ne) (hx.2 i hx_zero hx_nopend u hu_br)
  have hlt_f : nonBaseBaseSenders m n x' < nonBaseBaseSenders m n x := by
    let F' := Finset.univ.filter (fun i : Fin m ↦
      ∃ p : Fin m × Fin n, ReceivesSignal (extSunletGraph m n) x' (.inr p) (.inl i))
    let F := Finset.univ.filter (fun i : Fin m ↦
      ∃ p : Fin m × Fin n, ReceivesSignal (extSunletGraph m n) x (.inr p) (.inl i))
    change F'.card < F.card
    have hi0_mem : i₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨(i₀, jM), hrecM⟩⟩
    have hsub : F' ⊆ F.erase i₀ := by
      intro i hi
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
      have hi_ne : i ≠ i₀ := by
        intro hi_eq; rw [hi_eq] at hp
        have heq := (hbase_uniq' i₀).unique hp hx'_self_i0; cases heq
      refine Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      have hp' := (hsenders_other (v := .inr p) (u := .inl i) hi_ne).mp hp
      split_ifs at hp' with hp_br
      · cases hp'.1
      · exact ⟨p, hp'⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_lt_of_mem hi0_mem
    omega
  exact ⟨hvalid', hlt_f⟩

/-- Nonemptiness of `A'` with invariance `V` (`3 ≤ m`): if no `x ∈ B` has a pendant station
`.inr (i₀, jM)` sending a signal to `.inl i₀` with boundary strength
`x (.inr (i₀, jM)) = jM.val + 1`, then iterating `Φ` from an optimal efficient broadcast yields `x'`
satisfying both `IsValidPhiState m n x'` and `IsBaseStationOptimal m n x'`. -/
theorem exists_isValidPhiState_and_isBaseStationOptimal {m n : ℕ} (hm : 3 ≤ m)
    (hno_eq : ∀ x, IsBaseUniqueOptimal m n x →
      ¬∃ (i₀ : Fin m) (jM : Fin n),
        ReceivesSignal (extSunletGraph m n) x (.inr (i₀, jM)) (.inl i₀) ∧
          x (.inr (i₀, jM)) = jM.val + 1) :
    ∃ x', IsValidPhiState m n x' ∧ IsBaseStationOptimal m n x' := by
  classical
  let S : Set ℕ := {c : ℕ | ∃ x, IsValidPhiState m n x ∧ nonBaseBaseSenders m n x = c}
  have hS : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := exists_isValidPhiState m n
    exact ⟨nonBaseBaseSenders m n x₀, x₀, hx₀, rfl⟩
  obtain ⟨x', hx', hc⟩ := Nat.sInf_mem hS
  refine ⟨x', hx', hx'.1.isBaseStationOptimal_iff_nonBaseBaseSenders_eq_zero.mpr ?_⟩
  by_contra hnez
  rw [nonBaseBaseSenders_eq_zero_iff] at hnez; push Not at hnez
  obtain ⟨⟨i₁, jM⟩, i₂, hrec₂⟩ := hnez
  have hrec_i₁ : ReceivesSignal (extSunletGraph m n) x' (.inr (i₁, jM)) (.inl i₁) := by
    by_cases h12 : i₁ = i₂
    · subst h12; exact hrec₂
    · have hbr12 : extSunletBranch (.inr (i₁, jM)) ≠ extSunletBranch (n := n) (.inl i₂) := h12
      exact (hrec₂.inl_extSunletBranch_of_ne hm hbr12).1
  have hle : jM.val + 1 ≤ x' (.inr (i₁, jM)) := by
    have hd := hrec_i₁.extSunletDist_le hm
    rw [extSunletDist_inl_inr, cycleDist_self] at hd; dsimp only at hd; omega
  have hne_str : x' (.inr (i₁, jM)) ≠ jM.val + 1 := fun heq ↦
    hno_eq x' hx'.1 ⟨i₁, jM, hrec_i₁, heq⟩
  obtain ⟨hvalid'', hlt⟩ := exists_phiShiftBranch_step hm hx' hrec_i₁ (by omega)
  have hmin : sInf S ≤ nonBaseBaseSenders m n
      (phiShiftBranch i₁ (x' (.inr (i₁, jM)) - (jM.val + 1)) x') :=
    Nat.sInf_le ⟨_, hvalid'', rfl⟩
  omega

end PhiAlgorithm

/-! ### Active base station strength bound (`p_i < n` when `t ≥ 2`) -/

section BaseStationStrengthBound

private def cycleShiftPos {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (q : ℕ) : Fin m :=
  ⟨(i.val + q) % m, Nat.mod_lt _ hm⟩

private lemma cycleShiftPos_val {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {q : ℕ} (hq : q < m) :
    (cycleShiftPos hm i q).val = if i.val + q < m then i.val + q else i.val + q - m := by
  have hi := i.isLt; dsimp [cycleShiftPos]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc
      (i.val + q) % m = ((i.val + q - m) + m) % m := congrArg (· % m) (by omega)
      _ = (i.val + q - m) % m := Nat.add_mod_right _ _
      _ = i.val + q - m := Nat.mod_eq_of_lt (by omega)

private lemma cycleDist_cycleShiftPos {m : ℕ} (hm : 2 ≤ m) (i : Fin m) {q : ℕ} (hq : q ≤ m / 2) :
    cycleDist i (cycleShiftPos (by omega) i q) = q := by
  have := i.isLt
  rw [cycleDist_eq_min_pathDist, pathDist_def, cycleShiftPos_val (by omega) i (by omega)]
  split_ifs <;> omega

private def cycleShiftNeg {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (q : ℕ) : Fin m :=
  ⟨(i.val + m - q) % m, Nat.mod_lt _ hm⟩

private lemma cycleShiftNeg_val {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {q : ℕ} (hq : q < m) :
    (cycleShiftNeg hm i q).val = if q ≤ i.val then i.val - q else i.val + m - q := by
  have := i.isLt; dsimp [cycleShiftNeg]
  split_ifs with h
  · calc
      (i.val + m - q) % m = ((i.val - q) + m) % m := congrArg (· % m) (by omega)
      _ = (i.val - q) % m := Nat.add_mod_right _ _
      _ = i.val - q := Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleDist_cycleShiftNeg {m : ℕ} (hm : 2 ≤ m) (i : Fin m) {q : ℕ} (hq : q ≤ m / 2) :
    cycleDist i (cycleShiftNeg (by omega) i q) = q := by
  have := i.isLt
  rw [cycleDist_eq_min_pathDist, pathDist_def, cycleShiftNeg_val (by omega) i (by omega)]
  split_ifs <;> omega

private lemma cycleShiftPos_ne_cycleShiftNeg {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : 2 * q + 1 ≤ m) :
    cycleShiftPos (by omega) i q ≠ cycleShiftNeg (by omega) i q := by
  have := i.isLt; intro heq; have hval := congrArg Fin.val heq
  rw [cycleShiftPos_val (by omega) i (by omega), cycleShiftNeg_val (by omega) i (by omega)] at hval
  split_ifs at hval <;> omega

/-- The finset `S` of active base stations `{i : Fin m | 0 < x (.inl i)}` of a broadcast `x` on
`extSunletGraph m n`. -/
def baseStations (m n : ℕ) (x : Fin m ⊕ Fin m × Fin n → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ 0 < x (.inl i))

@[simp, grind =]
theorem mem_baseStations_iff {m n : ℕ} {x : Fin m ⊕ Fin m × Fin n → ℕ} {i : Fin m} :
    i ∈ baseStations m n x ↔ 0 < x (.inl i) := by simp [baseStations]

/-- When `3 ≤ m`, `1 ≤ n`, `x'` satisfies `IsValidPhiState m n x'` and
`IsBaseStationOptimal m n x'`, and at least two base stations are active
(`2 ≤ (baseStations m n x').card`), every active base station `i₀` has strength `< n`. -/
theorem apply_inl_lt_of_two_le_card_baseStations {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {x' : Fin m ⊕ Fin m × Fin n → ℕ}
    (hvalid : IsValidPhiState m n x') (hbase : IsBaseStationOptimal m n x')
    (ht : 2 ≤ (baseStations m n x').card) {i₀ : Fin m} (hi₀ : i₀ ∈ baseStations m n x') :
    x' (.inl i₀) < n := by
  have hi₀_pos : 0 < x' (.inl i₀) := mem_baseStations_iff.mp hi₀
  by_contra hge
  have hnp : n ≤ x' (.inl i₀) := Nat.le_of_not_lt hge
  obtain ⟨i₁, hi₁_erase⟩ := Finset.card_pos.mp
    (by have := Finset.card_erase_of_mem hi₀; omega : 0 < ((baseStations m n x').erase i₀).card)
  have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_erase).1
  have hi₁_pos : 0 < x' (.inl i₁) := mem_baseStations_iff.mp (Finset.mem_erase.mp hi₁_erase).2
  have hnot_i₁ : ¬ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inl i₁) := fun hrec ↦
    hi₁_ne (Sum.inl.inj (hvalid.1.eq_of_receivesSignal_inl
      (receivesSignal_self_iff.mpr hi₁_pos) hrec))
  have hp_lt_cd : x' (.inl i₀) < cycleDist i₀ i₁ := by
    rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inl_inl,
      cycleDist_comm] at hnot_i₁; omega
  have hcd_half : cycleDist i₀ i₁ ≤ m / 2 := cycleDist_le_half i₀ i₁
  let p : ℕ := x' (.inl i₀)
  let dc : ℕ := p + 1 - n
  have hdc_bounds : 1 ≤ dc ∧ dc ≤ p ∧ dc < m / 2 := by dsimp [dc, p]; omega
  let c : Fin m := cycleShiftPos (by omega) i₀ dc
  have hcd_c : cycleDist i₀ c = dc := cycleDist_cycleShiftPos (by omega) i₀ (by omega)
  have hc_ne : c ≠ i₀ := fun heq ↦ by rw [heq, cycleDist_self] at hcd_c; omega
  have hcov_inlc : ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inl c) := by
    rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inl_inl,
      cycleDist_comm, hcd_c]
    exact ⟨hi₀_pos, hdc_bounds.2.1⟩
  have hxc_zero : x' (.inl c) = 0 := by
    by_contra hnz
    exact hc_ne (Sum.inl.inj (hvalid.1.eq_of_receivesSignal_inl
      (receivesSignal_self_iff.mpr (Nat.pos_of_ne_zero hnz)) hcov_inlc))
  have hnopend_c : ∀ j : Fin n, ¬ReceivesSignal (extSunletGraph m n) x' (.inr (c, j)) (.inl c) := by
    intro j hrec; obtain ⟨k, hk⟩ := hbase.2 (.inr (c, j)) c hrec; cases hk
  have hbr_uniq : HasBranchUniqueReception m n x' c := hvalid.2 c hxc_zero hnopend_c
  have hcov_nonleaf : ∀ j : Fin n, j.val < n - 1 →
      ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inr (c, j)) := by
    intro j hj
    rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inr_inl,
      cycleDist_comm c i₀, hcd_c]
    exact ⟨hi₀_pos, by dsimp [dc, p]; omega⟩
  have hzero_nonleaf : ∀ j : Fin n, j.val < n - 1 → x' (.inr (c, j)) = 0 := by
    intro j hj; by_contra hnz
    have heq := (hbr_uniq (.inr (c, j)) rfl).unique
      (receivesSignal_self_iff.mpr (Nat.pos_of_ne_zero hnz)) (hcov_nonleaf j hj)
    cases heq
  let jT : Fin n := ⟨n - 1, by omega⟩
  let T : Fin m ⊕ Fin m × Fin n := .inr (c, jT)
  have hnot_T : ¬ReceivesSignal (extSunletGraph m n) x' (.inl i₀) T := by
    rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inr_inl,
      cycleDist_comm c i₀, hcd_c]
    dsimp [T, jT, dc, p]; omega
  obtain ⟨vT, hvT⟩ := hvalid.1.isDominatingBroadcast T
  have hvT_eq : vT = T := by
    by_cases hv_br : extSunletBranch vT = c
    · rcases vT with i' | ⟨i', j'⟩
      · have hi' : i' = c := hv_br; subst hi'; exact absurd hvT.pos (by simp [hxc_zero])
      · have hi' : i' = c := hv_br; subst hi'
        congr 2; apply Fin.ext; have := j'.isLt
        by_contra hne_val
        exact absurd hvT.pos (by simp [hzero_nonleaf j' (by dsimp [jT] at hne_val; omega)])
    · have hv_inlc := (hvT.inl_extSunletBranch_of_ne hm (w := T) hv_br).2
      exact False.elim (hnot_T ((hvalid.1.eq_of_receivesSignal_inl hv_inlc hcov_inlc) ▸ hvT))
  have hT_pos : 0 < x' (.inr (c, jT)) := by change 0 < x' T; exact hvT_eq ▸ hvT.pos
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hT_inlc : ReceivesSignal (extSunletGraph m 1) x' (.inr (c, jT)) (.inl c) := by
      rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inl_inr,
        cycleDist_self]
      exact ⟨hT_pos, by have hj0 : jT.val = 0 := rfl; dsimp only; omega⟩
    have heq := (hbr_uniq (.inl c) rfl).unique hT_inlc hcov_inlc; cases heq
  · let jPrev : Fin n := ⟨n - 2, by omega⟩
    have hT_prev : ReceivesSignal (extSunletGraph m n) x' (.inr (c, jT)) (.inr (c, jPrev)) := by
      rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inr_inr]
      refine ⟨hT_pos, ?_⟩
      have hj1 : jT.val = n - 1 := rfl
      have hj2 : jPrev.val = n - 2 := rfl
      simp only [↓reduceIte, pathDist_def]; omega
    have heq := (hbr_uniq (.inr (c, jPrev)) rfl).unique hT_prev
      (hcov_nonleaf jPrev (by dsimp [jPrev]; omega))
    cases heq

end BaseStationStrengthBound

/-! ### Discrete convexity and parity monotonicity of auxiliary ceiling sums `F` and `G` -/

section AuxiliaryCeilingFunctions

/-- Integer ceiling division by `3`: `⌈(z : ℚ) / 3⌉ = (z + 2) / 3`. -/
def intCeilDivThree (z : ℤ) : ℤ := ⌈(z : ℚ) / 3⌉

theorem intCeilDivThree_def (z : ℤ) : intCeilDivThree z = ⌈(z : ℚ) / 3⌉ := rfl

theorem intCeilDivThree_eq_div (z : ℤ) : intCeilDivThree z = (z + 2) / 3 := by
  apply eq_of_forall_ge_iff; intro k
  rw [intCeilDivThree, Int.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
  have hcast : (k : ℚ) * 3 = ((3 * k : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, Int.cast_le]; omega

theorem intCeilDivThree_mono {a b : ℤ} (h : a ≤ b) :
    intCeilDivThree a ≤ intCeilDivThree b := by
  rw [intCeilDivThree_eq_div, intCeilDivThree_eq_div]; omega

/-- Single-station branch pendant cost contribution
`⌈(n - p) / 3⌉ + 2 * ∑_{d=1}^p ⌈(n - p + d) / 3⌉` appearing in the auxiliary sum `F`. -/
def sunletBranchAux (n : ℤ) (p : ℕ) : ℤ :=
  intCeilDivThree (n - p) + 2 * ∑ d ∈ Finset.Icc 1 p, intCeilDivThree (n - p + d)

theorem sunletBranchAux_def (n : ℤ) (p : ℕ) :
    sunletBranchAux n p =
      intCeilDivThree (n - p) + 2 * ∑ d ∈ Finset.Icc 1 p, intCeilDivThree (n - p + d) := rfl

private lemma sum_Icc_shift_sub_one (g : ℤ → ℤ) (q : ℕ) :
    (∑ d ∈ Finset.Icc 1 (q + 1), g ((d : ℤ) - 1)) = g 0 + ∑ d ∈ Finset.Icc 1 q, g d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih, h2, Finset.sum_insert (by simp)]
    have harg : ((q + 2 : ℕ) : ℤ) - 1 = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [harg]; ring

/-- First difference of `sunletBranchAux`: for `1 ≤ p`,
`sunletBranchAux n p - sunletBranchAux n (p - 1) = ⌈(n - p) / 3⌉ + ⌈(n - p + 1) / 3⌉`. -/
theorem sunletBranchAux_sub_pred (n : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    sunletBranchAux n p - sunletBranchAux n (p - 1) =
      intCeilDivThree (n - p) + intCeilDivThree (n - p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rw [sunletBranchAux_def, sunletBranchAux_def]
  have hsum :
      (∑ d ∈ Finset.Icc 1 (q + 1), intCeilDivThree (n - ↑(q + 1) + ↑d)) =
        intCeilDivThree (n - q) + ∑ d ∈ Finset.Icc 1 q, intCeilDivThree (n - q + d) := by
    have h := sum_Icc_shift_sub_one (fun z ↦ intCeilDivThree (n - q + z)) q
    simp only [add_zero] at h; rw [← h]
    exact Finset.sum_congr rfl fun d _ ↦ congrArg intCeilDivThree (by push_cast; ring)
  rw [hsum, show n - ((q + 1 : ℕ) : ℤ) + 1 = n - q by push_cast; ring]; ring

/-- Pairwise smoothing inequality for `F`: when `1 ≤ p₂ < p₁`, moving one unit of base strength
from `p₁` to `p₂` cannot decrease the sum of `sunletBranchAux`. -/
theorem sunletBranchAux_pair_le {n : ℤ} {p₁ p₂ : ℕ} (hp₂ : 1 ≤ p₂) (hgt : p₂ < p₁) :
    sunletBranchAux n p₁ + sunletBranchAux n p₂ ≤
      sunletBranchAux n (p₁ - 1) + sunletBranchAux n (p₂ + 1) := by
  have hd1 := sunletBranchAux_sub_pred n (by omega : 1 ≤ p₁)
  have hd2 := sunletBranchAux_sub_pred n (by omega : 1 ≤ p₂ + 1)
  simp only [Nat.add_sub_cancel] at hd2
  have := intCeilDivThree_mono (a := n - p₁) (b := n - ↑(p₂ + 1)) (by omega)
  have := intCeilDivThree_mono (a := n - p₁ + 1) (b := n - ↑(p₂ + 1) + 1) (by omega)
  omega

/-- Extremal minimum of a pair in `F`: for `1 ≤ p₁` and `1 ≤ p₂`, concentrating strength into
`(1, p₁ + p₂ - 1)` minimizes `sunletBranchAux`. -/
theorem sunletBranchAux_one_add_le {n : ℤ} {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    sunletBranchAux n 1 + sunletBranchAux n (p₁ + p₂ - 1) ≤
      sunletBranchAux n p₁ + sunletBranchAux n p₂ := by
  have haux : ∀ k a b : ℕ, 1 ≤ a → a ≤ b → a - 1 = k →
      sunletBranchAux n 1 + sunletBranchAux n (a + b - 1) ≤
        sunletBranchAux n a + sunletBranchAux n b := by
    intro k; induction k with
    | zero =>
      intro a b ha _ ha0
      obtain rfl : a = 1 := by omega
      rw [show 1 + b - 1 = b by omega]
    | succ k ih =>
      intro a b ha hab hak
      have hstep := sunletBranchAux_pair_le (n := n) (p₁ := b + 1) (p₂ := a - 1)
        (by omega) (by omega)
      simp only [Nat.add_sub_cancel, show a - 1 + 1 = a by omega] at hstep
      have hih := ih (a - 1) (b + 1) (by omega) (by omega) (by omega)
      rw [show a - 1 + (b + 1) - 1 = a + b - 1 by omega] at hih; omega
  rcases le_total p₁ p₂ with hle | hle
  · exact haux (p₁ - 1) p₁ p₂ hp₁ hle rfl
  · have h := haux (p₂ - 1) p₂ p₁ hp₂ hle rfl; rw [Nat.add_comm p₂ p₁] at h; omega

/-- Extremal one-variable lower-bound function
`G(k) = (k - 1) * sunletBranchAux n 1 + sunletBranchAux n ((m - 3k + 2) / 2) + (m - k) / 2`. -/
def sunletExtremalG (n m k : ℕ) : ℤ :=
  ((k : ℤ) - 1) * sunletBranchAux n 1 + sunletBranchAux n ((m - 3 * k + 2) / 2) + (m - k) / 2

theorem sunletExtremalG_def (n m k : ℕ) :
    sunletExtremalG n m k =
      ((k : ℤ) - 1) * sunletBranchAux n 1 +
        sunletBranchAux n ((m - 3 * k + 2) / 2) + (m - k) / 2 := rfl

/-- Parity-step monotonicity `G(k) ≤ G(k + 2)` whenever `3 * (k + 2) ≤ m`. -/
theorem sunletExtremalG_le_add_two {n m k : ℕ} (hkm : 3 * (k + 2) ≤ m) :
    sunletExtremalG n m k ≤ sunletExtremalG n m (k + 2) := by
  let x : ℕ := (m - 3 * k + 2) / 2
  have hx4 : 4 ≤ x := by dsimp [x]; omega
  have hx_eq : (m - 3 * k + 2) / 2 = x := rfl
  have hx_next : (m - 3 * (k + 2) + 2) / 2 = x - 3 := by dsimp [x]; omega
  have hf1 : sunletBranchAux n 1 = intCeilDivThree ((n : ℤ) - 1) + 2 * intCeilDivThree n := by
    rw [sunletBranchAux_def]; simp
  have hs1 := sunletBranchAux_sub_pred (n : ℤ) (by omega : 1 ≤ x)
  have hs2 := sunletBranchAux_sub_pred (n : ℤ) (by omega : 1 ≤ x - 1)
  have hs3 := sunletBranchAux_sub_pred (n : ℤ) (by omega : 1 ≤ x - 2)
  rw [show x - 1 - 1 = x - 2 by omega] at hs2
  rw [show x - 2 - 1 = x - 3 by omega] at hs3
  rw [sunletExtremalG_def, sunletExtremalG_def, hx_eq, hx_next, hf1]
  have hk_mul :
      (((k + 2 : ℕ) : ℤ) - 1) * (intCeilDivThree ((n : ℤ) - 1) + 2 * intCeilDivThree n) =
        ((k : ℤ) - 1) * (intCeilDivThree ((n : ℤ) - 1) + 2 * intCeilDivThree n) +
          2 * (intCeilDivThree ((n : ℤ) - 1) + 2 * intCeilDivThree n) := by push_cast; ring
  rw [hk_mul]; simp only [intCeilDivThree_eq_div] at hs1 hs2 hs3 ⊢; omega

end AuxiliaryCeilingFunctions

/-! ### Case 1 (`t ≥ 2`), Case 2 (`t = 1`), and exact broadcast number of $S_m^n$ -/

section MainTheoremAndBenchmarks

private def branchPendantSum {m n : ℕ} (x : Fin m ⊕ Fin m × Fin n → ℕ) (c : Fin m) : ℕ :=
  ∑ j : Fin n, x (.inr (c, j))

private lemma broadcastCost_eq_base_add_branchPendantSum {m n : ℕ}
    (x : Fin m ⊕ Fin m × Fin n → ℕ) :
    broadcastCost x = (∑ i : Fin m, x (.inl i)) + ∑ c : Fin m, branchPendantSum x c := by
  rw [broadcastCost_def, Fintype.sum_sum_type, Fintype.sum_prod_type]; rfl

private lemma le_branchPendantSum_of_isBaseStationOptimal {m n : ℕ} (hm : 3 ≤ m)
    {x' : Fin m ⊕ Fin m × Fin n → ℕ} (hbase : IsBaseStationOptimal m n x')
    {i₀ c : Fin m} (hi₀ : i₀ ∈ baseStations m n x') (hcd : cycleDist i₀ c ≤ x' (.inl i₀)) :
    ((n - (x' (.inl i₀) - cycleDist i₀ c)) + 2) / 3 ≤ branchPendantSum x' c := by
  have hi₀_pos : 0 < x' (.inl i₀) := mem_baseStations_iff.mp hi₀
  have hcov_inlc : ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inl c) := by
    rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le, extSunletDist_inl_inl,
      cycleDist_comm]
    exact ⟨hi₀_pos, hcd⟩
  let d : ℕ := x' (.inl i₀) - cycleDist i₀ c
  let S : Finset (Fin m ⊕ Fin m × Fin n) :=
    Finset.univ.image (fun j : Fin n ↦ (.inr (c, j) : Fin m ⊕ Fin m × Fin n))
  have hS_sum : ∑ v ∈ S, x' v = branchPendantSum x' c :=
    Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  rw [← hS_sum]
  refine div_three_le_sum_of_extSunletTail_domination hm c d S fun r ↦ ?_
  let w := extSunletTailEmb n c d r
  obtain ⟨v, hvw⟩ := hbase.1.isDominatingBroadcast w
  have hv_not_i0 : v ≠ .inl i₀ := by
    intro hv0; rw [hv0] at hvw
    have hd_le := hvw.extSunletDist_le hm
    simp only [w, d, extSunletTailEmb_def, extSunletDist_inr_inl, cycleDist_comm c i₀] at hd_le
    omega
  have hv_br : extSunletBranch v = c := by
    by_contra hne
    have hv_inlc := (hvw.inl_extSunletBranch_of_ne hm (w := w) hne).2
    exact hv_not_i0 (hbase.1.eq_of_receivesSignal_inl hv_inlc hcov_inlc)
  rcases v with i' | ⟨i', j'⟩
  · have hi' : i' = c := hv_br; subst hi'
    have hne_c : i' ≠ i₀ := fun heq ↦ hv_not_i0 (congrArg Sum.inl heq)
    exact False.elim (hne_c (Sum.inl.inj (hbase.1.eq_of_receivesSignal_inl
      (receivesSignal_self_iff.mpr hvw.pos) hcov_inlc)))
  · have hi' : i' = c := hv_br; subst hi'
    exact ⟨.inr (i', j'), Finset.mem_image_of_mem _ (Finset.mem_univ j'), hvw⟩

private lemma card_baseStations_le_one {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {x' : Fin m ⊕ Fin m × Fin n → ℕ}
    (hvalid : IsValidPhiState m n x') (hbase : IsBaseStationOptimal m n x') :
    (baseStations m n x').card ≤ 1 := by
  by_contra hgt
  set S := baseStations m n x'
  have ht : 2 ≤ S.card := by omega
  obtain ⟨i_wit, hi_wit⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hn2 : 2 ≤ n := by
    have := apply_inl_lt_of_two_le_card_baseStations hm hn hvalid hbase ht hi_wit
    have := mem_baseStations_iff.mp hi_wit; omega
  let ball : Fin m → Finset (Fin m) := fun i₀ ↦
    Finset.univ.filter (fun c : Fin m ↦ (SimpleGraph.cycleGraph m).edist c i₀ ≤ x' (.inl i₀))
  have hmem_ball : ∀ {i₀ : Fin m}, i₀ ∈ S → ∀ c : Fin m,
      c ∈ ball i₀ ↔ ReceivesSignal (extSunletGraph m n) x' (.inl i₀) (.inl c) := fun hi₀ c ↦ by
    simp [ball, edist_cycleGraph hm, receivesSignal_iff, edist_extSunletGraph hm,
      mem_baseStations_iff.mp hi₀]
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint ball := fun i₁ hi₁ i₂ hi₂ hne ↦
    Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (Sum.inl.inj (hbase.1.eq_of_receivesSignal_inl
      ((hmem_ball hi₁ c).mp hc₁) ((hmem_ball hi₂ c).mp hc₂)))
  have hbiUnion : S.biUnion ball = Finset.univ := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨v, hvc⟩ := hbase.1.isDominatingBroadcast (.inl c)
    obtain ⟨i₀, rfl⟩ := hbase.2 v c hvc
    have hi₀ : i₀ ∈ S := mem_baseStations_iff.mpr hvc.pos
    exact ⟨i₀, hi₀, (hmem_ball hi₀ c).mpr hvc⟩
  have h2p_le : ∀ {i₀ : Fin m}, i₀ ∈ S → 2 * x' (.inl i₀) + 1 ≤ m := by
    intro i₀ hi₀
    obtain ⟨i₁, hi₁_er⟩ := Finset.card_pos.mp
      (by have := Finset.card_erase_of_mem hi₀; omega : 0 < (S.erase i₀).card)
    have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_er).1
    have hi₁_S : i₁ ∈ S := (Finset.mem_erase.mp hi₁_er).2
    have hni₁ : i₁ ∉ ball i₀ := fun hc ↦
      Finset.disjoint_left.mp (hdisj hi₀ hi₁_S hi₁_ne.symm) hc
        ((hmem_ball hi₁_S i₁).mpr (receivesSignal_self_iff.mpr (mem_baseStations_iff.mp hi₁_S)))
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, edist_cycleGraph hm,
      Nat.cast_le] at hni₁
    have := cycleDist_le_half i₁ i₀; omega
  have hsum_balls : (∑ i₀ ∈ S, (2 * x' (.inl i₀) + 1)) = m := by
    calc
      (∑ i₀ ∈ S, (2 * x' (.inl i₀) + 1)) = ∑ i₀ ∈ S, (ball i₀).card :=
        Finset.sum_congr rfl fun i₀ hi₀ ↦ (card_ball_cycleGraph_eq hm i₀ (h2p_le hi₀)).symm
      _ = (S.biUnion ball).card := (Finset.card_biUnion hdisj).symm
      _ = m := by rw [hbiUnion, Finset.card_univ, Fintype.card_fin]
  have hball_pend : ∀ i₀ ∈ S, n ≤ ∑ c ∈ ball i₀, branchPendantSum x' c := by
    intro i₀ hi₀
    let p : ℕ := x' (.inl i₀)
    have hp1 : 1 ≤ p := mem_baseStations_iff.mp hi₀
    have hp_lt : p < n := apply_inl_lt_of_two_le_card_baseStations hm hn hvalid hbase ht hi₀
    have hp_m : 2 * p + 1 ≤ m := h2p_le hi₀
    have hmem_of_cd : ∀ {c : Fin m}, cycleDist i₀ c ≤ p → c ∈ ball i₀ := fun hcd ↦ by
      simp [ball, edist_cycleGraph hm, cycleDist_comm _ i₀, p, hcd]
    rcases eq_or_lt_of_le hp1 with hp_eq1 | hp2
    · let c₁ := cycleShiftPos (by omega) i₀ 1
      let c₂ := cycleShiftNeg (by omega) i₀ 1
      have hd1 : cycleDist i₀ c₁ = 1 := cycleDist_cycleShiftPos (by omega) i₀ (by omega)
      have hd2 : cycleDist i₀ c₂ = 1 := cycleDist_cycleShiftNeg (by omega) i₀ (by omega)
      have hne01 : i₀ ≠ c₁ := fun h ↦ by rw [← h, cycleDist_self] at hd1; omega
      have hne02 : i₀ ≠ c₂ := fun h ↦ by rw [← h, cycleDist_self] at hd2; omega
      have hne12 : c₁ ≠ c₂ := cycleShiftPos_ne_cycleShiftNeg hm i₀ le_rfl (by omega)
      let T3 : Finset (Fin m) := {i₀, c₁, c₂}
      have hsub : T3 ⊆ ball i₀ := by
        intro c hc; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> exact hmem_of_cd (by simp_all)
      have hsum3 : ∑ c ∈ T3, branchPendantSum x' c =
          branchPendantSum x' i₀ + branchPendantSum x' c₁ + branchPendantSum x' c₂ := by
        simp only [T3]
        rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
          Finset.sum_singleton]; omega
      have hb0 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by simp : cycleDist i₀ i₀ ≤ x' (.inl i₀))
      have hb1 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₁ ≤ p; omega)
      have hb2 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₂ ≤ p; omega)
      rw [cycleDist_self] at hb0; rw [hd1] at hb1; rw [hd2] at hb2
      have hle_tot := Finset.sum_le_sum_of_subset (f := branchPendantSum x') hsub
      have hp1' : x' (.inl i₀) = 1 := hp_eq1.symm; omega
    · let c₁ := cycleShiftPos (by omega) i₀ (p - 1)
      let c₂ := cycleShiftNeg (by omega) i₀ (p - 1)
      let c₃ := cycleShiftPos (by omega) i₀ p
      let c₄ := cycleShiftNeg (by omega) i₀ p
      have hd1 : cycleDist i₀ c₁ = p - 1 := cycleDist_cycleShiftPos (by omega) i₀ (by omega)
      have hd2 : cycleDist i₀ c₂ = p - 1 := cycleDist_cycleShiftNeg (by omega) i₀ (by omega)
      have hd3 : cycleDist i₀ c₃ = p := cycleDist_cycleShiftPos (by omega) i₀ (by omega)
      have hd4 : cycleDist i₀ c₄ = p := cycleDist_cycleShiftNeg (by omega) i₀ (by omega)
      have hne12 : c₁ ≠ c₂ := cycleShiftPos_ne_cycleShiftNeg hm i₀ (by omega) (by omega)
      have hne34 : c₃ ≠ c₄ := cycleShiftPos_ne_cycleShiftNeg hm i₀ (by omega) hp_m
      let T4 : Finset (Fin m) := {c₁, c₂, c₃, c₄}
      have hsub : T4 ⊆ ball i₀ := by
        intro c hc; simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact hmem_of_cd (by omega)
      have hsum4 : ∑ c ∈ T4, branchPendantSum x' c =
          branchPendantSum x' c₁ + branchPendantSum x' c₂ +
            branchPendantSum x' c₃ + branchPendantSum x' c₄ := by
        have h1_not : c₁ ∉ ({c₂, c₃, c₄} : Finset (Fin m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          · exact hne12 h
          · rw [h] at hd1; omega
          · rw [h] at hd1; omega
        have h2_not : c₂ ∉ ({c₃, c₄} : Finset (Fin m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> { rw [h] at hd2; omega }
        simp only [T4]
        rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not,
          Finset.sum_insert (by simp [hne34]), Finset.sum_singleton]; omega
      have hb1 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₁ ≤ p; omega)
      have hb2 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₂ ≤ p; omega)
      have hb3 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₃ ≤ p; omega)
      have hb4 := le_branchPendantSum_of_isBaseStationOptimal hm hbase hi₀
        (by change cycleDist i₀ c₄ ≤ p; omega)
      rw [hd1] at hb1; rw [hd2] at hb2; rw [hd3] at hb3; rw [hd4] at hb4
      have hle_tot := Finset.sum_le_sum_of_subset (f := branchPendantSum x') hsub
      change 1 < p at hp2
      change ((n - (p - (p - 1))) + 2) / 3 ≤ _ at hb1 hb2
      change ((n - (p - p)) + 2) / 3 ≤ _ at hb3 hb4; omega
  have hbase_sum : (∑ i : Fin m, x' (.inl i)) = ∑ i₀ ∈ S, x' (.inl i₀) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    rw [mem_baseStations_iff] at hi; omega
  have hpend_sum : (∑ c : Fin m, branchPendantSum x' c) =
      ∑ i₀ ∈ S, ∑ c ∈ ball i₀, branchPendantSum x' c := by
    rw [← Finset.sum_biUnion hdisj, hbiUnion]
  have hpend_ge : S.card * n ≤ ∑ i₀ ∈ S, ∑ c ∈ ball i₀, branchPendantSum x' c := by
    simpa using Finset.sum_le_sum hball_pend
  have hn_le : n ≤ S.card * (n - 1) :=
    (show n ≤ 2 * (n - 1) by omega).trans (Nat.mul_le_mul_right _ ht)
  have htn : S.card + n ≤ S.card * n := by
    calc
      S.card + n ≤ S.card * 1 + S.card * (n - 1) := by
        rw [Nat.mul_one]; exact Nat.add_le_add_left hn_le _
      _ = S.card * n := by rw [← Nat.mul_add, show 1 + (n - 1) = n by omega]
  have h2sum : 2 * (∑ i₀ ∈ S, x' (.inl i₀)) + S.card = m := by
    have hlin : (∑ i₀ ∈ S, (2 * x' (.inl i₀) + 1)) =
        (∑ i₀ ∈ S, x' (.inl i₀)) + (∑ i₀ ∈ S, x' (.inl i₀)) + S.card := by
      have h2x : ∀ i₀ : Fin m, 2 * x' (.inl i₀) + 1 = x' (.inl i₀) + x' (.inl i₀) + 1 :=
        fun _ ↦ by omega
      simp_rw [h2x, Finset.sum_add_distrib]; simp
    omega
  have hcost_decomp := broadcastCost_eq_base_add_branchPendantSum x'
  have hcost_le : broadcastCost x' ≤ m / 2 + n :=
    hbase.1.isOptimalBroadcast.broadcastCost_eq.le.trans (broadcastNumber_extSunletGraph_le hm)
  omega

private lemma le_broadcastCost_of_card_baseStations_le_one {m n : ℕ} (hm : 4 ≤ m)
    {x' : Fin m ⊕ Fin m × Fin n → ℕ} (hbase : IsBaseStationOptimal m n x')
    (hcard : (baseStations m n x').card ≤ 1) :
    n + m / 2 ≤ broadcastCost x' := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨v₀, hv₀⟩ := hbase.1.isDominatingBroadcast (.inl ⟨0, by omega⟩)
  obtain ⟨i₀, rfl⟩ := hbase.2 v₀ ⟨0, by omega⟩ hv₀
  have hi₀ : i₀ ∈ baseStations m n x' := mem_baseStations_iff.mpr hv₀.pos
  have hsingleton : baseStations m n x' = {i₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj ↦ by
      by_contra hne
      have := Finset.one_lt_card.mpr ⟨j, hj, i₀, hi₀, hne⟩; omega⟩
  have hcov_all : ∀ c : Fin m, cycleDist i₀ c ≤ x' (.inl i₀) := by
    intro c
    obtain ⟨v, hvc⟩ := hbase.1.isDominatingBroadcast (.inl c)
    obtain ⟨j, rfl⟩ := hbase.2 v c hvc
    have hj : j = i₀ := Finset.mem_singleton.mp (hsingleton ▸ mem_baseStations_iff.mpr hvc.pos)
    subst hj; simpa [cycleDist_comm] using hvc.extSunletDist_le hm3
  let p : ℕ := x' (.inl i₀)
  let c₀ := cycleShiftPos (by omega) i₀ (m / 2)
  have hd0 : cycleDist i₀ c₀ = m / 2 := cycleDist_cycleShiftPos (by omega) i₀ le_rfl
  have hp_ge_half : m / 2 ≤ p := hd0 ▸ hcov_all c₀
  rcases le_or_gt (n + m / 2) p with hge | hlt
  · exact hge.trans (le_broadcastCost x' (.inl i₀))
  · let k : ℕ := n + m / 2 - p
    let c₁ := cycleShiftPos (by omega) i₀ (m / 2 - 1)
    let c₂ := cycleShiftPos (by omega) i₀ (m / 2 + 1)
    have hd1 : cycleDist i₀ c₁ = m / 2 - 1 := cycleDist_cycleShiftPos (by omega) i₀ (by omega)
    have hd2_ge : m / 2 - 1 ≤ cycleDist i₀ c₂ := by
      have := i₀.isLt
      rw [cycleDist_eq_min_pathDist, pathDist_def, cycleShiftPos_val (by omega) i₀ (by omega)]
      split_ifs <;> omega
    have hdistinct : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ := by
      have := i₀.isLt
      have hv0 := cycleShiftPos_val (by omega) i₀ (by omega : m / 2 < m)
      have hv1 := cycleShiftPos_val (by omega) i₀ (by omega : m / 2 - 1 < m)
      have hv2 := cycleShiftPos_val (by omega) i₀ (by omega : m / 2 + 1 < m)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> {
        have hv := congrArg Fin.val h; dsimp [c₀, c₁, c₂] at hv
        try rw [hv0] at hv
        try rw [hv1] at hv
        try rw [hv2] at hv
        split_ifs at hv <;> omega }
    let T3 : Finset (Fin m) := {c₀, c₁, c₂}
    have hsum3 : ∑ c ∈ T3, branchPendantSum x' c =
        branchPendantSum x' c₀ + branchPendantSum x' c₁ + branchPendantSum x' c₂ := by
      simp only [T3]
      rw [Finset.sum_insert (by simp [hdistinct.1, hdistinct.2.1]),
        Finset.sum_insert (by simp [hdistinct.2.2]), Finset.sum_singleton]; omega
    have hb0 := le_branchPendantSum_of_isBaseStationOptimal hm3 hbase hi₀ (hcov_all c₀)
    have hb1 := le_branchPendantSum_of_isBaseStationOptimal hm3 hbase hi₀ (hcov_all c₁)
    have hb2 := le_branchPendantSum_of_isBaseStationOptimal hm3 hbase hi₀ (hcov_all c₂)
    rw [hd0] at hb0; rw [hd1] at hb1
    have htot := broadcastCost_eq_base_add_branchPendantSum x'
    have hbase_le : p ≤ ∑ i : Fin m, x' (.inl i) :=
      Finset.single_le_sum (f := fun i : Fin m ↦ x' (.inl i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have hpend_le : ∑ c ∈ T3, branchPendantSum x' c ≤ ∑ c : Fin m, branchPendantSum x' c :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ T3)
    change ((n - (p - m / 2)) + 2) / 3 ≤ _ at hb0
    change ((n - (p - (m / 2 - 1))) + 2) / 3 ≤ _ at hb1
    change ((n - (p - cycleDist i₀ c₂)) + 2) / 3 ≤ _ at hb2
    dsimp [k] at *; omega

/-- Exact broadcast domination number of the `m`-sunlet graph of degree `n` (`3 ≤ m`, `1 ≤ n`):
`γ_b(S_m^n) = n + ⌊m / 2⌋`. -/
theorem broadcastNumber_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    broadcastNumber (extSunletGraph m n) = n + m / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero => simpa using broadcastNumber_extSunletGraph_three n
  | succ d ih =>
    have hm4 : 4 ≤ d + 1 + 3 := by omega
    have hm3 : 3 ≤ d + 1 + 3 := by omega
    have hih' : broadcastNumber (extSunletGraph (d + 1 + 3 - 1) n) =
        n + (d + 1 + 3 - 1) / 2 := ih (by omega)
    apply le_antisymm
    · have hle := broadcastNumber_extSunletGraph_le (n := n) hm3; omega
    · by_cases hex : ∃ x, IsBaseUniqueOptimal (d + 1 + 3) n x ∧
          ∃ (i₀ : Fin (d + 1 + 3)) (jM : Fin n),
            ReceivesSignal (extSunletGraph (d + 1 + 3) n) x (.inr (i₀, jM)) (.inl i₀) ∧
              x (.inr (i₀, jM)) = jM.val + 1
      · obtain ⟨x, hx, i₀, jM, hrec, hstr⟩ := hex
        exact le_broadcastNumber_of_exists_nonBase_eq_baseDist hm4 hih' hx hrec hstr
      · obtain ⟨x', hvalid, hbase⟩ := exists_isValidPhiState_and_isBaseStationOptimal hm3
          (fun x hx hex' ↦ hex ⟨x, hx, hex'⟩)
        have hlow := le_broadcastCost_of_card_baseStations_le_one hm4 hbase
          (card_baseStations_le_one hm3 hn hvalid hbase)
        rwa [hbase.1.isOptimalBroadcast.broadcastCost_eq] at hlow

/-- For all `3 ≤ m` and `1 ≤ n`, the broadcast domination number of `extSunletGraph m n` equals its
natural-number radius `natRadius (extSunletGraph m n)`. -/
theorem broadcastNumber_extSunletGraph_eq_natRadius {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    broadcastNumber (extSunletGraph m n) = natRadius (extSunletGraph m n) := by
  rw [broadcastNumber_extSunletGraph hm hn, natRadius_extSunletGraph hm, Nat.add_comm]

/-- Placing a single station of strength `m / 2 + n` at any base vertex `.inl i` of
`extSunletGraph m n` (`3 ≤ m`, `1 ≤ n`) is an optimal (`γ_b`-dominating) broadcast. -/
theorem isOptimalBroadcast_extSunletGraph_single_inl {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (i : Fin m) :
    IsOptimalBroadcast (extSunletGraph m n) (Pi.single (.inl i) (m / 2 + n)) := by
  rw [isOptimalBroadcast_iff, broadcastCost_single, broadcastNumber_extSunletGraph hm hn]
  exact ⟨isDominatingBroadcast_extSunletGraph_single_inl hm i, Nat.add_comm _ _⟩

/-- Unconditional nonemptiness of `A'`: for all `3 ≤ m` and `1 ≤ n`, `extSunletGraph m n` admits an
optimal broadcast in `A'` (`IsBaseStationOptimal m n`). -/
theorem exists_isBaseStationOptimal {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∃ x, IsBaseStationOptimal m n x := by
  let i0 : Fin m := ⟨0, by omega⟩
  refine ⟨Pi.single (.inl i0) (m / 2 + n),
    ⟨isOptimalBroadcast_extSunletGraph_single_inl hm hn i0,
      fun i ↦ isEfficientBroadcast_extSunletGraph_single_inl hm i0 (.inl i)⟩, fun v _ hv ↦ ?_⟩
  have hpos := hv.pos
  by_cases hveq : v = .inl i0
  · exact ⟨i0, hveq⟩
  · simp [hveq] at hpos

/-- Sharpness of `1 ≤ n` in `broadcastNumber_extSunletGraph`: on `S_6^0 ≅ C_6`,
`γ_b(S_6^0) = 2 ≠ 0 + 6 / 2`. -/
theorem broadcastNumber_extSunletGraph_six_zero_ne :
    broadcastNumber (extSunletGraph 6 0) ≠ 0 + 6 / 2 := by
  rw [← iso_broadcastNumber_eq (cycleGraphIsoExtSunletZero 6), broadcastNumber_cycleGraph_six]
  decide

/-- Sharpness of `3 ≤ m` in `broadcastNumber_extSunletGraph`: on `S_1^2`, a single unit-strength
station at the middle vertex `.inr (0, 0)` dominates all three vertices, giving
`γ_b(S_1^2) = 1 ≠ 2 + 1 / 2`. -/
theorem broadcastNumber_extSunletGraph_one_two_ne :
    broadcastNumber (extSunletGraph 1 2) ≠ 2 + 1 / 2 := by
  let mid : Fin 1 ⊕ Fin 1 × Fin 2 := .inr (0, 0)
  have hdom : IsDominatingBroadcast (extSunletGraph 1 2) (Pi.single mid 1) := by
    rw [isDominatingBroadcast_iff]
    rintro (i | ⟨i, j⟩)
    · fin_cases i; refine ⟨mid, by simp [mid], ?_⟩
      have hadj : (extSunletGraph 1 2).Adj (.inl 0) mid := ⟨rfl, rfl⟩
      exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
    · fin_cases i; fin_cases j
      · exact ⟨mid, receivesSignal_self_iff.mpr (by simp [mid])⟩
      · refine ⟨mid, by simp [mid], ?_⟩
        have hadj : (extSunletGraph 1 2).Adj (.inr (0, 1)) mid :=
          ⟨rfl, SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
  have hle : broadcastNumber (extSunletGraph 1 2) ≤ 1 := by
    simpa [mid] using broadcastNumber_le_of_isDominatingBroadcast hdom
  omega

/-- Concrete even-cycle benchmark on `S_6^3`: `γ_b(S_6^3) = 6`. -/
theorem broadcastNumber_extSunletGraph_six_three :
    broadcastNumber (extSunletGraph 6 3) = 6 := by
  rw [broadcastNumber_extSunletGraph (by decide) (by decide)]

/-- Concrete odd-cycle benchmark on `S_7^4`: `γ_b(S_7^4) = 7`. -/
theorem broadcastNumber_extSunletGraph_seven_four :
    broadcastNumber (extSunletGraph 7 4) = 7 := by
  rw [broadcastNumber_extSunletGraph (by decide) (by decide)]

end MainTheoremAndBenchmarks

end Papers.arxiv_2011_14993
