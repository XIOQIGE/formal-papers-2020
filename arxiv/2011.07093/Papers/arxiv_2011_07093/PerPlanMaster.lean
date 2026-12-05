module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Thomas C. Sharkey, John E.
   Mitchell, Kayse Lee Maass, Lauren Martin, "Interdicting Restructuring Networks with
   Applications in Illicit Trafficking", arXiv:2011.07093v4 (2022-12-02),
   https://arxiv.org/abs/2011.07093. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07093.IllicitNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Per-Plan Projection Master (16)–(23), Theorem 3, and Section 4.1 Rational Projection

Formalizes the two-mode per-plan partial-information projection constraints (16)–(21), the
full- and partial-enumeration master formulations (22)–(23), Theorem 3 (lower-bound property),
exactness of (22) with Model (1) for arbitrary `l_i, s_j, q_i ≥ 0`, and the Section 4.1 rational
`q_i = a_i / b_i` shared-`(w^{in}, w^{out})` specialization (25)–(26) for `l_i = s_i = 1` from
Kosmas, Sharkey, Mitchell, Maass, and Martin (`arXiv:2011.07093v4`, `main.tex:449-518, 568-578`),
under standard Lean axioms.

## Main declarations

- `IsValidFloorEps`, `exists_isValidFloorEps`, `IsPerPlanProjectionFeasible`,
  `isPerPlanProjectionFeasible_div_iff`, `IsPerPlanProjectionFeasible.kappaIn_eq_floor`,
  `IsPerPlanProjectionFeasible.kappaOut_eq_floor`,
  `IsPerPlanProjectionFeasible.projectTwoMode_eq_self_of_feasible`,
  `exists_perPlanProjection_feasible_in_Z`: Section 4 constraints (16)–(21) and exactness of
  per-plan projection for arbitrary nonnegative `(l, s, q)`.
- `ParticipantNetwork.IsPerPlanFEwPFeasible`, `ParticipantNetwork.perPlanFEwPOptVal`,
  `ParticipantNetwork.IsPerPlanPEwPFeasible`, `ParticipantNetwork.perPlanPEwPOptVal`,
  `ParticipantNetwork.perPlanPEwPOptVal_le_perPlanFEwPOptVal` (Theorem 3),
  `ParticipantNetwork.perPlanFEwPOptVal_eq_bilevelOptVal`,
  `ParticipantNetwork.perPlanFEwPOptVal_eq_tlfFEOptVal`,
  `ParticipantNetwork.exists_opt_perPlanPEwP`: master problems (22)–(23) and attainment.
- `IsRationalSharedWFeasible`, `minRationalWIn`, `minRationalWOut`,
  `isRationalSharedWFeasible_iff`, `ParticipantNetwork.IsRationalFEwPFeasible`,
  `ParticipantNetwork.rationalFEwPOptVal`, `ParticipantNetwork.IsRationalPEwPFeasible`,
  `ParticipantNetwork.rationalPEwPOptVal`,
  `ParticipantNetwork.rationalPEwPOptVal_le_rationalFEwPOptVal`,
  `ParticipantNetwork.rationalFEwPOptVal_eq_bilevelOptVal`,
  `ParticipantNetwork.exists_opt_rationalPEwP`: Section 4.1 rational `q_i = a_i / b_i`
  constraints (25)–(26) for `l_i, s_j ≤ 1`.
- `exists_nondegenerate_perPlan_illicitNetwork`, `exists_nondegenerate_rational_illicitNetwork`:
  multi-layer non-vacuity witnesses with uncapacitated terminals and fractional `q_i = 1 / 2`.

## Source correspondence

- Section 4 per-plan projection (16)–(21) (`main.tex:454-468`): `IsValidFloorEps`,
  `exists_isValidFloorEps`, `IsPerPlanProjectionFeasible`, `isPerPlanProjectionFeasible_div_iff`.
- Formulations (22)–(23) and Theorem 3 (`main.tex:469-517`): `IsPerPlanFEwPFeasible`,
  `perPlanFEwPOptVal`, `IsPerPlanPEwPFeasible`, `perPlanPEwPOptVal`,
  `perPlanPEwPOptVal_le_perPlanFEwPOptVal`, `perPlanFEwPOptVal_eq_bilevelOptVal`.
- Section 4.1 rational specialization (25)–(26) (`main.tex:568-578`): `IsRationalSharedWFeasible`,
  `rationalFEwPOptVal`, `rationalPEwPOptVal`, `rationalFEwPOptVal_eq_bilevelOptVal`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset TauCeti

universe u v w

/-! ### Section 4 per-plan projection constraints (16)–(21) (`main.tex:454-468`) -/

section PerPlanProjection

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  [Fintype V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]

private theorem ite_indicator_eq_and (b c : Bool) :
    (if b = true then indicator c else 0) = indicator (b && c) := by
  cases b <;> cases c <;> simp

/-- Tolerance validity for the floor-linearization parameter `γ > 0` in constraints (16) and (19)
(`main.tex:458, 461`): `γ` is strictly positive and at most `1 - fract(q_i * sum)` across every
`y ∈ Y` and every non-terminal node `i ∈ N \ {s, t}`, ensuring `⌊q_i * sum⌋` is the unique
nonnegative integer solution. -/
@[expose] def IsValidFloorEps (P : ParticipantNetwork V₀ E₀ ER₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (qParam : V₀ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ y ∈ Y,
    (∀ j, j ≠ P.source → j ≠ P.sink →
      qParam j * interdictedParentSum y j - 1 + γ ≤ ↑⌊qParam j * interdictedParentSum y j⌋) ∧
    (∀ i, i ≠ P.source → i ≠ P.sink →
      qParam i * interdictedChildSum y i - 1 + γ ≤ ↑⌊qParam i * interdictedChildSum y i⌋)

omit [∀ i j, Fintype (ER₀ i j)] in
/-- On any finite participant network, a strictly positive floor-linearization tolerance `γ > 0`
satisfying `IsValidFloorEps` always exists. -/
theorem exists_isValidFloorEps (P : ParticipantNetwork V₀ E₀ ER₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (qParam : V₀ → ℝ) :
    ∃ γ : ℝ, IsValidFloorEps P Y qParam γ := by
  classical
  let _instFintypeY : Fintype (InterdictionPlan (SplitHom E₀)) :=
    Fintype.ofEquiv ((s : Σ x y, SplitHom E₀ x y) → Bool)
      { toFun := fun f _ _ e ↦ f ⟨_, _, e⟩
        invFun := fun y s ↦ y s.2.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let S₁ : Finset ℝ := (univ : Finset (InterdictionPlan (SplitHom E₀) × V₀)).image fun p ↦
    1 - Int.fract (qParam p.2 * interdictedParentSum p.1 p.2)
  let S₂ : Finset ℝ := (univ : Finset (InterdictionPlan (SplitHom E₀) × V₀)).image fun p ↦
    1 - Int.fract (qParam p.2 * interdictedChildSum p.1 p.2)
  let S : Finset ℝ := insert (1 : ℝ) (S₁ ∪ S₂)
  have hSne : S.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨S.min' hSne, ?_, fun y _ ↦ ⟨fun j _ _ ↦ ?_, fun i _ _ ↦ ?_⟩⟩
  · rw [Finset.lt_min'_iff]
    intro r hr
    rcases mem_insert.1 hr with rfl | hr12
    · exact zero_lt_one
    · rcases mem_union.1 hr12 with hr1 | hr2
      · obtain ⟨p, -, rfl⟩ := mem_image.1 hr1; linarith [Int.fract_lt_one
          (qParam p.2 * interdictedParentSum p.1 p.2)]
      · obtain ⟨p, -, rfl⟩ := mem_image.1 hr2; linarith [Int.fract_lt_one
          (qParam p.2 * interdictedChildSum p.1 p.2)]
  · have hmem : 1 - Int.fract (qParam j * interdictedParentSum y j) ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨(y, j), mem_univ _, rfl⟩))
    have hle := Finset.min'_le S _ hmem
    linarith [Int.floor_add_fract (qParam j * interdictedParentSum y j)]
  · have hmem : 1 - Int.fract (qParam i * interdictedChildSum y i) ∈ S :=
      mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨(y, i), mem_univ _, rfl⟩))
    have hle := Finset.min'_le S _ hmem
    linarith [Int.floor_add_fract (qParam i * interdictedChildSum y i)]

/-- Exact Section 4 per-plan partial-information projection constraints (16)–(21)
(`main.tex:457-464`) relating `(y, z, w, κIn, κOut, δIn, δOut)` on all non-terminal nodes
`N \ {s, t}`. Constraints (18) and (21) are written in cross-multiplied form so that nodes with
zero previously restructured arcs permit `δ = true` cleanly without dividing by zero. -/
@[expose] def IsPerPlanProjectionFeasible (P : ParticipantNetwork V₀ E₀ ER₀)
    (qParam : V₀ → ℝ) (γ : ℝ)
    (y : InterdictionPlan (SplitHom E₀)) (z w : TwoModePlan ER₀)
    (κIn κOut : V₀ → ℕ) (δIn δOut : V₀ → Bool) : Prop :=
  (∀ j, j ≠ P.source → j ≠ P.sink →
    qParam j * interdictedParentSum y j - 1 + γ ≤ (κIn j : ℝ) ∧
    (κIn j : ℝ) ≤ qParam j * interdictedParentSum y j ∧
    (κIn j : ℝ) ≤ qParam j * inDeg E₀ j * indicator (δIn j) +
      ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator (w.1 e) else 0) ∧
    (∑ i, ∑ e : ER₀ i j, indicator (z.1 e)) * indicator (δIn j) ≤
      ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator (w.1 e) else 0)) ∧
  (∀ i, i ≠ P.source → i ≠ P.sink →
    qParam i * interdictedChildSum y i - 1 + γ ≤ (κOut i : ℝ) ∧
    (κOut i : ℝ) ≤ qParam i * interdictedChildSum y i ∧
    (κOut i : ℝ) ≤ qParam i * outDeg E₀ i * indicator (δOut i) +
      ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator (w.2 e) else 0) ∧
    (∑ j, ∑ e : ER₀ i j, indicator (z.2 e)) * indicator (δOut i) ≤
      ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator (w.2 e) else 0))

/-- Equivalence of the cross-multiplied form of (18) and (21) with the divided ratios written in
`main.tex:460, 463` whenever the denominator count of restructured arcs is strictly positive. -/
theorem isPerPlanProjectionFeasible_div_iff {a b d : ℝ} (ha : 0 < a) :
    a * d ≤ b ↔ d ≤ b / a := by
  rw [le_div_iff₀ ha, mul_comm]

private theorem nat_eq_floor_of_bounds {x γ : ℝ} {k : ℕ} (hγ : 0 < γ)
    (hlo : x - 1 + γ ≤ (k : ℝ)) (hhi : (k : ℝ) ≤ x) : (k : ℝ) = ↑⌊x⌋ := by
  have h1 : (k : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by exact_mod_cast hhi)
  have h2 : ⌊x⌋ ≤ (k : ℤ) := by
    have hlt : (⌊x⌋ : ℝ) - 1 < (k : ℝ) := by linarith [Int.floor_le x]
    have hltZ : ⌊x⌋ - 1 < (k : ℤ) := by exact_mod_cast hlt
    omega
  exact_mod_cast le_antisymm h1 h2

/-- Under `γ > 0`, constraint (16) uniquely determines `κ_j^{in,k} = ⌊q_j ∑ y_h⌋`. -/
theorem IsPerPlanProjectionFeasible.kappaIn_eq_floor {P : ParticipantNetwork V₀ E₀ ER₀}
    {qParam : V₀ → ℝ} {γ : ℝ} {y : InterdictionPlan (SplitHom E₀)} {z w : TwoModePlan ER₀}
    {κIn κOut : V₀ → ℕ} {δIn δOut : V₀ → Bool}
    (h : IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut) (hγ : 0 < γ)
    {j : V₀} (hjs : j ≠ P.source) (hjt : j ≠ P.sink) :
    (κIn j : ℝ) = ↑⌊qParam j * interdictedParentSum y j⌋ :=
  nat_eq_floor_of_bounds hγ (h.1 j hjs hjt).1 (h.1 j hjs hjt).2.1

/-- Under `γ > 0`, constraint (19) uniquely determines `κ_i^{out,k} = ⌊q_i ∑ y_h⌋`. -/
theorem IsPerPlanProjectionFeasible.kappaOut_eq_floor {P : ParticipantNetwork V₀ E₀ ER₀}
    {qParam : V₀ → ℝ} {γ : ℝ} {y : InterdictionPlan (SplitHom E₀)} {z w : TwoModePlan ER₀}
    {κIn κOut : V₀ → ℕ} {δIn δOut : V₀ → Bool}
    (h : IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut) (hγ : 0 < γ)
    {i : V₀} (his : i ≠ P.source) (hit : i ≠ P.sink) :
    (κOut i : ℝ) = ↑⌊qParam i * interdictedChildSum y i⌋ :=
  nat_eq_floor_of_bounds hγ (h.2 i his hit).1 (h.2 i his hit).2.1

private theorem natSum_le_floor_of_le {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Fintype (β a)] (g : ∀ a, β a → Bool) {x : ℝ}
    (hle : (∑ a, ∑ b, indicator (g a b)) ≤ x) :
    (∑ a, ∑ b, indicator (g a b)) ≤ ↑⌊x⌋ := by
  let n : ℕ := ∑ a, ∑ b, if g a b = true then 1 else 0
  have hn : (n : ℝ) = ∑ a, ∑ b, indicator (g a b) := by
    simp only [n, Nat.cast_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    cases g a b <;> simp
  rw [← hn] at hle ⊢
  exact_mod_cast Int.le_floor.2 (by exact_mod_cast hle)

private theorem forced_true_of_proj_constraints {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Fintype (β a)] (g w : ∀ a, β a → Bool) {M K : ℝ} {δ : Bool}
    (hKA : (∑ a, ∑ b, indicator (g a b)) ≤ K)
    (h17 : K ≤ M * indicator δ + ∑ a, ∑ b, if g a b = true then indicator (w a b) else 0)
    (h18 : (∑ a, ∑ b, indicator (g a b)) * indicator δ ≤
      ∑ a, ∑ b, if g a b = true then indicator (w a b) else 0)
    {a₀ : α} {b₀ : β a₀} (hg : g a₀ b₀ = true) : w a₀ b₀ = true := by
  cases hw : w a₀ b₀
  · exfalso
    have hlt : (∑ a, ∑ b, if g a b = true then indicator (w a b) else 0) <
        ∑ a, ∑ b, indicator (g a b) := by
      refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_) ⟨a₀, mem_univ a₀, ?_⟩
      · cases g a b <;> [simp; simpa using indicator_le_one (w a b)]
      · refine Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨b₀, mem_univ b₀, ?_⟩
        · cases g a₀ b <;> [simp; simpa using indicator_le_one (w a₀ b)]
        · simp [hg, hw]
    cases hδ : δ
    · simp only [hδ, indicator_false, mul_zero, zero_add] at h17; linarith
    · simp only [hδ, indicator_true, mul_one] at h18; linarith
  · rfl

/-- Self-preservation (Property A of Section 4): whenever a two-mode plan `z` is feasible for `y`
(and satisfies `NoTerminalRestructuring`), every `(w, κ, δ)` satisfying constraints (16)–(21) for
`(y, z)` preserves every active arc of `z`, i.e., `projectTwoMode z w = z`. -/
theorem IsPerPlanProjectionFeasible.projectTwoMode_eq_self_of_feasible
    {P : ParticipantNetwork V₀ E₀ ER₀} {outLim inLim qParam : V₀ → ℝ} {resCost : Assignment ER₀ ℝ}
    {resBudget γ : ℝ} {promoSet crossOrgSet : Finset V₀} {y : InterdictionPlan (SplitHom E₀)}
    {z w : TwoModePlan ER₀} {κIn κOut : V₀ → ℕ} {δIn δOut : V₀ → Bool}
    (hγ : 0 < γ) (hTerm : NoTerminalRestructuring P.source P.sink z)
    (hf : IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y z.1 z.2)
    (hproj : IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut) :
    projectTwoMode z w = z := by
  refine Prod.ext (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_)
    (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_)
  · rw [projectTwoMode_fst, projectPlan_apply]
    cases hz : z.1 e
    · simp
    · obtain ⟨hjs, hjt⟩ := (hTerm e).1 hz
      have hκ := hproj.kappaIn_eq_floor hγ hjs hjt
      have hKA : (∑ i', ∑ e' : ER₀ i' j, indicator (z.1 e')) ≤ (κIn j : ℝ) :=
        hκ ▸ natSum_le_floor_of_le (fun i' (e' : ER₀ i' j) ↦ z.1 e') (hf.2.2.2.1 j)
      have hw : w.1 e = true := forced_true_of_proj_constraints
        (fun i' (e' : ER₀ i' j) ↦ z.1 e') (fun i' (e' : ER₀ i' j) ↦ w.1 e') hKA
        (hproj.1 j hjs hjt).2.2.1 (hproj.1 j hjs hjt).2.2.2 hz
      simp [hw]
  · rw [projectTwoMode_snd, projectPlan_apply]
    cases hz : z.2 e
    · simp
    · obtain ⟨his, hit⟩ := (hTerm e).2 hz
      have hκ := hproj.kappaOut_eq_floor hγ his hit
      have hKA : (∑ j', ∑ e' : ER₀ i j', indicator (z.2 e')) ≤ (κOut i : ℝ) :=
        hκ ▸ natSum_le_floor_of_le (fun j' (e' : ER₀ i j') ↦ z.2 e') (hf.2.2.1 i)
      have hw : w.2 e = true := forced_true_of_proj_constraints
        (fun j' (e' : ER₀ i j') ↦ z.2 e') (fun j' (e' : ER₀ i j') ↦ w.2 e') hKA
        (hproj.2 i his hit).2.2.1 (hproj.2 i his hit).2.2.2 hz
      simp [hw]

private theorem exists_subset_projection_side {α : Type*} [Fintype α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (g : ∀ a, β a → Bool) {q deg sumVal γ : ℝ} (hq : 0 ≤ q) (hsum : 0 ≤ sumVal)
    (hsumDeg : sumVal ≤ deg) (hγ : q * sumVal - 1 + γ ≤ ↑⌊q * sumVal⌋) :
    ∃ (w : ∀ a, β a → Bool) (κ : ℕ) (δ : Bool),
      q * sumVal - 1 + γ ≤ (κ : ℝ) ∧ (κ : ℝ) ≤ q * sumVal ∧
      (κ : ℝ) ≤ q * deg * indicator δ +
        ∑ a, ∑ b : β a, (if g a b = true then indicator (w a b) else 0) ∧
      (∑ a, ∑ b : β a, indicator (g a b)) * indicator δ ≤
        ∑ a, ∑ b : β a, (if g a b = true then indicator (w a b) else 0) ∧
      (∑ a, ∑ b : β a, indicator (g a b && w a b)) ≤ q * sumVal := by
  classical
  let S : Finset (Σ a, β a) := univ.filter (fun p ↦ g p.1 p.2 = true)
  let K : ℕ := ⌊q * sumVal⌋.toNat
  have hfl0 : (0 : ℤ) ≤ ⌊q * sumVal⌋ := Int.floor_nonneg.2 (mul_nonneg hq hsum)
  have hKeq : (K : ℝ) = ↑⌊q * sumVal⌋ := by
    have : (K : ℤ) = ⌊q * sumVal⌋ := Int.toNat_of_nonneg hfl0
    exact_mod_cast this
  have hScard : ((S.card : ℕ) : ℝ) = ∑ a, ∑ b : β a, indicator (g a b) := by
    rw [Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    cases g a b <;> simp
  obtain ⟨T, hTS, hTcard⟩ : ∃ T ⊆ S, T.card = min S.card K := by
    by_cases hle : K ≤ S.card
    · obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hle
      exact ⟨T, hTS, by rw [hTc, min_eq_right hle]⟩
    · exact ⟨S, Subset.rfl, by rw [min_eq_left (le_of_not_ge hle)]⟩
  let w : ∀ a, β a → Bool := fun a b ↦ decide (⟨a, b⟩ ∈ T)
  let δ : Bool := decide (S.card ≤ K)
  have hWsum : (∑ a, ∑ b : β a, if g a b = true then indicator (w a b) else 0) = (T.card : ℝ) := by
    have h1 : (∑ a, ∑ b : β a, if g a b = true then indicator (w a b) else 0) =
        ∑ p : Σ a, β a, if p ∈ T then (1 : ℝ) else 0 := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      by_cases hpT : (⟨a, b⟩ : Σ a, β a) ∈ T
      · have hpS : g a b = true := (mem_filter.1 (hTS hpT)).2
        simp [w, hpT, hpS]
      · cases hg : g a b <;> simp [w, hpT]
    rw [h1, Finset.sum_boole]; simp
  have hAndSum : (∑ a, ∑ b : β a, indicator (g a b && w a b)) = (T.card : ℝ) := by
    rw [← hWsum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ (ite_indicator_eq_and _ _).symm
  refine ⟨w, K, δ, hKeq ▸ hγ, hKeq ▸ Int.floor_le _, ?_, ?_, ?_⟩
  · rw [hWsum, hTcard]
    by_cases hle : S.card ≤ K
    · simp only [δ, hle, decide_true, indicator_true, mul_one]
      have h1 : (K : ℝ) ≤ q * deg :=
        (hKeq ▸ Int.floor_le _).trans (mul_le_mul_of_nonneg_left hsumDeg hq)
      have h2 : (0 : ℝ) ≤ (min S.card K : ℕ) := Nat.cast_nonneg _
      linarith
    · simp only [δ, hle, decide_false, indicator_false, mul_zero, zero_add,
        min_eq_right (le_of_not_ge hle), le_refl]
  · rw [hWsum, ← hScard, hTcard]
    by_cases hle : S.card ≤ K
    · simp [δ, hle]
    · simp [δ, hle]
  · rw [hAndSum, hTcard]
    exact ((Nat.cast_le.2 (min_le_right _ _)).trans (hKeq ▸ Int.floor_le _))

/-- Feasible projection existence (Property B of Section 4): for any `outLim, inLim, qParam ≥ 0`
(including fractional `qParam` and `inLim > qParam` or `outLim > qParam`), for any `y ∈ Y` and any
previously visited `z ∈ Z₂(y₀)`, there exist `(w, κ, δ)` satisfying (16)–(21) whose projected
sub-plan `projectTwoMode z w` belongs to `Z₂(y)`. -/
theorem exists_perPlanProjection_feasible_in_Z {P : ParticipantNetwork V₀ E₀ ER₀}
    {outLim inLim qParam : V₀ → ℝ} {resCost : Assignment ER₀ ℝ} {resBudget γ : ℝ}
    {promoSet crossOrgSet : Finset V₀} {Y : Set (InterdictionPlan (SplitHom E₀))}
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    {y₀ y : InterdictionPlan (SplitHom E₀)} (hy : y ∈ Y) {z : TwoModePlan ER₀}
    (hf₀ : IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y₀ z.1 z.2) :
    ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut ∧
      IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet y
        (projectPlan z.1 w.1) (projectPlan z.2 w.2) := by
  classical
  have hInEx : ∀ j : V₀, ∃ (wj : ∀ i, ER₀ i j → Bool) (κj : ℕ) (δj : Bool),
      (j ≠ P.source → j ≠ P.sink →
        qParam j * interdictedParentSum y j - 1 + γ ≤ (κj : ℝ) ∧
        (κj : ℝ) ≤ qParam j * interdictedParentSum y j ∧
        (κj : ℝ) ≤ qParam j * inDeg E₀ j * indicator δj +
          ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator (wj i e) else 0) ∧
        (∑ i, ∑ e : ER₀ i j, indicator (z.1 e)) * indicator δj ≤
          ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator (wj i e) else 0)) ∧
      (∑ i, ∑ e : ER₀ i j, indicator (z.1 e && wj i e)) ≤ qParam j * interdictedParentSum y j := by
    intro j
    by_cases hj : j ≠ P.source ∧ j ≠ P.sink
    · obtain ⟨wj, κj, δj, h1, h2, h3, h4, h5⟩ := exists_subset_projection_side
        (fun i (e : ER₀ i j) ↦ z.1 e) (hq j) (interdictedParentSum_nonneg y j)
        (interdictedParentSum_le_inDeg y j) ((hγ.2 y hy).1 j hj.1 hj.2)
      exact ⟨wj, κj, δj, fun _ _ ↦ ⟨h1, h2, h3, h4⟩, h5⟩
    · refine ⟨fun _ _ ↦ false, 0, false, fun hjs hjt ↦ False.elim (hj ⟨hjs, hjt⟩), ?_⟩
      simpa using mul_nonneg (hq j) (interdictedParentSum_nonneg y j)
  have hOutEx : ∀ i : V₀, ∃ (wi : ∀ j, ER₀ i j → Bool) (κi : ℕ) (δi : Bool),
      (i ≠ P.source → i ≠ P.sink →
        qParam i * interdictedChildSum y i - 1 + γ ≤ (κi : ℝ) ∧
        (κi : ℝ) ≤ qParam i * interdictedChildSum y i ∧
        (κi : ℝ) ≤ qParam i * outDeg E₀ i * indicator δi +
          ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator (wi j e) else 0) ∧
        (∑ j, ∑ e : ER₀ i j, indicator (z.2 e)) * indicator δi ≤
          ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator (wi j e) else 0)) ∧
      (∑ j, ∑ e : ER₀ i j, indicator (z.2 e && wi j e)) ≤ qParam i * interdictedChildSum y i := by
    intro i
    by_cases hi : i ≠ P.source ∧ i ≠ P.sink
    · obtain ⟨wi, κi, δi, h1, h2, h3, h4, h5⟩ := exists_subset_projection_side
        (fun j (e : ER₀ i j) ↦ z.2 e) (hq i) (interdictedChildSum_nonneg y i)
        (interdictedChildSum_le_outDeg y i) ((hγ.2 y hy).2 i hi.1 hi.2)
      exact ⟨wi, κi, δi, fun _ _ ↦ ⟨h1, h2, h3, h4⟩, h5⟩
    · refine ⟨fun _ _ ↦ false, 0, false, fun his hit ↦ False.elim (hi ⟨his, hit⟩), ?_⟩
      simpa using mul_nonneg (hq i) (interdictedChildSum_nonneg y i)
  choose wIn κIn δIn hwIn using hInEx
  choose wOut κOut δOut hwOut using hOutEx
  let w : TwoModePlan ER₀ := (fun i j e ↦ wIn j i e, fun i j e ↦ wOut i j e)
  obtain ⟨hL, hE, -, -, hD, hB, hPr, hCr⟩ :=
    hf₀.mono hCost (projectPlan_le_left z.1 w.1) (projectPlan_le_left z.2 w.2)
  exact ⟨w, κIn, κOut, δIn, δOut,
    ⟨fun j hjs hjt ↦ (hwIn j).1 hjs hjt, fun i his hit ↦ (hwOut i).1 his hit⟩,
    ⟨hL, hE, fun i ↦ (hwOut i).2, fun j ↦ (hwIn j).2, hD, hB, hPr, hCr⟩⟩

/-- Every `(y, z)` with `y ∈ Y` admits at least one `(w, κ, δ)` satisfying (16)–(21)
(namely `w = (true, true)`, `δ = (true, true)`, `κ = ⌊q * sum⌋.toNat`). -/
theorem exists_perPlanProjection_any {P : ParticipantNetwork V₀ E₀ ER₀} {qParam : V₀ → ℝ} {γ : ℝ}
    {Y : Set (InterdictionPlan (SplitHom E₀))} (hγ : IsValidFloorEps P Y qParam γ)
    (hq : ∀ i, 0 ≤ qParam i) {y : InterdictionPlan (SplitHom E₀)} (hy : y ∈ Y)
    (z : TwoModePlan ER₀) :
    ∃ w κIn κOut δIn δOut, IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut := by
  refine ⟨(fun _ _ _ ↦ true, fun _ _ _ ↦ true),
    fun j ↦ ⌊qParam j * interdictedParentSum y j⌋.toNat,
    fun i ↦ ⌊qParam i * interdictedChildSum y i⌋.toNat,
    fun _ ↦ true, fun _ ↦ true, ⟨fun j hjs hjt ↦ ?_, fun i his hit ↦ ?_⟩⟩
  · have hfl : ((⌊qParam j * interdictedParentSum y j⌋.toNat : ℕ) : ℝ) =
        ↑⌊qParam j * interdictedParentSum y j⌋ := by
      have : (⌊qParam j * interdictedParentSum y j⌋.toNat : ℤ) =
          ⌊qParam j * interdictedParentSum y j⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.2
          (mul_nonneg (hq j) (interdictedParentSum_nonneg y j)))
      exact_mod_cast this
    have hsumNonneg : 0 ≤ ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator true else 0) :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hsumEq : (∑ i, ∑ e : ER₀ i j, indicator (z.1 e)) =
        ∑ i, ∑ e : ER₀ i j, (if z.1 e = true then indicator true else 0) :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun e _ ↦ by cases z.1 e <;> simp
    refine ⟨hfl ▸ (hγ.2 y hy).1 j hjs hjt, hfl ▸ Int.floor_le _, ?_, by simp [hsumEq]⟩
    have hdeg : qParam j * interdictedParentSum y j ≤ qParam j * inDeg E₀ j :=
      mul_le_mul_of_nonneg_left (interdictedParentSum_le_inDeg y j) (hq j)
    have hle := hfl ▸ Int.floor_le (qParam j * interdictedParentSum y j)
    simp only [indicator_true, mul_one] at hsumNonneg ⊢; linarith
  · have hfl : ((⌊qParam i * interdictedChildSum y i⌋.toNat : ℕ) : ℝ) =
        ↑⌊qParam i * interdictedChildSum y i⌋ := by
      have : (⌊qParam i * interdictedChildSum y i⌋.toNat : ℤ) =
          ⌊qParam i * interdictedChildSum y i⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.2
          (mul_nonneg (hq i) (interdictedChildSum_nonneg y i)))
      exact_mod_cast this
    have hsumNonneg : 0 ≤ ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator true else 0) :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hsumEq : (∑ j, ∑ e : ER₀ i j, indicator (z.2 e)) =
        ∑ j, ∑ e : ER₀ i j, (if z.2 e = true then indicator true else 0) :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun e _ ↦ by cases z.2 e <;> simp
    refine ⟨hfl ▸ (hγ.2 y hy).2 i his hit, hfl ▸ Int.floor_le _, ?_, by simp [hsumEq]⟩
    have hdeg : qParam i * interdictedChildSum y i ≤ qParam i * outDeg E₀ i :=
      mul_le_mul_of_nonneg_left (interdictedChildSum_le_outDeg y i) (hq i)
    have hle := hfl ▸ Int.floor_le (qParam i * interdictedChildSum y i)
    simp only [indicator_true, mul_one] at hsumNonneg ⊢; linarith

end PerPlanProjection

/-! ### Section 4 Master Problems (22)–(23) and Theorem 3 (`main.tex:469-517`) -/

namespace ParticipantNetwork

section PerPlanMaster

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  [Fintype V₀] [DecidableEq V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]
  (P : ParticipantNetwork V₀ E₀ ER₀)

/-- Feasibility in the full-enumeration per-plan master problem Eq. (22) (`\eqref{tlfFEwP}`,
`main.tex:472-488`) over `allTwoModePool`. -/
@[expose] def IsPerPlanFEwPFeasible (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget γ : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (η : ℝ) (y : InterdictionPlan (SplitHom E₀))
    (w : TwoModePlan ER₀ → TwoModePlan ER₀)
    (κIn κOut : TwoModePlan ER₀ → V₀ → ℕ) (δIn δOut : TwoModePlan ER₀ → V₀ → Bool)
    (π : TwoModePlan ER₀ → V₀ × Bool → ℝ)
    (θ : TwoModePlan ER₀ → Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  y ∈ Y ∧ ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
    IsPerPlanProjectionFeasible P qParam γ y z (w z) (κIn z) (κOut z) (δIn z) (δOut z) ∧
    P.splitDualObj (θ z) ≤ η ∧
    P.IsTwoModeDualFeasible y z.1 z.2 (w z).1 (w z).2 (π z) (θ z)

/-- Optimal objective value of the full-enumeration per-plan master problem Eq. (22)
(`\eqref{tlfFEwP}`, `main.tex:472-488`). -/
noncomputable def perPlanFEwPOptVal (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget γ : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) : ℝ :=
  sInf {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
    P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y
      η y w κIn κOut δIn δOut π θ}

/-- Feasibility in the partial-enumeration per-plan master problem Eq. (23) (`\eqref{tlfPEwP}`,
`main.tex:493-509`) over an indexed subset pool `pool : Fin n → TwoModePlan ER₀`. -/
@[expose] def IsPerPlanPEwPFeasible (qParam : V₀ → ℝ) (γ : ℝ)
    (Y : Set (InterdictionPlan (SplitHom E₀))) {n : ℕ} (pool : Fin n → TwoModePlan ER₀)
    (η : ℝ) (y : InterdictionPlan (SplitHom E₀))
    (w : Fin n → TwoModePlan ER₀) (κIn κOut : Fin n → V₀ → ℕ) (δIn δOut : Fin n → V₀ → Bool)
    (π : Fin n → V₀ × Bool → ℝ)
    (θ : Fin n → Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  y ∈ Y ∧ ∀ k : Fin n,
    IsPerPlanProjectionFeasible P qParam γ y (pool k) (w k) (κIn k) (κOut k) (δIn k) (δOut k) ∧
    P.splitDualObj (θ k) ≤ η ∧
    P.IsTwoModeDualFeasible y (pool k).1 (pool k).2 (w k).1 (w k).2 (π k) (θ k)

/-- Optimal objective value of the partial-enumeration per-plan master problem Eq. (23)
(`\eqref{tlfPEwP}`, `main.tex:493-509`). -/
noncomputable def perPlanPEwPOptVal (qParam : V₀ → ℝ) (γ : ℝ)
    (Y : Set (InterdictionPlan (SplitHom E₀))) {n : ℕ} (pool : Fin n → TwoModePlan ER₀) : ℝ :=
  sInf {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
    P.IsPerPlanPEwPFeasible qParam γ Y pool η y w κIn κOut δIn δOut π θ}

variable {outLim inLim qParam : V₀ → ℝ} {resCost : Assignment ER₀ ℝ} {resBudget γ : ℝ}
  {promoSet crossOrgSet : Finset V₀} {Y : Set (InterdictionPlan (SplitHom E₀))}

private noncomputable def minPerPlanProjectedFlow (qParam : V₀ → ℝ) (γ : ℝ)
    (y : InterdictionPlan (SplitHom E₀)) (z : TwoModePlan ER₀) : ℝ :=
  sInf {v : ℝ | ∃ w κIn κOut δIn δOut,
    IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut ∧
    P.toRestructuringNetwork.maxFlowVal y
      (SplitRestHom.assignment (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2))) = v}

private theorem exists_opt_perPlanProj (hγ : IsValidFloorEps P Y qParam γ)
    (hq : ∀ i, 0 ≤ qParam i) {y : InterdictionPlan (SplitHom E₀)} (hy : y ∈ Y)
    (z : TwoModePlan ER₀) :
    ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut ∧
      P.toRestructuringNetwork.maxFlowVal y
        (SplitRestHom.assignment (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2))) =
        P.minPerPlanProjectedFlow qParam γ y z := by
  let S : Set (TwoModePlan ER₀) :=
    {w | ∃ κIn κOut δIn δOut, IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut}
  have hSne : S.Nonempty := by
    obtain ⟨w, κIn, κOut, δIn, δOut, h⟩ := exists_perPlanProjection_any hγ hq hy z
    exact ⟨w, κIn, κOut, δIn, δOut, h⟩
  let f : TwoModePlan ER₀ → ℝ := fun w ↦ P.toRestructuringNetwork.maxFlowVal y
    (SplitRestHom.assignment (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2)))
  obtain ⟨wStar, ⟨κIn, κOut, δIn, δOut, hStar⟩, hmin⟩ :=
    Set.exists_min_image S f (Set.toFinite S) hSne
  have hImg : {v : ℝ | ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut ∧ f w = v} = f '' S := by
    ext v; simp [S]
  have hlb : ∀ v ∈ f '' S, f wStar ≤ v := by rintro _ ⟨w, hw, rfl⟩; exact hmin w hw
  have heq : P.minPerPlanProjectedFlow qParam γ y z = f wStar := by
    rw [minPerPlanProjectedFlow, hImg]
    exact le_antisymm (csInf_le ⟨f wStar, hlb⟩ ⟨wStar, ⟨κIn, κOut, δIn, δOut, hStar⟩, rfl⟩)
      (le_csInf ⟨f wStar, wStar, ⟨κIn, κOut, δIn, δOut, hStar⟩, rfl⟩ hlb)
  exact ⟨wStar, κIn, κOut, δIn, δOut, hStar, heq.symm⟩

private theorem minPerPlanProjectedFlow_le {y : InterdictionPlan (SplitHom E₀)}
    {z w : TwoModePlan ER₀} {κIn κOut : V₀ → ℕ} {δIn δOut : V₀ → Bool}
    (h : IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut) :
    P.minPerPlanProjectedFlow qParam γ y z ≤ P.toRestructuringNetwork.maxFlowVal y
      (SplitRestHom.assignment (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2))) := by
  have hbdd : BddBelow {v : ℝ | ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ y z w κIn κOut δIn δOut ∧
      P.toRestructuringNetwork.maxFlowVal y (SplitRestHom.assignment
        (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2))) = v} :=
    ⟨0, fun _ ⟨_, _, _, _, _, _, hv⟩ ↦ hv ▸ P.toRestructuringNetwork.maxFlowVal_nonneg _ _⟩
  exact csInf_le hbdd ⟨w, κIn, κOut, δIn, δOut, h, rfl⟩

/-- Attainment of the partial-enumeration per-plan master problem Eq. (23) for any nonempty finite
pool `pool : Fin n → TwoModePlan ER₀` (`[NeZero n]`). -/
theorem exists_opt_perPlanPEwP {n : ℕ} [NeZero n] (pool : Fin n → TwoModePlan ER₀)
    (hY : Y.Nonempty) (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    ∃ y w κIn κOut δIn δOut π θ,
      P.IsPerPlanPEwPFeasible qParam γ Y pool (P.perPlanPEwPOptVal qParam γ Y pool)
        y w κIn κOut δIn δOut π θ := by
  let fPE : InterdictionPlan (SplitHom E₀) → ℝ :=
    fun y ↦ sSup (Set.range fun k : Fin n ↦ P.minPerPlanProjectedFlow qParam γ y (pool k))
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image Y fPE (Set.toFinite Y) hY
  choose w₀ κIn₀ κOut₀ δIn₀ δOut₀ hw₀ using
    fun k : Fin n ↦ P.exists_opt_perPlanProj hγ hq hy₀ (pool k)
  choose π₀ θ₀ hdual₀ using fun k : Fin n ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal y₀ (pool k).1 (pool k).2 (w₀ k).1 (w₀ k).2
  have hfeas₀ : P.IsPerPlanPEwPFeasible qParam γ Y pool (fPE y₀) y₀
      w₀ κIn₀ κOut₀ δIn₀ δOut₀ π₀ θ₀ :=
    ⟨hy₀, fun k ↦ ⟨(hw₀ k).1,
      ((hdual₀ k).2.trans (hw₀ k).2).trans_le (le_csSup (Set.toFinite _).bddAbove ⟨k, rfl⟩),
      (hdual₀ k).1⟩⟩
  have hlb : ∀ η ∈ {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
      P.IsPerPlanPEwPFeasible qParam γ Y pool η y w κIn κOut δIn δOut π θ}, fPE y₀ ≤ η := by
    rintro η ⟨y, w, κIn, κOut, δIn, δOut, π, θ, hy, hall⟩
    refine (hmin y hy).trans (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
    rintro _ ⟨k, rfl⟩
    exact (P.minPerPlanProjectedFlow_le (hall k).1).trans
      ((P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible (hall k).2.2).trans (hall k).2.1)
  have heq : P.perPlanPEwPOptVal qParam γ Y pool = fPE y₀ :=
    le_antisymm (csInf_le ⟨fPE y₀, hlb⟩ ⟨y₀, w₀, κIn₀, κOut₀, δIn₀, δOut₀, π₀, θ₀, hfeas₀⟩)
      (le_csInf ⟨fPE y₀, y₀, w₀, κIn₀, κOut₀, δIn₀, δOut₀, π₀, θ₀, hfeas₀⟩ hlb)
  exact ⟨y₀, w₀, κIn₀, κOut₀, δIn₀, δOut₀, π₀, θ₀, heq.symm ▸ hfeas₀⟩

/-- Theorem 3 (`\label{thrm:LB}`, `main.tex:511-514`): the optimal objective value of the per-plan
partial-enumeration master problem Eq. (23) (`\eqref{tlfPEwP}`) is a valid lower bound on the
full-enumeration master problem Eq. (22) (`\eqref{tlfFEwP}`). -/
theorem perPlanPEwPOptVal_le_perPlanFEwPOptVal {n : ℕ} [NeZero n]
    {pool : Fin n → TwoModePlan ER₀}
    (hP : ∀ k, pool k ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y)
    (hY : Y.Nonempty) (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    P.perPlanPEwPOptVal qParam γ Y pool ≤
      P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y := by
  have hBdd : BddBelow {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
      P.IsPerPlanPEwPFeasible qParam γ Y pool η y w κIn κOut δIn δOut π θ} :=
    ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, _, hall⟩ ↦
      (P.toRestructuringNetwork.maxFlowVal_nonneg _ _).trans
        ((P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible (hall 0).2.2).trans (hall 0).2.1)⟩
  obtain ⟨y₀, hy₀⟩ := hY
  choose w₀ κIn₀ κOut₀ δIn₀ δOut₀ hw₀ using fun z : TwoModePlan ER₀ ↦
    exists_perPlanProjection_any hγ hq hy₀ z
  choose π₀ θ₀ hdual₀ using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal y₀ z.1 z.2 (w₀ z).1 (w₀ z).2
  let η₀ : ℝ := sSup ((fun z : TwoModePlan ER₀ ↦ P.splitDualObj (θ₀ z)) ''
    allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y)
  have hNE : {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
      P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y
        η y w κIn κOut δIn δOut π θ}.Nonempty :=
    ⟨η₀, y₀, w₀, κIn₀, κOut₀, δIn₀, δOut₀, π₀, θ₀, hy₀, fun z hz ↦
      ⟨hw₀ z, le_csSup ((Set.toFinite _).image _).bddAbove ⟨z, hz, rfl⟩, (hdual₀ z).1⟩⟩
  exact csInf_le_csInf hBdd hNE fun η ⟨y, w, κIn, κOut, δIn, δOut, π, θ, hy, hall⟩ ↦
    ⟨y, fun k ↦ w (pool k), fun k ↦ κIn (pool k), fun k ↦ κOut (pool k),
      fun k ↦ δIn (pool k), fun k ↦ δOut (pool k), fun k ↦ π (pool k), fun k ↦ θ (pool k),
      hy, fun k ↦ hall (pool k) (hP k)⟩

/-- Exact equivalence of Section 4 full-enumeration master Eq. (22) (`\eqref{tlfFEwP}`) and
Model (1) (`bilevelOptVal`) for arbitrary nonnegative `(outLim, inLim, qParam)`. -/
theorem perPlanFEwPOptVal_eq_bilevelOptVal (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget
      promoSet crossOrgSet y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z) :
    P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y =
      P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) := by
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  let pool := allTwoModePool (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet Y
  let N := P.toRestructuringNetwork
  obtain ⟨yStar, hyStar, -, hyEq⟩ := N.exists_isMinOn_bilevelOpt (Z := Z) hY
  have hProjStar : ∀ z : TwoModePlan ER₀, ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ yStar z w κIn κOut δIn δOut ∧
      (z ∈ pool → IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
        yStar (projectPlan z.1 w.1) (projectPlan z.2 w.2)) := by
    intro z
    by_cases hz : z ∈ pool
    · obtain ⟨y₀, -, hf₀⟩ := mem_allTwoModePool_iff.1 hz
      obtain ⟨w, κIn, κOut, δIn, δOut, hp, hf⟩ :=
        exists_perPlanProjection_feasible_in_Z hγ hq hCost hyStar hf₀
      exact ⟨w, κIn, κOut, δIn, δOut, hp, fun _ ↦ hf⟩
    · obtain ⟨w, κIn, κOut, δIn, δOut, hp⟩ := exists_perPlanProjection_any hγ hq hyStar z
      exact ⟨w, κIn, κOut, δIn, δOut, hp, fun h ↦ (hz h).elim⟩
  choose wStar κInStar κOutStar δInStar δOutStar hwStar using hProjStar
  choose πStar θStar hdualStar using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal yStar z.1 z.2 (wStar z).1 (wStar z).2
  have hfeStar : P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet
      crossOrgSet Y (N.bilevelOptVal Y Z) yStar wStar κInStar κOutStar δInStar δOutStar
      πStar θStar := by
    refine ⟨hyStar, fun z hz ↦ ⟨(hwStar z).1, ?_, (hdualStar z).1⟩⟩
    rw [(hdualStar z).2, ← hyEq]
    exact N.maxFlowVal_le_optResponseVal ⟨_, _, (hwStar z).2 hz, rfl⟩
  have hlb : ∀ η ∈ {η : ℝ | ∃ y w κIn κOut δIn δOut π θ,
      P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y
        η y w κIn κOut δIn δOut π θ}, N.bilevelOptVal Y Z ≤ η := by
    rintro η ⟨y, w, κIn, κOut, δIn, δOut, π, θ, hy, hall⟩
    have hZy : (Z y).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hZ y hy; exact ⟨_, z₀.1, z₀.2, hz₀, rfl⟩
    refine (N.bilevelOptVal_le hy).trans (N.optResponseVal_le hZy ?_)
    rintro _ ⟨zI, zO, hf, rfl⟩
    have hzPool : (zI, zO) ∈ pool := mem_allTwoModePool_iff.2 ⟨y, hy, hf⟩
    obtain ⟨hproj, hη, hdual⟩ := hall (zI, zO) hzPool
    have hself := hproj.projectTwoMode_eq_self_of_feasible hγ.1 (hTerm (zI, zO) hzPool) hf
    have h1 : projectPlan zI (w (zI, zO)).1 = zI := congrArg Prod.fst hself
    have h2 : projectPlan zO (w (zI, zO)).2 = zO := congrArg Prod.snd hself
    have hle := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
    rw [h1, h2] at hle
    exact hle.trans hη
  exact le_antisymm
    (csInf_le ⟨_, hlb⟩ ⟨yStar, wStar, κInStar, κOutStar, δInStar, δOutStar, πStar, θStar, hfeStar⟩)
    (le_csInf ⟨_, yStar, wStar, κInStar, κOutStar, δInStar, δOutStar, πStar, θStar, hfeStar⟩ hlb)

/-- Exact equivalence between Eq. (22) (`\eqref{tlfFEwP}`) and Eq. (15) (`\eqref{tlfFE}`). -/
theorem perPlanFEwPOptVal_eq_tlfFEOptVal (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget
      promoSet crossOrgSet y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z) :
    P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y =
      P.twoModeTlfFEOptVal Y
        (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) :=
  (P.perPlanFEwPOptVal_eq_bilevelOptVal hY hZ hγ hq hCost hTerm).trans
    (P.twoModeTlfFEOptVal_eq_bilevelOptVal hY hZ).symm

end PerPlanMaster

end ParticipantNetwork

/-! ### Section 4.1 rational `q_i = a_i / b_i` specialization (25)–(26) (`main.tex:568-578`) -/

section RationalSharedW

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  [Fintype V₀] [∀ i j, Fintype (E₀ i j)]

/-- Compact shared-`(w^{in}, w^{out})` constraints (25)–(26) (`main.tex:573-574`) for rational
`q_i = a_i / b_i` when `l_i = s_j = 1` (more generally `l_i, s_j ≤ 1`). -/
@[expose] def IsRationalSharedWFeasible (ER₀ : V₀ → V₀ → Type w) (a b : V₀ → ℕ)
    (y : InterdictionPlan (SplitHom E₀)) (w : TwoModePlan ER₀) : Prop :=
  (∀ ⦃i j⦄ (e : ER₀ i j),
    (a j : ℝ) * interdictedParentSum y j - (b j : ℝ) + 1 ≤
      (a j : ℝ) * inDeg E₀ j * indicator (w.1 e)) ∧
  (∀ ⦃i j⦄ (e : ER₀ i j),
    (a i : ℝ) * interdictedChildSum y i - (b i : ℝ) + 1 ≤
      (a i : ℝ) * outDeg E₀ i * indicator (w.2 e))

/-- Minimal incoming indicator for (25): active iff `q_j ∑_{h:(h,j) ∈ A} y_h ≥ 1`, i.e.,
`b_j ≤ a_j * interdictedParentNat y j`. -/
@[expose] def minRationalWIn (a b : V₀ → ℕ) (y : InterdictionPlan (SplitHom E₀)) :
    RestructuringPlan ER₀ :=
  fun _ j _ ↦ decide (b j ≤ a j * interdictedParentNat y j)

/-- Minimal outgoing indicator for (26): active iff `q_i ∑_{h:(i,h) ∈ A} y_h ≥ 1`, i.e.,
`b_i ≤ a_i * interdictedChildNat y i`. -/
@[expose] def minRationalWOut (a b : V₀ → ℕ) (y : InterdictionPlan (SplitHom E₀)) :
    RestructuringPlan ER₀ :=
  fun i _ _ ↦ decide (b i ≤ a i * interdictedChildNat y i)

/-- Minimal shared two-mode indicator `(minRationalWIn, minRationalWOut)` for (25)–(26). -/
@[expose] def minRationalW (a b : V₀ → ℕ) (y : InterdictionPlan (SplitHom E₀)) :
    TwoModePlan ER₀ :=
  (minRationalWIn a b y, minRationalWOut a b y)

private theorem rational_ineq_iff {a b s : ℕ} {d : ℝ} {wb : Bool} (hb : 1 ≤ b)
    (hsd : (s : ℝ) ≤ d) :
    ((a : ℝ) * (s : ℝ) - (b : ℝ) + 1 ≤ (a : ℝ) * d * indicator wb) ↔
      decide (b ≤ a * s) ≤ wb := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  by_cases h : b ≤ a * s
  · have hpos : (0 : ℝ) < (a : ℝ) * (s : ℝ) - (b : ℝ) + 1 := by
      have hba : (b : ℝ) ≤ (a : ℝ) * (s : ℝ) := by exact_mod_cast h
      linarith
    simp only [h, decide_true]
    cases wb
    · simp only [indicator_false, mul_zero]
      exact ⟨fun hle ↦ by linarith, fun hle ↦ Bool.noConfusion (Bool.eq_true_of_true_le hle)⟩
    · simp only [indicator_true, mul_one]
      exact ⟨fun _ ↦ Bool.le_true _, fun _ ↦ by linarith [mul_le_mul_of_nonneg_left hsd ha0]⟩
  · have hlt : a * s + 1 ≤ b := Nat.succ_le_of_lt (lt_of_not_ge h)
    have hle0 : (a : ℝ) * (s : ℝ) - (b : ℝ) + 1 ≤ 0 := by
      have hba : (a : ℝ) * (s : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith
    simp only [h, decide_false]
    have hd0 : 0 ≤ d := (Nat.cast_nonneg s).trans hsd
    exact ⟨fun _ ↦ Bool.false_le _,
      fun _ ↦ hle0.trans (mul_nonneg (mul_nonneg ha0 hd0) (indicator_nonneg wb))⟩

/-- Exact characterization of Section 4.1 constraints (25)–(26): for `1 ≤ b_i`, `w` satisfies
`IsRationalSharedWFeasible a b y w` iff `minRationalWIn a b y ≤ w.1 ∧ minRationalWOut a b y ≤ w.2`.
-/
theorem isRationalSharedWFeasible_iff {a b : V₀ → ℕ} (hb : ∀ i, 1 ≤ b i)
    (y : InterdictionPlan (SplitHom E₀)) (w : TwoModePlan ER₀) :
    IsRationalSharedWFeasible ER₀ a b y w ↔
      minRationalWIn a b y ≤ w.1 ∧ minRationalWOut a b y ≤ w.2 := by
  constructor
  · rintro ⟨hI, hO⟩
    refine ⟨fun i j e ↦ ?_, fun i j e ↦ ?_⟩
    · have h1 := hI e
      rw [← natCast_interdictedParentNat] at h1
      exact (rational_ineq_iff (hb j)
        ((natCast_interdictedParentNat y j).symm ▸ interdictedParentSum_le_inDeg y j)).1 h1
    · have h1 := hO e
      rw [← natCast_interdictedChildNat] at h1
      exact (rational_ineq_iff (hb i)
        ((natCast_interdictedChildNat y i).symm ▸ interdictedChildSum_le_outDeg y i)).1 h1
  · rintro ⟨hI, hO⟩
    refine ⟨fun i j e ↦ ?_, fun i j e ↦ ?_⟩
    · rw [← natCast_interdictedParentNat]
      exact (rational_ineq_iff (hb j)
        ((natCast_interdictedParentNat y j).symm ▸ interdictedParentSum_le_inDeg y j)).2 (hI i j e)
    · rw [← natCast_interdictedChildNat]
      exact (rational_ineq_iff (hb i)
        ((natCast_interdictedChildNat y i).symm ▸ interdictedChildSum_le_outDeg y i)).2 (hO i j e)

theorem isRationalSharedWFeasible_min {a b : V₀ → ℕ} (hb : ∀ i, 1 ≤ b i)
    (y : InterdictionPlan (SplitHom E₀)) :
    IsRationalSharedWFeasible ER₀ a b y (minRationalW a b y) :=
  (isRationalSharedWFeasible_iff hb y _).2 ⟨le_rfl, le_rfl⟩

variable [∀ i j, Fintype (ER₀ i j)] {outLim inLim : V₀ → ℝ} {a b : V₀ → ℕ}
  {resCost : Assignment ER₀ ℝ} {resBudget : ℝ} {promoSet crossOrgSet : Finset V₀}

/-- Any two-mode plan feasible for `y` under `q_i = a_i / b_i` is fixed by any `(25)-(26)`-feasible
`w`. -/
theorem IsFeasibleTwoModePlan.projectTwoMode_eq_self_of_rational
    {y : InterdictionPlan (SplitHom E₀)} {z w : TwoModePlan ER₀} (hb : ∀ i, 1 ≤ b i)
    (hf : IsFeasibleTwoModePlan outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
      promoSet crossOrgSet y z.1 z.2)
    (hw : IsRationalSharedWFeasible ER₀ a b y w) :
    projectTwoMode z w = z := by
  obtain ⟨hI, hO⟩ := (isRationalSharedWFeasible_iff hb y w).1 hw
  refine Prod.ext (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_)
    (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_)
  · rw [projectTwoMode_fst, projectPlan_apply]
    cases hz : z.1 e; · simp
    have h1 : (1 : ℝ) ≤ (a j : ℝ) / (b j : ℝ) * interdictedParentSum y j := by
      have hterm : (1 : ℝ) ≤ ∑ i', ∑ e' : ER₀ i' j, indicator (z.1 e') := by
        simpa [hz] using (Finset.single_le_sum (fun e' _ ↦ indicator_nonneg (z.1 e'))
          (mem_univ e)).trans (Finset.single_le_sum
            (f := fun i' ↦ ∑ e' : ER₀ i' j, indicator (z.1 e'))
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _) (mem_univ i))
      exact hterm.trans (hf.2.2.2.1 j)
    have hbjPos : (0 : ℝ) < (b j : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hb j)
    rw [← natCast_interdictedParentNat, div_mul_eq_mul_div, le_div_iff₀ hbjPos, one_mul] at h1
    have hnat : b j ≤ a j * interdictedParentNat y j := by exact_mod_cast h1
    have hmin : minRationalWIn (E₀ := E₀) (ER₀ := ER₀) a b y e = true := by
      simp [minRationalWIn, hnat]
    simp [Bool.eq_true_of_true_le (hmin ▸ hI i j e)]
  · rw [projectTwoMode_snd, projectPlan_apply]
    cases hz : z.2 e; · simp
    have h1 : (1 : ℝ) ≤ (a i : ℝ) / (b i : ℝ) * interdictedChildSum y i := by
      have hterm : (1 : ℝ) ≤ ∑ j', ∑ e' : ER₀ i j', indicator (z.2 e') := by
        simpa [hz] using (Finset.single_le_sum (fun e' _ ↦ indicator_nonneg (z.2 e'))
          (mem_univ e)).trans (Finset.single_le_sum
            (f := fun j' ↦ ∑ e' : ER₀ i j', indicator (z.2 e'))
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _) (mem_univ j))
      exact hterm.trans (hf.2.2.1 i)
    have hbiPos : (0 : ℝ) < (b i : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hb i)
    rw [← natCast_interdictedChildNat, div_mul_eq_mul_div, le_div_iff₀ hbiPos, one_mul] at h1
    have hnat : b i ≤ a i * interdictedChildNat y i := by exact_mod_cast h1
    have hmin : minRationalWOut (E₀ := E₀) (ER₀ := ER₀) a b y e = true := by
      simp [minRationalWOut, hnat]
    simp [Bool.eq_true_of_true_le (hmin ▸ hO i j e)]

/-- Under `outLim i ≤ 1`, `inLim j ≤ 1`, and `q_i = a_i / b_i` (`1 ≤ b_i`), projecting any
previously visited plan via `minRationalW a b y` produces a feasible plan for `y`
(`main.tex:570-577`). -/
theorem IsFeasibleTwoModePlan.project_minRationalW {y₀ : InterdictionPlan (SplitHom E₀)}
    (y : InterdictionPlan (SplitHom E₀)) {z : TwoModePlan ER₀} (hb : ∀ i, 1 ≤ b i)
    (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hf : IsFeasibleTwoModePlan outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
      promoSet crossOrgSet y₀ z.1 z.2) :
    IsFeasibleTwoModePlan outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
      promoSet crossOrgSet y
      (projectPlan z.1 (minRationalWIn a b y)) (projectPlan z.2 (minRationalWOut a b y)) := by
  obtain ⟨hL, hE, -, -, hD, hB, hPr, hCr⟩ :=
    hf.mono hCost (projectPlan_le_left z.1 _) (projectPlan_le_left z.2 _)
  refine ⟨hL, hE, fun i ↦ ?_, fun j ↦ ?_, hD, hB, hPr, hCr⟩
  · by_cases htrig : b i ≤ a i * interdictedChildNat y i
    · have hbiPos : (0 : ℝ) < (b i : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hb i)
      have hge1 : (1 : ℝ) ≤ (a i : ℝ) / (b i : ℝ) * interdictedChildSum y i := by
        rw [← natCast_interdictedChildNat, div_mul_eq_mul_div, le_div_iff₀ hbiPos, one_mul]
        exact_mod_cast htrig
      exact ((hL i).trans (hout i)).trans hge1
    · have h0 : (∑ j, ∑ e : ER₀ i j, indicator (projectPlan z.2 (minRationalWOut a b y) e)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [minRationalWOut, htrig]
      rw [h0]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (interdictedChildSum_nonneg y i)
  · by_cases htrig : b j ≤ a j * interdictedParentNat y j
    · have hbjPos : (0 : ℝ) < (b j : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hb j)
      have hge1 : (1 : ℝ) ≤ (a j : ℝ) / (b j : ℝ) * interdictedParentSum y j := by
        rw [← natCast_interdictedParentNat, div_mul_eq_mul_div, le_div_iff₀ hbjPos, one_mul]
        exact_mod_cast htrig
      exact ((hE j).trans (hin j)).trans hge1
    · have h0 : (∑ i, ∑ e : ER₀ i j, indicator (projectPlan z.1 (minRationalWIn a b y) e)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [minRationalWIn, htrig]
      rw [h0]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (interdictedParentSum_nonneg y j)

end RationalSharedW

namespace ParticipantNetwork

section RationalMaster

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  [Fintype V₀] [DecidableEq V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]
  (P : ParticipantNetwork V₀ E₀ ER₀)

/-- Feasibility in the Section 4.1 compact shared-`w` full-enumeration master problem (Eq. (22)
with (25)–(26) in place of (16)–(21), `main.tex:570-578`). -/
@[expose] def IsRationalFEwPFeasible (outLim inLim : V₀ → ℝ) (a b : V₀ → ℕ)
    (resCost : Assignment ER₀ ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (η : ℝ) (y : InterdictionPlan (SplitHom E₀))
    (w : TwoModePlan ER₀) (π : TwoModePlan ER₀ → V₀ × Bool → ℝ)
    (θ : TwoModePlan ER₀ → Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  y ∈ Y ∧ IsRationalSharedWFeasible ER₀ a b y w ∧
    ∀ z ∈ allTwoModePool outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
      promoSet crossOrgSet Y,
      P.splitDualObj (θ z) ≤ η ∧ P.IsTwoModeDualFeasible y z.1 z.2 w.1 w.2 (π z) (θ z)

/-- Optimal value of the Section 4.1 compact shared-`w` full-enumeration master problem. -/
noncomputable def rationalFEwPOptVal (outLim inLim : V₀ → ℝ) (a b : V₀ → ℕ)
    (resCost : Assignment ER₀ ℝ) (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) : ℝ :=
  sInf {η : ℝ | ∃ y w π θ,
    P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget promoSet crossOrgSet Y η y w π θ}

/-- Feasibility in the Section 4.1 compact shared-`w` partial-enumeration master problem (Eq. (23)
with (25)–(26) in place of (16)–(21), `main.tex:570-578`). -/
@[expose] def IsRationalPEwPFeasible (a b : V₀ → ℕ) (Y : Set (InterdictionPlan (SplitHom E₀)))
    {n : ℕ} (pool : Fin n → TwoModePlan ER₀) (η : ℝ) (y : InterdictionPlan (SplitHom E₀))
    (w : TwoModePlan ER₀) (π : Fin n → V₀ × Bool → ℝ)
    (θ : Fin n → Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  y ∈ Y ∧ IsRationalSharedWFeasible ER₀ a b y w ∧ ∀ k : Fin n,
    P.splitDualObj (θ k) ≤ η ∧
      P.IsTwoModeDualFeasible y (pool k).1 (pool k).2 w.1 w.2 (π k) (θ k)

/-- Optimal value of the Section 4.1 compact shared-`w` partial-enumeration master problem. -/
noncomputable def rationalPEwPOptVal (a b : V₀ → ℕ) (Y : Set (InterdictionPlan (SplitHom E₀)))
    {n : ℕ} (pool : Fin n → TwoModePlan ER₀) : ℝ :=
  sInf {η : ℝ | ∃ y w π θ, P.IsRationalPEwPFeasible a b Y pool η y w π θ}

variable {outLim inLim : V₀ → ℝ} {a b : V₀ → ℕ} {resCost : Assignment ER₀ ℝ} {resBudget : ℝ}
  {promoSet crossOrgSet : Finset V₀} {Y : Set (InterdictionPlan (SplitHom E₀))}

private theorem maxFlowVal_project_minRationalW_le {y : InterdictionPlan (SplitHom E₀)}
    {z w : TwoModePlan ER₀} {π : V₀ × Bool → ℝ} {θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ}
    (hb : ∀ i, 1 ≤ b i) (hw : IsRationalSharedWFeasible ER₀ a b y w)
    (hdual : P.IsTwoModeDualFeasible y z.1 z.2 w.1 w.2 π θ) :
    P.toRestructuringNetwork.maxFlowVal y (SplitRestHom.assignment (combinedRestPlan
      (projectPlan z.1 (minRationalWIn a b y)) (projectPlan z.2 (minRationalWOut a b y)))) ≤
      P.splitDualObj θ := by
  obtain ⟨hI, hO⟩ := (isRationalSharedWFeasible_iff hb y w).1 hw
  have hle : SplitRestHom.assignment (combinedRestPlan
      (projectPlan z.1 (minRationalWIn a b y)) (projectPlan z.2 (minRationalWOut a b y))) ≤
      SplitRestHom.assignment (combinedRestPlan (projectPlan z.1 w.1) (projectPlan z.2 w.2)) := by
    intro x x' r
    match x, x', r with
    | (_, false), _, r | (_, true), (_, true), r => exact r.elim
    | (i, true), (j, false), r =>
      simp only [SplitRestHom.assignment_arc, combinedRestPlan_apply, projectPlan_apply]
      have h1 := projectPlan_mono_right z.1 hI i j r
      have h2 := projectPlan_mono_right z.2 hO i j r
      cases h1' : (z.1 r && minRationalWIn a b y r) <;>
        cases h2' : (z.2 r && minRationalWOut a b y r) <;>
        cases h3' : (z.1 r && w.1 r) <;> cases h4' : (z.2 r && w.2 r) <;> simp_all
  exact (P.toRestructuringNetwork.maxFlowVal_mono_restructuring y hle).trans
    (P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual)

/-- Attainment of the Section 4.1 rational shared-`w` partial-enumeration master problem. -/
theorem exists_opt_rationalPEwP {n : ℕ} [NeZero n] (pool : Fin n → TwoModePlan ER₀)
    (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i) :
    ∃ y w π θ, P.IsRationalPEwPFeasible a b Y pool (P.rationalPEwPOptVal a b Y pool) y w π θ := by
  let fPE : InterdictionPlan (SplitHom E₀) → ℝ := fun y ↦
    sSup (Set.range fun k : Fin n ↦ P.toRestructuringNetwork.maxFlowVal y
      (SplitRestHom.assignment (combinedRestPlan
        (projectPlan (pool k).1 (minRationalWIn a b y))
        (projectPlan (pool k).2 (minRationalWOut a b y)))))
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image Y fPE (Set.toFinite Y) hY
  choose π₀ θ₀ hdual₀ using fun k : Fin n ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal y₀ (pool k).1 (pool k).2
      (minRationalWIn a b y₀) (minRationalWOut a b y₀)
  have hfeas₀ : P.IsRationalPEwPFeasible a b Y pool (fPE y₀) y₀ (minRationalW a b y₀) π₀ θ₀ :=
    ⟨hy₀, isRationalSharedWFeasible_min hb y₀, fun k ↦
      ⟨(hdual₀ k).2 ▸ le_csSup (Set.toFinite _).bddAbove ⟨k, rfl⟩, (hdual₀ k).1⟩⟩
  have hlb : ∀ η ∈ {η : ℝ | ∃ y w π θ, P.IsRationalPEwPFeasible a b Y pool η y w π θ},
      fPE y₀ ≤ η := by
    rintro η ⟨y, w, π, θ, hy, hw, hall⟩
    refine (hmin y hy).trans (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
    rintro _ ⟨k, rfl⟩
    exact (P.maxFlowVal_project_minRationalW_le hb hw (hall k).2).trans (hall k).1
  have heq : P.rationalPEwPOptVal a b Y pool = fPE y₀ :=
    le_antisymm (csInf_le ⟨fPE y₀, hlb⟩ ⟨y₀, minRationalW a b y₀, π₀, θ₀, hfeas₀⟩)
      (le_csInf ⟨fPE y₀, y₀, minRationalW a b y₀, π₀, θ₀, hfeas₀⟩ hlb)
  exact ⟨y₀, minRationalW a b y₀, π₀, θ₀, heq.symm ▸ hfeas₀⟩

/-- Theorem 3 for Section 4.1: partial enumeration with rational shared-`w` constraints (25)–(26)
lower-bounds full enumeration with (25)–(26). -/
theorem rationalPEwPOptVal_le_rationalFEwPOptVal {n : ℕ} [NeZero n]
    {pool : Fin n → TwoModePlan ER₀}
    (hP : ∀ k, pool k ∈ allTwoModePool outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet Y)
    (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i) :
    P.rationalPEwPOptVal a b Y pool ≤
      P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y := by
  have hBdd : BddBelow {η : ℝ | ∃ y w π θ, P.IsRationalPEwPFeasible a b Y pool η y w π θ} :=
    ⟨0, fun _ ⟨_, _, _, _, _, _, hall⟩ ↦
      (P.toRestructuringNetwork.maxFlowVal_nonneg _ _).trans
        ((P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible (hall 0).2).trans (hall 0).1)⟩
  obtain ⟨y₀, hy₀⟩ := hY
  choose π₀ θ₀ hdual₀ using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal y₀ z.1 z.2
      (minRationalWIn a b y₀) (minRationalWOut a b y₀)
  let η₀ : ℝ := sSup ((fun z : TwoModePlan ER₀ ↦ P.splitDualObj (θ₀ z)) ''
    allTwoModePool outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
      promoSet crossOrgSet Y)
  have hNE : {η : ℝ | ∃ y w π θ, P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget
      promoSet crossOrgSet Y η y w π θ}.Nonempty :=
    ⟨η₀, y₀, minRationalW a b y₀, π₀, θ₀, hy₀, isRationalSharedWFeasible_min hb y₀, fun z hz ↦
      ⟨le_csSup ((Set.toFinite _).image _).bddAbove ⟨z, hz, rfl⟩, (hdual₀ z).1⟩⟩
  exact csInf_le_csInf hBdd hNE fun η ⟨y, w, π, θ, hy, hw, hall⟩ ↦
    ⟨y, w, fun k ↦ π (pool k), fun k ↦ θ (pool k), hy, hw, fun k ↦ hall (pool k) (hP k)⟩

/-- Exactness of Section 4.1 rational shared-`w` master (25)–(26) (`main.tex:570-578`): when
`outLim i ≤ 1`, `inLim j ≤ 1`, and `q_i = a_i / b_i` (`1 ≤ b_i`), `rationalFEwPOptVal` equals
`bilevelOptVal`. -/
theorem rationalFEwPOptVal_eq_bilevelOptVal (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i)
    (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ))
      resCost resBudget promoSet crossOrgSet y).Nonempty) :
    P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y =
      P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ))
          resCost resBudget promoSet crossOrgSet) := by
  let q := fun i ↦ (a i : ℝ) / (b i : ℝ)
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim q resCost resBudget promoSet crossOrgSet
  let N := P.toRestructuringNetwork
  obtain ⟨yStar, hyStar, -, hyEq⟩ := N.exists_isMinOn_bilevelOpt (Z := Z) hY
  choose πStar θStar hdualStar using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal yStar z.1 z.2
      (minRationalWIn a b yStar) (minRationalWOut a b yStar)
  have hfeStar : P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget promoSet crossOrgSet Y
      (N.bilevelOptVal Y Z) yStar (minRationalW a b yStar) πStar θStar := by
    refine ⟨hyStar, isRationalSharedWFeasible_min hb yStar, fun z hz ↦ ⟨?_, (hdualStar z).1⟩⟩
    obtain ⟨_, -, hf₀⟩ := mem_allTwoModePool_iff.1 hz
    rw [(hdualStar z).2, ← hyEq]
    exact N.maxFlowVal_le_optResponseVal
      ⟨_, _, hf₀.project_minRationalW yStar hb hout hin hCost, rfl⟩
  have hlb : ∀ η ∈ {η : ℝ | ∃ y w π θ, P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget
      promoSet crossOrgSet Y η y w π θ}, N.bilevelOptVal Y Z ≤ η := by
    rintro η ⟨y, w, π, θ, hy, hw, hall⟩
    have hZy : (Z y).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hZ y hy; exact ⟨_, z₀.1, z₀.2, hz₀, rfl⟩
    refine (N.bilevelOptVal_le hy).trans (N.optResponseVal_le hZy ?_)
    rintro _ ⟨zI, zO, hf, rfl⟩
    obtain ⟨hη, hdual⟩ := hall (zI, zO) (mem_allTwoModePool_iff.2 ⟨y, hy, hf⟩)
    have hself := IsFeasibleTwoModePlan.projectTwoMode_eq_self_of_rational (z := (zI, zO)) hb hf hw
    have h1 : projectPlan zI w.1 = zI := congrArg Prod.fst hself
    have h2 : projectPlan zO w.2 = zO := congrArg Prod.snd hself
    have hle := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
    rw [h1, h2] at hle
    exact hle.trans hη
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨yStar, minRationalW a b yStar, πStar, θStar, hfeStar⟩)
    (le_csInf ⟨_, yStar, minRationalW a b yStar, πStar, θStar, hfeStar⟩ hlb)

/-- Under `outLim i ≤ 1`, `inLim j ≤ 1`, and `q_i = a_i / b_i`, Section 4.1's compact shared-`w`
master (25)–(26) attains the exact same optimum as Section 4's general per-plan master (22). -/
theorem rationalFEwPOptVal_eq_perPlanFEwPOptVal {γ : ℝ} (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i)
    (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ))
      resCost resBudget promoSet crossOrgSet y).Nonempty)
    (hγ : IsValidFloorEps P Y (fun i ↦ (a i : ℝ) / (b i : ℝ)) γ)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ))
      resCost resBudget promoSet crossOrgSet Y, NoTerminalRestructuring P.source P.sink z) :
    P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y =
      P.perPlanFEwPOptVal outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget γ
        promoSet crossOrgSet Y :=
  (P.rationalFEwPOptVal_eq_bilevelOptVal hY hb hout hin hCost hZ).trans
    (P.perPlanFEwPOptVal_eq_bilevelOptVal hY hZ hγ
      (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCost hTerm).symm

end RationalMaster

end ParticipantNetwork

/-! ### Non-vacuous multi-layer illicit-network witnesses (uncapacitated terminals) -/

section NonVacuityWitnesses

private abbrev WOrig (i j : Fin 5) : Type :=
  Fin (if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 2) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) ∨
    (i = 3 ∧ j = 4) then 1 else 0)

private abbrev WRest (i j : Fin 5) : Type := Fin (if i = 0 ∧ j = 3 then 2 else 0)
private abbrev wR0 : WRest 0 3 := (0 : Fin 2)
private abbrev wR1 : WRest 0 3 := (1 : Fin 2)

private theorem wRest_elim {i j : Fin 5} (h : ¬(i = 0 ∧ j = 3)) (e : WRest i j) : False :=
  Fin.elim0 (cast (by simp [WRest, h]) e)

/-- 5-node hierarchical participant network (`source = 0`, `sink = 4`) with `nodeCap 0 = 0` and
`nodeCap 4 = 0` (witnessing uncapacitated terminals!), intermediate nodes `1, 2, 3`, and two
parallel supplier-promotion restructurable arcs `(0, 3)` entering non-terminal node `3`. -/
private noncomputable def wNet : ParticipantNetwork (Fin 5) WOrig WRest where
  nodeCap i := if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 10 else 0
  origArcCap _ _ _ := 10
  restArcCap _ _ _ := 1
  nodeCap_nonneg i := by split_ifs <;> norm_num
  origArcCap_nonneg _ _ _ := by norm_num
  restArcCap_nonneg _ _ _ := by norm_num
  source := 0
  sink := 4
  source_ne_sink := by decide

private noncomputable abbrev wRN := wNet.toRestructuringNetwork
private def wCost (i : Fin 5) : ℝ := if i = 1 ∨ i = 2 then 1 else 10
private def wTau (i : Fin 5) : ℕ := if i = 1 then 1 else 0
private def wY12 (i : Fin 5) : Bool := decide (i = 1 ∨ i = 2)

private theorem wSum_in (g : RestructuringPlan WRest) (j : Fin 5) :
    (∑ i : Fin 5, ∑ e : WRest i j, indicator (g e)) =
      if j = 3 then indicator (g wR0) + indicator (g wR1) else 0 := by
  split_ifs with hj
  · subst hj
    rw [Fintype.sum_eq_single 0 fun i hi ↦ Finset.sum_eq_zero fun e _ ↦
      (wRest_elim (fun h ↦ hi h.1) e).elim]
    exact Fin.sum_univ_two fun e : Fin 2 ↦ indicator _
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ (wRest_elim (hj ·.2) e).elim

private theorem wPair_sum_le_arrowSum {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] {c : Assignment Q ℝ} (hc : 0 ≤ c)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    (∑ e : Q u v, c e) ≤ arrowSum c S Sᶜ :=
  arrowSum_def c S Sᶜ ▸
    (Finset.single_le_sum (f := fun y ↦ ∑ e : Q u y, c e)
      (fun _ _ ↦ sum_nonneg fun e _ ↦ hc _ _ e) (mem_compl.2 hv)).trans
    (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ Sᶜ, ∑ e : Q x y, c e)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun e _ ↦ hc _ _ e) hu)

private theorem wNet_rest_le (yN : Fin 5 → Bool) (z₀ : RestructuringPlan WRest)
    (h3 : yN 3 = false) :
    indicator (z₀ wR0) + indicator (z₀ wR1) ≤
      wRN.maxFlowVal (nodeInterdictionPlan yN) (SplitRestHom.assignment z₀) := by
  let z := SplitRestHom.assignment z₀
  have hq : indicator (z₀ wR0) + indicator (z₀ wR1) ≤ 10 := by
    linarith [indicator_le_one (z₀ wR0), indicator_le_one (z₀ wR1)]
  obtain ⟨S, hs, ht, hS⟩ := wRN.exists_minCut_eq_maxFlowVal (nodeInterdictionPlan yN) z
  change ((0 : Fin 5), true) ∈ S at hs; change ((4 : Fin 5), false) ∉ S at ht; rw [hS]
  have hc := wRN.effectiveCap_nonneg (nodeInterdictionPlan yN) z
  have h1 {u v} (hu : u ∈ S) (hv : v ∉ S) (e : SplitCombinedHom WOrig WRest u v) :=
    (Finset.single_le_sum (fun e' _ ↦ hc u v e') (mem_univ e)).trans
      (wPair_sum_le_arrowSum hc hu hv)
  by_cases h3f : ((3 : Fin 5), false) ∈ S
  · by_cases h3t : ((3 : Fin 5), true) ∈ S
    · exact le_trans hq (by
        have := h1 h3t ht (Sum.inl (.original (⟨0, by decide⟩ : WOrig 3 4)))
        simpa [wRN, wNet] using this)
    · exact le_trans (by simpa [wNet, h3] using hq) (h1 h3f h3t (Sum.inl (.split 3)))
  · refine le_trans ?_ (wPair_sum_le_arrowSum hc hs h3f)
    rw [Fintype.sum_sum_type,
      Finset.sum_eq_zero fun (a : SplitHom WOrig (0, true) (3, false)) _ ↦ by
        obtain ⟨e, _⟩ := SplitHom.exists_original a; exact Fin.elim0 e, zero_add]
    have hrc : wNet.restArcCap = fun _ _ _ ↦ 1 := rfl
    simp only [Fin.isValue, RestructuringNetwork.effectiveCap_inr,
      ParticipantNetwork.toRestructuringNetwork_restCap_arc, SplitRestHom.assignment_arc,
      hrc, one_mul, z]
    exact (Fin.sum_univ_two fun e : Fin 2 ↦ indicator (@z₀ 0 3 e)).ge

private theorem wNet_cut_le (yN : Fin 5 → Bool) (z₀ : RestructuringPlan WRest) :
    wRN.maxFlowVal (nodeInterdictionPlan yN) (SplitRestHom.assignment z₀) ≤
      3 * (1 - indicator (yN 1)) + 1 * (1 - indicator (yN 2)) +
        indicator (z₀ wR0) + indicator (z₀ wR1) := by
  let S : Finset (Fin 5 × Bool) := {(0, false), (0, true), (1, false), (2, false)}
  have hSc : Sᶜ = {(1, true), (2, true), (3, false), (3, true), (4, false), (4, true)} := by decide
  have hc := wRN.maxFlowVal_le_cut (nodeInterdictionPlan yN) (SplitRestHom.assignment z₀)
    (S := S) (by decide) (by decide)
  rw [wRN.arrowSum_effectiveCap, ← arrowSum_def,
    show (fun u v (a : SplitHom WOrig u v) ↦
      wRN.origCap a * (1 - indicator (nodeInterdictionPlan yN a))) =
      SplitHom.assignment wNet.origArcCap (fun v ↦ wNet.nodeCap v * (1 - indicator (yN v))) from
        SplitHom.assignment_ext (by ext _ _ _; simp) fun _ ↦ by simp,
    SplitHom.arrowSum_assignment_compl,
    show SplitHom.cutVertices S = univ.filter (fun v ↦ (v, false) ∈ S ∧ (v, true) ∉ S) by
      ext v; simp,
    Finset.sum_filter,
    Finset.sum_eq_zero (s := SplitHom.cutArrows WOrig S) fun ⟨i, j, e⟩ ha ↦ by
      rw [SplitHom.mem_cutArrows] at ha; fin_cases i <;> fin_cases j <;> simp [S] at ha
      all_goals exact Fin.elim0 e,
    hSc] at hc
  simp [Fin.sum_univ_five, S, wNet] at hc
  have h2 := Fin.sum_univ_two fun e : Fin 2 ↦ indicator (@z₀ 0 3 e)
  change (∑ x : SplitRestHom WRest (0, true) (3, false), indicator (z₀ x)) = _ at h2; linarith

private theorem wY_unique :
    let Y := illicitInterdictionSet WOrig wCost 2 wTau {1} 1
    let yS := nodeInterdictionPlan (E₀ := WOrig) wY12
    yS ∈ Y ∧ ∀ y ∈ Y, y = yS := by
  intro Y yS
  have hyS : yS ∈ Y := ⟨wY12, ⟨by simp [Fin.sum_univ_five, wCost, wY12]; norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_five, WOrig, wTau, wY12], by simp [wY12]⟩, rfl⟩
  refine ⟨hyS, ?_⟩
  rintro y ⟨yN, ⟨hbud, hclimb, hlead⟩, rfl⟩; congr 1
  have h1 : yN 1 = true := by
    cases h : yN 1
    · norm_num [Finset.sum_singleton, h, indicator_false] at hlead
    · rfl
  have h0 : yN 0 = false := by
    cases h : yN 0; · rfl
    exfalso; rw [Fin.sum_univ_five] at hbud
    have := indicator_nonneg (yN 2)
    have := indicator_nonneg (yN 3); have := indicator_nonneg (yN 4)
    norm_num [wCost, h, h1, indicator_true] at hbud; linarith
  have h3 : yN 3 = false := by
    cases h : yN 3; · rfl
    exfalso; rw [Fin.sum_univ_five] at hbud
    have := indicator_nonneg (yN 2); have := indicator_nonneg (yN 4)
    norm_num [wCost, h0, h1, h, indicator_false, indicator_true] at hbud; linarith
  have h4 : yN 4 = false := by
    cases h : yN 4; · rfl
    exfalso; rw [Fin.sum_univ_five] at hbud
    have := indicator_nonneg (yN 2)
    norm_num [wCost, h0, h1, h3, h, indicator_false, indicator_true] at hbud; linarith
  have h2 : yN 2 = true := by
    cases h : yN 2
    · exfalso; have hc1 := hclimb 1; rw [Fin.sum_univ_five] at hc1
      norm_num [WOrig, wTau, h1, h, h3, h4, indicator_false, indicator_true] at hc1
    · rfl
  funext i; fin_cases i <;> simp [wY12, h0, h1, h2, h3, h4]

private theorem wNoTerm (z : TwoModePlan WRest) :
    (∀ i (e : WRest i 3), z.2 e = false) → NoTerminalRestructuring wNet.source wNet.sink z := by
  intro h3 i j e
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 3 := by by_contra hne; exact wRest_elim hne e
  exact ⟨fun _ ↦ ⟨by decide, by decide⟩, fun h ↦ absurd h (by simp [h3 0 e])⟩

/-- Non-vacuous multi-layer witness for Section 4 per-plan master (16)–(23) and Theorem 3 with
uncapacitated terminals (`nodeCap source = nodeCap sink = 0`), fractional `q_i = 1 / 2`,
`inLim 3 = 2 > 1 / 2 = q_3`, active climbing-the-ladder, leadership, and supplier promotion:
`mfnipOptVal = 0` while `perPlanFEwPOptVal = bilevelOptVal = 1`. -/
theorem exists_nondegenerate_perPlan_illicitNetwork :
    ∃ (E₀ ER₀ : Fin 5 → Fin 5 → Type) (_instE₀ : ∀ i j, Fintype (E₀ i j))
      (_instER₀ : ∀ i j, Fintype (ER₀ i j)) (P : ParticipantNetwork (Fin 5) E₀ ER₀)
      (cost : Fin 5 → ℝ) (budget : ℝ) (τ : Fin 5 → ℕ) (T : Finset (Fin 5)) (gLead : ℕ)
      (outLim inLim qParam : Fin 5 → ℝ) (resCost : Assignment ER₀ ℝ) (resBudget γ : ℝ)
      (promoSet : Finset (Fin 5)),
      let Y := illicitInterdictionSet E₀ cost budget τ T gLead
      let Z := illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet ∅
      P.nodeCap P.source = 0 ∧ P.nodeCap P.sink = 0 ∧
      Y.Nonempty ∧ τ 1 = 1 ∧ gLead = 1 ∧ promoSet.Nonempty ∧
      (∀ i, qParam i = 1 / 2) ∧ inLim 3 = 2 ∧ IsValidFloorEps P Y qParam γ ∧
      IsMonotonicRestructuring Y Z ∧
      P.toRestructuringNetwork.mfnipOptVal Y = 0 ∧
      P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet ∅ Y =
        P.toRestructuringNetwork.bilevelOptVal Y Z ∧
      P.toRestructuringNetwork.bilevelOptVal Y Z = 1 := by
  let inLim : Fin 5 → ℝ := fun j ↦ if j = 3 then 2 else 1
  let qParam : Fin 5 → ℝ := fun _ ↦ 1 / 2
  obtain ⟨γ, hγ⟩ := exists_isValidFloorEps wNet (illicitInterdictionSet WOrig wCost 2 wTau {1} 1)
    qParam
  refine ⟨WOrig, WRest, inferInstance, inferInstance, wNet, wCost, 2, wTau, {1}, 1,
    fun _ ↦ 1, inLim, qParam, fun _ _ _ ↦ 1, 2, γ, {3}, ?_⟩
  intro Y Z
  obtain ⟨hyS, hYuniq⟩ := wY_unique
  let yS := nodeInterdictionPlan (E₀ := WOrig) wY12
  have hYne : Y.Nonempty := ⟨yS, hyS⟩
  have hin0 : ∀ j, 0 ≤ inLim j := fun j ↦ by dsimp [inLim]; split_ifs <;> norm_num
  have hq0 : ∀ i, 0 ≤ qParam i := fun _ ↦ by norm_num [qParam]
  have hZne : ∀ y ∈ Y, (twoModeFeasibleSet (E₀ := WOrig) (ER₀ := WRest)
      (fun _ ↦ 1) inLim qParam (fun _ _ _ ↦ 1) 2 {3} ∅ y).Nonempty := fun y _ ↦
    ⟨noTwoModeRestructuring, isFeasibleTwoModePlan_noTwoMode _ {3} ∅
      (fun _ ↦ zero_le_one) hin0 hq0 (by norm_num) y⟩
  have hTerm : ∀ z ∈ allTwoModePool (E₀ := WOrig) (ER₀ := WRest) (fun _ ↦ 1) inLim qParam
      (fun _ _ _ ↦ 1) 2 {3} ∅ Y, NoTerminalRestructuring wNet.source wNet.sink z := by
    intro z hz; obtain ⟨_, -, hf⟩ := mem_allTwoModePool_iff.1 hz
    exact wNoTerm z (hf.2.2.2.2.2.2.1 3 (by simp))
  have hmfnip : wRN.mfnipOptVal Y = 0 := by
    have h := wNet_cut_le wY12 noRestructuring; rw [SplitRestHom.assignment_noRestructuring] at h
    have hle : wRN.bilevelOptVal Y (fun _ ↦ {noRestructuring}) ≤
        wRN.maxFlowVal yS noRestructuring :=
      by simpa [RestructuringNetwork.optResponseVal_def] using
        wRN.bilevelOptVal_le (Z := fun _ ↦ {noRestructuring}) hyS
    exact RestructuringNetwork.mfnipOptVal_def wRN Y ▸ le_antisymm
      (hle.trans (h.trans (by simp [wY12])))
      (wRN.bilevelOptVal_nonneg hYne fun _ _ ↦ ⟨_, Set.mem_singleton _⟩)
  have hbilevel : wRN.bilevelOptVal Y Z = 1 := by
    let zIn₁ : RestructuringPlan WRest := fun _ _ e ↦ decide (e.val = 0)
    have hf1 : IsFeasibleTwoModePlan (E₀ := WOrig) (fun _ ↦ 1) inLim qParam (fun _ _ _ ↦ 1) 2 {3} ∅
        yS zIn₁ noRestructuring :=
      ⟨fun _ ↦ by simp,
        fun j ↦ by
          rw [wSum_in zIn₁ j]; by_cases h : j = 3 <;> simp [h, inLim, zIn₁],
        fun i ↦ by simpa using mul_nonneg (hq0 i) (interdictedChildSum_nonneg yS i),
        fun j ↦ by
          rw [wSum_in zIn₁ j]
          by_cases h : j = 3
          · subst h; simp [Fin.sum_univ_five, WOrig, yS, wY12, qParam, zIn₁]; norm_num
          · simp only [h, ↓reduceIte]; exact mul_nonneg (hq0 j) (interdictedParentSum_nonneg yS j),
        fun _ _ e ↦ by simpa using indicator_le_one (zIn₁ e),
        by
          rw [Finset.sum_comm]
          have hcomb : ∀ j : Fin 5, (∑ i : Fin 5, ∑ e : WRest i j,
              (1 : ℝ) * indicator (combinedRestPlan zIn₁ noRestructuring e)) =
              if j = 3 then indicator (zIn₁ wR0) + indicator (zIn₁ wR1) else 0 := fun j ↦ by
            simpa [combinedRestPlan_apply] using wSum_in zIn₁ j
          simp only [hcomb, Finset.sum_ite_eq', mem_univ, ↓reduceIte, zIn₁]; norm_num,
        by simp, by simp⟩
    have hZyS : (Z yS).Nonempty := ⟨_, zIn₁, noRestructuring, hf1, rfl⟩
    refine (wRN.bilevelOptVal_eq_of_isMinOn (Z := Z) hyS fun y hy ↦ by simp [hYuniq y hy]).trans
      (le_antisymm (wRN.optResponseVal_le hZyS ?_) ?_)
    · rintro _ ⟨zI, zO, hf, rfl⟩
      have hP3 := hf.2.2.2.1 3; rw [wSum_in zI 3] at hP3
      have hsum3 : interdictedParentSum yS 3 = 2 := by
        simp [Fin.sum_univ_five, WOrig, yS, wY12]; norm_num
      rw [hsum3] at hP3; simp only [↓reduceIte, qParam] at hP3
      have hc := wNet_cut_le wY12 (combinedRestPlan zI zO)
      simp only [combinedRestPlan_apply, hf.2.2.2.2.2.2.1 3 (by simp) 0, Bool.or_false] at hc
      simp only [wY12] at hc; norm_num at hP3 hc; linarith
    · have h1 : (1 : ℝ) ≤ indicator (combinedRestPlan zIn₁ noRestructuring wR0) +
          indicator (combinedRestPlan zIn₁ noRestructuring wR1) := by simp [zIn₁]
      exact h1.trans ((wNet_rest_le wY12 _ rfl).trans
        (wRN.maxFlowVal_le_optResponseVal ⟨zIn₁, noRestructuring, hf1, rfl⟩))
  exact ⟨by simp [wNet], by simp [wNet], hYne, rfl, rfl, by simp, fun _ ↦ rfl, by simp [inLim], hγ,
    isMonotonicRestructuring_illicitRestructuringSet _ _ _ 2 {3} ∅ (fun _ _ _ ↦ zero_le_one) Y,
    hmfnip, wNet.perPlanFEwPOptVal_eq_bilevelOptVal hYne hZne hγ hq0
      (fun _ _ _ ↦ zero_le_one) hTerm,
    hbilevel⟩

/-- Non-vacuous witness for Section 4.1 rational shared-`w` specialization (25)–(26) with
`l_i = s_j = 1`, `a_i = 1, b_i = 2` (`q_i = 1 / 2 < 1`), and uncapacitated terminals:
`rationalFEwPOptVal = perPlanFEwPOptVal = bilevelOptVal = 1`. -/
theorem exists_nondegenerate_rational_illicitNetwork :
    ∃ (E₀ ER₀ : Fin 5 → Fin 5 → Type) (_instE₀ : ∀ i j, Fintype (E₀ i j))
      (_instER₀ : ∀ i j, Fintype (ER₀ i j)) (P : ParticipantNetwork (Fin 5) E₀ ER₀)
      (cost : Fin 5 → ℝ) (budget : ℝ) (τ : Fin 5 → ℕ) (T : Finset (Fin 5)) (gLead : ℕ)
      (a b : Fin 5 → ℕ) (resCost : Assignment ER₀ ℝ) (resBudget γ : ℝ)
      (promoSet : Finset (Fin 5)),
      let Y := illicitInterdictionSet E₀ cost budget τ T gLead
      let q := fun i ↦ (a i : ℝ) / (b i : ℝ)
      let Z := illicitRestructuringSet (fun _ ↦ 1) (fun _ ↦ 1) q resCost resBudget promoSet ∅
      Y.Nonempty ∧ (∀ i, a i = 1 ∧ b i = 2) ∧ IsValidFloorEps P Y q γ ∧
      P.rationalFEwPOptVal (fun _ ↦ 1) (fun _ ↦ 1) a b resCost resBudget promoSet ∅ Y =
        P.perPlanFEwPOptVal (fun _ ↦ 1) (fun _ ↦ 1) q resCost resBudget γ promoSet ∅ Y ∧
      P.rationalFEwPOptVal (fun _ ↦ 1) (fun _ ↦ 1) a b resCost resBudget promoSet ∅ Y =
        P.toRestructuringNetwork.bilevelOptVal Y Z ∧
      P.toRestructuringNetwork.bilevelOptVal Y Z = 1 := by
  let a : Fin 5 → ℕ := fun _ ↦ 1
  let b : Fin 5 → ℕ := fun _ ↦ 2
  let q : Fin 5 → ℝ := fun i ↦ (a i : ℝ) / (b i : ℝ)
  obtain ⟨γ, hγ⟩ := exists_isValidFloorEps wNet (illicitInterdictionSet WOrig wCost 2 wTau {1} 1) q
  refine ⟨WOrig, WRest, inferInstance, inferInstance, wNet, wCost, 2, wTau, {1}, 1,
    a, b, fun _ _ _ ↦ 1, 2, γ, {3}, ?_⟩
  intro Y q' Z
  obtain ⟨hyS, hYuniq⟩ := wY_unique
  let yS := nodeInterdictionPlan (E₀ := WOrig) wY12
  have hYne : Y.Nonempty := ⟨yS, hyS⟩
  have hb : ∀ i, 1 ≤ b i := fun _ ↦ by norm_num [b]
  have hq0 : ∀ i, 0 ≤ q' i := fun _ ↦ by norm_num [q', a, b]
  have hZne : ∀ y ∈ Y, (twoModeFeasibleSet (E₀ := WOrig) (ER₀ := WRest)
      (fun _ ↦ 1) (fun _ ↦ 1) q' (fun _ _ _ ↦ 1) 2 {3} ∅ y).Nonempty := fun y _ ↦
    ⟨noTwoModeRestructuring, isFeasibleTwoModePlan_noTwoMode _ {3} ∅
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hq0 (by norm_num) y⟩
  have hTerm : ∀ z ∈ allTwoModePool (E₀ := WOrig) (ER₀ := WRest) (fun _ ↦ 1) (fun _ ↦ 1) q'
      (fun _ _ _ ↦ 1) 2 {3} ∅ Y, NoTerminalRestructuring wNet.source wNet.sink z := by
    intro z hz; obtain ⟨_, -, hf⟩ := mem_allTwoModePool_iff.1 hz
    exact wNoTerm z (hf.2.2.2.2.2.2.1 3 (by simp))
  have hbilevel : wRN.bilevelOptVal Y Z = 1 := by
    let zIn₁ : RestructuringPlan WRest := fun _ _ e ↦ decide (e.val = 0)
    have hf1 : IsFeasibleTwoModePlan (E₀ := WOrig) (fun _ ↦ 1) (fun _ ↦ 1) q' (fun _ _ _ ↦ 1) 2
        {3} ∅ yS zIn₁ noRestructuring :=
      ⟨fun _ ↦ by simp,
        fun j ↦ by rw [wSum_in zIn₁ j]; by_cases h : j = 3 <;> simp [h, zIn₁],
        fun i ↦ by simpa using mul_nonneg (hq0 i) (interdictedChildSum_nonneg yS i),
        fun j ↦ by
          rw [wSum_in zIn₁ j]
          by_cases h : j = 3
          · subst h; simp [Fin.sum_univ_five, WOrig, yS, wY12, q', a, b, zIn₁]; norm_num
          · simp only [h, ↓reduceIte]; exact mul_nonneg (hq0 j) (interdictedParentSum_nonneg yS j),
        fun _ _ e ↦ by simpa using indicator_le_one (zIn₁ e),
        by
          rw [Finset.sum_comm]
          have hcomb : ∀ j : Fin 5, (∑ i : Fin 5, ∑ e : WRest i j,
              (1 : ℝ) * indicator (combinedRestPlan zIn₁ noRestructuring e)) =
              if j = 3 then indicator (zIn₁ wR0) + indicator (zIn₁ wR1) else 0 := fun j ↦ by
            simpa [combinedRestPlan_apply] using wSum_in zIn₁ j
          simp only [hcomb, Finset.sum_ite_eq', mem_univ, ↓reduceIte, zIn₁]; norm_num,
        by simp, by simp⟩
    have hZyS : (Z yS).Nonempty := ⟨_, zIn₁, noRestructuring, hf1, rfl⟩
    refine (wRN.bilevelOptVal_eq_of_isMinOn (Z := Z) hyS fun y hy ↦ by simp [hYuniq y hy]).trans
      (le_antisymm (wRN.optResponseVal_le hZyS ?_) ?_)
    · rintro _ ⟨zI, zO, hf, rfl⟩
      have hE3 := hf.2.1 3; rw [wSum_in zI 3] at hE3; simp only [↓reduceIte] at hE3
      have hc := wNet_cut_le wY12 (combinedRestPlan zI zO)
      simp only [combinedRestPlan_apply, hf.2.2.2.2.2.2.1 3 (by simp) 0, Bool.or_false] at hc
      simp only [wY12] at hc; norm_num at hc; linarith
    · have h1 : (1 : ℝ) ≤ indicator (combinedRestPlan zIn₁ noRestructuring wR0) +
          indicator (combinedRestPlan zIn₁ noRestructuring wR1) := by simp [zIn₁]
      exact h1.trans ((wNet_rest_le wY12 _ rfl).trans
        (wRN.maxFlowVal_le_optResponseVal ⟨zIn₁, noRestructuring, hf1, rfl⟩))
  exact ⟨hYne, fun _ ↦ ⟨rfl, rfl⟩, hγ,
    wNet.rationalFEwPOptVal_eq_perPlanFEwPOptVal hYne hb (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ _ _ ↦ zero_le_one) hZne hγ hTerm,
    wNet.rationalFEwPOptVal_eq_bilevelOptVal hYne hb (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ _ _ ↦ zero_le_one) hZne,
    hbilevel⟩

end NonVacuityWitnesses

end Papers.arxiv_2011_07093
