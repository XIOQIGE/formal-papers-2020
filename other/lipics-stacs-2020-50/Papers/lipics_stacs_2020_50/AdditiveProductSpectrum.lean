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

public import Papers.lipics_stacs_2020_50.AdditiveProduct

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Enclosure for Infinite Additive Products (Section E.1)

Formalizes Section E.1 of Mohanty–O'Donnell–Paredes (STACS 2020):

* `TreeDart` and `treeNomadicOp` (`B_X`) on `ℓ²(Darts(X), ℂ)`.
* `spectralRadius_treeNomadicOp_le` (**Lemma 51**): `ρ(B_X) ≤ √α_gr` via
  `B_X = B_up + B_side + B_down`.
* `isApproxEigenvalue_treeNomadicOp_of_deformed` (**Lemma 52**): approximate eigenvalue transfer.
* `spectrum_treeAdjOp_subset` (**Theorem 47(1)**): `Spec_ℝ(A_X) ⊆ [λ₁ + λ₂ - r_X, λ₁ + λ₂ + r_X]`
  under the sharp multiplicity threshold `-λ₂ ≤ (c - 1) λ₁` and `λ₁ ≤ (c - 1)(-λ₂)`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators ComplexInnerProductSpace ENNReal

/-! ### Directed edges `TreeDart` and nomadic walk operator `B_X` (Lemma 51 & Lemma 52) -/

/-- A directed edge (dart) of the infinite additive product `X`. -/
@[ext]
structure TreeDart {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (i₀ : Fin r) where
  /-- Tail vertex of the dart. -/
  tail : TreeVertex r c i₀
  /-- Constraint group of the atom containing this dart. -/
  group : Fin c
  /-- Variable type of the head vertex within that atom. -/
  headType : Fin r
  /-- Nonzero adjacency weight `(A group)_{tail.varType, headType} ≠ 0`. -/
  adj : A group tail.varType headType ≠ 0

instance instDecidableEqTreeDart {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (i₀ : Fin r) :
    DecidableEq (TreeDart A i₀) := fun d₁ d₂ ↦
  decidable_of_iff (d₁.tail = d₂.tail ∧ d₁.group = d₂.group ∧ d₁.headType = d₂.headType)
    ⟨fun ⟨h1, h2, h3⟩ ↦ TreeDart.ext h1 h2 h3,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Head vertex of a dart in `X`. -/
def TreeDart.head {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : TreeVertex r c i₀ :=
  d.tail.moveInAtom d.group d.headType

/-- Weight `∈ {±1}` of a dart in `X`. -/
def TreeDart.weight {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : ℝ :=
  A d.group d.tail.varType d.headType

/-- Whether a dart moves strictly toward the root (`depth` decreases by 1). -/
@[expose] def TreeDart.isUp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : Prop :=
  d.tail.lastGroup? = some d.group ∧ d.headType = d.tail.parent.varType

/-- Whether a dart moves sideways within its tail's parent atom (`depth` unchanged). -/
@[expose] def TreeDart.isSide {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : Prop :=
  d.tail.lastGroup? = some d.group ∧ d.headType ≠ d.tail.parent.varType

/-- Whether a dart moves strictly away from the root (`depth` increases by 1). -/
@[expose] def TreeDart.isDown {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : Prop :=
  d.tail.lastGroup? ≠ some d.group

instance {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r} (d : TreeDart A i₀) :
    Decidable d.isUp := by
  unfold TreeDart.isUp; infer_instance

instance {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r} (d : TreeDart A i₀) :
    Decidable d.isSide := by
  unfold TreeDart.isSide; infer_instance

instance {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r} (d : TreeDart A i₀) :
    Decidable d.isDown := by
  unfold TreeDart.isDown; infer_instance

theorem TreeDart.headType_ne_tail_varType {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) {i₀ : Fin r}
    (d : TreeDart A i₀) : d.headType ≠ d.tail.varType := by
  intro heq
  exact d.adj (heq.symm ▸ (hA d.group).diag_zero d.tail.varType)

theorem TreeDart.head_lastGroup?_of_not_isUp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) {i₀ : Fin r}
    (d : TreeDart A i₀) (h : d.isSide ∨ d.isDown) :
    d.head.lastGroup? = some d.group := by
  have hne := d.headType_ne_tail_varType hA
  rcases h with ⟨hlg, hnp⟩ | hlg
  · rw [TreeDart.head, d.tail.moveInAtom_sibling d.group d.headType hlg hne hnp,
      TreeVertex.snoc_lastGroup?]
  · have hlg' : d.tail.lastGroup? ≠ some d.group := hlg
    rw [TreeDart.head, d.tail.moveInAtom_of_ne_lastGroup d.group d.headType hlg' hne,
      TreeVertex.snoc_lastGroup?]

theorem TreeDart.head_eq_snoc_of_isDown {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) {i₀ : Fin r}
    (d : TreeDart A i₀) (hd : d.tail.lastGroup? ≠ some d.group) :
    d.head = d.tail.snoc d.group d.headType hd (d.headType_ne_tail_varType hA) :=
  d.tail.moveInAtom_of_ne_lastGroup d.group d.headType hd (d.headType_ne_tail_varType hA)

/-- The `ℓ²(Darts(X), ℂ)` Hilbert space for the nomadic walk operator `B_X`. -/
abbrev TreeDartL2 {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (i₀ : Fin r) : Type :=
  lp (fun _ : TreeDart A i₀ ↦ ℂ) 2

/-- Finite set of nomadic successor darts `d'` following `d` (`d'.tail = d.head`,
`d'.group ≠ d.group`). -/
noncomputable def TreeDart.nextFinset {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d : TreeDart A i₀) : Finset (TreeDart A i₀) := by
  classical
  exact (Finset.univ.erase d.group).biUnion fun j' ↦
    Finset.univ.attach.biUnion fun ⟨i'', _⟩ ↦
      if h : A j' d.head.varType i'' ≠ 0 then {⟨d.head, j', i'', h⟩} else ∅

/-- Membership characterization for `TreeDart.nextFinset`. -/
theorem TreeDart.mem_nextFinset_iff {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {i₀ : Fin r}
    (d d' : TreeDart A i₀) :
    d' ∈ d.nextFinset ↔ d'.tail = d.head ∧ d'.group ≠ d.group := by
  classical
  simp only [TreeDart.nextFinset, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨j', hj', i'', _, hd'⟩
    split_ifs at hd' with hadj
    · simp only [Finset.mem_singleton] at hd'
      rw [hd']
      exact ⟨rfl, hj'⟩
    · simp at hd'
  · rintro ⟨htail, hgrp⟩
    refine ⟨d'.group, hgrp, d'.headType, trivial, ?_⟩
    split_ifs with hadj
    · rw [Finset.mem_singleton]
      exact TreeDart.ext htail rfl rfl
    · exact absurd (htail ▸ d'.adj) hadj

/-- Generic filtered nomadic operator on `ℓ²(Darts(X), ℂ)` keeping only transitions where
`pred d d'` holds, with operator-norm bound `√(rowBound · colBound)` via Cauchy–Schwarz. -/
private noncomputable def mkFilteredNomadicOp {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (_hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (i₀ : Fin r)
    (pred : TreeDart A i₀ → TreeDart A i₀ → Prop) [DecidableRel pred]
    (rowBound colBound : ℝ) (hrow_nn : 0 ≤ rowBound) (hcol_nn : 0 ≤ colBound)
    (hrow : ∀ d : TreeDart A i₀,
      ((d.nextFinset.filter fun d' ↦ pred d d').card : ℝ) ≤ rowBound)
    (hcol : ∀ d' : TreeDart A i₀, ∀ s : Finset (TreeDart A i₀),
      ((s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ pred d d').card : ℝ) ≤
        colBound) :
    TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀ := by
  let nxt (d : TreeDart A i₀) : Finset (TreeDart A i₀) :=
    d.nextFinset.filter fun d' ↦ pred d d'
  have hw_norm : ∀ d' : TreeDart A i₀, ‖(d'.weight : ℂ)‖ = 1 := by
    intro d'
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases isPmOneMatrix_iff.mp (hpm d'.group) d'.tail.varType d'.headType with h | h | h
    · exact absurd h d'.adj
    · simp [TreeDart.weight, h]
    · simp [TreeDart.weight, h]
  have hbound : ∀ (f : TreeDartL2 A i₀) (s : Finset (TreeDart A i₀)),
      ∑ d ∈ s, ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖ ^ 2 ≤
        (Real.sqrt (rowBound * colBound) * ‖f‖) ^ 2 := by
    intro f s
    have hpt : ∀ d : TreeDart A i₀,
        ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖ ^ 2 ≤
          rowBound * ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 := by
      intro d
      have h1 : ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖ ≤ ∑ d' ∈ nxt d, ‖f d'‖ := by
        calc ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖
            ≤ ∑ d' ∈ nxt d, ‖(d'.weight : ℂ) * f d'‖ := norm_sum_le _ _
          _ = ∑ d' ∈ nxt d, ‖f d'‖ := by
              refine Finset.sum_congr rfl fun d' _ ↦ by rw [norm_mul, hw_norm, one_mul]
      have h2 := sq_sum_le_card_mul_sum_sq (s := nxt d) (f := fun d' ↦ ‖f d'‖)
      calc ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖ ^ 2
          ≤ (∑ d' ∈ nxt d, ‖f d'‖) ^ 2 := by
            nlinarith [norm_nonneg (∑ d' ∈ nxt d, (d'.weight : ℂ) * f d')]
        _ ≤ ((nxt d).card : ℝ) * ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 := h2
        _ ≤ rowBound * ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hrow d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    let target : Finset (TreeDart A i₀) := s.biUnion nxt
    have hswap : ∑ d ∈ s, ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 ≤ colBound * ∑ d' ∈ target, ‖f d'‖ ^ 2 := by
      have hrew : ∑ d ∈ s, ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 =
          ∑ d ∈ s, ∑ d' ∈ target, if d' ∈ nxt d then ‖f d'‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext d'
        simp only [Finset.mem_filter, target, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨⟨d, hd, h⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun d' _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hfeq : s.filter (fun d ↦ d' ∈ nxt d) =
          s.filter (fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ pred d d') := by
        ext d
        simp [nxt, TreeDart.mem_nextFinset_iff, and_assoc]
      rw [hfeq]
      exact hcol d' s
    calc ∑ d ∈ s, ‖∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'‖ ^ 2
        ≤ ∑ d ∈ s, (rowBound * ∑ d' ∈ nxt d, ‖f d'‖ ^ 2) :=
          Finset.sum_le_sum fun d _ ↦ hpt d
      _ = rowBound * ∑ d ∈ s, ∑ d' ∈ nxt d, ‖f d'‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ rowBound * (colBound * ∑ d' ∈ target, ‖f d'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hswap hrow_nn
      _ ≤ rowBound * (colBound * ‖f‖ ^ 2) := by
          gcongr
          exact lp2_sum_le_norm_sq f target
      _ = (Real.sqrt (rowBound * colBound) * ‖f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hrow_nn hcol_nn)]; ring
  let lin : TreeDartL2 A i₀ →ₗ[ℂ] TreeDartL2 A i₀ :=
    { toFun := fun f ↦
        ⟨fun d ↦ ∑ d' ∈ nxt d, (d'.weight : ℂ) * f d',
          memℓp_gen' (C := (Real.sqrt (rowBound * colBound) * ‖f‖) ^ 2) fun s ↦ by
            simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hbound f s⟩
      map_add' := fun f g ↦ by
        ext d
        change ∑ d' ∈ nxt d, (d'.weight : ℂ) * (f d' + g d') =
          (∑ d' ∈ nxt d, (d'.weight : ℂ) * f d') + (∑ d' ∈ nxt d, (d'.weight : ℂ) * g d')
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z f ↦ by
        ext d
        change ∑ d' ∈ nxt d, (d'.weight : ℂ) * (z * f d') =
          z * ∑ d' ∈ nxt d, (d'.weight : ℂ) * f d'
        simp [Finset.mul_sum, mul_left_comm] }
  refine lin.mkContinuous (Real.sqrt (rowBound * colBound)) fun f ↦ ?_
  exact lp2_norm_le_of_finset_sum_le (lin f) (by positivity) (hbound f)

private theorem mkFilteredNomadicOp_apply {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (i₀ : Fin r)
    (pred : TreeDart A i₀ → TreeDart A i₀ → Prop) [DecidableRel pred]
    (rowBound colBound : ℝ) (hrow_nn : 0 ≤ rowBound) (hcol_nn : 0 ≤ colBound)
    (hrow : ∀ d : TreeDart A i₀,
      ((d.nextFinset.filter fun d' ↦ pred d d').card : ℝ) ≤ rowBound)
    (hcol : ∀ d' : TreeDart A i₀, ∀ s : Finset (TreeDart A i₀),
      ((s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ pred d d').card : ℝ) ≤
        colBound)
    (f : TreeDartL2 A i₀) (d : TreeDart A i₀) :
    mkFilteredNomadicOp hA hpm i₀ pred rowBound colBound hrow_nn hcol_nn hrow hcol f d =
      ∑ d' ∈ d.nextFinset.filter (fun d' ↦ pred d d'), (d'.weight : ℂ) * f d' := rfl

private theorem mkFilteredNomadicOp_norm_le {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (i₀ : Fin r)
    (pred : TreeDart A i₀ → TreeDart A i₀ → Prop) [DecidableRel pred]
    (rowBound colBound : ℝ) (hrow_nn : 0 ≤ rowBound) (hcol_nn : 0 ≤ colBound)
    (hrow : ∀ d : TreeDart A i₀,
      ((d.nextFinset.filter fun d' ↦ pred d d').card : ℝ) ≤ rowBound)
    (hcol : ∀ d' : TreeDart A i₀, ∀ s : Finset (TreeDart A i₀),
      ((s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ pred d d').card : ℝ) ≤
        colBound) :
    ‖mkFilteredNomadicOp hA hpm i₀ pred rowBound colBound hrow_nn hcol_nn hrow hcol‖ ≤
      Real.sqrt (rowBound * colBound) := by
  unfold mkFilteredNomadicOp
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem card_nextFinset_eq {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (i₀ : Fin r)
    (d : TreeDart A i₀) :
    (d.nextFinset.card : ℝ) = alphaGr lam₁ lam₂ c := by
  classical
  have hdisj : (Finset.univ.erase d.group : Set (Fin c)).PairwiseDisjoint fun j' ↦
      Finset.univ.attach.biUnion fun ⟨i'', _⟩ ↦
        if h : A j' d.head.varType i'' ≠ 0 then
          ({⟨d.head, j', i'', h⟩} : Finset (TreeDart A i₀))
        else ∅ := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx₁ hx₂
    obtain ⟨i₁, _, hx₁⟩ := hx₁
    obtain ⟨i₂, _, hx₂⟩ := hx₂
    split_ifs at hx₁ with h1
    · split_ifs at hx₂ with h2
      · simp only [Finset.mem_singleton] at hx₁ hx₂
        rw [hx₁] at hx₂
        exact hne (congr_arg TreeDart.group hx₂)
      · simp at hx₂
    · simp at hx₁
  rw [TreeDart.nextFinset, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hj_card : ∀ j' ∈ Finset.univ.erase d.group,
      (((Finset.univ.attach.biUnion fun ⟨i'', _⟩ ↦
          if h : A j' d.head.varType i'' ≠ 0 then
            ({⟨d.head, j', i'', h⟩} : Finset (TreeDart A i₀))
          else ∅).card : ℕ) : ℝ) =
        -(lam₁ * lam₂) := by
    intro j' _
    rw [Finset.card_biUnion, Nat.cast_sum]
    swap
    · intro ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      split_ifs at hx₁ with h1
      · split_ifs at hx₂ with h2
        · simp only [Finset.mem_singleton] at hx₁ hx₂
          rw [hx₁] at hx₂
          exact hne (Subtype.ext (congr_arg TreeDart.headType hx₂))
        · simp at hx₂
      · simp at hx₁
    have hsum_eq : ∑ x ∈ (Finset.univ : Finset (Fin r)).attach,
        (((if h : A j' d.head.varType x.1 ≠ 0 then
            ({⟨d.head, j', x.1, h⟩} : Finset (TreeDart A i₀)) else ∅).card : ℕ) : ℝ) =
        ((Finset.univ.filter fun i'' : Fin r ↦ A j' d.head.varType i'' ≠ 0).card : ℝ) := by
      rw [← Finset.sum_boole]
      rw [← Finset.sum_attach (Finset.univ : Finset (Fin r))]
      refine Finset.sum_congr rfl fun ⟨i'', _⟩ _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_eq]
    convert card_atom_neighbors_eq (hA j') (hpm j') d.head.varType using 2
  rw [Finset.sum_congr rfl hj_card, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hc1 : 1 ≤ c := by have := d.group.isLt; omega
  rw [Nat.cast_sub hc1, Nat.cast_one, alphaGr_eq]

private theorem card_prev_darts_le {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (i₀ : Fin r) (d' : TreeDart A i₀)
    (s : Finset (TreeDart A i₀)) :
    ((s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group).card : ℝ) ≤ alphaGr lam₁ lam₂ c := by
  classical
  let inj : TreeDart A i₀ → Fin c × Fin r := fun d ↦ (d.group, d.tail.varType)
  have hinj : Set.InjOn inj (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_filter.mp hd₁).2.1
    have h2 := (Finset.mem_filter.mp hd₂).2.1
    have hg : d₁.group = d₂.group := congr_arg Prod.fst heq
    have ht : d₁.tail.varType = d₂.tail.varType := congr_arg Prod.snd heq
    have hh1 : d₁.headType = d'.tail.varType := by
      have := congr_arg TreeVertex.varType h1; simpa [TreeDart.head] using this.symm
    have hh2 : d₂.headType = d'.tail.varType := by
      have := congr_arg TreeVertex.varType h2; simpa [TreeDart.head] using this.symm
    have htail : d₁.tail = d₂.tail := by
      have hm1 : d₁.tail = d'.tail.moveInAtom d₁.group d₁.tail.varType := by
        rw [h1]; simp [TreeDart.head, TreeVertex.moveInAtom_moveInAtom]
      have hm2 : d₂.tail = d'.tail.moveInAtom d₂.group d₂.tail.varType := by
        rw [h2]; simp [TreeDart.head, TreeVertex.moveInAtom_moveInAtom]
      rw [hm1, hm2, hg, ht]
    exact TreeDart.ext htail hg (hh1.trans hh2.symm)
  let target : Finset (Fin c × Fin r) :=
    (Finset.univ.erase d'.group).biUnion fun j ↦
      (Finset.univ.filter fun i : Fin r ↦ A j d'.tail.varType i ≠ 0).image fun i ↦ (j, i)
  have hsub : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group).image inj ⊆ target := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hhead, hgrp⟩ := Finset.mem_filter.mp hd
    simp only [target, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, Finset.mem_filter, inj]
    refine ⟨d.group, hgrp.symm, d.tail.varType, ?_, rfl⟩
    have hh : d.headType = d'.tail.varType := by
      have := congr_arg TreeVertex.varType hhead; simpa [TreeDart.head] using this.symm
    rw [(hA d.group).apply_symm d'.tail.varType d.tail.varType]
    exact ⟨trivial, hh ▸ d.adj⟩
  have hle : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group).card ≤ target.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have ht_card : (target.card : ℝ) = alphaGr lam₁ lam₂ c := by
    have hdisj : (Finset.univ.erase d'.group : Set (Fin c)).PairwiseDisjoint fun j ↦
        (Finset.univ.filter fun i : Fin r ↦ A j d'.tail.varType i ≠ 0).image fun i ↦ (j, i) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (congr_arg Prod.fst heq).symm
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.univ.erase d'.group,
        (((Finset.univ.filter fun i : Fin r ↦ A j d'.tail.varType i ≠ 0).image
            fun i ↦ (j, i)).card : ℝ) = -(lam₁ * lam₂) := by
      intro j _
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congr_arg Prod.snd h)]
      exact card_atom_neighbors_eq (hA j) (hpm j) d'.tail.varType
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hc1 : 1 ≤ c := by have := d'.group.isLt; omega
    rw [Nat.cast_sub hc1, Nat.cast_one, alphaGr_eq]
  calc ((s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group).card : ℝ)
      ≤ (target.card : ℝ) := by exact_mod_cast hle
    _ = alphaGr lam₁ lam₂ c := ht_card

/-- Nomadic walk operator `B_X` on `ℓ²(Darts(X), ℂ)`. (Section E.1) -/
noncomputable def treeNomadicOp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) (i₀ : Fin r) :
    TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀ := by
  classical
  have hα_nn : 0 ≤ alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hneg : 0 < -(lam₁ * lam₂) := (hA ⟨0, by omega⟩).neg_mul_pos
    exact mul_nonneg hc1 hneg.le
  exact mkFilteredNomadicOp hA hpm i₀ (fun _ _ ↦ True) (alphaGr lam₁ lam₂ c)
    (alphaGr lam₁ lam₂ c) hα_nn hα_nn
    (fun d ↦ by
      rw [Finset.filter_true, card_nextFinset_eq hA hpm i₀ d])
    (fun d' s ↦ by
      simpa using card_prev_darts_le hA hpm i₀ d' s)

theorem treeNomadicOp_apply {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) (i₀ : Fin r)
    (f : TreeDartL2 A i₀) (d : TreeDart A i₀) :
    treeNomadicOp hA hpm hc i₀ f d = ∑ d' ∈ d.nextFinset, (d'.weight : ℂ) * f d' := by
  unfold treeNomadicOp
  rw [mkFilteredNomadicOp_apply, Finset.filter_true]

/-- **Lemma 51**: The spectral radius of the nomadic walk operator `B_X` on the infinite additive
product `X` satisfies `ρ(B_X) ≤ √α_gr` (so every `μ ∈ Spec_ℂ(B_X)` has `‖μ‖ ≤ √α_gr`). -/
theorem spectralRadius_treeNomadicOp_le {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (i₀ : Fin r) :
    spectralRadius ℂ (treeNomadicOp hA hpm hc i₀) ≤
      ENNReal.ofReal (Real.sqrt (alphaGr lam₁ lam₂ c)) := by
  classical
  have hα_pos : 0 < alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_pos hc1 (hA ⟨0, by omega⟩).neg_mul_pos
  have hα_nn : 0 ≤ alphaGr lam₁ lam₂ c := hα_pos.le
  -- Decompose `B_X = B_up + B_side + B_down` and let `B_pdown := P_down * B_down`.
  let B_up := mkFilteredNomadicOp hA hpm i₀ (fun _ d' ↦ d'.isUp) 1 (alphaGr lam₁ lam₂ c)
    zero_le_one hα_nn
    (fun d ↦ by
      have hle : (d.nextFinset.filter fun d' ↦ d'.isUp).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        obtain ⟨hx_n, hxu⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy_n, hyu⟩ := Finset.mem_filter.mp hy
        have hxt := (d.mem_nextFinset_iff x).mp hx_n |>.1
        have hyt := (d.mem_nextFinset_iff y).mp hy_n |>.1
        have hgrp : x.group = y.group := by
          have hxlg := hxu.1; have hylg := hyu.1
          rw [hxt] at hxlg; rw [hyt] at hylg
          exact Option.some.inj (hxlg.symm.trans hylg)
        have hht : x.headType = y.headType := by
          rw [hxu.2, hyu.2, hxt, hyt]
        exact TreeDart.ext (hxt.trans hyt.symm) hgrp hht
      exact_mod_cast hle)
    (fun d' s ↦ by
      have hsub : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ d'.isUp) ⊆
          (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group) := by
        intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_prev_darts_le hA hpm i₀ d' s))
  let B_side := mkFilteredNomadicOp hA hpm i₀ (fun _ d' ↦ d'.isSide)
    (alphaGr lam₁ lam₂ c) (alphaGr lam₁ lam₂ c) hα_nn hα_nn
    (fun d ↦ (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (card_nextFinset_eq hA hpm i₀ d).le)
    (fun d' s ↦ by
      have hsub : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ d'.isSide) ⊆
          (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group) := by
        intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_prev_darts_le hA hpm i₀ d' s))
  let B_down := mkFilteredNomadicOp hA hpm i₀ (fun _ d' ↦ d'.isDown)
    (alphaGr lam₁ lam₂ c) (alphaGr lam₁ lam₂ c) hα_nn hα_nn
    (fun d ↦ (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (card_nextFinset_eq hA hpm i₀ d).le)
    (fun d' s ↦ by
      have hsub : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧ d'.isDown) ⊆
          (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group) := by
        intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_prev_darts_le hA hpm i₀ d' s))
  let B_pdown := mkFilteredNomadicOp hA hpm i₀ (fun d d' ↦ d.isDown ∧ d'.isDown)
    (alphaGr lam₁ lam₂ c) 1 hα_nn zero_le_one
    (fun d ↦ (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (card_nextFinset_eq hA hpm i₀ d).le)
    (fun d' s ↦ by
      have hle : (s.filter fun d ↦ d'.tail = d.head ∧ d'.group ≠ d.group ∧
          (d.isDown ∧ d'.isDown)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ ?_
        obtain ⟨_, hh1, _, hdown1, _⟩ := Finset.mem_filter.mp hd₁
        obtain ⟨_, hh2, _, hdown2, _⟩ := Finset.mem_filter.mp hd₂
        have hs1 := d₁.head_eq_snoc_of_isDown hA
          (show d₁.tail.lastGroup? ≠ some d₁.group from hdown1)
        have hs2 := d₂.head_eq_snoc_of_isDown hA
          (show d₂.tail.lastGroup? ≠ some d₂.group from hdown2)
        have heq_head : d₁.head = d₂.head := hh1.symm.trans hh2
        rw [hs1, hs2] at heq_head
        have htail : d₁.tail = d₂.tail := by
          have := congr_arg TreeVertex.parent heq_head
          simpa using this
        have hgrp : d₁.group = d₂.group := by
          have := congr_arg TreeVertex.lastGroup? heq_head
          simpa using this
        have hht : d₁.headType = d₂.headType := by
          have := congr_arg TreeVertex.varType heq_head
          simpa using this
        exact TreeDart.ext htail hgrp hht
      exact_mod_cast hle)
  have hB_eq : treeNomadicOp hA hpm hc i₀ = B_up + B_side + B_down := by
    ext f d
    simp only [add_apply, lp.coeFn_add, Pi.add_apply, treeNomadicOp_apply,
      B_up, B_side, B_down, mkFilteredNomadicOp_apply]
    have hsplit1 := Finset.sum_filter_add_sum_filter_not d.nextFinset
      (fun d' : TreeDart A i₀ ↦ d'.tail.lastGroup? = some d'.group)
      (fun d' ↦ (d'.weight : ℂ) * f d')
    rw [← hsplit1]
    congr 1
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (d.nextFinset.filter fun d' : TreeDart A i₀ ↦ d'.tail.lastGroup? = some d'.group)
      (fun d' : TreeDart A i₀ ↦ d'.headType = d'.tail.parent.varType)
      (fun d' ↦ (d'.weight : ℂ) * f d')
    rw [← hsplit2]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d'; simp only [Finset.mem_filter]; simp [TreeDart.isUp, and_assoc]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d'; simp only [Finset.mem_filter]; simp [TreeDart.isSide, and_assoc]
  have hSD_up : (B_side + B_down) * B_up = 0 := by
    ext f d
    simp only [mul_apply_eq_comp, add_apply, zero_apply, lp.coeFn_add, lp.coeFn_zero,
      Pi.add_apply, Pi.zero_apply, B_side, B_down, B_up, mkFilteredNomadicOp_apply]
    have hkill : ∀ d' : TreeDart A i₀, d'.isSide ∨ d'.isDown →
        d'.nextFinset.filter (fun d'' ↦ d''.isUp) = ∅ := by
      intro d' hd'
      rw [Finset.filter_eq_empty_iff]
      intro d'' hd'' hup
      obtain ⟨htail, hgrp⟩ := (d'.mem_nextFinset_iff d'').mp hd''
      have hlg := d'.head_lastGroup?_of_not_isUp hA hd'
      have hup1 := hup.1
      rw [htail, hlg] at hup1
      exact hgrp (Option.some.inj hup1).symm
    have h1 : ∑ d' ∈ d.nextFinset.filter (fun d' ↦ d'.isSide),
        (d'.weight : ℂ) * (∑ d'' ∈ d'.nextFinset.filter (fun d'' ↦ d''.isUp),
          (d''.weight : ℂ) * f d'') = 0 := by
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [hkill d' (Or.inl (Finset.mem_filter.mp hd').2), Finset.sum_empty, mul_zero]
    have h2 : ∑ d' ∈ d.nextFinset.filter (fun d' ↦ d'.isDown),
        (d'.weight : ℂ) * (∑ d'' ∈ d'.nextFinset.filter (fun d'' ↦ d''.isUp),
          (d''.weight : ℂ) * f d'') = 0 := by
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [hkill d' (Or.inr (Finset.mem_filter.mp hd').2), Finset.sum_empty, mul_zero]
    rw [h1, h2, add_zero]
  have hSD_side : (B_side + B_down) * B_side = 0 := by
    ext f d
    simp only [mul_apply_eq_comp, add_apply, zero_apply, lp.coeFn_add, lp.coeFn_zero,
      Pi.add_apply, Pi.zero_apply, B_side, B_down, mkFilteredNomadicOp_apply]
    have hkill : ∀ d' : TreeDart A i₀, d'.isSide ∨ d'.isDown →
        d'.nextFinset.filter (fun d'' ↦ d''.isSide) = ∅ := by
      intro d' hd'
      rw [Finset.filter_eq_empty_iff]
      intro d'' hd'' hside
      obtain ⟨htail, hgrp⟩ := (d'.mem_nextFinset_iff d'').mp hd''
      have hlg := d'.head_lastGroup?_of_not_isUp hA hd'
      have hs1 := hside.1
      rw [htail, hlg] at hs1
      exact hgrp (Option.some.inj hs1).symm
    have h1 : ∑ d' ∈ d.nextFinset.filter (fun d' ↦ d'.isSide),
        (d'.weight : ℂ) * (∑ d'' ∈ d'.nextFinset.filter (fun d'' ↦ d''.isSide),
          (d''.weight : ℂ) * f d'') = 0 := by
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [hkill d' (Or.inl (Finset.mem_filter.mp hd').2), Finset.sum_empty, mul_zero]
    have h2 : ∑ d' ∈ d.nextFinset.filter (fun d' ↦ d'.isDown),
        (d'.weight : ℂ) * (∑ d'' ∈ d'.nextFinset.filter (fun d'' ↦ d''.isSide),
          (d''.weight : ℂ) * f d'') = 0 := by
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [hkill d' (Or.inr (Finset.mem_filter.mp hd').2), Finset.sum_empty, mul_zero]
    rw [h1, h2, add_zero]
  have hdown_mul : B_down * B_down = B_down * B_pdown := by
    ext f d
    simp only [mul_apply_eq_comp, B_down, B_pdown, mkFilteredNomadicOp_apply]
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    have hdd := (Finset.mem_filter.mp hd').2
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d''; simp [hdd]
  -- Induction: `B_X^k = B_up^k + ∑ m < k, B_up^m * (B_side + B_down) * B_down^(k - 1 - m)`.
  let B := treeNomadicOp hA hpm hc i₀
  have hB_split : B = B_up + (B_side + B_down) := by dsimp [B]; rw [hB_eq, add_assoc]
  have hpow_decomp : ∀ k : ℕ,
      B ^ k = B_up ^ k +
        ∑ m ∈ Finset.range k, B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ih, hB_split]
        rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have hkill_up : (B_side + B_down) * B_up ^ k =
            if k = 0 then (B_side + B_down) else 0 := by
          cases k with
          | zero => simp
          | succ k' =>
              rw [pow_succ', ← mul_assoc, hSD_up, zero_mul]
              simp
        have hkill_sum : ∑ m ∈ Finset.range k,
            (B_side + B_down) * (B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)) =
            if k = 0 then 0 else (B_side + B_down) * B_down ^ k := by
          cases k with
          | zero => simp
          | succ k' =>
              rw [Finset.sum_range_succ']
              have hrest : ∑ m ∈ Finset.range k',
                  (B_side + B_down) *
                    (B_up ^ (m + 1) * (B_side + B_down) * B_down ^ (k' + 1 - 1 - (m + 1))) = 0 := by
                refine Finset.sum_eq_zero fun m _ ↦ ?_
                rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, hSD_up, zero_mul, zero_mul,
                  zero_mul]
              rw [hrest, zero_add]
              simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, ↓reduceIte]
              rw [← mul_assoc, mul_add, hSD_side, zero_add, mul_assoc, ← pow_succ']
        rw [hkill_up, hkill_sum]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
        have hshift : ∑ m ∈ Finset.range k,
            B_up * (B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)) =
            ∑ m ∈ Finset.range k,
              B_up ^ (m + 1) * (B_side + B_down) * B_down ^ (k + 1 - 1 - (m + 1)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hsub : k + 1 - 1 - (m + 1) = k - 1 - m := by omega
          rw [hsub, pow_succ', ← mul_assoc, ← mul_assoc]
        rw [hshift]
        cases k with
        | zero => simp
        | succ k' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hpow_up : B_up * B_up ^ (k' + 1) = B_up ^ (k' + 1 + 1) := (pow_succ' _ _).symm
            rw [hpow_up]
            abel
  have hBup_norm : ‖B_up‖ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
    dsimp only [B_up]
    exact (mkFilteredNomadicOp_norm_le ..).trans_eq (by rw [one_mul])
  have hBpdown_norm : ‖B_pdown‖ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
    dsimp only [B_pdown]
    exact (mkFilteredNomadicOp_norm_le ..).trans_eq (by rw [mul_one])
  have hBdown_pow_eq : ∀ j : ℕ, 1 ≤ j → B_down ^ j = B_down * B_pdown ^ (j - 1) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero => simp
    | succ m ih =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hih := ih hm1
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
        rw [hsub1] at hih
        rw [hsub2, pow_succ', hih, ← mul_assoc, hdown_mul, mul_assoc, ← pow_succ']
  let sα : ℝ := Real.sqrt (alphaGr lam₁ lam₂ c)
  have hsα_pos : 0 < sα := Real.sqrt_pos.mpr hα_pos
  let Cd : ℝ := max 1 (‖B_down‖ / sα)
  have hCd_pos : 0 < Cd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_one_le : ‖(1 : TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hBdown_pow_norm : ∀ j : ℕ, ‖B_down ^ j‖ ≤ Cd * sα ^ j := by
    intro j
    cases j with
    | zero =>
        simp only [pow_zero, mul_one]
        exact hnorm_one_le.trans (le_max_left _ _)
    | succ j' =>
        rw [hBdown_pow_eq (j' + 1) (Nat.succ_pos j'), Nat.add_sub_cancel]
        have hp_le : ‖B_pdown ^ j'‖ ≤ sα ^ j' := by
          cases j' with
          | zero => simpa using hnorm_one_le
          | succ j'' =>
              exact (norm_pow_le' _ (Nat.succ_pos _)).trans
                (pow_le_pow_left₀ (norm_nonneg _) hBpdown_norm _)
        calc ‖B_down * B_pdown ^ j'‖
            ≤ ‖B_down‖ * ‖B_pdown ^ j'‖ := norm_mul_le _ _
          _ ≤ ‖B_down‖ * sα ^ j' := mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
          _ = (‖B_down‖ / sα) * sα ^ (j' + 1) := by
              rw [pow_succ']; field_simp [hsα_pos.ne']
          _ ≤ Cd * sα ^ (j' + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let C : ℝ := 1 + ‖B_side + B_down‖ * Cd / sα
  have hC_pos : 0 < C := by positivity
  have hBpow_norm : ∀ k : ℕ, 1 ≤ k → ‖B ^ k‖ ≤ C * (k : ℝ) * sα ^ k := by
    intro k hk
    rw [hpow_decomp k]
    have h1 : ‖B_up ^ k‖ ≤ sα ^ k :=
      (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) hBup_norm k)
    have h2 : ‖∑ m ∈ Finset.range k, B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖ ≤
        (k : ℝ) * (‖B_side + B_down‖ * Cd / sα) * sα ^ k := by
      calc ‖∑ m ∈ Finset.range k, B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖
          ≤ ∑ m ∈ Finset.range k, ‖B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range k, (‖B_side + B_down‖ * Cd / sα) * sα ^ k := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmk : m < k := Finset.mem_range.mp hm
            have hup_m : ‖B_up ^ m‖ ≤ sα ^ m := by
              cases m with
              | zero => simpa using hnorm_one_le
              | succ m' =>
                  exact (norm_pow_le' _ (Nat.succ_pos _)).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hBup_norm _)
            calc ‖B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖
                ≤ ‖B_up ^ m * (B_side + B_down)‖ * ‖B_down ^ (k - 1 - m)‖ := norm_mul_le _ _
              _ ≤ (‖B_up ^ m‖ * ‖B_side + B_down‖) * ‖B_down ^ (k - 1 - m)‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (sα ^ m * ‖B_side + B_down‖) * (Cd * sα ^ (k - 1 - m)) := by
                  gcongr
                  exact hBdown_pow_norm _
              _ = ‖B_side + B_down‖ * Cd * (sα ^ m * sα ^ (k - 1 - m)) := by ring
              _ = ‖B_side + B_down‖ * Cd * sα ^ (k - 1) := by
                  rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega]
              _ = (‖B_side + B_down‖ * Cd / sα) * sα ^ k := by
                  have hk1 : k = (k - 1) + 1 := by omega
                  conv_rhs => rw [hk1, pow_succ]
                  field_simp [hsα_pos.ne']
        _ = (k : ℝ) * (‖B_side + B_down‖ * Cd / sα) * sα ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc ‖B_up ^ k + ∑ m ∈ Finset.range k, B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖
        ≤ ‖B_up ^ k‖ +
            ‖∑ m ∈ Finset.range k, B_up ^ m * (B_side + B_down) * B_down ^ (k - 1 - m)‖ :=
          norm_add_le _ _
      _ ≤ sα ^ k + (k : ℝ) * (‖B_side + B_down‖ * Cd / sα) * sα ^ k := add_le_add h1 h2
      _ ≤ (k : ℝ) * sα ^ k + (k : ℝ) * (‖B_side + B_down‖ * Cd / sα) * sα ^ k := by
          have : sα ^ k ≤ (k : ℝ) * sα ^ k := le_mul_of_one_le_left (by positivity) hk_ge1
          linarith
      _ = C * (k : ℝ) * sα ^ k := by simp only [C]; ring
  -- Now deduce `spectralRadius ℂ B ≤ ENNReal.ofReal sα` via
  -- `spectralRadius_le_pow_nnNorm_pow_one_div`.
  have hle_eps : ∀ ε : ℝ, 0 < ε → spectralRadius ℂ B ≤ ENNReal.ofReal (sα + ε) := by
    intro ε hε
    let δ : ℝ := ε / sα
    have hδ_pos : 0 < δ := div_pos hε hsα_pos
    obtain ⟨m, hm⟩ := exists_nat_gt (3 * C / δ ^ 2 + 2)
    have hm_pos : 1 ≤ m := by
      have hgt1 : (1 : ℝ) < (m : ℝ) := by
        have : (0 : ℝ) < 3 * C / δ ^ 2 := by positivity
        linarith
      exact_mod_cast hgt1.le
    let k : ℕ := 2 * m
    have hbern_all : ∀ n : ℕ, (1 : ℝ) + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          nlinarith [ih, show (0 : ℝ) ≤ (n : ℝ) * δ by positivity]
    have hbern : (1 : ℝ) + (m : ℝ) * δ ≤ (1 + δ) ^ m := hbern_all m
    have hpow_ge : C * ((k + 1 : ℕ) : ℝ) ≤ (1 + δ) ^ (k + 1) := by
      have hsq : ((m : ℝ) * δ) ^ 2 ≤ (1 + δ) ^ (2 * m) := by
        calc ((m : ℝ) * δ) ^ 2 ≤ (1 + (m : ℝ) * δ) ^ 2 := by
              nlinarith [mul_pos (Nat.cast_pos.mpr hm_pos) hδ_pos]
          _ ≤ ((1 + δ) ^ m) ^ 2 := by
              nlinarith [hbern, show (0 : ℝ) ≤ 1 + (m : ℝ) * δ by positivity]
          _ = (1 + δ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
      have hle_next : (1 + δ) ^ (2 * m) ≤ (1 + δ) ^ (k + 1) := by
        dsimp only [k]
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      have hcm : C * ((k + 1 : ℕ) : ℝ) ≤ ((m : ℝ) * δ) ^ 2 := by
        have hk_cast : ((k + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
          simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have h3m : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
        have hdiv : 3 * C ≤ (m : ℝ) * δ ^ 2 := by
          have : 3 * C / δ ^ 2 < (m : ℝ) := by linarith
          exact (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp this |>.le
        calc C * ((k + 1 : ℕ) : ℝ) = C * (2 * (m : ℝ) + 1) := by rw [hk_cast]
          _ ≤ C * (3 * (m : ℝ)) := mul_le_mul_of_nonneg_left h3m hC_pos.le
          _ = (3 * C) * (m : ℝ) := by ring
          _ ≤ ((m : ℝ) * δ ^ 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = ((m : ℝ) * δ) ^ 2 := by ring
      exact hcm.trans (hsq.trans hle_next)
    have hnorm_le : ‖B ^ (k + 1)‖ ≤ (sα + ε) ^ (k + 1) := by
      calc ‖B ^ (k + 1)‖ ≤ C * ((k + 1 : ℕ) : ℝ) * sα ^ (k + 1) :=
            hBpow_norm (k + 1) (Nat.succ_pos k)
        _ ≤ (1 + δ) ^ (k + 1) * sα ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        _ = ((1 + δ) * sα) ^ (k + 1) := (mul_pow _ _ _).symm
        _ = (sα + ε) ^ (k + 1) := by
            congr 1; simp only [δ]; field_simp [hsα_pos.ne']
    have hsr := spectrum.spectralRadius_le_pow_nnNorm_pow_one_div (𝕜 := ℂ) B k
    have h1_le : ((‖(1 : TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀)‖₊ : ℝ≥0∞) ^
        (1 / ((k : ℝ) + 1))) ≤ 1 := by
      have h1n : (‖(1 : TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀)‖₊ : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast hnorm_one_le
      calc _ ≤ (1 : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) :=
            ENNReal.rpow_le_rpow h1n (by positivity)
        _ = 1 := ENNReal.one_rpow _
    have hpow_enn : ((‖B ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1))) ≤
        ENNReal.ofReal (sα + ε) := by
      have h1 : (‖B ^ (k + 1)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ((sα + ε) ^ (k + 1)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hnorm_le
      have h2 : ENNReal.ofReal ((sα + ε) ^ (k + 1)) = (ENNReal.ofReal (sα + ε)) ^ (k + 1) :=
        ENNReal.ofReal_pow (by positivity) (k + 1)
      calc (‖B ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1))
          ≤ ((ENNReal.ofReal (sα + ε)) ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
            rw [← h2]; exact ENNReal.rpow_le_rpow h1 (by positivity)
        _ = (ENNReal.ofReal (sα + ε)) ^ (((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1))) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        _ = ENNReal.ofReal (sα + ε) := by
            have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hexp : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by
              push_cast; field_simp [hne]
            rw [hexp, ENNReal.rpow_one]
    calc spectralRadius ℂ B
        ≤ (‖B ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) *
            (‖(1 : TreeDartL2 A i₀ →L[ℂ] TreeDartL2 A i₀)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) := by
          simpa [Nat.cast_add, Nat.cast_one] using hsr
      _ ≤ ENNReal.ofReal (sα + ε) * 1 := mul_le_mul' hpow_enn h1_le
      _ = ENNReal.ofReal (sα + ε) := mul_one _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have h1 := hle_eps (ε : ℝ) hε_pos
  have h2 : ENNReal.ofReal (sα + (ε : ℝ)) = ENNReal.ofReal sα + (ε : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add hsα_pos.le hε_pos.le, ENNReal.ofReal_coe_nnreal]
  rwa [h2] at h1

/-- **Lemma 52**: If `0` is an approximate eigenvalue of
`Q_t = (t² + (c - 1)(-λ₁ λ₂) + (λ₁ + λ₂) t) I - t A_X` and `t ≠ -λ₁, -λ₂`, then `t` is an
approximate eigenvalue of the nomadic walk operator `B_X`. -/
theorem isApproxEigenvalue_treeNomadicOp_of_deformed {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) (i₀ : Fin r) {t : ℝ} (ht1 : t ≠ -lam₁) (ht2 : t ≠ -lam₂)
    (happrox : IsApproxEigenvalue
      ((((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) • (1 : TreeL2 r c i₀ →L[ℂ] _)) -
        (t : ℂ) • treeAdjOp A i₀) 0) :
    IsApproxEigenvalue (treeNomadicOp hA hpm hc i₀) (t : ℂ) := by
  classical
  let Q : TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀ :=
    (((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) • 1) -
      (t : ℂ) • treeAdjOp A i₀
  let H (j : Fin c) : TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀ :=
    treeAtomOp A i₀ j - (((lam₁ + lam₂ + t : ℝ) : ℂ) • 1)
  have hneg_pos : 0 < -(lam₁ * lam₂) := (hA ⟨0, by omega⟩).neg_mul_pos
  -- Key algebraic identity (1): `(A_{X, j} + t I) * H_j = -((t + λ₁)(t + λ₂)) I`.
  have hH_inv : ∀ j : Fin c,
      (treeAtomOp A i₀ j + (t : ℂ) • 1) * H j =
        ((-((t + lam₁) * (t + lam₂)) : ℝ) : ℂ) • 1 := by
    intro j
    have hsq := treeAtomOp_sq hA i₀ j
    ext f u
    have h1 : ((treeAtomOp A i₀ j + (t : ℂ) • 1) * H j) f =
        (treeAtomOp A i₀ j * treeAtomOp A i₀ j) f -
          (((lam₁ + lam₂ + t : ℝ) : ℂ) • treeAtomOp A i₀ j) f +
          ((t : ℂ) • treeAtomOp A i₀ j) f -
          ((t : ℂ) * ((lam₁ + lam₂ + t : ℝ) : ℂ)) • f := by
      simp only [H, add_mul, mul_sub, sub_apply, add_apply, mul_apply_eq_comp, smul_apply,
        one_apply_eq_self, map_smul, smul_smul]
      rw [mul_comm (t : ℂ)]
      abel
    rw [h1, hsq]
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  -- Key algebraic identity (2): `A_{X, j} * H_j = (-λ₁ λ₂) I - t A_{X, j}`.
  have hH_step : ∀ j : Fin c,
      treeAtomOp A i₀ j * H j =
        ((-(lam₁ * lam₂) : ℝ) : ℂ) • 1 - (t : ℂ) • treeAtomOp A i₀ j := by
    intro j
    have hsq := treeAtomOp_sq hA i₀ j
    ext f u
    have h1 : (treeAtomOp A i₀ j * H j) f =
        (treeAtomOp A i₀ j * treeAtomOp A i₀ j) f -
          (((lam₁ + lam₂ + t : ℝ) : ℂ) • treeAtomOp A i₀ j) f := by
      simp only [H, mul_sub, sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul]
    rw [h1, hsq]
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  -- Fiber cardinality: for every `(v, j)`, exactly `-(lam₁ * lam₂)` darts end at `v` in group `j`.
  have hfiber_card : ∀ (v : TreeVertex r c i₀) (j : Fin c) (s : Finset (TreeDart A i₀)),
      ((s.filter fun d ↦ d.head = v ∧ d.group = j).card : ℝ) ≤ -(lam₁ * lam₂) := by
    intro v j s
    let inj : TreeDart A i₀ → Fin r := fun d ↦ d.tail.varType
    have hinj : Set.InjOn inj (s.filter fun d ↦ d.head = v ∧ d.group = j) := by
      intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨_, hh1, hg1⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, hh2, hg2⟩ := Finset.mem_filter.mp hd₂
      have hht1 : d₁.headType = v.varType := by
        have := congr_arg TreeVertex.varType hh1; simpa [TreeDart.head] using this
      have hht2 : d₂.headType = v.varType := by
        have := congr_arg TreeVertex.varType hh2; simpa [TreeDart.head] using this
      have htail : d₁.tail = d₂.tail := by
        have m1 : d₁.tail = v.moveInAtom j d₁.tail.varType := by
          rw [← hh1, ← hg1]; simp [TreeDart.head, TreeVertex.moveInAtom_moveInAtom]
        have m2 : d₂.tail = v.moveInAtom j d₂.tail.varType := by
          rw [← hh2, ← hg2]; simp [TreeDart.head, TreeVertex.moveInAtom_moveInAtom]
        rw [m1, m2]; exact congr_arg (v.moveInAtom j) heq
      exact TreeDart.ext htail (hg1.trans hg2.symm) (hht1.trans hht2.symm)
    have hsub : (s.filter fun d ↦ d.head = v ∧ d.group = j).image inj ⊆
        Finset.univ.filter fun i : Fin r ↦ A j v.varType i ≠ 0 := by
      intro i hi
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, hh, hg⟩ := Finset.mem_filter.mp hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inj]
      have hht : d.headType = v.varType := by
        have := congr_arg TreeVertex.varType hh; simpa [TreeDart.head] using this
      rw [(hA j).apply_symm v.varType d.tail.varType]
      simpa [hg, hht] using d.adj
    calc ((s.filter fun d ↦ d.head = v ∧ d.group = j).card : ℝ)
        = (((s.filter fun d ↦ d.head = v ∧ d.group = j).image inj).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ ((Finset.univ.filter fun i : Fin r ↦ A j v.varType i ≠ 0).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = -(lam₁ * lam₂) := card_atom_neighbors_eq (hA j) (hpm j) v.varType
  -- For any `f`, define `lift f ∈ TreeDartL2 A i₀` by `(lift f) d := H d.group f d.head`.
  have hlift_mem : ∀ f : TreeL2 r c i₀,
      Memℓp (fun d : TreeDart A i₀ ↦ H d.group f d.head) 2 := by
    intro f
    refine memℓp_gen' (C := -(lam₁ * lam₂) * ∑ j : Fin c, ‖H j f‖ ^ 2) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    let Vs : Finset (TreeVertex r c i₀) := s.image TreeDart.head
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun d : TreeDart A i₀ ↦ (d.head, d.group))
      (t := Vs ×ˢ (Finset.univ : Finset (Fin c)))
      (fun d hd ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd, Finset.mem_univ _⟩)]
    rw [Finset.sum_product_right]
    calc ∑ j : Fin c, ∑ v ∈ Vs,
            ∑ d ∈ s.filter (fun d ↦ (d.head, d.group) = (v, j)), ‖H d.group f d.head‖ ^ 2
        ≤ ∑ j : Fin c, ∑ v ∈ Vs, (-(lam₁ * lam₂)) * ‖H j f v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have hconst : ∑ d ∈ s.filter (fun d ↦ (d.head, d.group) = (v, j)),
              ‖H d.group f d.head‖ ^ 2 =
              ((s.filter fun d ↦ d.head = v ∧ d.group = j).card : ℝ) * ‖H j f v‖ ^ 2 := by
            have hfeq : s.filter (fun d ↦ (d.head, d.group) = (v, j)) =
                s.filter (fun d ↦ d.head = v ∧ d.group = j) := by
              ext d; simp [Prod.ext_iff]
            rw [hfeq]
            have hcongr : ∀ d ∈ s.filter (fun d ↦ d.head = v ∧ d.group = j),
                ‖H d.group f d.head‖ ^ 2 = ‖H j f v‖ ^ 2 := by
              intro d hd
              obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd
              rw [h1, h2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          exact mul_le_mul_of_nonneg_right (hfiber_card v j s) (sq_nonneg _)
      _ = -(lam₁ * lam₂) * ∑ j : Fin c, ∑ v ∈ Vs, ‖H j f v‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ -(lam₁ * lam₂) * ∑ j : Fin c, ‖H j f‖ ^ 2 := by
          gcongr with j _
          exact lp2_sum_le_norm_sq (H j f) Vs
  let lift (f : TreeL2 r c i₀) : TreeDartL2 A i₀ :=
    ⟨fun d ↦ H d.group f d.head, hlift_mem f⟩
  -- Lower bound on `‖lift f‖` when `‖f‖ = 1`:
  let j0 : Fin c := ⟨0, by omega⟩
  have hprod_pos : 0 < |(t + lam₁) * (t + lam₂)| := by
    refine abs_pos.mpr (mul_ne_zero ?_ ?_)
    · intro h; exact ht1 (by linarith)
    · intro h; exact ht2 (by linarith)
  let opB : ℝ := ‖treeAtomOp A i₀ j0 + (t : ℂ) • 1‖ + 1
  have hopB_pos : 0 < opB := by positivity
  have hHj0_lb : ∀ f : TreeL2 r c i₀,
      |(t + lam₁) * (t + lam₂)| / opB * ‖f‖ ≤ ‖H j0 f‖ := by
    intro f
    have heq := congr_arg (fun L : TreeL2 r c i₀ →L[ℂ] _ ↦ L f) (hH_inv j0)
    have hnorm := congr_arg norm heq
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg] at hnorm
    have hle : ‖(treeAtomOp A i₀ j0 + (t : ℂ) • 1) (H j0 f)‖ ≤ opB * ‖H j0 f‖ := by
      calc ‖(treeAtomOp A i₀ j0 + (t : ℂ) • 1) (H j0 f)‖
          ≤ ‖treeAtomOp A i₀ j0 + (t : ℂ) • 1‖ * ‖H j0 f‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ opB * ‖H j0 f‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [opB]; linarith) (norm_nonneg _)
    rw [hnorm] at hle
    rw [div_mul_eq_mul_div, div_le_iff₀ hopB_pos]
    linarith
  have hlift_lb : ∀ f : TreeL2 r c i₀, ‖H j0 f‖ ≤ ‖lift f‖ := by
    intro f
    -- For each `v`, pick at least one incoming dart `d` in group `j0` with `d.head = v`.
    have hex_in : ∀ v : TreeVertex r c i₀, ∃ d : TreeDart A i₀, d.head = v ∧ d.group = j0 := by
      intro v
      have hcard_pos : 0 < (Finset.univ.filter fun i : Fin r ↦ A j0 v.varType i ≠ 0).card := by
        have h := card_atom_neighbors_eq (hA j0) (hpm j0) v.varType
        have : (0 : ℝ) < ((Finset.univ.filter fun i : Fin r ↦ A j0 v.varType i ≠ 0).card : ℝ) := by
          linarith
        exact_mod_cast this
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
      have hadj_vi : A j0 v.varType i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hadj_iv : A j0 (v.moveInAtom j0 i).varType v.varType ≠ 0 := by
        simpa [TreeVertex.varType_moveInAtom, (hA j0).apply_symm i v.varType] using hadj_vi
      refine ⟨⟨v.moveInAtom j0 i, j0, v.varType, hadj_iv⟩, ?_, rfl⟩
      simp [TreeDart.head, TreeVertex.moveInAtom_moveInAtom]
    choose pick hpick_head hpick_grp using hex_in
    have hpick_inj : Function.Injective pick := by
      intro v₁ v₂ heq
      have := congr_arg TreeDart.head heq
      rwa [hpick_head v₁, hpick_head v₂] at this
    refine lp2_norm_le_of_finset_sum_le (H j0 f) (norm_nonneg _) fun s ↦ ?_
    calc ∑ v ∈ s, ‖H j0 f v‖ ^ 2
        = ∑ v ∈ s, ‖lift f (pick v)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ by simp [lift, hpick_head v, hpick_grp v]
      _ = ∑ d ∈ s.image pick, ‖lift f d‖ ^ 2 :=
          (Finset.sum_image (f := fun d : TreeDart A i₀ ↦ ‖lift f d‖ ^ 2)
            (fun _ _ _ _ h ↦ hpick_inj h)).symm
      _ ≤ ‖lift f‖ ^ 2 := lp2_sum_le_norm_sq (lift f) _
  -- Exact identity: `((B_X - t I) (lift f)) d = Q f d.head`.
  have hres_eq : ∀ (f : TreeL2 r c i₀) (d : TreeDart A i₀),
      ((treeNomadicOp hA hpm hc i₀ - (t : ℂ) • 1) (lift f)) d = Q f d.head := by
    intro f d
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, treeNomadicOp_apply]
    have hsum_next : ∑ d' ∈ d.nextFinset, (d'.weight : ℂ) * lift f d' =
        ∑ j' ∈ Finset.univ.erase d.group, (treeAtomOp A i₀ j' * H j') f d.head := by
      have hdisj : (Finset.univ.erase d.group : Set (Fin c)).PairwiseDisjoint fun j' ↦
          Finset.univ.attach.biUnion fun ⟨i'', _⟩ ↦
            if h : A j' d.head.varType i'' ≠ 0 then
              ({⟨d.head, j', i'', h⟩} : Finset (TreeDart A i₀))
            else ∅ := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx₁ hx₂
        obtain ⟨_, _, hx₁⟩ := hx₁; obtain ⟨_, _, hx₂⟩ := hx₂
        split_ifs at hx₁ <;> split_ifs at hx₂ <;> simp_all
      rw [TreeDart.nextFinset, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_biUnion]
      swap
      · intro ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        split_ifs at hx₁ with h1
        · split_ifs at hx₂ with h2
          · simp only [Finset.mem_singleton] at hx₁ hx₂
            rw [hx₁] at hx₂
            exact hne (Subtype.ext (congr_arg TreeDart.headType hx₂))
          · simp at hx₂
        · simp at hx₁
      rw [mul_apply_eq_comp, treeAtomOp_apply]
      rw [← Finset.sum_attach (Finset.univ : Finset (Fin r))]
      refine Finset.sum_congr rfl fun ⟨i'', _⟩ _ ↦ ?_
      dsimp only
      split_ifs with hne
      · simp [lift, TreeDart.weight, TreeDart.head]
      · push Not at hne
        simp [hne]
    rw [hsum_next]
    have hstep_apply : ∀ j' ∈ Finset.univ.erase d.group,
        (treeAtomOp A i₀ j' * H j') f d.head =
          ((-(lam₁ * lam₂) : ℝ) : ℂ) * f d.head - (t : ℂ) * treeAtomOp A i₀ j' f d.head := by
      intro j' _
      rw [hH_step j']
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hstep_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_adj : ∑ j' ∈ Finset.univ.erase d.group, treeAtomOp A i₀ j' f d.head =
        treeAdjOp A i₀ f d.head - treeAtomOp A i₀ d.group f d.head := by
      have htot := treeAdjOp_apply_eq_sum_atomOp A i₀ f d.head
      rw [htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ d.group)]
      ring
    rw [hsum_adj]
    have hlift_d : lift f d =
        treeAtomOp A i₀ d.group f d.head - ((lam₁ + lam₂ + t : ℝ) : ℂ) * f d.head := by
      simp only [lift, H, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlift_d]
    have hc1 : 1 ≤ c := by omega
    have hcast_c : ((c - 1 : ℕ) : ℂ) = (c : ℂ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    simp only [Q, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, alphaGr_eq, hcast_c]
    push_cast
    ring
  -- Norm bound on residual: `‖(B_X - t I) (lift f)‖ ≤ √(c (-λ₁ λ₂)) * ‖Q f‖`.
  have hres_norm : ∀ f : TreeL2 r c i₀,
      ‖(treeNomadicOp hA hpm hc i₀ - (t : ℂ) • 1) (lift f)‖ ≤
        Real.sqrt ((c : ℝ) * (-(lam₁ * lam₂))) * ‖Q f‖ := by
    intro f
    refine lp2_norm_le_of_finset_sum_le _ (by positivity) fun s ↦ ?_
    simp_rw [hres_eq f]
    let Vs : Finset (TreeVertex r c i₀) := s.image TreeDart.head
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun d : TreeDart A i₀ ↦ (d.head, d.group))
      (t := Vs ×ˢ (Finset.univ : Finset (Fin c)))
      (fun d hd ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd, Finset.mem_univ _⟩)]
    rw [Finset.sum_product_right]
    calc ∑ j : Fin c, ∑ v ∈ Vs,
            ∑ d ∈ s.filter (fun d ↦ (d.head, d.group) = (v, j)), ‖Q f d.head‖ ^ 2
        ≤ ∑ j : Fin c, ∑ v ∈ Vs, (-(lam₁ * lam₂)) * ‖Q f v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have hfeq : s.filter (fun d ↦ (d.head, d.group) = (v, j)) =
              s.filter (fun d ↦ d.head = v ∧ d.group = j) := by ext d; simp [Prod.ext_iff]
          rw [hfeq]
          have hcongr : ∀ d ∈ s.filter (fun d ↦ d.head = v ∧ d.group = j),
              ‖Q f d.head‖ ^ 2 = ‖Q f v‖ ^ 2 := fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2.1]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hfiber_card v j s) (sq_nonneg _)
      _ = (c : ℝ) * (-(lam₁ * lam₂)) * ∑ v ∈ Vs, ‖Q f v‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (c : ℝ) * (-(lam₁ * lam₂)) * ‖Q f‖ ^ 2 := by
          gcongr
          exact lp2_sum_le_norm_sq (Q f) Vs
      _ = (Real.sqrt ((c : ℝ) * (-(lam₁ * lam₂))) * ‖Q f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  -- Conclude approximate eigenvalue of `B_X` at `t`.
  rw [isApproxEigenvalue_iff]
  intro ε hε
  let c0 : ℝ := |(t + lam₁) * (t + lam₂)| / opB
  have hc0_pos : 0 < c0 := div_pos hprod_pos hopB_pos
  let K : ℝ := Real.sqrt ((c : ℝ) * (-(lam₁ * lam₂))) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨f, hf1, hfε⟩ := isApproxEigenvalue_iff.mp happrox (ε * c0 / K) (by positivity)
  have hQf_le : ‖Q f‖ ≤ ε * c0 / K := by simpa [Q] using hfε
  have hlift_pos : 0 < ‖lift f‖ := by
    have h1 := hHj0_lb f
    have h2 := hlift_lb f
    rw [hf1, mul_one] at h1
    linarith
  let g : TreeDartL2 A i₀ := ((‖lift f‖ : ℂ)⁻¹) • lift f
  refine ⟨g, ?_, ?_⟩
  · simp [g, norm_smul, inv_mul_cancel₀ hlift_pos.ne']
  · have hscale : treeNomadicOp hA hpm hc i₀ g - (t : ℂ) • g =
        ((‖lift f‖ : ℂ)⁻¹) • ((treeNomadicOp hA hpm hc i₀ - (t : ℂ) • 1) (lift f)) := by
      simp only [g, map_smul, sub_apply, smul_apply, one_apply_eq_self, smul_sub]
      rw [smul_comm ((t : ℂ))]
    rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlift_pos.le]
    have hc0_le : c0 ≤ ‖lift f‖ := by
      have h1 := hHj0_lb f; rw [hf1, mul_one] at h1
      exact h1.trans (hlift_lb f)
    calc ‖lift f‖⁻¹ * ‖(treeNomadicOp hA hpm hc i₀ - (t : ℂ) • 1) (lift f)‖
        ≤ c0⁻¹ * (Real.sqrt ((c : ℝ) * (-(lam₁ * lam₂))) * ‖Q f‖) := by
          gcongr
          exact hres_norm f
      _ ≤ c0⁻¹ * (K * (ε * c0 / K)) := by
          gcongr
          dsimp [K]; linarith
      _ = ε := by field_simp [hc0_pos.ne', hK_pos.ne']

/-! ### Enclosing `Spec(A_X)` under the sharp multiplicity threshold (Theorem 47(1)) -/

/-- **Theorem 47(1) (upper bound)**: Under the sharp threshold `-λ₂ ≤ (c - 1) λ₁` (equivalently
`c m₂ ≥ r`), every spectral value `μ ∈ Spec_ℝ(A_X)` satisfies `μ ≤ λ₁ + λ₂ + r_X`. -/
theorem spectrum_treeAdjOp_le {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hlam : lam₂ < lam₁) (hc : 2 ≤ c) (i₀ : Fin r)
    (hmult : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (treeAdjOp A i₀)) :
    μ ≤ lam₁ + lam₂ + rX lam₁ lam₂ c := by
  by_contra hgt
  push Not at hgt
  have hneg_pos : 0 < -(lam₁ * lam₂) := (hA ⟨0, by omega⟩).neg_mul_pos
  have hlam₁_pos : 0 < lam₁ := by nlinarith
  have hlam₂_neg : lam₂ < 0 := by nlinarith
  have hα_pos : 0 < alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_pos hc1 hneg_pos
  have hsα_pos : 0 < Real.sqrt (alphaGr lam₁ lam₂ c) := Real.sqrt_pos.mpr hα_pos
  have hdisc_pos : 0 < (μ - (lam₁ + lam₂)) ^ 2 - 4 * alphaGr lam₁ lam₂ c := by
    rw [rX_eq] at hgt
    have hdiff : 2 * Real.sqrt (alphaGr lam₁ lam₂ c) < μ - (lam₁ + lam₂) := by linarith
    have hsq := Real.sq_sqrt hα_pos.le
    nlinarith
  let t : ℝ := ((μ - (lam₁ + lam₂)) + Real.sqrt ((μ - (lam₁ + lam₂)) ^ 2 -
      4 * alphaGr lam₁ lam₂ c)) / 2
  have ht_gt : Real.sqrt (alphaGr lam₁ lam₂ c) < t := by
    rw [rX_eq] at hgt
    have hsqrt_pos : 0 < Real.sqrt ((μ - (lam₁ + lam₂)) ^ 2 - 4 * alphaGr lam₁ lam₂ c) :=
      Real.sqrt_pos.mpr hdisc_pos
    dsimp [t]; linarith
  have ht_quad : t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t = μ * t := by
    have hsq := Real.sq_sqrt hdisc_pos.le
    dsimp [t]
    nlinarith
  have ht1 : t ≠ -lam₁ := by linarith
  have ht2 : t ≠ -lam₂ := by
    have hsq_le : (-lam₂) ^ 2 ≤ alphaGr lam₁ lam₂ c := by
      rw [alphaGr_eq]
      nlinarith
    have hle_sα : -lam₂ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
      calc -lam₂ = Real.sqrt ((-lam₂) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := Real.sqrt_le_sqrt hsq_le
    linarith
  have hT_sa : IsSelfAdjoint (treeAdjOp A i₀) :=
    isSelfAdjoint_treeAdjOp (fun j ↦ (hA j).isSymm) i₀
  have happrox_A : IsApproxEigenvalue (treeAdjOp A i₀) (μ : ℂ) :=
    isApproxEigenvalue_of_mem_spectrum hT_sa (hT_sa.coe_mem_spectrum_complex.mpr hμ)
  have happrox_Q : IsApproxEigenvalue
      ((((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) • (1 : TreeL2 r c i₀ →L[ℂ] _)) -
        (t : ℂ) • treeAdjOp A i₀) 0 := by
    rw [isApproxEigenvalue_iff]
    intro ε hε
    have ht_pos : 0 < t := lt_trans hsα_pos ht_gt
    obtain ⟨x, hx1, hxε⟩ := isApproxEigenvalue_iff.mp happrox_A (ε / t) (div_pos hε ht_pos)
    refine ⟨x, hx1, ?_⟩
    have heq : ((((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) •
          (1 : TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀) - (t : ℂ) • treeAdjOp A i₀) x - (0 : ℂ) • x) =
        (-(t : ℂ)) • (treeAdjOp A i₀ x - (μ : ℂ) • x) := by
      rw [ht_quad]
      simp only [sub_apply, smul_apply, one_apply_eq_self, zero_smul, sub_zero, smul_sub,
        neg_smul, sub_neg_eq_add, Complex.ofReal_mul, mul_smul]
      rw [smul_comm (μ : ℂ) (t : ℂ)]
      abel
    rw [heq, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖treeAdjOp A i₀ x - (μ : ℂ) • x‖ ≤ t * (ε / t) :=
          mul_le_mul_of_nonneg_left hxε ht_pos.le
      _ = ε := mul_div_cancel₀ ε ht_pos.ne'
  have happrox_B := isApproxEigenvalue_treeNomadicOp_of_deformed hA hpm hc i₀ ht1 ht2 happrox_Q
  have hmem_B : (t : ℂ) ∈ spectrum ℂ (treeNomadicOp hA hpm hc i₀) :=
    mem_spectrum_of_isApproxEigenvalue happrox_B
  have hle_sr : (‖(t : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (treeNomadicOp hA hpm hc i₀) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (treeNomadicOp hA hpm hc i₀)) ↦ (‖k‖₊ : ℝ≥0∞))
      (t : ℂ) hmem_B
  have hsr_le := spectralRadius_treeNomadicOp_le hA hpm hc i₀
  have hle_enn : (‖(t : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (alphaGr lam₁ lam₂ c)) :=
    hle_sr.trans hsr_le
  have ht_pos : 0 < t := lt_trans hsα_pos ht_gt
  have hle_real : t ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
    have h1 : ENNReal.ofReal t ≤ ENNReal.ofReal (Real.sqrt (alphaGr lam₁ lam₂ c)) := by
      convert hle_enn using 1
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [Real.norm_of_nonneg ht_pos.le]
    exact (ENNReal.ofReal_le_ofReal_iff hsα_pos.le).mp h1
  linarith

/-- **Theorem 47(1) (lower bound)**: Under the sharp threshold `λ₁ ≤ (c - 1)(-λ₂)` (equivalently
`c m₁ ≥ r`), every spectral value `μ ∈ Spec_ℝ(A_X)` satisfies `λ₁ + λ₂ - r_X ≤ μ`. -/
theorem le_spectrum_treeAdjOp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hlam : lam₂ < lam₁) (hc : 2 ≤ c) (i₀ : Fin r)
    (hmult : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (treeAdjOp A i₀)) :
    lam₁ + lam₂ - rX lam₁ lam₂ c ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hneg_pos : 0 < -(lam₁ * lam₂) := (hA ⟨0, by omega⟩).neg_mul_pos
  have hlam₁_pos : 0 < lam₁ := by nlinarith
  have hlam₂_neg : lam₂ < 0 := by nlinarith
  have hα_pos : 0 < alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_pos hc1 hneg_pos
  have hsα_pos : 0 < Real.sqrt (alphaGr lam₁ lam₂ c) := Real.sqrt_pos.mpr hα_pos
  have hdisc_pos : 0 < (μ - (lam₁ + lam₂)) ^ 2 - 4 * alphaGr lam₁ lam₂ c := by
    rw [rX_eq] at hlt
    have hdiff : 2 * Real.sqrt (alphaGr lam₁ lam₂ c) < (lam₁ + lam₂) - μ := by linarith
    have hsq := Real.sq_sqrt hα_pos.le
    nlinarith
  let t : ℝ := ((μ - (lam₁ + lam₂)) - Real.sqrt ((μ - (lam₁ + lam₂)) ^ 2 -
      4 * alphaGr lam₁ lam₂ c)) / 2
  have ht_lt : t < -Real.sqrt (alphaGr lam₁ lam₂ c) := by
    rw [rX_eq] at hlt
    have hsqrt_pos : 0 < Real.sqrt ((μ - (lam₁ + lam₂)) ^ 2 - 4 * alphaGr lam₁ lam₂ c) :=
      Real.sqrt_pos.mpr hdisc_pos
    dsimp [t]; linarith
  have ht_quad : t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t = μ * t := by
    have hsq := Real.sq_sqrt hdisc_pos.le
    dsimp [t]
    nlinarith
  have ht2 : t ≠ -lam₂ := by linarith
  have ht1 : t ≠ -lam₁ := by
    have hsq_le : lam₁ ^ 2 ≤ alphaGr lam₁ lam₂ c := by
      rw [alphaGr_eq]
      nlinarith
    have hle_sα : lam₁ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
      calc lam₁ = Real.sqrt (lam₁ ^ 2) := (Real.sqrt_sq hlam₁_pos.le).symm
        _ ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := Real.sqrt_le_sqrt hsq_le
    linarith
  have hT_sa : IsSelfAdjoint (treeAdjOp A i₀) :=
    isSelfAdjoint_treeAdjOp (fun j ↦ (hA j).isSymm) i₀
  have happrox_A : IsApproxEigenvalue (treeAdjOp A i₀) (μ : ℂ) :=
    isApproxEigenvalue_of_mem_spectrum hT_sa (hT_sa.coe_mem_spectrum_complex.mpr hμ)
  have happrox_Q : IsApproxEigenvalue
      ((((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) • (1 : TreeL2 r c i₀ →L[ℂ] _)) -
        (t : ℂ) • treeAdjOp A i₀) 0 := by
    rw [isApproxEigenvalue_iff]
    intro ε hε
    have hnt_pos : 0 < -t := by linarith
    obtain ⟨x, hx1, hxε⟩ := isApproxEigenvalue_iff.mp happrox_A (ε / (-t)) (div_pos hε hnt_pos)
    refine ⟨x, hx1, ?_⟩
    have heq : ((((t ^ 2 + alphaGr lam₁ lam₂ c + (lam₁ + lam₂) * t : ℝ) : ℂ) •
          (1 : TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀) - (t : ℂ) • treeAdjOp A i₀) x - (0 : ℂ) • x) =
        (-(t : ℂ)) • (treeAdjOp A i₀ x - (μ : ℂ) • x) := by
      rw [ht_quad]
      simp only [sub_apply, smul_apply, one_apply_eq_self, zero_smul, sub_zero, smul_sub,
        neg_smul, sub_neg_eq_add, Complex.ofReal_mul, mul_smul]
      rw [smul_comm (μ : ℂ) (t : ℂ)]
      abel
    rw [heq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    calc (-t) * ‖treeAdjOp A i₀ x - (μ : ℂ) • x‖ ≤ (-t) * (ε / (-t)) :=
          mul_le_mul_of_nonneg_left hxε hnt_pos.le
      _ = ε := mul_div_cancel₀ ε hnt_pos.ne'
  have happrox_B := isApproxEigenvalue_treeNomadicOp_of_deformed hA hpm hc i₀ ht1 ht2 happrox_Q
  have hmem_B : (t : ℂ) ∈ spectrum ℂ (treeNomadicOp hA hpm hc i₀) :=
    mem_spectrum_of_isApproxEigenvalue happrox_B
  have hle_sr : (‖(t : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (treeNomadicOp hA hpm hc i₀) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (treeNomadicOp hA hpm hc i₀)) ↦ (‖k‖₊ : ℝ≥0∞))
      (t : ℂ) hmem_B
  have hsr_le := spectralRadius_treeNomadicOp_le hA hpm hc i₀
  have hle_enn : (‖(t : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (alphaGr lam₁ lam₂ c)) :=
    hle_sr.trans hsr_le
  have hle_real : -t ≤ Real.sqrt (alphaGr lam₁ lam₂ c) := by
    have h1 : ENNReal.ofReal (-t) ≤ ENNReal.ofReal (Real.sqrt (alphaGr lam₁ lam₂ c)) := by
      convert hle_enn using 1
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    exact (ENNReal.ofReal_le_ofReal_iff hsα_pos.le).mp h1
  linarith

/-- **Theorem 47(1)**: Under the sharp threshold `-λ₂ ≤ (c - 1) λ₁` and `λ₁ ≤ (c - 1)(-λ₂)`,
`Spec_ℝ(A_X) ⊆ [λ₁ + λ₂ - r_X, λ₁ + λ₂ + r_X]`. -/
theorem spectrum_treeAdjOp_subset {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hlam : lam₂ < lam₁) (hc : 2 ≤ c) (i₀ : Fin r)
    (hmult₁ : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    (hmult₂ : -lam₂ ≤ ((c : ℝ) - 1) * lam₁) :
    spectrum ℝ (treeAdjOp A i₀) ⊆
      Set.Icc (lam₁ + lam₂ - rX lam₁ lam₂ c) (lam₁ + lam₂ + rX lam₁ lam₂ c) := fun _ hμ ↦
  ⟨le_spectrum_treeAdjOp hA hpm hlam hc i₀ hmult₁ hμ,
   spectrum_treeAdjOp_le hA hpm hlam hc i₀ hmult₂ hμ⟩


end Papers.lipics_stacs_2020_50
