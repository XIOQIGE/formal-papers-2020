module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2005_09152.TreePotentials

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LARS Path Quantities and Single-Tree Post-Connection Formulas

This module formalizes the Least Angle Regression (LARS) piecewise-linear path quantities,
joining and crossing time expressions, general active-set equicorrelation, and post-connection
single-tree crossing and joining formulas in Dong, Taghvaei, and Georgiou (*Lasso formulation of
the shortest path problem*, `arXiv:2005.09152v1`, Section 4.2 and Section 5(c)), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.larsA`, `larsB`, `larsBetaActive`, `larsBeta`, `larsJoinCandidate`,
  `larsJoinTime`, `larsCrossTime`, `larsNextJoin`, `larsNextCross`, `larsNextBreak`: LARS path
  intercept/slope, joining and crossing candidates, and next breakpoint `λ_{k+1}` (Eqs. (10)–(14)).
* `Papers.arxiv_2005_09152.active_kkt_eq_of_injective`: active-set equicorrelation identity when
  `D_A` has full column rank.
* `Papers.arxiv_2005_09152.singleTreeSignedPot`, `singleTree_Qa_eq_y`,
  `singleTree_larsJoinTime_eq_zero`, `singleTree_larsA_eq`, `singleTree_larsB_eq`,
  `singleTree_larsA_div_larsB`: exact post-connection single-tree formulas (Eq. (17)).
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### General LARS path quantities (Section 4.2) -/

section GeneralLars

variable {V : Type*} {G : SimpleGraph V} [Fintype V]
variable (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (A : Finset G.edgeSet)

/-- LARS intercept vector `a = (Q_Aᵀ Q_A)⁺ Q_Aᵀ y^{(s,t)}` on an active edge set `A`. -/
noncomputable def larsA : A → ℝ :=
  ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv *ᵥ
    ((activeScaledIncidence o w A)ᵀ *ᵥ demandVec s t)

/-- Definitional formula for `larsA`. -/
lemma larsA_def : larsA o w s t A =
    ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv *ᵥ
      ((activeScaledIncidence o w A)ᵀ *ᵥ demandVec s t) := by unfold larsA; rfl

/-- LARS slope vector `b = (Q_Aᵀ Q_A)⁺ sgn` on an active edge set `A`. -/
noncomputable def larsB (sgn : A → ℝ) : A → ℝ :=
  ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv *ᵥ sgn

/-- Definitional formula for `larsB`. -/
lemma larsB_def (sgn : A → ℝ) : larsB o w A sgn =
    ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv *ᵥ sgn := by
  unfold larsB; rfl

/-- Active-set LARS coefficient vector `β_A(λ) = a - λ b`. -/
noncomputable def larsBetaActive (sgn : A → ℝ) (lam : ℝ) : A → ℝ :=
  larsA o w s t A - lam • larsB o w A sgn

/-- Definitional formula for `larsBetaActive`. -/
lemma larsBetaActive_def (sgn : A → ℝ) (lam : ℝ) :
    larsBetaActive o w s t A sgn lam = larsA o w s t A - lam • larsB o w A sgn := by
  unfold larsBetaActive; rfl

/-- Entrywise evaluation of `larsBetaActive`. -/
@[simp]
lemma larsBetaActive_apply (sgn : A → ℝ) (lam : ℝ) (e : A) :
    larsBetaActive o w s t A sgn lam e = larsA o w s t A e - lam * larsB o w A sgn e := by
  unfold larsBetaActive; rfl

/-- Full edge-indexed LARS vector `β(λ)` extending `larsBetaActive` by `0` outside `A`. -/
noncomputable def larsBeta (sgn : A → ℝ) (lam : ℝ) : G.edgeSet → ℝ := by
  classical exact fun e ↦ if he : e ∈ A then larsBetaActive o w s t A sgn lam ⟨e, he⟩ else 0

/-- Definitional formula for `larsBeta`. -/
lemma larsBeta_def [DecidableEq G.edgeSet] (sgn : A → ℝ) (lam : ℝ) :
    larsBeta o w s t A sgn lam =
      fun e ↦ if he : e ∈ A then larsBetaActive o w s t A sgn lam ⟨e, he⟩ else 0 := by
  ext e; unfold larsBeta; split_ifs <;> rfl

/-- Evaluation of `larsBeta` on an active edge `e ∈ A`. -/
lemma larsBeta_apply_mem (sgn : A → ℝ) (lam : ℝ) {e : G.edgeSet} (he : e ∈ A) :
    larsBeta o w s t A sgn lam e = larsBetaActive o w s t A sgn lam ⟨e, he⟩ := by
  classical rw [larsBeta_def]; simp only [he, ↓reduceDIte]

/-- Evaluation of `larsBeta` on an inactive edge `e ∉ A` vanishes. -/
lemma larsBeta_apply_not_mem (sgn : A → ℝ) (lam : ℝ) {e : G.edgeSet} (he : e ∉ A) :
    larsBeta o w s t A sgn lam e = 0 := by
  classical rw [larsBeta_def]; simp only [he, ↓reduceDIte]

/-- Multiplying `Q` by `larsBeta` agrees with multiplying `Q_A` by `larsBetaActive`. -/
theorem scaledIncidence_mulVec_larsBeta [Fintype G.edgeSet] (sgn : A → ℝ) (lam : ℝ) :
    scaledIncidence o w *ᵥ larsBeta o w s t A sgn lam =
      activeScaledIncidence o w A *ᵥ larsBetaActive o w s t A sgn lam := by
  classical ext v
  simp only [Matrix.mulVec, dotProduct, activeScaledIncidence_apply]
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (fun e _ he ↦ by rw [larsBeta_apply_not_mem o w s t A sgn lam he, mul_zero])]
  exact (Finset.sum_coe_sort A
    (fun e ↦ scaledIncidence o w v e * larsBeta o w s t A sgn lam e)).symm.trans
    (Finset.sum_congr rfl fun e _ ↦ by rw [larsBeta_apply_mem o w s t A sgn lam e.2])

/-- Candidate joining value `Q_eᵀ (Q_A a - y) / (Q_eᵀ Q_A b - σ)` for edge `e` and sign `σ`. -/
noncomputable def larsJoinCandidate (sgn : A → ℝ) (e : G.edgeSet) (σ : ℝ) : ℝ :=
  let Qa := activeScaledIncidence o w A *ᵥ larsA o w s t A
  let Qb := activeScaledIncidence o w A *ᵥ larsB o w A sgn
  (((scaledIncidence o w)ᵀ *ᵥ (Qa - demandVec s t)) e) / (((scaledIncidence o w)ᵀ *ᵥ Qb) e - σ)

/-- Definitional formula for `larsJoinCandidate`. -/
lemma larsJoinCandidate_def (sgn : A → ℝ) (e : G.edgeSet) (σ : ℝ) :
    larsJoinCandidate o w s t A sgn e σ =
      let Qa := activeScaledIncidence o w A *ᵥ larsA o w s t A
      let Qb := activeScaledIncidence o w A *ᵥ larsB o w A sgn
      (((scaledIncidence o w)ᵀ *ᵥ (Qa - demandVec s t)) e) /
        (((scaledIncidence o w)ᵀ *ᵥ Qb) e - σ) := by unfold larsJoinCandidate; rfl

/-- Joining time `t_e^{join}` for `e` below `lamPrev`, maximized over `σ ∈ {1, -1}`. -/
noncomputable def larsJoinTime (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : G.edgeSet) : ℝ :=
  let c₁ := larsJoinCandidate o w s t A sgn e 1
  let c₂ := larsJoinCandidate o w s t A sgn e (-1)
  max (if 0 < c₁ ∧ (c₁ : WithTop ℝ) < lamPrev then c₁ else 0)
    (if 0 < c₂ ∧ (c₂ : WithTop ℝ) < lamPrev then c₂ else 0)

/-- Definitional formula for `larsJoinTime`. -/
lemma larsJoinTime_def (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : G.edgeSet) :
    larsJoinTime o w s t A sgn lamPrev e =
      let c₁ := larsJoinCandidate o w s t A sgn e 1
      let c₂ := larsJoinCandidate o w s t A sgn e (-1)
      max (if 0 < c₁ ∧ (c₁ : WithTop ℝ) < lamPrev then c₁ else 0)
        (if 0 < c₂ ∧ (c₂ : WithTop ℝ) < lamPrev then c₂ else 0) := by unfold larsJoinTime; rfl

/-- Every edge joining time is nonnegative. -/
theorem larsJoinTime_nonneg (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : G.edgeSet) :
    0 ≤ larsJoinTime o w s t A sgn lamPrev e := by
  rw [larsJoinTime_def]; dsimp only
  apply le_max_of_le_left; split_ifs with h <;> [exact le_of_lt h.1; exact le_rfl]

/-- Crossing time `t_e^{cross}` for an active edge `e ∈ A` below `lamPrev`. -/
noncomputable def larsCrossTime (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : A) : ℝ :=
  let ratio := larsA o w s t A e / larsB o w A sgn e
  if 0 < ratio ∧ (ratio : WithTop ℝ) < lamPrev then ratio else 0

/-- Definitional formula for `larsCrossTime`. -/
lemma larsCrossTime_def (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : A) :
    larsCrossTime o w s t A sgn lamPrev e =
      let ratio := larsA o w s t A e / larsB o w A sgn e
      if 0 < ratio ∧ (ratio : WithTop ℝ) < lamPrev then ratio else 0 := by
  unfold larsCrossTime; rfl

/-- Every active-edge crossing time is nonnegative. -/
theorem larsCrossTime_nonneg (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : A) :
    0 ≤ larsCrossTime o w s t A sgn lamPrev e := by
  rw [larsCrossTime_def]; dsimp only; split_ifs with h <;> [exact le_of_lt h.1; exact le_rfl]

/-- Maximum joining time over all inactive edges `e ∉ A` (or `0` if none is positive). -/
noncomputable def larsNextJoin [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) : ℝ := by
  classical exact ((Finset.univ : Finset G.edgeSet).fold max (0 : ℝ)
    fun e ↦ if e ∉ A then larsJoinTime o w s t A sgn lamPrev e else 0)

/-- Definitional formula for `larsNextJoin`. -/
lemma larsNextJoin_def [Fintype G.edgeSet] [DecidableEq G.edgeSet] (sgn : A → ℝ)
    (lamPrev : WithTop ℝ) :
    larsNextJoin o w s t A sgn lamPrev = (Finset.univ : Finset G.edgeSet).fold max (0 : ℝ)
      (fun e ↦ if e ∉ A then larsJoinTime o w s t A sgn lamPrev e else 0) := by
  unfold larsNextJoin; congr 1; ext e; split_ifs <;> rfl

/-- Upper-bound characterization of `larsNextJoin`. -/
theorem larsNextJoin_le_iff [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) {c : ℝ} :
    larsNextJoin o w s t A sgn lamPrev ≤ c ↔
      0 ≤ c ∧ ∀ e : G.edgeSet, e ∉ A → larsJoinTime o w s t A sgn lamPrev e ≤ c := by
  classical rw [larsNextJoin_def, Finset.fold_max_le]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun e he ↦ by simpa [he] using h e (Finset.mem_univ e)⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun e _ ↦ by by_cases he : e ∉ A <;> simp [he, hc, h]⟩⟩

/-- The aggregate joining time `larsNextJoin` is nonnegative. -/
theorem larsNextJoin_nonneg [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) :
    0 ≤ larsNextJoin o w s t A sgn lamPrev :=
  ((larsNextJoin_le_iff o w s t A sgn lamPrev).mp le_rfl).1

/-- Every inactive edge's joining time is bounded above by `larsNextJoin`. -/
theorem le_larsNextJoin [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ)
    {e : G.edgeSet} (he : e ∉ A) :
    larsJoinTime o w s t A sgn lamPrev e ≤ larsNextJoin o w s t A sgn lamPrev :=
  ((larsNextJoin_le_iff o w s t A sgn lamPrev).mp le_rfl).2 e he

/-- Maximum crossing time over all active edges `e ∈ A` (or `0` if `A` is empty). -/
noncomputable def larsNextCross (sgn : A → ℝ) (lamPrev : WithTop ℝ) : ℝ :=
  A.attach.fold max (0 : ℝ) (fun e ↦ larsCrossTime o w s t A sgn lamPrev e)

/-- Definitional formula for `larsNextCross`. -/
lemma larsNextCross_def (sgn : A → ℝ) (lamPrev : WithTop ℝ) :
    larsNextCross o w s t A sgn lamPrev =
      A.attach.fold max (0 : ℝ) (fun e ↦ larsCrossTime o w s t A sgn lamPrev e) := by
  unfold larsNextCross; rfl

/-- Upper-bound characterization of `larsNextCross`. -/
theorem larsNextCross_le_iff (sgn : A → ℝ) (lamPrev : WithTop ℝ) {c : ℝ} :
    larsNextCross o w s t A sgn lamPrev ≤ c ↔
      0 ≤ c ∧ ∀ e : A, larsCrossTime o w s t A sgn lamPrev e ≤ c := by
  rw [larsNextCross_def, Finset.fold_max_le]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun e ↦ h e (Finset.mem_attach A e)⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun e _ ↦ h e⟩⟩

/-- The aggregate crossing time `larsNextCross` is nonnegative. -/
theorem larsNextCross_nonneg (sgn : A → ℝ) (lamPrev : WithTop ℝ) :
    0 ≤ larsNextCross o w s t A sgn lamPrev :=
  ((larsNextCross_le_iff o w s t A sgn lamPrev).mp le_rfl).1

/-- Every active edge's crossing time is bounded above by `larsNextCross`. -/
theorem le_larsNextCross (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : A) :
    larsCrossTime o w s t A sgn lamPrev e ≤ larsNextCross o w s t A sgn lamPrev :=
  ((larsNextCross_le_iff o w s t A sgn lamPrev).mp le_rfl).2 e

/-- Next LARS breakpoint `λ_{k+1} = max(max_{j ∈ Aᶜ} t_j^{join}, max_{j ∈ A} t_j^{cross})`. -/
noncomputable def larsNextBreak [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) : ℝ :=
  max (larsNextJoin o w s t A sgn lamPrev) (larsNextCross o w s t A sgn lamPrev)

/-- Definitional formula for `larsNextBreak`. -/
lemma larsNextBreak_def [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) :
    larsNextBreak o w s t A sgn lamPrev =
      max (larsNextJoin o w s t A sgn lamPrev) (larsNextCross o w s t A sgn lamPrev) := by
  unfold larsNextBreak; rfl

/-- The next LARS breakpoint is nonnegative. -/
theorem larsNextBreak_nonneg [Fintype G.edgeSet] (sgn : A → ℝ) (lamPrev : WithTop ℝ) :
    0 ≤ larsNextBreak o w s t A sgn lamPrev :=
  le_max_of_le_left (larsNextJoin_nonneg o w s t A sgn lamPrev)

/-- Normal-equation simplification `a = Q_A⁺ y^{(s,t)}`. -/
theorem larsA_eq_pinv :
    larsA o w s t A = (activeScaledIncidence o w A).pinv *ᵥ demandVec s t := by
  rw [larsA_def, Matrix.mulVec_mulVec, gram_activeScaledIncidence_pinv_mul_transpose]

/-- When `A = ∅`, the joining candidate for edge `e` and sign `σ` is `((Qᵀ y^{(s,t)})_e) / σ`. -/
theorem larsJoinCandidate_empty (sgn : (∅ : Finset G.edgeSet) → ℝ) (e : G.edgeSet) (σ : ℝ) :
    larsJoinCandidate o w s t ∅ sgn e σ =
      (((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e) / σ := by
  rw [larsJoinCandidate_def]; dsimp only
  have hzero : ∀ x : (∅ : Finset G.edgeSet) → ℝ, activeScaledIncidence o w ∅ *ᵥ x = 0 := fun x ↦ by
    ext v; simp [Matrix.mulVec, dotProduct]
  rw [hzero, hzero, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_zero, Pi.neg_apply, Pi.zero_apply,
    zero_sub, neg_div_neg_eq]

/-- When `A = ∅`, `larsJoinTime` equals `|(Qᵀ y^{(s,t)})_e|` if `< lamPrev`, else `0`. -/
theorem larsJoinTime_empty (sgn : (∅ : Finset G.edgeSet) → ℝ) (lamPrev : WithTop ℝ)
    (e : G.edgeSet) :
    larsJoinTime o w s t ∅ sgn lamPrev e =
      if WithTop.some |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e| < lamPrev then
        |((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e|
      else 0 := by
  rw [larsJoinTime_def]; dsimp only
  rw [larsJoinCandidate_empty, larsJoinCandidate_empty, div_one, div_neg, div_one]
  set u := ((scaledIncidence o w)ᵀ *ᵥ demandVec s t) e
  rcases lt_trichotomy 0 u with hu | hu | hu
  · have hneg : ¬ (0 < -u ∧ ((-u : ℝ) : WithTop ℝ) < lamPrev) := fun h ↦ by linarith [h.1]
    rw [abs_of_pos hu, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    by_cases hlt : (u : WithTop ℝ) < lamPrev
    · simp only [hu, hlt, and_self, ↓reduceIte, max_eq_left hu.le]
    · simp only [hlt, and_false, ↓reduceIte, max_self]
  · rw [← hu]; simp
  · have hneg : 0 < -u := neg_pos.mpr hu
    have hpos : ¬ (0 < u ∧ (u : WithTop ℝ) < lamPrev) := fun h ↦ by linarith [h.1]
    rw [abs_of_neg hu, ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    by_cases hlt : ((-u : ℝ) : WithTop ℝ) < lamPrev
    · simp only [hneg, hlt, and_self, ↓reduceIte, max_eq_right hneg.le]
    · simp only [hlt, and_false, ↓reduceIte, max_self]

/-- When the active set is empty, the aggregate crossing time vanishes. -/
@[simp]
theorem larsNextCross_empty (sgn : (∅ : Finset G.edgeSet) → ℝ) (lamPrev : WithTop ℝ) :
    larsNextCross o w s t ∅ sgn lamPrev = 0 := by rw [larsNextCross_def]; simp

end GeneralLars

section FullRankLars

variable {V : Type*} {G : SimpleGraph V} [Fintype V]
variable (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)

include hw in
/-- Full-column-rank entrywise formula `a_e = w_e (D_A⁺ y^{(s,t)})_e`. -/
theorem larsA_apply_eq (s t : V) (A : Finset G.edgeSet)
    (hD : Function.Injective (activeIncidence o A).mulVec) (e : A) :
    larsA o w s t A e =
      edgeWeight o w e.1 * ((activeIncidence o A).pinv *ᵥ demandVec s t) e := by
  classical rw [larsA_eq_pinv, activeScaledIncidence_pinv_eq o hw A hD, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]

include hw in
/-- Full-column-rank entrywise formula `b_e = w_e (D_A⁺ (D_A⁺)ᵀ W_A sgn)_e`. -/
theorem larsB_apply_eq (A : Finset G.edgeSet)
    (hD : Function.Injective (activeIncidence o A).mulVec) (sgn : A → ℝ) (e : A) :
    larsB o w A sgn e =
      edgeWeight o w e.1 *
        (((activeIncidence o A).pinv * (activeIncidence o A).pinvᵀ) *ᵥ
          (fun e' ↦ edgeWeight o w e'.1 * sgn e')) e := by
  classical
  rw [larsB_def, gram_activeScaledIncidence_pinv_eq, activeScaledIncidence_pinv_eq o hw A hD,
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hassoc :
      (Matrix.diagonal (fun e' : A ↦ edgeWeight o w e'.1) * (activeIncidence o A).pinv) *
          ((activeIncidence o A).pinvᵀ * Matrix.diagonal (fun e' : A ↦ edgeWeight o w e'.1)) =
        Matrix.diagonal (fun e' : A ↦ edgeWeight o w e'.1) *
          ((activeIncidence o A).pinv * (activeIncidence o A).pinvᵀ) *
          Matrix.diagonal (fun e' : A ↦ edgeWeight o w e'.1) := by simp only [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 2; ext e'; rw [Matrix.mulVec_diagonal]

include hw in
/-- Fitted intercept identity `Q_A a = (D_A D_A⁺) y^{(s,t)}` for positive edge weights. -/
theorem activeScaledIncidence_mulVec_larsA (s t : V) (A : Finset G.edgeSet) :
    activeScaledIncidence o w A *ᵥ larsA o w s t A =
      (activeIncidence o A * (activeIncidence o A).pinv) *ᵥ demandVec s t := by
  rw [larsA_eq_pinv, Matrix.mulVec_mulVec, activeScaledIncidence_mul_pinv_eq o hw A]

include hw in
/-- Fitted slope identity `Q_A b = (D_A⁺)ᵀ (W_A sgn)` under full column rank and positive edge
weights. -/
theorem activeScaledIncidence_mulVec_larsB (A : Finset G.edgeSet)
    (hD : Function.Injective (activeIncidence o A).mulVec) (sgn : A → ℝ) :
    activeScaledIncidence o w A *ᵥ larsB o w A sgn =
      (activeIncidence o A).pinvᵀ *ᵥ (fun e' ↦ edgeWeight o w e'.1 * sgn e') := by
  classical
  rw [larsB_def, Matrix.mulVec_mulVec, activeScaledIncidence_mul_gram_pinv_eq o hw A hD,
    ← Matrix.mulVec_mulVec]
  congr 1; ext e'; rw [Matrix.mulVec_diagonal]

include hw in
/-- Rewrites `b_e` via `w_e · (D_A⁺ (Q_A b))_e` under full column rank. -/
lemma larsB_apply_eq_pinv_mulVec_Qb (A : Finset G.edgeSet)
    (hD : Function.Injective (activeIncidence o A).mulVec) (sgn : A → ℝ) (e : A) :
    larsB o w A sgn e = edgeWeight o w e.1 *
      ((activeIncidence o A).pinv *ᵥ (activeScaledIncidence o w A *ᵥ larsB o w A sgn)) e := by
  rw [larsB_apply_eq o hw A hD sgn e, activeScaledIncidence_mulVec_larsB o hw A hD sgn,
    Matrix.mulVec_mulVec]

private lemma activeIncidence_pinv_mul_self (A : Finset G.edgeSet) [DecidableEq A]
    (hD : Function.Injective (activeIncidence o A).mulVec) :
    (activeIncidence o A).pinv * activeIncidence o A = 1 := by
  have hu := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hD
  rw [Matrix.pinv_eq_of_mulVec_injective hD, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

include hw in
/-- Active-set equicorrelation identity: when `D_A` has full column rank and edge weights are
positive, `(Qᵀ (y - Q β(λ)))_e = λ sgn_e` for every `e ∈ A` and `λ ∈ ℝ`. -/
theorem active_kkt_eq_of_injective [Fintype G.edgeSet] (s t : V) (A : Finset G.edgeSet)
    (hD : Function.Injective (activeIncidence o A).mulVec) (sgn : A → ℝ) (lam : ℝ) (e : A) :
    ((scaledIncidence o w)ᵀ *ᵥ
        (demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t A sgn lam)) e.1 =
      lam * sgn e := by
  classical
  have hsub : ∀ z : V → ℝ,
      ((scaledIncidence o w)ᵀ *ᵥ z) e.1 = ((activeScaledIncidence o w A)ᵀ *ᵥ z) e := fun z ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, activeScaledIncidence_apply]
  have hres :
      demandVec s t - activeScaledIncidence o w A *ᵥ larsBetaActive o w s t A sgn lam =
        (demandVec s t - activeScaledIncidence o w A *ᵥ larsA o w s t A) +
          lam • (activeScaledIncidence o w A *ᵥ larsB o w A sgn) := by
    rw [larsBetaActive_def, Matrix.mulVec_sub, Matrix.mulVec_smul]; abel
  have hQa :
      (activeScaledIncidence o w A)ᵀ *ᵥ (activeScaledIncidence o w A *ᵥ larsA o w s t A) =
        (activeScaledIncidence o w A)ᵀ *ᵥ demandVec s t := by
    rw [larsA_eq_pinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hct : (activeScaledIncidence o w A)ᴴ = (activeScaledIncidence o w A)ᵀ := by ext i j; rfl
    have hconj := Matrix.conjTranspose_mul_self_mul_pinv (activeScaledIncidence o w A)
    rw [hct] at hconj; rw [hconj]
  have hQb :
      (activeScaledIncidence o w A)ᵀ *ᵥ (activeScaledIncidence o w A *ᵥ larsB o w A sgn) = sgn := by
    rw [activeScaledIncidence_mulVec_larsB o hw A hD sgn, activeScaledIncidence_eq_mul_diagonal,
      Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
    have h1 : (activeIncidence o A)ᵀ *ᵥ
        ((activeIncidence o A).pinvᵀ *ᵥ (fun e' ↦ edgeWeight o w e'.1 * sgn e')) =
        fun e' ↦ edgeWeight o w e'.1 * sgn e' := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, activeIncidence_pinv_mul_self o A hD,
        Matrix.transpose_one, Matrix.one_mulVec]
    rw [h1]; ext e'
    rw [Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (edgeWeight_ne_zero o hw e'.1)]
  rw [hsub, scaledIncidence_mulVec_larsBeta, hres, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hQa, sub_self, zero_add, hQb, Pi.smul_apply, smul_eq_mul]

end FullRankLars

/-- Algebraic simplification for crossing-ratio cancellation in rooted active trees. -/
lemma larsA_div_larsB_tree_aux {w rCard tCard sumR sumT : ℝ}
    (hw : w ≠ 0) (hR : rCard ≠ 0) (hT : tCard ≠ 0) :
    (w * rCard / tCard) / (w * (sumR - rCard / tCard * sumT)) =
      1 / (tCard / rCard * sumR - sumT) := by
  rw [mul_div_assoc, mul_div_mul_left _ _ hw]
  have hden : sumR - rCard / tCard * sumT = (rCard / tCard) * (tCard / rCard * sumR - sumT) := by
    field_simp [hR, hT]
  rw [hden, ← div_div, div_self (div_ne_zero hR hT)]

/-! ### Post-connection single-tree formulas (Section 5(c), Eq. (17)) -/

section SingleTreeDefs

variable {V : Type*} {G : SimpleGraph V}
variable (o : EdgeOrientation G) (w : V → V → ℝ) (S : Finset V) (A : Finset G.edgeSet)
  (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (s : V) (hs : s ∈ S)

/-- Signed tree potential `-(Pᵀ W sgn)_v` on a single connected active tree `S` rooted at `s`. -/
noncomputable def singleTreeSignedPot (sgn : A → ℝ) (v : V) : ℝ :=
  -∑ e : A, subsetPathMatrix o S A hTS s hs e v * (edgeWeight o w e.1 * sgn e)

/-- Definitional formula for `singleTreeSignedPot`. -/
lemma singleTreeSignedPot_def (sgn : A → ℝ) (v : V) :
    singleTreeSignedPot o w S A hTS s hs sgn v =
      -∑ e : A, subsetPathMatrix o S A hTS s hs e v * (edgeWeight o w e.1 * sgn e) := by
  unfold singleTreeSignedPot; rfl

/-- For away-from-root signs `treeAwaySign`, `singleTreeSignedPot` equals `treeDist` on `S`. -/
theorem singleTreeSignedPot_eq_treeDist_of_awaySign [Finite V] [Finite G.edgeSet]
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S) {w : V → V → ℝ}
    (hsymm : ∀ x y, w x y = w y x) {v : V} (hv : v ∈ S) :
    singleTreeSignedPot o w S A hTS s hs (treeAwaySign o S A hTS s hs) v =
      treeDist S A hTS s hs w v := by
  rw [singleTreeSignedPot_def,
    sum_subsetPathMatrix_mul_weight_awaySign o S A hA hTS s hs hsymm hv, neg_neg]

end SingleTreeDefs

section SingleTreeFormulas

variable {V : Type*} {G : SimpleGraph V} [Fintype V]
variable (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
variable (S : Finset V) (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
  (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)

include hw hA hTS

/-- Section 5(c) (`main-ArXiv.tex:1145`): on a single active tree containing `s, t`,
`Q_A a = y^{(s,t)}`. -/
theorem singleTree_Qa_eq_y (s t : V) (hs : s ∈ S) (ht : t ∈ S) :
    activeScaledIncidence o w A *ᵥ larsA o w s t A = demandVec s t := by
  classical
  rw [activeScaledIncidence_mulVec_larsA o hw s t A]; ext v; simp only [Matrix.mulVec, dotProduct]
  by_cases hst : s = t
  · subst hst; simp
  · rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)) (fun u _ hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [demandVec_apply_of_ne hu.1 hu.2, mul_zero]),
      Finset.sum_pair hst, demandVec_apply_left hst, demandVec_apply_right hst,
      activeIncidence_mul_pinv_of_singleTree o S A hA hTS v s,
      activeIncidence_mul_pinv_of_singleTree o S A hA hTS v t, demandVec_apply]
    by_cases hv : v ∈ S
    · simp only [hv, hs, ht, and_self, ↓reduceIte, mul_one, mul_neg]
      by_cases hvs : v = s
      · subst hvs; simp
      · by_cases hvt : v = t <;> simp [hvs, hvt]
    · simp [hv, show v ≠ s from fun h ↦ hv (h ▸ hs), show v ≠ t from fun h ↦ hv (h ▸ ht)]

/-- Section 5(c) (`main-ArXiv.tex:1145`): on a single active tree containing `s, t`, every
joining candidate vanishes. -/
theorem singleTree_larsJoinCandidate_eq_zero (s t : V) (hs : s ∈ S) (ht : t ∈ S)
    (sgn : A → ℝ) (e : G.edgeSet) (σ : ℝ) : larsJoinCandidate o w s t A sgn e σ = 0 := by
  rw [larsJoinCandidate_def]; dsimp only
  rw [singleTree_Qa_eq_y o hw S A hA hTS s t hs ht, sub_self, Matrix.mulVec_zero, Pi.zero_apply,
    zero_div]

/-- Section 5(c) (`main-ArXiv.tex:1145`): on a single active tree containing `s, t`, every
joining time vanishes. -/
theorem singleTree_larsJoinTime_eq_zero (s t : V) (hs : s ∈ S) (ht : t ∈ S)
    (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : G.edgeSet) :
    larsJoinTime o w s t A sgn lamPrev e = 0 := by
  rw [larsJoinTime_def]; dsimp only
  rw [singleTree_larsJoinCandidate_eq_zero o hw S A hA hTS s t hs ht,
    singleTree_larsJoinCandidate_eq_zero o hw S A hA hTS s t hs ht]; simp

/-- Section 5(c): on a single active tree containing `s, t`, `a_e = w_e x^{(p_{s→t})}_e`. -/
theorem singleTree_larsA_eq (s t : V) (hs : s ∈ S) (ht : t ∈ S) (e : A) :
    larsA o w s t A e =
      edgeWeight o w e.1 *
        walkIncidence o
          ((treeUniquePath hTS ⟨s, hs⟩ ⟨t, ht⟩).map (inducedActiveHom G S A)) e.1 := by
  classical
  have hD := activeIncidence_mulVec_injective_of_singleTree o S A hA hTS
  rw [larsA_apply_eq o hw s t A hD e]; congr 1
  have hst_walk : (treeUniquePath hTS ⟨s, hs⟩ ⟨t, ht⟩).map (inducedActiveHom G S A) =
      ((treeUniquePath hTS ⟨t, ht⟩ ⟨s, hs⟩).map (inducedActiveHom G S A)).reverse := by
    rw [Walk.reverse_map, treeUniquePath_reverse]
  rw [hst_walk, walkIncidence_reverse o, Pi.neg_apply,
    ← subsetPathMatrix_apply_mem o S A hTS s hs e ht]
  by_cases hst : s = t
  · subst hst; simp
  · simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)) (fun u _ hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [demandVec_apply_of_ne hu.1 hu.2, mul_zero]),
      Finset.sum_pair hst, demandVec_apply_left hst, demandVec_apply_right hst,
      activeIncidence_pinv_of_singleTree o S A hA hTS s hs e s,
      activeIncidence_pinv_of_singleTree o S A hA hTS s hs e t]
    simp only [hs, ht, ↓reduceIte, subsetPathMatrix_apply_root]; ring

/-- Section 5(c): on a single active tree `S` rooted at `s`, `Q_A b` equals
`|S|⁻¹ ∑_{u ∈ S} pot(u) - pot(v)` on `S` and `0` outside `S`. -/
theorem singleTree_Qb_eq [DecidableEq V] (s : V) (hs : s ∈ S) (sgn : A → ℝ) (v : V) :
    (activeScaledIncidence o w A *ᵥ larsB o w A sgn) v =
      if v ∈ S then
        (S.card : ℝ)⁻¹ * ∑ u ∈ S, singleTreeSignedPot o w S A hTS s hs sgn u -
          singleTreeSignedPot o w S A hTS s hs sgn v
      else 0 := by
  classical
  have hD := activeIncidence_mulVec_injective_of_singleTree o S A hA hTS
  rw [activeScaledIncidence_mulVec_larsB o hw A hD sgn]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte, singleTreeSignedPot_def]
    have hterm : ∀ e ∈ (Finset.univ : Finset A),
        (activeIncidence o A).pinv e v * (edgeWeight o w e.1 * sgn e) =
          subsetPathMatrix o S A hTS s hs e v * (edgeWeight o w e.1 * sgn e) -
          (S.card : ℝ)⁻¹ * ∑ u ∈ S,
            subsetPathMatrix o S A hTS s hs e u * (edgeWeight o w e.1 * sgn e) := fun e _ ↦ by
      rw [activeIncidence_pinv_of_singleTree o S A hA hTS s hs e v]
      simp only [hv, ↓reduceIte, sub_mul, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]; ring
  · simp only [hv, ↓reduceIte]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [activeIncidence_pinv_of_singleTree o S A hA hTS s hs e v]; simp [hv]

/-- Section 5(c): on a single active tree `S` rooted at `s`,
`b_e = w_e · treeAwaySign(e) · (∑_{v ∈ R_e} pot(v) - (|R_e| / |S|) ∑_{v ∈ S} pot(v))`. -/
theorem singleTree_larsB_eq [Finite G.edgeSet] (s : V) (hs : s ∈ S) (sgn : A → ℝ) (e : A) :
    larsB o w A sgn e =
      edgeWeight o w e.1 * treeAwaySign o S A hTS s hs e *
        (∑ v ∈ treeSubtree o S A hTS s hs e, singleTreeSignedPot o w S A hTS s hs sgn v -
          ((treeSubtree o S A hTS s hs e).card : ℝ) / (S.card : ℝ) *
            ∑ v ∈ S, singleTreeSignedPot o w S A hTS s hs sgn v) := by
  classical
  have hD := activeIncidence_mulVec_injective_of_singleTree o S A hA hTS
  rw [larsB_apply_eq_pinv_mulVec_Qb o hw A hD sgn e]; simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by
    rw [activeIncidence_pinv_of_singleTree o S A hA hTS s hs e v]; simp [hv])]
  have hterm : ∀ v ∈ S,
      (activeIncidence o A).pinv e v *
          (∑ u, activeScaledIncidence o w A v u * larsB o w A sgn u) =
        (subsetPathMatrix o S A hTS s hs e v -
          (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS s hs e u) *
        ((S.card : ℝ)⁻¹ * ∑ u ∈ S, singleTreeSignedPot o w S A hTS s hs sgn u -
          singleTreeSignedPot o w S A hTS s hs sgn v) := fun v hv ↦ by
    change (activeIncidence o A).pinv e v * (activeScaledIncidence o w A *ᵥ larsB o w A sgn) v = _
    rw [activeIncidence_pinv_of_singleTree o S A hA hTS s hs e v,
      singleTree_Qb_eq o hw S A hA hTS s hs sgn v]; simp only [hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm,
    sum_centered_mul_treePot o S A hA hTS s hs e _ (singleTreeSignedPot o w S A hTS s hs sgn),
    mul_assoc]

/-- Equation (17) (`main-ArXiv.tex:1148-1156`): post-connection crossing ratio
`a_e / b_e` on a single active tree `S` containing `s` and `t`. -/
theorem singleTree_larsA_div_larsB [DecidableEq V] [Finite G.edgeSet]
    (s t : V) (hs : s ∈ S) (ht : t ∈ S) (sgn : A → ℝ) (e : A) :
    larsA o w s t A e / larsB o w A sgn e =
      if e.1.1 ∈ ((treeUniquePath hTS ⟨s, hs⟩ ⟨t, ht⟩).map (inducedActiveHom G S A)).edges then
        1 / (∑ v ∈ treeSubtree o S A hTS s hs e, singleTreeSignedPot o w S A hTS s hs sgn v -
          ((treeSubtree o S A hTS s hs e).card : ℝ) / (S.card : ℝ) *
            ∑ v ∈ S, singleTreeSignedPot o w S A hTS s hs sgn v)
      else 0 := by
  classical
  by_cases hmem :
      e.1.1 ∈ ((treeUniquePath hTS ⟨s, hs⟩ ⟨t, ht⟩).map (inducedActiveHom G S A)).edges
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmem hnot),
      singleTree_larsA_eq o hw S A hA hTS s t hs ht e,
      singleTree_larsB_eq o hw S A hA hTS s hs sgn e]
    have hst_walk : (treeUniquePath hTS ⟨s, hs⟩ ⟨t, ht⟩).map (inducedActiveHom G S A) =
        ((treeUniquePath hTS ⟨t, ht⟩ ⟨s, hs⟩).map (inducedActiveHom G S A)).reverse := by
      rw [Walk.reverse_map, treeUniquePath_reverse]
    have hpath := map_inducedActiveHom_isPath o S A hA hTS e
      (treeUniquePath_isPath hTS ⟨t, ht⟩ ⟨s, hs⟩)
    have habs := abs_walkIncidence_of_isTrail o hpath.1.isTrail e.1
    have hmem_rev :
        e.1.1 ∈ ((treeUniquePath hTS ⟨t, ht⟩ ⟨s, hs⟩).map (inducedActiveHom G S A)).edges := by
      rw [hst_walk, Walk.edges_reverse, List.mem_reverse] at hmem; exact hmem
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmem_rev hnot)] at habs
    have htR : t ∈ treeSubtree o S A hTS s hs e := (mem_treeSubtree_iff o S A hTS s hs e).mpr
      ⟨ht, by rw [subsetPathMatrix_apply_mem o S A hTS s hs e ht]
              intro h0; rw [h0, abs_zero] at habs; exact zero_ne_one habs⟩
    rw [hst_walk, walkIncidence_reverse o, Pi.neg_apply,
      ← subsetPathMatrix_apply_mem o S A hTS s hs e ht,
      subsetPathMatrix_eq_ite_treeSubtree o S A hA hTS s hs e t,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd htR hnot), neg_neg]
    have hc_ne : edgeWeight o w e.1 * treeAwaySign o S A hTS s hs e ≠ 0 :=
      mul_ne_zero (edgeWeight_ne_zero o hw e.1) (treeAwaySign_ne_zero o S A hA hTS s hs e)
    nth_rw 1 [← mul_one (edgeWeight o w e.1 * treeAwaySign o S A hTS s hs e)]
    rw [mul_div_mul_left _ _ hc_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem),
      singleTree_larsA_eq o hw S A hA hTS s t hs ht e,
      walkIncidence_apply_of_not_mem_edges o _ hmem, mul_zero, zero_div]

end SingleTreeFormulas

end Papers.arxiv_2005_09152
