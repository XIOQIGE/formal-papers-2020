module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Conflict-Set Decoding on Arbitrary Finite Alphabets

Formalization of the conflict-set decoding machinery on finite input and output alphabets:
probable output sets, conflict sets, greedy pairwise-disjoint code selection, the conflict-set
decoder, the sharp non-strict error bound `q ≤ ε`, a strict `< ε` variant under strict probable
mass, a finite counterexample showing literal `< ε` fails under weak `1 - ε ≤ P`, and a
concrete non-vacuity witness.

## Main declarations

* `Papers.arxiv_2012_10897.conflictSet`
* `Papers.arxiv_2012_10897.maxProbableCard`
* `Papers.arxiv_2012_10897.maxConflictCard`
* `Papers.arxiv_2012_10897.conflictChannelError`
* `Papers.arxiv_2012_10897.exists_pairwiseDisjoint_probable_code`
* `Papers.arxiv_2012_10897.conflictSetDecoder`
* `Papers.arxiv_2012_10897.conflict_set_decoding_le`
* `Papers.arxiv_2012_10897.conflict_set_decoding_lt_of_strict`
* `Papers.arxiv_2012_10897.conflict_set_decoding_strict_false`
* `Papers.arxiv_2012_10897.exists_nontrivial_conflict_set_witness`

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_10897

open MeasureTheory

section ConflictSets

variable {X₀ Y₀ : Type*}

/-- The conflict set of an output element `y`, consisting of all inputs `x` whose probable output
set `D x` contains `y`. -/
def conflictSet [Fintype X₀] [DecidableEq Y₀] (D : X₀ → Finset Y₀) (y : Y₀) : Finset X₀ :=
  Finset.univ.filter fun x ↦ y ∈ D x

/-- Definitional unfolding lemma for `conflictSet`. -/
lemma conflictSet_def [Fintype X₀] [DecidableEq Y₀] (D : X₀ → Finset Y₀) (y : Y₀) :
    conflictSet D y = Finset.univ.filter fun x ↦ y ∈ D x := by
  rfl

/-- Membership characterization for `conflictSet`. -/
@[simp]
theorem mem_conflictSet [Fintype X₀] [DecidableEq Y₀]
    {D : X₀ → Finset Y₀} {y : Y₀} {x : X₀} :
    x ∈ conflictSet D y ↔ y ∈ D x := by
  simp [conflictSet_def]

/-- The maximum cardinality of a probable output set `D x` over all inputs `x`. -/
def maxProbableCard [Fintype X₀] (D : X₀ → Finset Y₀) : ℕ :=
  Finset.univ.sup fun x ↦ (D x).card

/-- Definitional unfolding lemma for `maxProbableCard`. -/
lemma maxProbableCard_def [Fintype X₀] (D : X₀ → Finset Y₀) :
    maxProbableCard D = Finset.univ.sup fun x ↦ (D x).card := by
  rfl

/-- Every probable output set has cardinality at most `maxProbableCard D`. -/
theorem card_le_maxProbableCard [Fintype X₀] (D : X₀ → Finset Y₀) (x : X₀) :
    (D x).card ≤ maxProbableCard D := by
  rw [maxProbableCard_def]
  exact Finset.le_sup (f := fun x ↦ (D x).card) (Finset.mem_univ x)

/-- Upper-bound characterization for `maxProbableCard`. -/
@[simp]
theorem maxProbableCard_le_iff [Fintype X₀] {D : X₀ → Finset Y₀} {n : ℕ} :
    maxProbableCard D ≤ n ↔ ∀ x, (D x).card ≤ n := by
  simp [maxProbableCard_def, Finset.sup_le_iff]

/-- The maximum cardinality of a conflict set `conflictSet D y` over all outputs `y`. -/
def maxConflictCard [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    (D : X₀ → Finset Y₀) : ℕ :=
  Finset.univ.sup fun y ↦ (conflictSet D y).card

/-- Definitional unfolding lemma for `maxConflictCard`. -/
lemma maxConflictCard_def [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    (D : X₀ → Finset Y₀) :
    maxConflictCard D = Finset.univ.sup fun y ↦ (conflictSet D y).card := by
  rfl

/-- Every conflict set has cardinality at most `maxConflictCard D`. -/
theorem card_conflictSet_le_maxConflictCard [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    (D : X₀ → Finset Y₀) (y : Y₀) :
    (conflictSet D y).card ≤ maxConflictCard D := by
  rw [maxConflictCard_def]
  exact Finset.le_sup (f := fun y ↦ (conflictSet D y).card) (Finset.mem_univ y)

/-- Upper-bound characterization for `maxConflictCard`. -/
@[simp]
theorem maxConflictCard_le_iff [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    {D : X₀ → Finset Y₀} {n : ℕ} :
    maxConflictCard D ≤ n ↔ ∀ y, (conflictSet D y).card ≤ n := by
  simp [maxConflictCard_def, Finset.sup_le_iff]

end ConflictSets

section ChannelError

/-- Maximum decoding error probability of a nonempty code `C` and decoder `g` over random
channel outputs `θ x`. -/
noncomputable def conflictChannelError {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C) : ℝ :=
  C.sup' hC fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x}

/-- Definitional unfolding lemma for `conflictChannelError`. -/
lemma conflictChannelError_def {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C) :
    conflictChannelError P θ C hC g = C.sup' hC fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x} := by
  rfl

/-- The maximum decoding error probability is nonnegative. -/
theorem conflictChannelError_nonneg {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C) :
    0 ≤ conflictChannelError P θ C hC g := by
  rw [conflictChannelError_def]
  obtain ⟨x, hx⟩ := hC
  exact le_trans MeasureTheory.measureReal_nonneg
    (Finset.le_sup' (fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x}) hx)

/-- Each codeword's decoding error probability is bounded above by `conflictChannelError`. -/
theorem le_conflictChannelError {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) {C : Finset X₀} (hC : C.Nonempty) (g : Y₀ → C) {x : X₀} (hx : x ∈ C) :
    P.real {ω | (g (θ x ω) : X₀) ≠ x} ≤ conflictChannelError P θ C hC g := by
  rw [conflictChannelError_def]
  exact Finset.le_sup' (fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x}) hx

/-- Non-strict upper-bound characterization for `conflictChannelError`. -/
@[simp]
theorem conflictChannelError_le_iff {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C) {r : ℝ} :
    conflictChannelError P θ C hC g ≤ r ↔ ∀ x ∈ C, P.real {ω | (g (θ x ω) : X₀) ≠ x} ≤ r := by
  rw [conflictChannelError_def]
  exact Finset.sup'_le_iff (s := C) (H := hC) (f := fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x})

/-- Strict upper-bound characterization for `conflictChannelError`. -/
@[simp]
theorem conflictChannelError_lt_iff {Ω X₀ Y₀ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : X₀ → Ω → Y₀) (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C) {r : ℝ} :
    conflictChannelError P θ C hC g < r ↔ ∀ x ∈ C, P.real {ω | (g (θ x ω) : X₀) ≠ x} < r := by
  constructor
  · intro h x hx
    exact lt_of_le_of_lt (le_conflictChannelError P θ hC g hx) h
  · intro h
    obtain ⟨x, hx, hsup⟩ := C.exists_mem_eq_sup' hC (fun x ↦ P.real {ω | (g (θ x ω) : X₀) ≠ x})
    rw [conflictChannelError_def, hsup]
    exact h x hx

end ChannelError

section CodeConstruction

private def conflictNeighborhood {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀] [DecidableEq Y₀]
    (D : X₀ → Finset Y₀) (x : X₀) : Finset X₀ :=
  insert x ((D x).biUnion fun y ↦ conflictSet D y)

private lemma conflictNeighborhood_def {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] (D : X₀ → Finset Y₀) (x : X₀) :
    conflictNeighborhood D x = insert x ((D x).biUnion fun y ↦ conflictSet D y) :=
  rfl

private lemma mem_conflictNeighborhood_self {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] (D : X₀ → Finset Y₀) (x : X₀) :
    x ∈ conflictNeighborhood D x :=
  Finset.mem_insert_self x _

private lemma disjoint_of_notMem_conflictNeighborhood {X₀ Y₀ : Type*} [Fintype X₀]
    [DecidableEq X₀] [DecidableEq Y₀] {D : X₀ → Finset Y₀} {x z : X₀}
    (hz : z ∉ conflictNeighborhood D x) :
    Disjoint (D z) (D x) := by
  rw [Finset.disjoint_left]
  intro y hyz hyx
  apply hz
  refine Finset.mem_insert_of_mem ?_
  rw [Finset.mem_biUnion]
  exact ⟨y, hyx, mem_conflictSet.mpr hyz⟩

private lemma card_conflictNeighborhood_le {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [Fintype Y₀] [DecidableEq Y₀] (D : X₀ → Finset Y₀)
    (hdL : 0 < maxProbableCard D) (hdR : 0 < maxConflictCard D) (x : X₀) :
    (conflictNeighborhood D x).card ≤ maxProbableCard D * maxConflictCard D := by
  by_cases hDx : (D x).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hDx
    have hx_mem : x ∈ (D x).biUnion fun y ↦ conflictSet D y := by
      rw [Finset.mem_biUnion]
      exact ⟨y₀, hy₀, mem_conflictSet.mpr hy₀⟩
    have h_eq : conflictNeighborhood D x = (D x).biUnion fun y ↦ conflictSet D y := by
      rw [conflictNeighborhood_def]
      exact Finset.insert_eq_of_mem hx_mem
    rw [h_eq]
    calc
      ((D x).biUnion fun y ↦ conflictSet D y).card
          ≤ ∑ y ∈ D x, (conflictSet D y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ D x, maxConflictCard D :=
          Finset.sum_le_sum fun y _ ↦ card_conflictSet_le_maxConflictCard D y
      _ = (D x).card * maxConflictCard D := by simp
      _ ≤ maxProbableCard D * maxConflictCard D :=
          Nat.mul_le_mul_right _ (card_le_maxProbableCard D x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hDx
    have h_eq : conflictNeighborhood D x = {x} := by
      simp [conflictNeighborhood, hDx]
    rw [h_eq, Finset.card_singleton]
    exact Nat.mul_pos hdL hdR

/-- Greedy counting construction of a code of size `M` whose probable output sets are pairwise
disjoint whenever `M < |X₀| / (d_L * d_R)`. -/
theorem exists_pairwiseDisjoint_probable_code {X₀ Y₀ : Type*} [Fintype X₀]
    [Fintype Y₀] [DecidableEq Y₀] (D : X₀ → Finset Y₀) {M : ℕ}
    (hM : (M : ℝ) < (Fintype.card X₀ : ℝ) /
      ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ))) :
    ∃ C : Finset X₀, C.card = M ∧ ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → Disjoint (D x) (D x') := by
  classical
  have hprod_pos : 0 < maxProbableCard D * maxConflictCard D := by
    by_contra h0
    have h0' : (maxProbableCard D : ℝ) * (maxConflictCard D : ℝ) = 0 := by
      exact_mod_cast (by omega : maxProbableCard D * maxConflictCard D = 0)
    rw [h0', div_zero] at hM
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hdL_pos : 0 < maxProbableCard D := Nat.pos_of_mul_pos_right hprod_pos
  have hdR_pos : 0 < maxConflictCard D := Nat.pos_of_mul_pos_left hprod_pos
  have hprod_real_pos : (0 : ℝ) < (maxProbableCard D : ℝ) * (maxConflictCard D : ℝ) := by
    exact_mod_cast hprod_pos
  have hM_nat : M * (maxProbableCard D * maxConflictCard D) < Fintype.card X₀ := by
    have h_mul : (M : ℝ) * ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) <
        (Fintype.card X₀ : ℝ) :=
      (lt_div_iff₀ hprod_real_pos).mp hM
    exact_mod_cast h_mul
  suffices h_ind : ∀ k ≤ M, ∃ C : Finset X₀, C.card = k ∧
      ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → Disjoint (D x) (D x') from
    h_ind M le_rfl
  intro k hk
  induction k with
  | zero =>
      exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
      obtain ⟨C, hCcard, hCdisj⟩ := ih (Nat.le_of_succ_le hk)
      let avoid : Finset X₀ := C.biUnion (conflictNeighborhood D)
      have havoid_card : avoid.card ≤ k * (maxProbableCard D * maxConflictCard D) := by
        calc
          avoid.card ≤ ∑ x ∈ C, (conflictNeighborhood D x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ C, maxProbableCard D * maxConflictCard D :=
              Finset.sum_le_sum fun x _ ↦ card_conflictNeighborhood_le D hdL_pos hdR_pos x
          _ = C.card * (maxProbableCard D * maxConflictCard D) := by simp
          _ = k * (maxProbableCard D * maxConflictCard D) := by rw [hCcard]
      have h_lt_card : avoid.card < (Finset.univ : Finset X₀).card := by
        have hk_lt : k * (maxProbableCard D * maxConflictCard D) <
            M * (maxProbableCard D * maxConflictCard D) :=
          Nat.mul_lt_mul_of_pos_right hk hprod_pos
        rw [Finset.card_univ]
        omega
      have h_rem_nonempty : (Finset.univ \ avoid).Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
        exact absurd (Finset.card_le_card h_empty) (not_le_of_gt h_lt_card)
      obtain ⟨z, hz⟩ := h_rem_nonempty
      have hz_not_avoid : z ∉ avoid := (Finset.mem_sdiff.mp hz).2
      have hz_not_C : z ∉ C := by
        intro hzC
        apply hz_not_avoid
        exact Finset.mem_biUnion.mpr ⟨z, hzC, mem_conflictNeighborhood_self D z⟩
      have hz_disj : ∀ x ∈ C, Disjoint (D z) (D x) := by
        intro x hxC
        apply disjoint_of_notMem_conflictNeighborhood
        intro hzx
        exact hz_not_avoid (Finset.mem_biUnion.mpr ⟨x, hxC, hzx⟩)
      refine ⟨insert z C, Finset.card_insert_of_notMem hz_not_C |>.trans (by rw [hCcard]), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact absurd rfl hab
      · exact hz_disj b hbC
      · exact (hz_disj a haC).symm
      · exact hCdisj a haC b hbC hab

end CodeConstruction

section DecoderAndBounds

/-- The conflict-set decoder for a nonempty code `C`: maps `y` to the unique codeword `x ∈ C`
such that `y ∈ D x` and `C \ {x}` is disjoint from `conflictSet D y`, defaulting to an
arbitrary element `hC.choose` of `C` otherwise. -/
noncomputable def conflictSetDecoder {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] (D : X₀ → Finset Y₀) (C : Finset X₀) (hC : C.Nonempty) (y : Y₀) : C :=
  if h : ∃ x ∈ C, y ∈ D x ∧ ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y then
    ⟨h.choose, h.choose_spec.1⟩
  else
    ⟨hC.choose, hC.choose_spec⟩

/-- Definitional unfolding lemma for `conflictSetDecoder`. -/
lemma conflictSetDecoder_def {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀] [DecidableEq Y₀]
    (D : X₀ → Finset Y₀) (C : Finset X₀) (hC : C.Nonempty) (y : Y₀) :
    conflictSetDecoder D C hC y =
      if h : ∃ x ∈ C, y ∈ D x ∧ ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y then
        ⟨h.choose, h.choose_spec.1⟩
      else
        ⟨hC.choose, hC.choose_spec⟩ := by
  rfl

/-- Uniqueness evaluation lemma for `conflictSetDecoder`: when `x ∈ C` is the unique codeword
with `y ∈ D x` in `C`, the decoder outputs `⟨x, hx⟩`. -/
theorem conflictSetDecoder_eq_of_unique {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] {D : X₀ → Finset Y₀} {C : Finset X₀} (hC : C.Nonempty)
    {x : X₀} (hx : x ∈ C) {y : Y₀} (hy : y ∈ D x)
    (huniq : ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y) :
    conflictSetDecoder D C hC y = ⟨x, hx⟩ := by
  have h : ∃ x ∈ C, y ∈ D x ∧ ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y := ⟨x, hx, hy, huniq⟩
  rw [conflictSetDecoder_def]
  split_ifs
  have hx0_uniq : ∀ x' ∈ C \ {h.choose}, x' ∉ conflictSet D y := h.choose_spec.2.2
  have h_eq : h.choose = x := by
    by_contra hne
    have hx_sdiff : x ∈ C \ {h.choose} :=
      Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr (Ne.symm hne)⟩
    exact hx0_uniq x hx_sdiff (mem_conflictSet.mpr hy)
  exact Subtype.ext h_eq

/-- Evaluation lemma for `conflictSetDecoder` on a code with pairwise-disjoint probable output
sets: whenever `x ∈ C` and `y ∈ D x`, the decoded codeword value equals `x`. -/
theorem conflictSetDecoder_eq {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀] [DecidableEq Y₀]
    {D : X₀ → Finset Y₀} {C : Finset X₀} (hC : C.Nonempty)
    (hdisj : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (D a) (D b))
    {x : X₀} (hx : x ∈ C) {y : Y₀} (hy : y ∈ D x) :
    (conflictSetDecoder D C hC y : X₀) = x := by
  have huniq : ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y := by
    intro x' hx' hx'_conf
    obtain ⟨hx'C, hx'_ne⟩ := Finset.mem_sdiff.mp hx'
    have hx'_ne' : x ≠ x' := (Finset.notMem_singleton.mp hx'_ne).symm
    have hdisj_xx' : Disjoint (D x) (D x') := hdisj x hx x' hx'C hx'_ne'
    exact Finset.disjoint_left.mp hdisj_xx' hy (mem_conflictSet.mp hx'_conf)
  exact congrArg Subtype.val (conflictSetDecoder_eq_of_unique hC hx hy huniq)

/-- Fallback evaluation lemma for `conflictSetDecoder` when no unique candidate codeword
exists. -/
theorem conflictSetDecoder_eq_default {X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] {D : X₀ → Finset Y₀} {C : Finset X₀} (hC : C.Nonempty) {y : Y₀}
    (hnone : ¬ ∃ x ∈ C, y ∈ D x ∧ ∀ x' ∈ C \ {x}, x' ∉ conflictSet D y) :
    conflictSetDecoder D C hC y = ⟨hC.choose, hC.choose_spec⟩ := by
  rw [conflictSetDecoder_def]
  split_ifs
  rfl

private lemma conflictSetDecoder_error_le {Ω X₀ Y₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    [DecidableEq Y₀] [MeasurableSpace Ω] [MeasurableSpace Y₀] [MeasurableSingletonClass Y₀]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : X₀ → Ω → Y₀) (hθ : ∀ x, Measurable (θ x)) (D : X₀ → Finset Y₀)
    {C : Finset X₀} (hC : C.Nonempty)
    (hdisj : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (D a) (D b))
    {x : X₀} (hx : x ∈ C) :
    P.real {ω | (conflictSetDecoder D C hC (θ x ω) : X₀) ≠ x} ≤
      1 - P.real {ω | θ x ω ∈ (D x : Set Y₀)} := by
  have hsub : {ω | (conflictSetDecoder D C hC (θ x ω) : X₀) ≠ x} ⊆
      {ω | θ x ω ∈ (D x : Set Y₀)}ᶜ := by
    intro ω hω h_mem
    apply hω
    exact conflictSetDecoder_eq hC hdisj hx h_mem
  have h_meas_Dx : MeasurableSet {ω | θ x ω ∈ (D x : Set Y₀)} :=
    (hθ x) (Finset.measurableSet (D x))
  calc
    P.real {ω | (conflictSetDecoder D C hC (θ x ω) : X₀) ≠ x}
        ≤ P.real ({ω | θ x ω ∈ (D x : Set Y₀)}ᶜ) :=
          MeasureTheory.measureReal_mono hsub
    _ = P.real Set.univ - P.real {ω | θ x ω ∈ (D x : Set Y₀)} :=
          MeasureTheory.measureReal_compl h_meas_Dx
    _ = 1 - P.real {ω | θ x ω ∈ (D x : Set Y₀)} := by
          rw [MeasureTheory.probReal_univ]

/-- Repaired conflict-set decoding bound: if every input `x` has probable output set mass at
least `1 - ε`, then any code size `M` strictly below `|X₀| / (d_L * d_R)` is achievable with
maximum decoding error probability at most `ε`. -/
theorem conflict_set_decoding_le {Ω X₀ Y₀ : Type*}
    [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    [MeasurableSpace Ω] [MeasurableSpace Y₀] [MeasurableSingletonClass Y₀]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : X₀ → Ω → Y₀) (hθ : ∀ x, Measurable (θ x))
    (D : X₀ → Finset Y₀) {ε : ℝ}
    (hD : ∀ x, 1 - ε ≤ P.real {ω | θ x ω ∈ (D x : Set Y₀)})
    {M : ℕ} (hM1 : 1 ≤ M)
    (hM : (M : ℝ) < (Fintype.card X₀ : ℝ) /
      ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ))) :
    ∃ (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C),
      C.card = M ∧ conflictChannelError P θ C hC g ≤ ε := by
  classical
  obtain ⟨C, hCcard, hdisj⟩ := exists_pairwiseDisjoint_probable_code D hM
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨C, hC, conflictSetDecoder D C hC, hCcard, ?_⟩
  rw [conflictChannelError_le_iff]
  intro x hx
  have h1 := conflictSetDecoder_error_le P θ hθ D hC hdisj hx
  have h2 := hD x
  linarith

/-- Strict conflict-set decoding bound: if every input `x` has probable output set mass strictly
greater than `1 - ε`, then the constructed code and conflict-set decoder achieve maximum error
probability strictly less than `ε`. -/
theorem conflict_set_decoding_lt_of_strict {Ω X₀ Y₀ : Type*}
    [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
    [MeasurableSpace Ω] [MeasurableSpace Y₀] [MeasurableSingletonClass Y₀]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : X₀ → Ω → Y₀) (hθ : ∀ x, Measurable (θ x))
    (D : X₀ → Finset Y₀) {ε : ℝ}
    (hD : ∀ x, 1 - ε < P.real {ω | θ x ω ∈ (D x : Set Y₀)})
    {M : ℕ} (hM1 : 1 ≤ M)
    (hM : (M : ℝ) < (Fintype.card X₀ : ℝ) /
      ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ))) :
    ∃ (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C),
      C.card = M ∧ conflictChannelError P θ C hC g < ε := by
  classical
  obtain ⟨C, hCcard, hdisj⟩ := exists_pairwiseDisjoint_probable_code D hM
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨C, hC, conflictSetDecoder D C hC, hCcard, ?_⟩
  rw [conflictChannelError_lt_iff]
  intro x hx
  have h1 := conflictSetDecoder_error_le P θ hθ D hC hdisj hx
  have h2 := hD x
  linarith

end DecoderAndBounds

section CounterexampleAndWitness

private lemma measurable_of_bool {α : Type*} [MeasurableSpace α] (f : Bool → α) :
    Measurable f := by
  intro s _
  exact (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Finite counterexample showing that the weak probable-set assumption `1 - ε ≤ P(θ_x ∈ D x)`
is insufficient to guarantee a strict error bound `conflictChannelError P θ C hC g < ε`: for
`X₀ = Fin 5`, `Y₀ = Option (Fin 5)`, `ε = 1/2`, `M = 2`, `D x = {some x}`, and an erasure
channel returning `some x` or `none` with probability `1/2` each, every code of size `2` and
every decoder incurs error at least `1/2`. -/
theorem conflict_set_decoding_strict_false :
    ∃ (Ω X₀ Y₀ : Type)
      (_ : Fintype X₀) (_ : DecidableEq X₀) (_ : Fintype Y₀) (_ : DecidableEq Y₀)
      (_ : MeasurableSpace Ω) (_ : MeasurableSpace Y₀) (_ : MeasurableSingletonClass Y₀)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : X₀ → Ω → Y₀) (D : X₀ → Finset Y₀) (ε : ℝ) (M : ℕ),
      (∀ x, Measurable (θ x)) ∧
      0 < ε ∧ ε < 1 ∧
      (∀ x, 1 - ε ≤ P.real {ω | θ x ω ∈ (D x : Set Y₀)}) ∧
      1 ≤ M ∧
      (M : ℝ) < (Fintype.card X₀ : ℝ) /
        ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) ∧
      ¬ ∃ (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C),
        C.card = M ∧ conflictChannelError P θ C hC g < ε := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let θ : Fin 5 → Bool → Option (Fin 5) := fun x b ↦ cond b (some x) none
  let D : Fin 5 → Finset (Option (Fin 5)) := fun x ↦ {some x}
  have instMSY₀ : MeasurableSingletonClass (Option (Fin 5)) := by
    refine ⟨fun y ↦ ?_⟩
    cases y with
    | none => exact Option.measurableSet_none
    | some x =>
        simpa [Set.image_singleton] using
          Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
  refine ⟨Bool, Fin 5, Option (Fin 5), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Option.instMeasurableSpace, instMSY₀, P, inferInstance,
    θ, D, 1 / 2, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact measurable_of_bool (θ x)
  · norm_num
  · norm_num
  · intro x
    have hset : {ω : Bool | θ x ω ∈ (D x : Set (Option (Fin 5)))} = {true} := by
      ext ω
      cases ω <;> simp [θ, D]
    rw [hset, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    norm_num [p]
  · norm_num
  · have hdL : maxProbableCard D = 1 := by
      refine le_antisymm ?_ ?_
      · rw [maxProbableCard_le_iff]
        intro x
        simp [D]
      · simpa [D] using card_le_maxProbableCard D (0 : Fin 5)
    have hdR : maxConflictCard D = 1 := by
      refine le_antisymm ?_ ?_
      · rw [maxConflictCard_le_iff]
        intro y
        cases y with
        | none =>
            have h0 : conflictSet D none = ∅ := by
              ext x
              simp [D]
            simp [h0]
        | some x₀ =>
            have hx₀ : conflictSet D (some x₀) = {x₀} := by
              ext x
              simp [D, eq_comm]
            simp [hx₀]
      · have h0 : (0 : Fin 5) ∈ conflictSet D (some 0) := by simp [D]
        have hpos : 1 ≤ (conflictSet D (some 0)).card := Finset.card_pos.mpr ⟨0, h0⟩
        exact hpos.trans (card_conflictSet_le_maxConflictCard D (some 0))
    rw [hdL, hdR]
    norm_num [Fintype.card_fin]
  · rintro ⟨C, hC, g, hcard, hlt⟩
    have herase : (C.erase (g none : Fin 5)).Nonempty := by
      rw [← Finset.card_pos]
      have hmem : (g none : Fin 5) ∈ C := (g none).prop
      rw [Finset.card_erase_of_mem hmem, hcard]
      norm_num
    obtain ⟨x, hx_erase⟩ := herase
    have hxC : x ∈ C := Finset.mem_of_mem_erase hx_erase
    have hx_ne : x ≠ (g none : Fin 5) := Finset.ne_of_mem_erase hx_erase
    have hsub : ({false} : Set Bool) ⊆ {ω | (g (θ x ω) : Fin 5) ≠ x} := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      simpa [θ] using hx_ne.symm
    have hfalse : P.real {false} = 1 / 2 := by
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
        (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
      norm_num [p]
    have herr : (1 / 2 : ℝ) ≤ conflictChannelError P θ C hC g := by
      calc
        (1 / 2 : ℝ) = P.real {false} := hfalse.symm
        _ ≤ P.real {ω | (g (θ x ω) : Fin 5) ≠ x} := MeasureTheory.measureReal_mono hsub
        _ ≤ conflictChannelError P θ C hC g := le_conflictChannelError P θ hC g hxC
    linarith

/-- Literal negation of the universally quantified strict `< ε` conflict-set decoding claim. -/
theorem not_forall_conflict_set_decoding_strict :
    ¬ ∀ (Ω X₀ Y₀ : Type)
        [Fintype X₀] [Fintype Y₀] [DecidableEq Y₀]
        [MeasurableSpace Ω] [MeasurableSpace Y₀] [MeasurableSingletonClass Y₀]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (θ : X₀ → Ω → Y₀) (_ : ∀ x, Measurable (θ x))
        (D : X₀ → Finset Y₀) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1)
        (_ : ∀ x, 1 - ε ≤ P.real {ω | θ x ω ∈ (D x : Set Y₀)})
        (M : ℕ) (_ : 1 ≤ M)
        (_ : (M : ℝ) < (Fintype.card X₀ : ℝ) /
          ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ))),
        ∃ (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C),
          C.card = M ∧ conflictChannelError P θ C hC g < ε := by
  intro hall
  obtain ⟨Ω, X₀, Y₀, i1, _i2, i3, i4, i5, i6, i7, P, i8, θ, D, ε, M,
    hθ, hε0, hε1, hD, hM1, hM, hnot⟩ := conflict_set_decoding_strict_false
  exact hnot (hall Ω X₀ Y₀ P θ hθ D ε hε0 hε1 hD M hM1 hM)

/-- Concrete non-vacuity witness for `conflict_set_decoding_le` on a noisy `9`-ary channel
with overlapping probable output sets (`d_L = 2`, `d_R = 2`, `M = 2`, `ε = 1/4`). -/
theorem exists_nontrivial_conflict_set_witness :
    ∃ (Ω X₀ Y₀ : Type)
      (_ : Fintype X₀) (_ : DecidableEq X₀) (_ : Fintype Y₀) (_ : DecidableEq Y₀)
      (_ : MeasurableSpace Ω) (_ : MeasurableSpace Y₀) (_ : MeasurableSingletonClass Y₀)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : X₀ → Ω → Y₀) (D : X₀ → Finset Y₀) (ε : ℝ) (M : ℕ),
      (∀ x, Measurable (θ x)) ∧
      0 < ε ∧ ε < 1 ∧
      (∀ x, 1 - ε ≤ P.real {ω | θ x ω ∈ (D x : Set Y₀)}) ∧
      2 ≤ M ∧
      2 ≤ maxProbableCard D ∧
      2 ≤ maxConflictCard D ∧
      (M : ℝ) < (Fintype.card X₀ : ℝ) /
        ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) ∧
      ∃ (C : Finset X₀) (hC : C.Nonempty) (g : Y₀ → C),
        C.card = M ∧ conflictChannelError P θ C hC g ≤ ε := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let θ : Fin 9 → Bool → Fin 9 := fun x b ↦ cond b x (x + 2)
  let D : Fin 9 → Finset (Fin 9) := fun x ↦ {x, x + 1}
  have hθ : ∀ x, Measurable (θ x) := fun x ↦ measurable_of_bool (θ x)
  have hD : ∀ x, 1 - (1 / 4 : ℝ) ≤ P.real {ω | θ x ω ∈ (D x : Set (Fin 9))} := by
    intro x
    have hset : {ω : Bool | θ x ω ∈ (D x : Set (Fin 9))} = {true} := by
      ext ω
      cases ω
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
        simp only [θ, Bool.cond_false, D, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have hv := congrArg Fin.val h <;> omega
      · simp [θ, D]
    rw [hset, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    norm_num [p]
  have hdL : maxProbableCard D = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxProbableCard_le_iff]
      intro x
      exact Finset.card_le_two
    · have h01 : (0 : Fin 9) ≠ 1 := by decide
      have hcard : (D 0).card = 2 := Finset.card_pair h01
      rw [← hcard]
      exact card_le_maxProbableCard D 0
  have hdR : maxConflictCard D = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxConflictCard_le_iff]
      intro y
      have hsub : conflictSet D y ⊆ {y, y - 1} := by
        intro x hx
        rw [mem_conflictSet] at hx
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; abel
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have h01 : (0 : Fin 9) ≠ 8 := by decide
      have hsub : ({0, 8} : Finset (Fin 9)) ⊆ conflictSet D 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [D]
      have hcard : ({0, 8} : Finset (Fin 9)).card = 2 := Finset.card_pair h01
      calc
        2 = ({0, 8} : Finset (Fin 9)).card := hcard.symm
        _ ≤ (conflictSet D 0).card := Finset.card_le_card hsub
        _ ≤ maxConflictCard D := card_conflictSet_le_maxConflictCard D 0
  have hM : (2 : ℝ) < (Fintype.card (Fin 9) : ℝ) /
      ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) := by
    rw [hdL, hdR]
    norm_num [Fintype.card_fin]
  refine ⟨Bool, Fin 9, Fin 9, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, P, inferInstance,
    θ, D, 1 / 4, 2, hθ, by norm_num, by norm_num, hD, le_rfl, hdL.ge, hdR.ge, hM,
    conflict_set_decoding_le P θ hθ D hD (by norm_num) hM⟩

end CounterexampleAndWitness

end Papers.arxiv_2012_10897
