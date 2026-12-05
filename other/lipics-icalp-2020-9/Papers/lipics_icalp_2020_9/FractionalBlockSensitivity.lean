module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
public import Cslib.Computability.QueryComplexity.Measures
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Function Composition and Fractional Block Sensitivity

This module defines partial and total Boolean function composition (`composePartial`,
`composeTotal`) and fractional block sensitivity (`fbsAt`, `fbs`) for partial Boolean functions,
proving LP attainment by compactness, `bs(f) ≤ fbs(f) ≤ n`, and complement invariance.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## Function Composition -/

/-- Composition `f ∘ g` of partial Boolean functions `f : PartialBoolFun n` and
`g : PartialBoolFun m`, taking inputs in `Cslib.BitString (n * m)` indexed via
`finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)`. -/
@[expose] noncomputable def composePartial {n m : ℕ} (f : PartialBoolFun n)
    (g : PartialBoolFun m) : PartialBoolFun (n * m) := fun x => by
  classical
  exact if ∀ i : Fin n, (g (fun j => x (finProdFinEquiv (i, j)))).isSome then
    f (fun i => (g (fun j => x (finProdFinEquiv (i, j)))).getD false)
  else none

/-- Characterization of `composePartial` at an input `x`. -/
theorem composePartial_eq {n m : ℕ} (f : PartialBoolFun n)
    (g : PartialBoolFun m) (x : Cslib.BitString (n * m)) :
    composePartial f g x =
      if ∀ i : Fin n, (g (fun j => x (finProdFinEquiv (i, j)))).isSome then
        f (fun i => (g (fun j => x (finProdFinEquiv (i, j)))).getD false)
      else none :=
  rfl

/-- Composition `f ∘ g` of total Boolean functions `f : Cslib.BooleanFunction n` and
`g : Cslib.BooleanFunction m`. -/
@[expose] def composeTotal {n m : ℕ} (f : Cslib.BooleanFunction n)
    (g : Cslib.BooleanFunction m) : Cslib.BooleanFunction (n * m) :=
  fun x => f (fun i => g (fun j => x (finProdFinEquiv (i, j))))

theorem composePartial_ofTotal {n m : ℕ} (f : Cslib.BooleanFunction n)
    (g : Cslib.BooleanFunction m) :
    composePartial (ofTotal f) (ofTotal g) = ofTotal (composeTotal f g) := by
  funext x
  simp [composePartial, composeTotal, ofTotal_apply]

theorem composePartial_negPartial {n m : ℕ} (f : PartialBoolFun n) (g : PartialBoolFun m) :
    composePartial (negPartial f) g = negPartial (composePartial f g) := by
  classical
  funext x
  simp only [composePartial, negPartial_apply]
  split_ifs <;> rfl

/-! ## Fractional Block Sensitivity for Partial Boolean Functions -/

/-- Block `B` is sensitive for a partial Boolean function `f` at `y` if both `y` and
`flipBlock B y` lie in `f`'s domain and receive opposite Boolean outputs. -/
@[expose] def IsPartialSensitiveBlock {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n)
    (B : Cslib.QueryComplexity.Block n) : Prop :=
  ∃ b : Bool, f y = some b ∧ f (Cslib.BitString.flipBlock B y) = some (!b)

theorem isPartialSensitiveBlock_ofTotal_iff {n : ℕ} (f : Cslib.BooleanFunction n)
    (y : Cslib.BitString n) (B : Cslib.QueryComplexity.Block n) :
    IsPartialSensitiveBlock (ofTotal f) y B ↔ Cslib.QueryComplexity.IsSensitiveBlock f y B := by
  constructor
  · rintro ⟨b, h1, h2⟩
    simp only [ofTotal_apply, Option.some.injEq] at h1 h2
    change f (Cslib.BitString.flipBlock B y) ≠ f y
    rw [h1, h2]
    cases b <;> decide
  · intro h
    refine ⟨f y, rfl, ?_⟩
    simp only [ofTotal_apply, Option.some.injEq]
    change f (Cslib.BitString.flipBlock B y) ≠ f y at h
    cases h1 : f y <;> cases h2 : f (Cslib.BitString.flipBlock B y) <;> simp_all

theorem nonempty_of_isPartialSensitiveBlock {n : ℕ} {f : PartialBoolFun n}
    {y : Cslib.BitString n} {B : Cslib.QueryComplexity.Block n}
    (h : IsPartialSensitiveBlock f y B) :
    B.Nonempty := by
  rcases h with ⟨b, h1, h2⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have hflip : Cslib.BitString.flipBlock ∅ y = y := by
    funext i; simp [Cslib.BitString.flipBlock]
  rw [hflip, h1] at h2
  cases b <;> simp at h2

theorem isPartialSensitiveBlock_negPartial_iff {n : ℕ} (f : PartialBoolFun n)
    (y : Cslib.BitString n) (B : Cslib.QueryComplexity.Block n) :
    IsPartialSensitiveBlock (negPartial f) y B ↔ IsPartialSensitiveBlock f y B := by
  constructor <;> rintro ⟨b, h1, h2⟩
  · refine ⟨!b, ?_, ?_⟩
    · cases hfy : f y with
      | none => simp [negPartial_apply, hfy] at h1
      | some c =>
        simp only [negPartial_apply, hfy, Option.map_some, Option.some.injEq] at h1
        simp [← h1]
    · cases hfb : f (Cslib.BitString.flipBlock B y) with
      | none => simp [negPartial_apply, hfb] at h2
      | some c =>
        simp only [negPartial_apply, hfb, Option.map_some, Option.some.injEq] at h2
        cases b <;> cases c <;> simp_all
  · refine ⟨!b, ?_, ?_⟩
    · simp [negPartial_apply, h1]
    · simp [negPartial_apply, h2]

/-- A valid fractional block-sensitivity weighting `w : Block n → ℝ` for `f` at `y`:
nonnegative weights supported on sensitive blocks with total weight at most `1` per coordinate. -/
@[expose] def IsFbsWeighting {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n)
    (w : Cslib.QueryComplexity.Block n → ℝ) : Prop :=
  (∀ B : Cslib.QueryComplexity.Block n, 0 ≤ w B) ∧
  (∀ B : Cslib.QueryComplexity.Block n, ¬ IsPartialSensitiveBlock f y B → w B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Cslib.QueryComplexity.Block n => i ∈ B), w B ≤ 1)

theorem isFbsWeighting_zero {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) :
    IsFbsWeighting f y (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

theorem isFbsWeighting_le_one {n : ℕ} {f : PartialBoolFun n} {y : Cslib.BitString n}
    {w : Cslib.QueryComplexity.Block n → ℝ} (hw : IsFbsWeighting f y w)
    (B : Cslib.QueryComplexity.Block n) : w B ≤ 1 := by
  by_cases hsens : IsPartialSensitiveBlock f y B
  · obtain ⟨i, hi⟩ := nonempty_of_isPartialSensitiveBlock hsens
    have hmem : B ∈ Finset.univ.filter (fun B' : Cslib.QueryComplexity.Block n => i ∈ B') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hle := Finset.single_le_sum (f := w) (fun B' _ => hw.1 B') hmem
    exact hle.trans (hw.2.2 i)
  · rw [hw.2.1 B hsens]; norm_num

theorem sum_le_n_of_isFbsWeighting {n : ℕ} {f : PartialBoolFun n} {y : Cslib.BitString n}
    {w : Cslib.QueryComplexity.Block n → ℝ} (hw : IsFbsWeighting f y w) :
    ∑ B : Cslib.QueryComplexity.Block n, w B ≤ (n : ℝ) := by
  calc ∑ B : Cslib.QueryComplexity.Block n, w B
      ≤ ∑ B : Cslib.QueryComplexity.Block n, (B.card : ℝ) * w B := by
        refine Finset.sum_le_sum fun B _ => ?_
        by_cases hsens : IsPartialSensitiveBlock f y B
        · have hpos : (1 : ℝ) ≤ (B.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (nonempty_of_isPartialSensitiveBlock hsens)
          nlinarith [hw.1 B]
        · rw [hw.2.1 B hsens, mul_zero]
    _ = ∑ i : Fin n,
          ∑ B ∈ Finset.univ.filter (fun B : Cslib.QueryComplexity.Block n => i ∈ B), w B := by
        have hrew (B : Cslib.QueryComplexity.Block n) : (B.card : ℝ) * w B =
            ∑ i : Fin n, if i ∈ B then w B else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw.2.2 i
    _ = (n : ℝ) := by simp

/-- Pointwise fractional block sensitivity `fbs(f, y)`. -/
noncomputable def fbsAt {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) : ℝ :=
  sSup {s : ℝ | ∃ w : Cslib.QueryComplexity.Block n → ℝ,
    IsFbsWeighting f y w ∧ s = ∑ B : Cslib.QueryComplexity.Block n, w B}

/-- Fractional block sensitivity `fbs(f) := max_y fbs(f, y)`. -/
noncomputable def fbs {n : ℕ} (f : PartialBoolFun n) : ℝ :=
  ⨆ y : Cslib.BitString n, fbsAt f y

/-- Attainment of the fractional block sensitivity LP at a fixed input `y` by compactness of the
feasible polytope in `[0, 1]^{2^n}`. -/
theorem exists_isFbsWeighting_eq_fbsAt {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) :
    ∃ w : Cslib.QueryComplexity.Block n → ℝ,
      IsFbsWeighting f y w ∧ ∑ B : Cslib.QueryComplexity.Block n, w B = fbsAt f y := by
  let W : Set (Cslib.QueryComplexity.Block n → ℝ) := {w | IsFbsWeighting f y w}
  have hW_ne : W.Nonempty := ⟨fun _ => 0, isFbsWeighting_zero f y⟩
  have hW_sub : W ⊆ Set.pi Set.univ fun _ : Cslib.QueryComplexity.Block n => Set.Icc (0 : ℝ) 1 := by
    intro w hw B _
    exact ⟨hw.1 B, isFbsWeighting_le_one hw B⟩
  have hcont_sum (S : Finset (Cslib.QueryComplexity.Block n)) :
      Continuous (fun w : Cslib.QueryComplexity.Block n → ℝ => ∑ B ∈ S, w B) := by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert B₀ S' hnot ih =>
      have hrew : (fun w : Cslib.QueryComplexity.Block n → ℝ => ∑ B ∈ insert B₀ S', w B) =
          fun w => w B₀ + ∑ B ∈ S', w B := by
        funext w; exact Finset.sum_insert hnot
      rw [hrew]
      exact (continuous_apply B₀).add ih
  have hW_closed : IsClosed W := by
    have h1 : IsClosed {w : Cslib.QueryComplexity.Block n → ℝ | ∀ B, 0 ≤ w B} := by
      have : {w : Cslib.QueryComplexity.Block n → ℝ | ∀ B, 0 ≤ w B} = ⋂ B, {w | 0 ≤ w B} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun B => isClosed_le continuous_const (continuous_apply B)
    have h2 : IsClosed {w : Cslib.QueryComplexity.Block n → ℝ |
        ∀ B, ¬ IsPartialSensitiveBlock f y B → w B = 0} := by
      have : {w : Cslib.QueryComplexity.Block n → ℝ |
          ∀ B, ¬ IsPartialSensitiveBlock f y B → w B = 0} =
          ⋂ B, ⋂ (_ : ¬ IsPartialSensitiveBlock f y B), {w | w B = 0} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun B => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply B) continuous_const
    have h3 : IsClosed {w : Cslib.QueryComplexity.Block n → ℝ |
        ∀ i : Fin n,
          ∑ B ∈ Finset.univ.filter (fun B => i ∈ B), w B ≤ 1} := by
      have : {w : Cslib.QueryComplexity.Block n → ℝ |
          ∀ i : Fin n,
            ∑ B ∈ Finset.univ.filter (fun B => i ∈ B), w B ≤ 1} =
          ⋂ i : Fin n, {w |
            ∑ B ∈ Finset.univ.filter (fun B => i ∈ B), w B ≤ 1} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (hcont_sum _) continuous_const
    have hW_eq : W = {w | ∀ B, 0 ≤ w B} ∩
        ({w | ∀ B, ¬ IsPartialSensitiveBlock f y B → w B = 0} ∩
          {w | ∀ i : Fin n,
            ∑ B ∈ Finset.univ.filter (fun B => i ∈ B), w B ≤ 1}) := by
      ext w; simp [W, IsFbsWeighting]
    rw [hW_eq]
    exact h1.inter (h2.inter h3)
  have hW_compact : IsCompact W :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hW_closed hW_sub
  have hcont : Continuous
      (fun w : Cslib.QueryComplexity.Block n → ℝ => ∑ B : Cslib.QueryComplexity.Block n, w B) :=
    hcont_sum Finset.univ
  obtain ⟨wStar, hwStar, hmax⟩ := hW_compact.exists_isMaxOn hW_ne hcont.continuousOn
  refine ⟨wStar, hwStar, ?_⟩
  unfold fbsAt
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨(n : ℝ), ?_⟩ ⟨wStar, hwStar, rfl⟩
    rintro s ⟨w, hw, rfl⟩
    exact sum_le_n_of_isFbsWeighting hw
  · refine csSup_le ⟨0, fun _ => 0, isFbsWeighting_zero f y, by simp⟩ ?_
    rintro s ⟨w, hw, rfl⟩
    exact hmax hw

theorem fbsAt_nonneg {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) : 0 ≤ fbsAt f y := by
  obtain ⟨w, hw, heq⟩ := exists_isFbsWeighting_eq_fbsAt f y
  rw [← heq]
  exact Finset.sum_nonneg fun B _ => hw.1 B

theorem fbsAt_le_n {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) :
    fbsAt f y ≤ (n : ℝ) := by
  obtain ⟨w, hw, heq⟩ := exists_isFbsWeighting_eq_fbsAt f y
  rw [← heq]
  exact sum_le_n_of_isFbsWeighting hw

theorem sum_le_fbsAt {n : ℕ} {f : PartialBoolFun n} {y : Cslib.BitString n}
    {w : Cslib.QueryComplexity.Block n → ℝ} (hw : IsFbsWeighting f y w) :
    ∑ B : Cslib.QueryComplexity.Block n, w B ≤ fbsAt f y := by
  refine le_csSup ⟨(n : ℝ), ?_⟩ ⟨w, hw, rfl⟩
  rintro s ⟨w', hw', rfl⟩
  exact sum_le_n_of_isFbsWeighting hw'

theorem exists_input_fbsAt_eq_fbs {n : ℕ} (f : PartialBoolFun n) :
    ∃ y : Cslib.BitString n, fbsAt f y = fbs f := by
  have hne : (Finset.univ : Finset (Cslib.BitString n)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image Finset.univ (fbsAt f) hne
  refine ⟨y, ?_⟩
  unfold fbs
  refine le_antisymm ?_ ?_
  · exact le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) y
  · exact ciSup_le fun y' => hmax y' (Finset.mem_univ _)

theorem fbs_nonneg {n : ℕ} (f : PartialBoolFun n) : 0 ≤ fbs f := by
  obtain ⟨y, hy⟩ := exists_input_fbsAt_eq_fbs f
  rw [← hy]; exact fbsAt_nonneg f y

theorem fbs_le_n {n : ℕ} (f : PartialBoolFun n) : fbs f ≤ (n : ℝ) := by
  obtain ⟨y, hy⟩ := exists_input_fbsAt_eq_fbs f
  rw [← hy]; exact fbsAt_le_n f y

theorem fbsAt_le_fbs {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) :
    fbsAt f y ≤ fbs f :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) y

/-- Pointwise fractional block sensitivity is invariant under negating `f`. -/
theorem fbsAt_negPartial {n : ℕ} (f : PartialBoolFun n) (y : Cslib.BitString n) :
    fbsAt (negPartial f) y = fbsAt f y := by
  unfold fbsAt
  congr 1; ext s
  constructor <;> rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
  · exact ⟨w, ⟨h1, fun B hB => h2 B (by rwa [isPartialSensitiveBlock_negPartial_iff]), h3⟩, rfl⟩
  · exact ⟨w, ⟨h1, fun B hB => h2 B (by rwa [← isPartialSensitiveBlock_negPartial_iff]), h3⟩, rfl⟩

/-- Fractional block sensitivity is invariant under negating `f`. -/
theorem fbs_negPartial {n : ℕ} (f : PartialBoolFun n) : fbs (negPartial f) = fbs f := by
  simp [fbs, fbsAt_negPartial]

/-- Fractional block sensitivity upper-bounds ordinary block sensitivity for every total Boolean
function: `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fbs {n : ℕ} (f : Cslib.BooleanFunction n) :
    (Cslib.QueryComplexity.blockSensitivity f : ℝ) ≤ fbs (ofTotal f) := by
  have hne : (Finset.univ : Finset (Cslib.BitString n)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_max_image Finset.univ (Cslib.QueryComplexity.blockSensitivityAt f) hne
  have hbs_eq : Cslib.QueryComplexity.blockSensitivity f =
    Cslib.QueryComplexity.blockSensitivityAt f y :=
    le_antisymm (Finset.sup_le fun z _ => hy z (Finset.mem_univ _))
      (Cslib.QueryComplexity.blockSensitivityAt_le_blockSensitivity f y)
  have hneF : (Cslib.QueryComplexity.sensitiveFamilies f y).Nonempty := by
    refine ⟨∅, Cslib.QueryComplexity.mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image _ Finset.card hneF
  have hF_sens : Cslib.QueryComplexity.IsSensitiveFamily f y F :=
    Cslib.QueryComplexity.mem_sensitiveFamilies.mp hF_mem
  have hF_card : Cslib.QueryComplexity.blockSensitivityAt f y = F.card :=
    le_antisymm (Finset.sup_le fun G hG => hF_max G hG)
      (Cslib.QueryComplexity.card_le_blockSensitivityAt hF_sens)
  rw [hbs_eq, hF_card]
  let w : Cslib.QueryComplexity.Block n → ℝ := fun B => if B ∈ F then 1 else 0
  have hw : IsFbsWeighting (ofTotal f) y w := by
    refine ⟨fun B => by dsimp [w]; split_ifs <;> norm_num, fun B hB => ?_, fun i => ?_⟩
    · dsimp [w]
      have hnot : B ∉ F := fun hmem =>
        hB ((isPartialSensitiveBlock_ofTotal_iff f y B).mpr (hF_sens.1 B hmem))
      simp [hnot]
    · have hcard_le : (F.filter fun B => i ∈ B).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ => ?_
        obtain ⟨h1F, hi1⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨h2F, hi2⟩ := Finset.mem_filter.mp hB₂
        by_contra hneB
        have hdisj := hF_sens.2 h1F h2F hneB
        exact Finset.disjoint_left.mp hdisj hi1 hi2
      have hsum : ∑ B ∈ Finset.univ.filter (fun B : Cslib.QueryComplexity.Block n => i ∈ B), w B =
          ((F.filter fun B => i ∈ B).card : ℝ) := by
        dsimp [w]
        rw [Finset.sum_boole]
        congr 2
        ext B
        simp [and_comm]
      rw [hsum]
      exact_mod_cast hcard_le
  have hsum_w : ∑ B : Cslib.QueryComplexity.Block n, w B = (F.card : ℝ) := by
    dsimp [w]
    rw [Finset.sum_boole]
    simp
  rw [← hsum_w]
  exact (sum_le_fbsAt hw).trans (fbsAt_le_fbs (ofTotal f) y)

/-! ## Error Amplification and Negation Invariance for `partialRandomizedComplexity` -/

end Papers.lipics_icalp_2020_9
