module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.Shareability

import Mathlib.Tactic.NormNum

/-!
# Algorithm 1: Level-Wise Bus Trip Generation and General Candidate-Step Expansion

Formalization of Algorithm 1 (`BusTripGeneration`, `CliqueCheck`, `FeasibilityCheck`) from
Section 4.1 together with generalized candidate-step level expansion (`expandBusTripLevelWith`,
`busTripLevelWith`, `busTripGenerationWith`) supporting both exact clique checking (Algorithm 1)
and relaxed `γ`-quasi-clique checking (Algorithm 2):

1. **Candidate-step and feasibility predicates**: `cliqueCheck`, `feasibilityCheckLiteral`
   (verbatim `P.card + 1 ≤ cap`), and `feasibilityCheckRepaired` (`P.card ≤ cap`).
2. **Generalized level-wise expansion and monotonicity**: `expandBusTripLevelWith`,
   `busTripLevelWith`, `busTripWhileLoopWith`, `busTripGenerationWith`, specializing to
   `expandBusTripLevel`, `busTripLevel`, `busTripWhileLoop`, `busTripGenerationLiteral`, and
   `busTripGenerationRepaired`, with monotonicity (`busTripGenerationWith_subset_of_imp`) in the
   candidate-step predicate and monotonicity (`busTripGenerationRepaired_mono_graph`) in the
   shareability graph `G`.
3. **Soundness and completeness of repaired Algorithm 1**: `mem_busTripGenerationRepaired_sound`
   and `mem_busTripGenerationRepaired_iff`.
4. **Note 2 (Algorithm 1 capacity off-by-one and unguarded singletons)**:
   `busTripGenerationLiteral_card_lt_cap`, `busTripGenerationLiteral_no_multi_of_cap_le_two`,
   `singleton_mem_busTripGenerationLiteral`, and concrete `Fin 5` separating witnesses
   (`sampleSbrpInstanceCapTwo`, `sampleSbrpInstanceTightTime`).

## Main declarations

- `cliqueCheck`, `feasibilityCheckLiteral`, `feasibilityCheckRepaired`.
- `expandBusTripLevelWith`, `busTripLevelWith`, `busTripWhileLoopWith`, `busTripGenerationWith`,
  `busTripGenerationWith_subset_of_imp`, `busTripGenerationWith_sound`.
- `expandBusTripLevel`, `busTripLevel`, `busTripWhileLoop`, `literalSingletonLevel`,
  `repairedSingletonLevel`, `busTripGenerationLiteral`, `busTripGenerationRepaired`,
  `mem_busTripGenerationRepaired_sound`, `mem_busTripGenerationRepaired_iff`,
  `busTripGenerationRepaired_mono_graph`.
- `busTripGenerationLiteral_card_lt_cap`, `busTripGenerationLiteral_no_multi_of_cap_le_two`,
  `singleton_mem_busTripGenerationLiteral`, `sampleSbrpInstanceCapTwo`,
  `sampleSbrpInstanceTightTime`, `sampleSbrpInstanceCapTwo_separates_repaired_from_literal`,
  `sampleSbrpInstanceTightTime_separates_literal_from_repaired`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 4.1, Algorithm 1
  `\label{alg1}`, lines 501–549; Section 4.3.2, Algorithm 2 integration, lines 797–817).

## Formalization notes

- **Note 2 (`main.tex:507–510, 517–519, 542`, Algorithm 1)**:
  Line 517 builds `τ' ← τ ∪ {s}` before line 519 calls `FeasibilityCheck(τ', ...)`, yet line 542
  checks `|S(τ')| + 1 ≤ C`, rejecting all feasible trips of size `C` (and all multi-student trips
  when `C ≤ 2`, `busTripGenerationLiteral_card_lt_cap`). Lines 507–510 also insert every `{s}`
  without checking `t_{v_s v_d} + t^{delay}_{v_s} ≤ t^{max}` or `1 ≤ C`
  (`singleton_mem_busTripGenerationLiteral`). Separated from `busTripGenerationRepaired` via
  `sampleSbrpInstanceCapTwo` and `sampleSbrpInstanceTightTime`.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

section BusTripGeneration

variable {Student : Type*}

/-- Clique-extension predicate `CliqueCheck(τ, s, G)`: `s` is adjacent in `G` to all of `P`. -/
def cliqueCheck (G : SimpleGraph Student) (P : Finset Student) (s : Student) : Prop :=
  ∀ s' ∈ P, G.Adj s s'

lemma cliqueCheck_def (G : SimpleGraph Student) (P : Finset Student) (s : Student) :
    cliqueCheck G P s = (∀ s' ∈ P, G.Adj s s') := rfl

@[simp, grind =] lemma cliqueCheck_iff (G : SimpleGraph Student) (P : Finset Student)
    (s : Student) : cliqueCheck G P s ↔ ∀ s' ∈ P, G.Adj s s' := Iff.rfl

/-- Increasing the shareability graph `G₁ ≤ G₂` preserves `cliqueCheck`. -/
theorem cliqueCheck_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂)
    {P : Finset Student} {s : Student} (h : cliqueCheck G₁ P s) : cliqueCheck G₂ P s :=
  fun s' hs' ↦ hG (h s' hs')

section Checks

variable (timeSolver : Finset Student → ℝ) (tMax : ℝ) (cap : ℕ) (P : Finset Student)

/-- Literal feasibility check from Algorithm 1 (`main.tex:542`): `timeSolver P ≤ tMax` and
`P.card + 1 ≤ cap` after `s` has already been added to `P`. -/
def feasibilityCheckLiteral : Prop := timeSolver P ≤ tMax ∧ P.card + 1 ≤ cap

lemma feasibilityCheckLiteral_def :
    feasibilityCheckLiteral timeSolver tMax cap P = (timeSolver P ≤ tMax ∧ P.card + 1 ≤ cap) := rfl

@[simp, grind =] lemma feasibilityCheckLiteral_iff :
    feasibilityCheckLiteral timeSolver tMax cap P ↔
      timeSolver P ≤ tMax ∧ P.card + 1 ≤ cap := Iff.rfl

/-- Repaired feasibility check testing `timeSolver P ≤ tMax ∧ P.card ≤ cap`. -/
def feasibilityCheckRepaired : Prop := timeSolver P ≤ tMax ∧ P.card ≤ cap

lemma feasibilityCheckRepaired_def :
    feasibilityCheckRepaired timeSolver tMax cap P = (timeSolver P ≤ tMax ∧ P.card ≤ cap) := rfl

@[simp, grind =] lemma feasibilityCheckRepaired_iff :
    feasibilityCheckRepaired timeSolver tMax cap P ↔ timeSolver P ≤ tMax ∧ P.card ≤ cap := Iff.rfl

end Checks

section GeneralizedLevelExpansion

variable [Fintype Student] [DecidableEq Student]
  (stepCheck : Finset Student → Student → Prop) (check : Finset Student → Prop)

/-- One generalized level-expansion step: from `prevLevel`, form all `insert s τ` (`s ∉ τ`)
passing `stepCheck τ s` and `check (insert s τ)`. -/
noncomputable def expandBusTripLevelWith (prevLevel : Finset (Finset Student)) :
    Finset (Finset Student) := by
  classical
  exact prevLevel.biUnion fun τ ↦
    (Finset.univ.filter fun s ↦ s ∉ τ ∧ stepCheck τ s ∧ check (insert s τ)).image
      fun s ↦ insert s τ

lemma expandBusTripLevelWith_def (prevLevel : Finset (Finset Student)) :
    expandBusTripLevelWith stepCheck check prevLevel = (by
      classical
      exact prevLevel.biUnion fun τ ↦
        (Finset.univ.filter fun s ↦ s ∉ τ ∧ stepCheck τ s ∧ check (insert s τ)).image
          fun s ↦ insert s τ) := rfl

/-- Membership characterization for `expandBusTripLevelWith`. -/
theorem mem_expandBusTripLevelWith (prevLevel : Finset (Finset Student)) {P : Finset Student} :
    P ∈ expandBusTripLevelWith stepCheck check prevLevel ↔
      ∃ τ ∈ prevLevel, ∃ s : Student,
        s ∉ τ ∧ stepCheck τ s ∧ check (insert s τ) ∧ insert s τ = P := by
  classical
  rw [expandBusTripLevelWith_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨τ, hτ, hP⟩
    rcases Finset.mem_image.mp hP with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs; exact ⟨τ, hτ, s, hs.2.1, hs.2.2.1, hs.2.2.2, rfl⟩
  · rintro ⟨τ, hτ, s, hsτ, hstp, hchk, rfl⟩
    exact ⟨τ, hτ, Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsτ, hstp, hchk⟩, rfl⟩⟩

@[simp] lemma expandBusTripLevelWith_empty : expandBusTripLevelWith stepCheck check ∅ = ∅ := by
  classical
  simp [expandBusTripLevelWith_def]

/-- Monotonicity of `expandBusTripLevelWith` in the candidate step check, feasibility check,
and previous level. -/
theorem expandBusTripLevelWith_subset_of_imp
    {step₁ step₂ : Finset Student → Student → Prop} {chk₁ chk₂ : Finset Student → Prop}
    {prev₁ prev₂ : Finset (Finset Student)}
    (hstep : ∀ τ s, step₁ τ s → step₂ τ s) (hchk : ∀ P, chk₁ P → chk₂ P)
    (hprev : prev₁ ⊆ prev₂) :
    expandBusTripLevelWith step₁ chk₁ prev₁ ⊆ expandBusTripLevelWith step₂ chk₂ prev₂ := by
  intro P hP
  rw [mem_expandBusTripLevelWith] at hP ⊢
  rcases hP with ⟨τ, hτ, s, hsτ, hs1, hc1, rfl⟩
  exact ⟨τ, hprev hτ, s, hsτ, hstep τ s hs1, hchk _ hc1, rfl⟩

variable (initLevel : Finset (Finset Student))

/-- Generalized level `k` (`T_b^k`) produced by iterated expansion from `initLevel`. -/
noncomputable def busTripLevelWith : ℕ → Finset (Finset Student)
  | 0 => ∅
  | 1 => initLevel
  | n + 2 => expandBusTripLevelWith stepCheck check (busTripLevelWith (n + 1))

@[simp] lemma busTripLevelWith_zero : busTripLevelWith stepCheck check initLevel 0 = ∅ := rfl
@[simp] lemma busTripLevelWith_one : busTripLevelWith stepCheck check initLevel 1 = initLevel := rfl
@[simp] lemma busTripLevelWith_succ_succ (n : ℕ) :
    busTripLevelWith stepCheck check initLevel (n + 2) =
      expandBusTripLevelWith stepCheck check (busTripLevelWith stepCheck check initLevel (n + 1)) :=
  rfl

/-- Once a level `k ≥ 1` is empty, every higher level `m ≥ k` is also empty. -/
theorem busTripLevelWith_eq_empty_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hempty : busTripLevelWith stepCheck check initLevel k = ∅) :
    busTripLevelWith stepCheck check initLevel m = ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hempty
  | succ d ih =>
    rw [show k + (d + 1) = (k + d - 1) + 2 by omega, busTripLevelWith_succ_succ,
      show (k + d - 1) + 1 = k + d by omega, ih (by omega), expandBusTripLevelWith_empty]

/-- If every trip in `initLevel` has size `1`, every trip in `busTripLevelWith ... k` (`k ≥ 1`)
has size `k`. -/
theorem busTripLevelWith_card_eq (hinit : ∀ τ ∈ initLevel, τ.card = 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ P ∈ busTripLevelWith stepCheck check initLevel k, P.card = k := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact hinit
    · intro P hP; rw [busTripLevelWith_succ_succ, mem_expandBusTripLevelWith] at hP
      rcases hP with ⟨τ, hτ, s, hsτ, -, -, rfl⟩
      rw [Finset.card_insert_of_notMem hsτ, ih (by omega) τ hτ]

/-- Monotonicity of `busTripLevelWith` across all levels `k`. -/
theorem busTripLevelWith_subset_of_imp
    {step₁ step₂ : Finset Student → Student → Prop} {chk₁ chk₂ : Finset Student → Prop}
    {init₁ init₂ : Finset (Finset Student)}
    (hstep : ∀ τ s, step₁ τ s → step₂ τ s) (hchk : ∀ P, chk₁ P → chk₂ P)
    (hinit : init₁ ⊆ init₂) :
    ∀ k : ℕ, busTripLevelWith step₁ chk₁ init₁ k ⊆ busTripLevelWith step₂ chk₂ init₂ k
  | 0 => Finset.Subset.refl ∅
  | 1 => hinit
  | n + 2 => expandBusTripLevelWith_subset_of_imp hstep hchk
      (busTripLevelWith_subset_of_imp hstep hchk hinit (n + 1))

/-- Bounded `while` loop with generalized candidate-step predicate `stepCheck`. -/
noncomputable def busTripWhileLoopWith (k : ℕ)
    (acc curLevel : Finset (Finset Student)) : Finset (Finset Student) :=
  if hk : k ≤ Fintype.card Student then
    let nextLevel := expandBusTripLevelWith stepCheck check curLevel
    if nextLevel = ∅ then acc else busTripWhileLoopWith (k + 1) (acc ∪ nextLevel) nextLevel
  else acc
termination_by Fintype.card Student + 1 - k
decreasing_by omega

private lemma biUnion_busTripLevelWith_eq_empty {a b : ℕ}
    (h : ∀ m ∈ Finset.Icc a b, busTripLevelWith stepCheck check initLevel m = ∅) :
    (Finset.Icc a b).biUnion (busTripLevelWith stepCheck check initLevel) = ∅ := by
  ext P; simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro m hm hPm; rw [h m hm] at hPm; exact Finset.notMem_empty P hPm

private lemma busTripWhileLoopWith_eq_union_biUnion_aux :
    ∀ d k : ℕ, Fintype.card Student + 1 - k = d → 2 ≤ k → ∀ acc : Finset (Finset Student),
      busTripWhileLoopWith stepCheck check k acc
          (busTripLevelWith stepCheck check initLevel (k - 1)) =
        acc ∪ (Finset.Icc k (Fintype.card Student)).biUnion
          (busTripLevelWith stepCheck check initLevel) := by
  intro d; induction d with
  | zero =>
    intro k hd hk acc; rw [busTripWhileLoopWith]; split_ifs with hle
    · omega
    · rw [biUnion_busTripLevelWith_eq_empty stepCheck check initLevel
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega), Finset.union_empty]
  | succ d ih =>
    intro k hd hk acc
    have hnext : expandBusTripLevelWith stepCheck check
        (busTripLevelWith stepCheck check initLevel (k - 1)) =
        busTripLevelWith stepCheck check initLevel k := by
      conv_rhs => rw [show k = (k - 2) + 2 by omega, busTripLevelWith_succ_succ,
        show (k - 2) + 1 = k - 1 by omega]
    rw [busTripWhileLoopWith]; split_ifs with hle
    · dsimp only; split_ifs with hemp
      · rw [biUnion_busTripLevelWith_eq_empty stepCheck check initLevel
          (fun m hm ↦ busTripLevelWith_eq_empty_of_le stepCheck check initLevel (by omega)
            (Finset.mem_Icc.mp hm).1 (hnext.symm.trans hemp)), Finset.union_empty]
      · have hsub := ih (k + 1) (by omega) (by omega)
          (acc ∪ expandBusTripLevelWith stepCheck check
            (busTripLevelWith stepCheck check initLevel (k - 1)))
        rw [show (k + 1) - 1 = k by omega, hnext] at hsub; rw [hnext, hsub]
        ext P; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with (hP | hP) | ⟨m, ⟨hm1, hm2⟩, hPm⟩
          · exact Or.inl hP
          · exact Or.inr ⟨k, ⟨le_rfl, hle⟩, hP⟩
          · exact Or.inr ⟨m, ⟨by omega, hm2⟩, hPm⟩
        · rcases h with hP | ⟨m, ⟨hm1, hm2⟩, hPm⟩
          · exact Or.inl (Or.inl hP)
          · rcases eq_or_lt_of_le hm1 with rfl | hlt
            · exact Or.inl (Or.inr hPm)
            · exact Or.inr ⟨m, ⟨hlt, hm2⟩, hPm⟩
    · omega

/-- Early termination on an empty level equals full bounded accumulation over
`Finset.Icc k (Fintype.card Student)`. -/
theorem busTripWhileLoopWith_eq_union_biUnion {k : ℕ} (hk : 2 ≤ k)
    (acc : Finset (Finset Student)) :
    busTripWhileLoopWith stepCheck check k acc
        (busTripLevelWith stepCheck check initLevel (k - 1)) =
      acc ∪ (Finset.Icc k (Fintype.card Student)).biUnion
        (busTripLevelWith stepCheck check initLevel) :=
  busTripWhileLoopWith_eq_union_biUnion_aux stepCheck check initLevel
    (Fintype.card Student + 1 - k) k rfl hk acc

private lemma busTripWhileLoopWith_two_eq_biUnion (hinit : ∀ τ ∈ initLevel, τ.card = 1) :
    busTripWhileLoopWith stepCheck check 2 initLevel initLevel =
      (Finset.Icc 1 (Fintype.card Student)).biUnion
        (busTripLevelWith stepCheck check initLevel) := by
  have h := busTripWhileLoopWith_eq_union_biUnion stepCheck check initLevel le_rfl initLevel
  rw [show (2 : ℕ) - 1 = 1 from rfl, busTripLevelWith_one] at h; rw [h]
  by_cases hcard : 1 ≤ Fintype.card Student
  · ext P; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hP ↦ ?_, fun ⟨m, ⟨hm1, hm2⟩, hPm⟩ ↦ ?_⟩
    · rcases hP with hP | ⟨m, ⟨hm1, hm2⟩, hPm⟩
      · exact ⟨1, ⟨le_rfl, hcard⟩, hP⟩
      · exact ⟨m, ⟨by omega, hm2⟩, hPm⟩
    · rcases eq_or_lt_of_le hm1 with rfl | hlt
      · exact Or.inl hPm
      · exact Or.inr ⟨m, ⟨hlt, hm2⟩, hPm⟩
  · have hinit_empty : initLevel = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ; have h1 := hinit τ hτ; have hle := Finset.card_le_univ τ; omega
    rw [biUnion_busTripLevelWith_eq_empty stepCheck check initLevel (a := 1)
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega),
      biUnion_busTripLevelWith_eq_empty stepCheck check initLevel (a := 2)
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega),
      hinit_empty, Finset.empty_union]

end GeneralizedLevelExpansion

section LevelExpansion

variable [Fintype Student] [DecidableEq Student]
  (G : SimpleGraph Student) (check : Finset Student → Prop)

/-- One level-expansion step in Algorithm 1: from `prevLevel`, form all `insert s τ` (`s ∉ τ`)
passing `cliqueCheck G τ s` and `check (insert s τ)`. -/
noncomputable def expandBusTripLevel (prevLevel : Finset (Finset Student)) :
    Finset (Finset Student) :=
  expandBusTripLevelWith (cliqueCheck G) check prevLevel

lemma expandBusTripLevel_def (prevLevel : Finset (Finset Student)) :
    expandBusTripLevel G check prevLevel =
      expandBusTripLevelWith (cliqueCheck G) check prevLevel := rfl

/-- Membership characterization for `expandBusTripLevel`. -/
theorem mem_expandBusTripLevel (prevLevel : Finset (Finset Student)) {P : Finset Student} :
    P ∈ expandBusTripLevel G check prevLevel ↔
      ∃ τ ∈ prevLevel, ∃ s : Student,
        s ∉ τ ∧ cliqueCheck G τ s ∧ check (insert s τ) ∧ insert s τ = P :=
  mem_expandBusTripLevelWith (cliqueCheck G) check prevLevel

@[simp] lemma expandBusTripLevel_empty : expandBusTripLevel G check ∅ = ∅ :=
  expandBusTripLevelWith_empty (cliqueCheck G) check

variable (initLevel : Finset (Finset Student))

/-- Level `k` (`T_b^k`) produced by iterated Algorithm 1 expansion from `initLevel`. -/
noncomputable def busTripLevel : ℕ → Finset (Finset Student) :=
  busTripLevelWith (cliqueCheck G) check initLevel

lemma busTripLevel_def :
    busTripLevel G check initLevel = busTripLevelWith (cliqueCheck G) check initLevel := rfl

@[simp] lemma busTripLevel_zero : busTripLevel G check initLevel 0 = ∅ := rfl
@[simp] lemma busTripLevel_one : busTripLevel G check initLevel 1 = initLevel := rfl
@[simp] lemma busTripLevel_succ_succ (n : ℕ) : busTripLevel G check initLevel (n + 2) =
    expandBusTripLevel G check (busTripLevel G check initLevel (n + 1)) := rfl

/-- Once a level `k ≥ 1` is empty, every higher level `m ≥ k` is also empty. -/
theorem busTripLevel_eq_empty_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hempty : busTripLevel G check initLevel k = ∅) :
    busTripLevel G check initLevel m = ∅ :=
  busTripLevelWith_eq_empty_of_le (cliqueCheck G) check initLevel hk hkm hempty

/-- If every trip in `initLevel` has size `1`, every trip in `busTripLevel ... k` (`k ≥ 1`)
has size `k`. -/
theorem busTripLevel_card_eq (hinit : ∀ τ ∈ initLevel, τ.card = 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ P ∈ busTripLevel G check initLevel k, P.card = k :=
  busTripLevelWith_card_eq (cliqueCheck G) check initLevel hinit

/-- Bounded `while` loop of Algorithm 1 (`main.tex:513–529`). -/
noncomputable def busTripWhileLoop (k : ℕ)
    (acc curLevel : Finset (Finset Student)) : Finset (Finset Student) :=
  busTripWhileLoopWith (cliqueCheck G) check k acc curLevel

lemma busTripWhileLoop_def (k : ℕ) (acc curLevel : Finset (Finset Student)) :
    busTripWhileLoop G check k acc curLevel =
      busTripWhileLoopWith (cliqueCheck G) check k acc curLevel := rfl

/-- Early termination on an empty level equals full bounded accumulation over
`Finset.Icc k (Fintype.card Student)`. -/
theorem busTripWhileLoop_eq_union_biUnion {k : ℕ} (hk : 2 ≤ k) (acc : Finset (Finset Student)) :
    busTripWhileLoop G check k acc (busTripLevel G check initLevel (k - 1)) =
      acc ∪ (Finset.Icc k (Fintype.card Student)).biUnion (busTripLevel G check initLevel) :=
  busTripWhileLoopWith_eq_union_biUnion (cliqueCheck G) check initLevel hk acc

end LevelExpansion

section GenerationAlgorithms

variable [Fintype Student] [DecidableEq Student]

/-- Initial level `T_b^1` of unguarded singleton bus trips `{s}` for every `s : Student`. -/
def literalSingletonLevel : Finset (Finset Student) :=
  Finset.univ.image fun s : Student ↦ ({s} : Finset Student)

lemma literalSingletonLevel_def : (literalSingletonLevel : Finset (Finset Student)) =
    Finset.univ.image fun s : Student ↦ ({s} : Finset Student) := rfl

@[simp, grind =] lemma mem_literalSingletonLevel {P : Finset Student} :
    P ∈ (literalSingletonLevel : Finset (Finset Student)) ↔
      ∃ s : Student, ({s} : Finset Student) = P := by
  rw [literalSingletonLevel_def, Finset.mem_image]; simp

private lemma literalSingletonLevel_card_eq_one :
    ∀ τ ∈ (literalSingletonLevel : Finset (Finset Student)), τ.card = 1 := by
  intro τ hτ; rcases mem_literalSingletonLevel.mp hτ with ⟨s, rfl⟩; exact Finset.card_singleton s

/-- Initial level `T_b^1` of guarded singleton bus trips `{s}` satisfying
`feasibilityCheckRepaired timeSolver tMax cap {s}` (`timeSolver {s} ≤ tMax ∧ 1 ≤ cap`). -/
noncomputable def repairedSingletonLevel (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) : Finset (Finset Student) := by
  classical
  exact (Finset.univ.filter fun s : Student ↦ timeSolver {s} ≤ tMax ∧ 1 ≤ cap).image
    fun s : Student ↦ ({s} : Finset Student)

lemma repairedSingletonLevel_def (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) :
    repairedSingletonLevel tMax cap timeSolver = (by
      classical
      exact (Finset.univ.filter fun s : Student ↦ timeSolver {s} ≤ tMax ∧ 1 ≤ cap).image
        fun s : Student ↦ ({s} : Finset Student)) := rfl

@[simp, grind =] lemma mem_repairedSingletonLevel (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) {P : Finset Student} :
    P ∈ repairedSingletonLevel tMax cap timeSolver ↔
      ∃ s : Student, timeSolver {s} ≤ tMax ∧ 1 ≤ cap ∧ ({s} : Finset Student) = P := by
  classical
  rw [repairedSingletonLevel_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; rw [Finset.mem_filter] at hs; exact ⟨s, hs.2.1, hs.2.2, rfl⟩
  · rintro ⟨s, ht, hc, rfl⟩; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ht, hc⟩, rfl⟩

private lemma repairedSingletonLevel_card_eq_one (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) :
    ∀ τ ∈ repairedSingletonLevel tMax cap timeSolver, τ.card = 1 := by
  intro τ hτ; rcases (mem_repairedSingletonLevel tMax cap timeSolver).mp hτ with ⟨s, -, -, rfl⟩
  exact Finset.card_singleton s

/-- Generalized repaired bus-trip generation using candidate-step predicate `stepCheck`
(specializing to `cliqueCheck G` for Algorithm 1 and `quasiCliqueProcess G _ _ γ = true` for
Algorithm 2). -/
noncomputable def busTripGenerationWith (stepCheck : Finset Student → Student → Prop)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) : Finset (Finset Student) :=
  busTripWhileLoopWith stepCheck (feasibilityCheckRepaired timeSolver tMax cap)
    2 (repairedSingletonLevel tMax cap timeSolver) (repairedSingletonLevel tMax cap timeSolver)

lemma busTripGenerationWith_def (stepCheck : Finset Student → Student → Prop)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) :
    busTripGenerationWith stepCheck tMax cap timeSolver =
      busTripWhileLoopWith stepCheck (feasibilityCheckRepaired timeSolver tMax cap)
        2 (repairedSingletonLevel tMax cap timeSolver)
        (repairedSingletonLevel tMax cap timeSolver) := rfl

/-- Bounded level-union form of `busTripGenerationWith`. -/
theorem busTripGenerationWith_eq_biUnion (stepCheck : Finset Student → Student → Prop)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) :
    busTripGenerationWith stepCheck tMax cap timeSolver =
      (Finset.Icc 1 (Fintype.card Student)).biUnion
        (busTripLevelWith stepCheck (feasibilityCheckRepaired timeSolver tMax cap)
          (repairedSingletonLevel tMax cap timeSolver)) :=
  busTripWhileLoopWith_two_eq_biUnion stepCheck (feasibilityCheckRepaired timeSolver tMax cap)
    (repairedSingletonLevel tMax cap timeSolver)
    (repairedSingletonLevel_card_eq_one tMax cap timeSolver)

/-- Relaxing `stepCheck` monotonically enlarges `busTripGenerationWith`. -/
theorem busTripGenerationWith_subset_of_imp {step₁ step₂ : Finset Student → Student → Prop}
    (hstep : ∀ τ s, step₁ τ s → step₂ τ s)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) :
    busTripGenerationWith step₁ tMax cap timeSolver ⊆
      busTripGenerationWith step₂ tMax cap timeSolver := by
  rw [busTripGenerationWith_eq_biUnion, busTripGenerationWith_eq_biUnion]
  intro P hP
  rw [Finset.mem_biUnion] at hP ⊢
  rcases hP with ⟨k, hk, hPk⟩
  exact ⟨k, hk, busTripLevelWith_subset_of_imp hstep (fun _ h ↦ h) (Finset.Subset.refl _) k hPk⟩

/-- Soundness of `busTripGenerationWith` for arbitrary `stepCheck` and `timeSolver`: every
generated trip is nonempty and satisfies `timeSolver P ≤ tMax` and `P.card ≤ cap`. -/
theorem busTripGenerationWith_sound {stepCheck : Finset Student → Student → Prop}
    {tMax : ℝ} {cap : ℕ} {timeSolver : Finset Student → ℝ} {P : Finset Student}
    (hP : P ∈ busTripGenerationWith stepCheck tMax cap timeSolver) :
    P.Nonempty ∧ timeSolver P ≤ tMax ∧ P.card ≤ cap := by
  rw [busTripGenerationWith_eq_biUnion, Finset.mem_biUnion] at hP
  rcases hP with ⟨k, hk, hPk⟩; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases k with _ | (_ | k)
  · omega
  · rw [busTripLevelWith_one, mem_repairedSingletonLevel] at hPk
    rcases hPk with ⟨s, ht, hc, rfl⟩; exact ⟨Finset.singleton_nonempty s, ht, by simpa using hc⟩
  · rw [busTripLevelWith_succ_succ, mem_expandBusTripLevelWith] at hPk
    rcases hPk with ⟨τ, -, s, -, -, hchk, rfl⟩; rw [feasibilityCheckRepaired_iff] at hchk
    exact ⟨Finset.insert_nonempty s τ, hchk.1, hchk.2⟩

variable (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ)

/-- Literal Algorithm 1 (`main.tex:505–531`): unguarded singletons `{s}` followed by level-wise
expansion using `feasibilityCheckLiteral`. -/
noncomputable def busTripGenerationLiteral : Finset (Finset Student) :=
  busTripWhileLoop G (feasibilityCheckLiteral timeSolver tMax cap)
    2 literalSingletonLevel literalSingletonLevel

lemma busTripGenerationLiteral_def : busTripGenerationLiteral G tMax cap timeSolver =
    busTripWhileLoop G (feasibilityCheckLiteral timeSolver tMax cap)
      2 literalSingletonLevel literalSingletonLevel := rfl

/-- Bounded level-union form of `busTripGenerationLiteral`. -/
theorem busTripGenerationLiteral_eq_biUnion : busTripGenerationLiteral G tMax cap timeSolver =
    (Finset.Icc 1 (Fintype.card Student)).biUnion
      (busTripLevel G (feasibilityCheckLiteral timeSolver tMax cap) literalSingletonLevel) :=
  busTripWhileLoopWith_two_eq_biUnion (cliqueCheck G) (feasibilityCheckLiteral timeSolver tMax cap)
    literalSingletonLevel literalSingletonLevel_card_eq_one

/-- Repaired Algorithm 1: guarded singletons `{s}` checking `timeSolver {s} ≤ tMax ∧ 1 ≤ cap`,
followed by level-wise expansion using `feasibilityCheckRepaired`. -/
noncomputable def busTripGenerationRepaired : Finset (Finset Student) :=
  busTripGenerationWith (cliqueCheck G) tMax cap timeSolver

lemma busTripGenerationRepaired_def : busTripGenerationRepaired G tMax cap timeSolver =
    busTripGenerationWith (cliqueCheck G) tMax cap timeSolver := rfl

/-- Bounded level-union form of `busTripGenerationRepaired`. -/
theorem busTripGenerationRepaired_eq_biUnion : busTripGenerationRepaired G tMax cap timeSolver =
    (Finset.Icc 1 (Fintype.card Student)).biUnion
      (busTripLevel G (feasibilityCheckRepaired timeSolver tMax cap)
        (repairedSingletonLevel tMax cap timeSolver)) :=
  busTripGenerationWith_eq_biUnion (cliqueCheck G) tMax cap timeSolver

/-- Enlarging the shareability graph `G₁ ≤ G₂` monotonically enlarges
`busTripGenerationRepaired`. -/
theorem busTripGenerationRepaired_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂) :
    busTripGenerationRepaired G₁ tMax cap timeSolver ⊆
      busTripGenerationRepaired G₂ tMax cap timeSolver :=
  busTripGenerationWith_subset_of_imp (fun _ _ h ↦ cliqueCheck_mono_graph hG h) tMax cap timeSolver

/-- Soundness of `busTripGenerationRepaired` for arbitrary `G` and `timeSolver`: every generated
trip is nonempty and satisfies `timeSolver P ≤ tMax` and `P.card ≤ cap`. -/
theorem mem_busTripGenerationRepaired_sound {P : Finset Student}
    (hP : P ∈ busTripGenerationRepaired G tMax cap timeSolver) :
    P.Nonempty ∧ timeSolver P ≤ tMax ∧ P.card ≤ cap :=
  busTripGenerationWith_sound hP

private lemma isBusTripFeasible_mem_busTripLevel {V Bus AltMode : Type*}
    [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V) :
    ∀ k : ℕ, 1 ≤ k → ∀ P : Finset Student, P.card = k → IsBusTripFeasible inst hconn P →
      P ∈ busTripLevel (shareabilityGraph inst hconn)
        (feasibilityCheckRepaired (busTripTime inst hconn) inst.maxTravelTime inst.capacity)
        (repairedSingletonLevel inst.maxTravelTime inst.capacity (busTripTime inst hconn)) k := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro P hcard hfeas; obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [busTripLevel_one, mem_repairedSingletonLevel]
      exact ⟨s, hfeas.time_le, by simpa using hfeas.card_le, rfl⟩
    | succ k =>
      intro P hcard hfeas; obtain ⟨s, hsP⟩ := hfeas.nonempty
      let τ : Finset Student := P.erase s
      have hsτ : s ∉ τ := Finset.notMem_erase s P
      have hins : insert s τ = P := Finset.insert_erase hsP
      have hτ_sub : τ ⊆ P := Finset.erase_subset s P
      have hτ_card : τ.card = k + 1 := by rw [Finset.card_erase_of_mem hsP, hcard]; omega
      have hτ_mem := ih (by omega) τ hτ_card (hfeas.mono (Finset.card_pos.mp (by omega)) hτ_sub)
      have hclq : cliqueCheck (shareabilityGraph inst hconn) τ s := fun s' hs' ↦
        hfeas.isClique_shareabilityGraph hsP (hτ_sub hs') (Finset.ne_of_mem_erase hs').symm
      have hchk : feasibilityCheckRepaired (busTripTime inst hconn)
          inst.maxTravelTime inst.capacity (insert s τ) := by
        rw [hins, feasibilityCheckRepaired_iff]; exact ⟨hfeas.time_le, hfeas.card_le⟩
      rw [busTripLevel_succ_succ, mem_expandBusTripLevel]
      exact ⟨τ, hτ_mem, s, hsτ, hclq, hchk, hins⟩

/-- **Completeness and soundness of repaired Algorithm 1**: when invoked on
`shareabilityGraph inst hconn` with exact open-route solver `busTripTime inst hconn`,
`busTripGenerationRepaired` produces precisely the set of feasible bus trips. -/
theorem mem_busTripGenerationRepaired_iff {V Bus AltMode : Type*}
    [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (P : Finset Student) :
    P ∈ busTripGenerationRepaired (shareabilityGraph inst hconn) inst.maxTravelTime
      inst.capacity (busTripTime inst hconn) ↔ IsBusTripFeasible inst hconn P := by
  refine ⟨fun hP ↦ mem_busTripGenerationRepaired_sound _ _ _ _ hP, fun hfeas ↦ ?_⟩
  rw [busTripGenerationRepaired_eq_biUnion, Finset.mem_biUnion]
  have hpos : 1 ≤ P.card := Finset.Nonempty.card_pos hfeas.nonempty
  refine ⟨P.card, Finset.mem_Icc.mpr ⟨hpos, Finset.card_le_univ P⟩,
    isBusTripFeasible_mem_busTripLevel inst hconn P.card hpos P rfl hfeas⟩

/-! ### Note 2: Algorithm 1 capacity off-by-one and unguarded singletons -/

/-- **Note 2 (capacity off-by-one)**: every multi-student trip `P` (`2 ≤ P.card`) produced by
`busTripGenerationLiteral` satisfies `P.card + 1 ≤ cap` (fewer than `cap` students). -/
theorem busTripGenerationLiteral_card_lt_cap {P : Finset Student}
    (hP : P ∈ busTripGenerationLiteral G tMax cap timeSolver) (hmulti : 2 ≤ P.card) :
    P.card + 1 ≤ cap := by
  rw [busTripGenerationLiteral_eq_biUnion, Finset.mem_biUnion] at hP
  rcases hP with ⟨k, hk, hPk⟩; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases k with _ | (_ | k)
  · omega
  · have hcard1 := busTripLevel_card_eq G (feasibilityCheckLiteral timeSolver tMax cap)
      literalSingletonLevel literalSingletonLevel_card_eq_one 1 le_rfl P hPk; omega
  · rw [busTripLevel_succ_succ, mem_expandBusTripLevel] at hPk
    rcases hPk with ⟨τ, -, s, -, -, hchk, rfl⟩
    exact (feasibilityCheckLiteral_iff timeSolver tMax cap (insert s τ)).mp hchk |>.2

/-- Whenever `cap ≤ 2`, `busTripGenerationLiteral` outputs no multi-student trips at all
(`P.card = 1` for every generated trip). -/
theorem busTripGenerationLiteral_no_multi_of_cap_le_two (G : SimpleGraph Student) (tMax : ℝ)
    (cap : ℕ) (hcap : cap ≤ 2) (timeSolver : Finset Student → ℝ) {P : Finset Student}
    (hP : P ∈ busTripGenerationLiteral G tMax cap timeSolver) : P.card = 1 := by
  have hpos : 1 ≤ P.card := by
    rw [busTripGenerationLiteral_eq_biUnion, Finset.mem_biUnion] at hP
    rcases hP with ⟨k, hk, hPk⟩; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [busTripLevel_card_eq G (feasibilityCheckLiteral timeSolver tMax cap)
      literalSingletonLevel literalSingletonLevel_card_eq_one k hk1 P hPk]; exact hk1
  by_contra hne1
  have hlt := busTripGenerationLiteral_card_lt_cap G tMax cap timeSolver hP (by omega); omega

/-- **Note 2 (unguarded singletons)**: `busTripGenerationLiteral` unconditionally outputs `{s}`
for every student `s`, even when `timeSolver {s} > tMax` or `cap = 0`. -/
theorem singleton_mem_busTripGenerationLiteral (s : Student) :
    ({s} : Finset Student) ∈ busTripGenerationLiteral G tMax cap timeSolver := by
  rw [busTripGenerationLiteral_eq_biUnion, Finset.mem_biUnion]
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos_iff.mpr ⟨s⟩⟩, ?_⟩
  rw [busTripLevel_one, mem_literalSingletonLevel]; exact ⟨s, rfl⟩

end GenerationAlgorithms

end BusTripGeneration

section Note2Witness

attribute [local instance] sampleRoadQuiver

/-- `sampleSbrpInstance` modified to bus capacity `C = 2`, leaving `{0, 1}` feasible. -/
def sampleSbrpInstanceCapTwo : SbrpInstance (Fin 5) (Fin 2) (Fin 1) (Fin 1) :=
  { sampleSbrpInstance with capacity := 2 }

/-- `sampleSbrpInstance` modified to tight travel-time limit `t^{max} = 1`. -/
def sampleSbrpInstanceTightTime : SbrpInstance (Fin 5) (Fin 2) (Fin 1) (Fin 1) :=
  { sampleSbrpInstance with maxTravelTime := 1 }

/-- On `sampleSbrpInstanceCapTwo`, the full 2-student trip `Finset.univ = {0, 1}` is feasible
(`busTripTime ≤ 8`, `card = 2 ≤ 2`). -/
theorem isBusTripFeasible_sampleSbrpInstanceCapTwo_univ : IsBusTripFeasible
    sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver Finset.univ := by
  rw [isBusTripFeasible_iff]
  refine ⟨⟨0, Finset.mem_univ 0⟩, ?_, by simp [sampleSbrpInstanceCapTwo]⟩
  have hperm : List.Perm [(0 : Fin 2), 1] (Finset.univ : Finset (Fin 2)).toList :=
    perm_toList_iff.mpr ⟨by simp, fun b ↦ by fin_cases b <;> simp⟩
  have hdel : busTripDelay sampleSbrpInstanceCapTwo Finset.univ = 0 :=
    busTripDelay_eq_zero sampleSbrpInstanceCapTwo fun s _ ↦ by
      fin_cases s <;> simp [sampleSbrpInstanceCapTwo]
  calc busTripTime sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver Finset.univ
      ≤ openRouteCost (sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver)
          4 [1, 2] := by
        rw [busTripTime_def, hdel, add_zero]
        exact minOpenRouteCost_le_openRouteCost _ _ _ hperm
    _ = 8 := by simp [sampleRoadNetwork_roadTime]; norm_num
    _ ≤ sampleSbrpInstanceCapTwo.maxTravelTime := by
        change (8 : ℝ) ≤ 8; norm_num

/-- Separating witness (capacity off-by-one): `Finset.univ` is returned by
`busTripGenerationRepaired` on `sampleSbrpInstanceCapTwo`, but omitted by
`busTripGenerationLiteral`. -/
theorem sampleSbrpInstanceCapTwo_separates_repaired_from_literal :
    Finset.univ ∈ busTripGenerationRepaired
        (shareabilityGraph sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver)
        sampleSbrpInstanceCapTwo.maxTravelTime sampleSbrpInstanceCapTwo.capacity
        (busTripTime sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver) ∧
      Finset.univ ∉ busTripGenerationLiteral
        (shareabilityGraph sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver)
        sampleSbrpInstanceCapTwo.maxTravelTime sampleSbrpInstanceCapTwo.capacity
        (busTripTime sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver) := by
  refine ⟨(mem_busTripGenerationRepaired_iff sampleSbrpInstanceCapTwo
    isStronglyConnected_sampleRoadQuiver Finset.univ).mpr
    isBusTripFeasible_sampleSbrpInstanceCapTwo_univ, fun hmem ↦ ?_⟩
  have hcard1 := busTripGenerationLiteral_no_multi_of_cap_le_two
    (shareabilityGraph sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver)
    sampleSbrpInstanceCapTwo.maxTravelTime sampleSbrpInstanceCapTwo.capacity
    (by decide) (busTripTime sampleSbrpInstanceCapTwo isStronglyConnected_sampleRoadQuiver) hmem
  simp at hcard1

/-- Separating witness (unguarded singleton): on `sampleSbrpInstanceTightTime` (`t^{max} = 1`),
`{0}` is emitted by `busTripGenerationLiteral` even though `t_{1,4} = 8 > 1` and `{0}` is
infeasible and rejected by `busTripGenerationRepaired`. -/
theorem sampleSbrpInstanceTightTime_separates_literal_from_repaired :
    ({0} : Finset (Fin 2)) ∈ busTripGenerationLiteral
        (shareabilityGraph sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver)
        sampleSbrpInstanceTightTime.maxTravelTime sampleSbrpInstanceTightTime.capacity
        (busTripTime sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver) ∧
      ¬ IsBusTripFeasible sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver {0} ∧
      ({0} : Finset (Fin 2)) ∉ busTripGenerationRepaired
        (shareabilityGraph sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver)
        sampleSbrpInstanceTightTime.maxTravelTime sampleSbrpInstanceTightTime.capacity
        (busTripTime sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver) := by
  have hlit := singleton_mem_busTripGenerationLiteral
    (shareabilityGraph sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver)
    sampleSbrpInstanceTightTime.maxTravelTime sampleSbrpInstanceTightTime.capacity
    (busTripTime sampleSbrpInstanceTightTime isStronglyConnected_sampleRoadQuiver) (0 : Fin 2)
  have hnot_feas : ¬ IsBusTripFeasible sampleSbrpInstanceTightTime
      isStronglyConnected_sampleRoadQuiver {0} := by
    rw [isBusTripFeasible_singleton_iff]; rintro ⟨htime, -⟩
    have hdel : sampleSbrpInstanceTightTime.stopDelay
        (sampleSbrpInstanceTightTime.studentLoc 0) = 0 := by
      simp [sampleSbrpInstanceTightTime]
    rw [hdel, add_zero] at htime
    change sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver 1 4 ≤ 1 at htime
    rw [sampleRoadNetwork_roadTime] at htime; norm_num at htime
  exact ⟨hlit, hnot_feas, (mem_busTripGenerationRepaired_iff sampleSbrpInstanceTightTime
    isStronglyConnected_sampleRoadQuiver {0}).not.mpr hnot_feas⟩

end Note2Witness

end Papers.arxiv_2009_13468
