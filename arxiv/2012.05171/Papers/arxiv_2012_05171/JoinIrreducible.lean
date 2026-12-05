module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Irreducible
public import Papers.arxiv_2012_05171.Extensible

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Join-Irreducible Step Operators and the Lattice Germ Set

This module formalizes the first part of Section 4 of Serge Bouc, *"Germs in a poset"*
(`arXiv:2012.05171v1`), introducing the set $E = \mathrm{Irr}(T)$ of join-irreducible elements of
a finite lattice $T$, its meet-closure $\Lambda E$, the lower and upper step operators $r$ and
$\sigma$, their stabilization limits $r^\infty$ and $\sigma^\infty$, the canonical lattice germ
sets $G_T^\sharp$, $\widehat{G}_T$, and $G_T$, their disjoint union decompositions, and the germ
extensibility of $\mathrm{Irr}(T)$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.joinIrreducibleSet`,
  `Papers.arxiv_2012_05171.sup_joinIrreducibleSet_le_eq`,
  `Papers.arxiv_2012_05171.irrMeetClosure`,
  `Papers.arxiv_2012_05171.irrMeetClosure_iff_exists_subset`: the join-irreducible subset
  $E = \mathrm{Irr}(T)$, join generation of $T$ by $E$, and the meet-closure $\Lambda E$.
- `Papers.arxiv_2012_05171.irrLowerJoin`, `Papers.arxiv_2012_05171.irrUpperMeet`,
  `Papers.arxiv_2012_05171.irrLowerJoin_le_and_eq_iff`,
  `Papers.arxiv_2012_05171.le_irrUpperMeet_and_eq_iff`,
  `Papers.arxiv_2012_05171.isGermExtensible_joinIrreducible`: the step operators $r(t)$ and
  $\sigma(t)$, their fixed-point characterizations, and germ extensibility of $E$ in $T$.
- `Papers.arxiv_2012_05171.irrLowerJoinStabilize`, `Papers.arxiv_2012_05171.irrLowerJoinLimit`,
  `Papers.arxiv_2012_05171.irrLowerJoinLimit_eventually_const_and_isGLB`,
  `Papers.arxiv_2012_05171.irrUpperMeetStabilize`, `Papers.arxiv_2012_05171.irrUpperMeetLimit`,
  `Papers.arxiv_2012_05171.irrUpperMeetLimit_eventually_const_and_isLUB`: stabilization indices
  and limits $r^\infty(t)$ and $\sigma^\infty(t)$ as eventually constant infima and suprema.
- `Papers.arxiv_2012_05171.germSharpLatticeSet`, `Papers.arxiv_2012_05171.germHatLatticeSet`,
  `Papers.arxiv_2012_05171.germLatticeSet`,
  `Papers.arxiv_2012_05171.disjoint_joinIrreducibleSet_germSharpLatticeSet`,
  `Papers.arxiv_2012_05171.disjoint_irrMeetClosure_germHatLatticeSet`,
  `Papers.arxiv_2012_05171.germLatticeSet_eq_union`,
  `Papers.arxiv_2012_05171.germLatticeSet_disjoint_unions`: the lattice germ sets $G_T^\sharp$,
  $\widehat{G}_T$, and $G_T$, together with their disjoint decompositions.

## Source correspondence

- `main.tex` (Section 4, lines 651–665, `arXiv:2012.05171v1`):
  - Notation and properties of $\Lambda E$, $r$, $\sigma$, $r^\infty$, $\sigma^\infty$
    (lines 652–658): `Papers.arxiv_2012_05171.joinIrreducibleSet`,
    `Papers.arxiv_2012_05171.irrMeetClosure`, `Papers.arxiv_2012_05171.irrLowerJoin`,
    `Papers.arxiv_2012_05171.irrUpperMeet`, `Papers.arxiv_2012_05171.irrLowerJoinLimit`,
    `Papers.arxiv_2012_05171.irrUpperMeetLimit`,
    `Papers.arxiv_2012_05171.irrLowerJoin_le_and_eq_iff`,
    `Papers.arxiv_2012_05171.le_irrUpperMeet_and_eq_iff`,
    `Papers.arxiv_2012_05171.isGermExtensible_joinIrreducible`,
    `Papers.arxiv_2012_05171.irrLowerJoinLimit_eventually_const_and_isGLB`,
    `Papers.arxiv_2012_05171.irrUpperMeetLimit_eventually_const_and_isLUB`
  -  (lines 659–664): `Papers.arxiv_2012_05171.germSharpLatticeSet`,
    `Papers.arxiv_2012_05171.germHatLatticeSet`, `Papers.arxiv_2012_05171.germLatticeSet`,
    `Papers.arxiv_2012_05171.disjoint_joinIrreducibleSet_germSharpLatticeSet`,
    `Papers.arxiv_2012_05171.disjoint_irrMeetClosure_germHatLatticeSet`,
    `Papers.arxiv_2012_05171.germLatticeSet_eq_union`,
    `Papers.arxiv_2012_05171.germLatticeSet_disjoint_unions`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open Set

section JoinIrreducibleDef

/-- The set `E = \mathrm{Irr}(T)` of join-irreducible (`SupIrred`) elements of a
join-semilattice `T`. -/
def joinIrreducibleSet (T : Type*) [SemilatticeSup T] : Set T :=
  {t : T | SupIrred t}

/-- Definitional unfolding of `joinIrreducibleSet`. -/
theorem joinIrreducibleSet_def (T : Type*) [SemilatticeSup T] :
    joinIrreducibleSet T = {t : T | SupIrred t} := by rfl

@[simp, grind =]
lemma mem_joinIrreducibleSet_iff {T : Type*} [SemilatticeSup T] {t : T} :
    t ∈ joinIrreducibleSet T ↔ SupIrred t := by rfl

end JoinIrreducibleDef

section IrrMeetClosureDef

/-- The meet-closure `\Lambda E` of the join-irreducible elements `E = \mathrm{Irr}(T)` in a
finite bounded lattice `T`, consisting of all `t ∈ T` equal to the infimum of
`{e ∈ E | t ≤ e}`. -/
noncomputable def irrMeetClosure (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] : Set T :=
  {t : T | ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id = t}

/-- Definitional unfolding of `irrMeetClosure`. -/
theorem irrMeetClosure_def (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    irrMeetClosure T =
      {t : T | ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id = t} := by
  rfl

@[simp, grind =]
lemma mem_irrMeetClosure_iff {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] {t : T} :
    t ∈ irrMeetClosure T ↔
      ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id = t := by
  rfl

end IrrMeetClosureDef

section StepOperators

variable {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]

/-- Every element `t` of a finite bounded lattice `T` is the supremum of all join-irreducible
elements below `t`. -/
theorem sup_joinIrreducibleSet_le_eq (t : T) :
    ({e : T | e ∈ joinIrreducibleSet T ∧ e ≤ t}.toFinite.toFinset).sup id = t := by
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition t
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun e he ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
    exact he.2
  · refine Finset.sup_mono fun e he ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hs he, Finset.le_sup (f := id) he⟩

lemma le_irrMeetClosure_inf (t : T) :
    t ≤ ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id := by
  refine Finset.le_inf fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  exact he.2

lemma irrMeetClosure_iff_le {t : T} :
    t ∈ irrMeetClosure T ↔
      ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id ≤ t := by
  rw [mem_irrMeetClosure_iff]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (le_irrMeetClosure_inf t)⟩

/-- Characterization of `\Lambda E` as the set of elements of `T` equal to the meet (`inf`) of
some subset `B ⊆ \mathrm{Irr}(T)`. -/
theorem irrMeetClosure_iff_exists_subset {t : T} :
    t ∈ irrMeetClosure T ↔
      ∃ B : Set T, B ⊆ joinIrreducibleSet T ∧ (B.toFinite.toFinset).inf id = t := by
  refine ⟨fun ht ↦ ⟨{e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}, fun _ he ↦ he.1,
    mem_irrMeetClosure_iff.mp ht⟩, ?_⟩
  rintro ⟨B, hBE, rfl⟩
  refine irrMeetClosure_iff_le.mpr ?_
  refine Finset.inf_mono fun b hb ↦ ?_
  rw [Set.Finite.mem_toFinset] at hb
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨hBE hb, Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr hb)⟩

lemma joinIrreducibleSet_subset_irrMeetClosure :
    joinIrreducibleSet T ⊆ irrMeetClosure T := by
  intro e he
  refine irrMeetClosure_iff_le.mpr ?_
  refine Finset.inf_le (f := id) ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨he, le_rfl⟩

/-- The lower join-irreducible step operator `r(t) = \bigvee \{e \in \mathrm{Irr}(T) \mid e < t\}`
in a finite bounded lattice `T`. -/
noncomputable def irrLowerJoin (t : T) : T :=
  ({e : T | e ∈ joinIrreducibleSet T ∧ e < t}.toFinite.toFinset).sup id

/-- Definitional unfolding of `irrLowerJoin`. -/
theorem irrLowerJoin_def (t : T) :
    irrLowerJoin t =
      ({e : T | e ∈ joinIrreducibleSet T ∧ e < t}.toFinite.toFinset).sup id := by rfl

/-- The upper join-irreducible step operator `\sigma(t) = \bigwedge \{e \in \mathrm{Irr}(T) \mid
t < e\}` in a finite bounded lattice `T`. -/
noncomputable def irrUpperMeet (t : T) : T :=
  ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset).inf id

/-- Definitional unfolding of `irrUpperMeet`. -/
theorem irrUpperMeet_def (t : T) :
    irrUpperMeet t =
      ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset).inf id := by rfl

lemma irrLowerJoin_le (t : T) : irrLowerJoin t ≤ t := by
  rw [irrLowerJoin_def]
  refine Finset.sup_le fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  exact he.2.le

@[mono]
lemma irrLowerJoin_mono : Monotone (irrLowerJoin (T := T)) := by
  intro x y hxy
  rw [irrLowerJoin_def, irrLowerJoin_def]
  refine Finset.sup_mono fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
  exact ⟨he.1, he.2.trans_le hxy⟩

lemma irrLowerJoin_eq_self_iff (t : T) :
    irrLowerJoin t = t ↔ t ∉ joinIrreducibleSet T := by
  refine ⟨fun hEq ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [irrLowerJoin_def] at hEq
    rw [mem_joinIrreducibleSet_iff] at ht
    obtain ⟨e, heMem, heEq⟩ := SupIrred.finset_sup_eq ht hEq
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heMem
    exact lt_irrefl t (heEq ▸ heMem.2)
  · have hFin : ({e : T | e ∈ joinIrreducibleSet T ∧ e < t}.toFinite.toFinset) =
        ({e : T | e ∈ joinIrreducibleSet T ∧ e ≤ t}.toFinite.toFinset) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨he, het⟩ ↦ ⟨he, het.le⟩, fun ⟨he, het⟩ ↦ ⟨he, lt_of_le_of_ne het
        (fun hEq ↦ ht (hEq ▸ he))⟩⟩
    rw [irrLowerJoin_def, hFin, sup_joinIrreducibleSet_le_eq]

lemma irrLowerJoin_lt_of_mem {t : T} (ht : t ∈ joinIrreducibleSet T) :
    irrLowerJoin t < t :=
  lt_of_le_of_ne (irrLowerJoin_le t) fun hEq ↦ ((irrLowerJoin_eq_self_iff t).mp hEq) ht

lemma isGreatest_Iio_irrLowerJoin {t : T} (ht : t ∈ joinIrreducibleSet T) :
    IsGreatest (Set.Iio t) (irrLowerJoin t) := by
  refine ⟨irrLowerJoin_lt_of_mem ht, fun x hx ↦ ?_⟩
  rw [← sup_joinIrreducibleSet_le_eq x, irrLowerJoin_def]
  refine Finset.sup_le fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  refine Finset.le_sup (f := id) ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨he.1, he.2.trans_lt hx⟩

lemma le_irrLowerJoin_of_lt {x t : T} (ht : t ∈ joinIrreducibleSet T) (hxt : x < t) :
    x ≤ irrLowerJoin t :=
  (isGreatest_Iio_irrLowerJoin ht).2 hxt

/-- Properties of the lower step operator `r(t)`: `r(t) ≤ t`, `r(t) = t ↔ t ∉ \mathrm{Irr}(T)`,
and if `t ∈ \mathrm{Irr}(T)`, then `r(t)` is the greatest element of `]., t[_T`. -/
theorem irrLowerJoin_le_and_eq_iff (t : T) :
    irrLowerJoin t ≤ t ∧
      (irrLowerJoin t = t ↔ t ∉ joinIrreducibleSet T) ∧
      (t ∈ joinIrreducibleSet T → IsGreatest (Set.Iio t) (irrLowerJoin t)) :=
  ⟨irrLowerJoin_le t, irrLowerJoin_eq_self_iff t, fun ht ↦ isGreatest_Iio_irrLowerJoin ht⟩

lemma le_irrUpperMeet (t : T) : t ≤ irrUpperMeet t := by
  rw [irrUpperMeet_def]
  refine Finset.le_inf fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  exact he.2.le

@[mono]
lemma irrUpperMeet_mono : Monotone (irrUpperMeet (T := T)) := by
  intro x y hxy
  rw [irrUpperMeet_def, irrUpperMeet_def]
  refine Finset.inf_mono fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
  exact ⟨he.1, hxy.trans_lt he.2⟩

lemma irrUpperMeet_eq_self_of_mem_sdiff {t : T}
    (htL : t ∈ irrMeetClosure T) (htE : t ∉ joinIrreducibleSet T) :
    irrUpperMeet t = t := by
  have hFin : ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset) =
      ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, hte⟩ ↦ ⟨he, hte.le⟩, fun ⟨he, hte⟩ ↦ ⟨he, lt_of_le_of_ne hte
      (fun hEq ↦ htE (hEq.symm ▸ he))⟩⟩
  rw [irrUpperMeet_def, hFin]
  exact mem_irrMeetClosure_iff.mp htL

lemma notMem_joinIrreducibleSet_of_notMem_irrMeetClosure {t : T} (ht : t ∉ irrMeetClosure T) :
    t ∉ joinIrreducibleSet T :=
  fun htE ↦ ht (joinIrreducibleSet_subset_irrMeetClosure htE)

lemma lt_irrUpperMeet_of_notMem {t : T} (ht : t ∉ irrMeetClosure T) :
    t < irrUpperMeet t := by
  have htE := notMem_joinIrreducibleSet_of_notMem_irrMeetClosure ht
  have hFin : ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset) =
      ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, hte⟩ ↦ ⟨he, hte.le⟩, fun ⟨he, hte⟩ ↦ ⟨he, lt_of_le_of_ne hte
      (fun hEq ↦ htE (hEq.symm ▸ he))⟩⟩
  refine lt_of_le_of_ne (le_irrUpperMeet t) fun hEq ↦ ht ?_
  rw [mem_irrMeetClosure_iff, ← hFin, ← irrUpperMeet_def]
  exact hEq.symm

/-- Properties of the upper step operator `\sigma(t)`: `t ≤ \sigma(t)`, and `\sigma(t) = t` if
and only if either `t ∈ \Lambda E \setminus E`, or `t ∈ E` and `t = \bigwedge \{e ∈ E \mid
t < e\}`. -/
theorem le_irrUpperMeet_and_eq_iff (t : T) :
    t ≤ irrUpperMeet t ∧
      (irrUpperMeet t = t ↔
        (t ∈ irrMeetClosure T \ joinIrreducibleSet T) ∨
          (t ∈ joinIrreducibleSet T ∧
            ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset).inf id = t)) := by
  refine ⟨le_irrUpperMeet t, ⟨fun hEq ↦ ?_, ?_⟩⟩
  · by_cases htE : t ∈ joinIrreducibleSet T
    · exact Or.inr ⟨htE, irrUpperMeet_def t ▸ hEq⟩
    · refine Or.inl ⟨?_, htE⟩
      have hFin : ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset) =
          ({e : T | e ∈ joinIrreducibleSet T ∧ t < e}.toFinite.toFinset) := by
        ext e
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun ⟨he, hte⟩ ↦ ⟨he, lt_of_le_of_ne hte fun h ↦ htE (h.symm ▸ he)⟩,
          fun ⟨he, hte⟩ ↦ ⟨he, hte.le⟩⟩
      rw [mem_irrMeetClosure_iff, hFin, ← irrUpperMeet_def]
      exact hEq
  · rintro (⟨htL, htE⟩ | ⟨_, hInf⟩)
    · exact irrUpperMeet_eq_self_of_mem_sdiff htL htE
    · rw [irrUpperMeet_def]
      exact hInf

lemma exists_irrLowerJoin_iterate_eq (t : T) :
    ∃ k : ℕ, irrLowerJoin^[k + 1] t = irrLowerJoin^[k] t := by
  by_contra! hNe
  have hLt : ∀ k : ℕ, irrLowerJoin^[k + 1] t < irrLowerJoin^[k] t := fun k ↦
    lt_of_le_of_ne (by rw [Function.iterate_succ_apply']; exact irrLowerJoin_le _) (hNe k)
  have hAnti : StrictAnti (fun k : ℕ ↦ irrLowerJoin^[k] t) :=
    strictAnti_nat_of_succ_lt hLt
  exact not_injective_infinite_finite (fun k : ℕ ↦ irrLowerJoin^[k] t) hAnti.injective

/-- The stabilization index of `irrLowerJoin` starting at `t : T`. -/
noncomputable def irrLowerJoinStabilize (t : T) : ℕ := by
  classical
  exact Nat.find (exists_irrLowerJoin_iterate_eq t)

private lemma irrLowerJoinStabilize_spec (t : T) :
    irrLowerJoin^[irrLowerJoinStabilize t + 1] t = irrLowerJoin^[irrLowerJoinStabilize t] t := by
  classical
  exact Nat.find_spec (exists_irrLowerJoin_iterate_eq t)

private lemma irrLowerJoinStabilize_min {t : T} {i : ℕ} (hi : i < irrLowerJoinStabilize t) :
    irrLowerJoin^[i + 1] t ≠ irrLowerJoin^[i] t := by
  classical
  exact Nat.find_min (exists_irrLowerJoin_iterate_eq t) hi

/-- The stabilization limit `r^\infty(t)` of the decreasing sequence
`t ≥ r(t) ≥ r^2(t) ≥ \dots` in a finite bounded lattice `T`. -/
noncomputable def irrLowerJoinLimit (t : T) : T :=
  irrLowerJoin^[irrLowerJoinStabilize t] t

/-- Definitional unfolding of `irrLowerJoinLimit`. -/
theorem irrLowerJoinLimit_def (t : T) :
    irrLowerJoinLimit t = irrLowerJoin^[irrLowerJoinStabilize t] t := by rfl

lemma irrLowerJoinLimit_of_eq {t : T} (ht : irrLowerJoin t = t) :
    irrLowerJoinLimit t = t := by
  rw [irrLowerJoinLimit_def, Function.iterate_fixed ht]

lemma irrLowerJoin_irrLowerJoinLimit (t : T) :
    irrLowerJoin (irrLowerJoinLimit t) = irrLowerJoinLimit t := by
  rw [irrLowerJoinLimit_def, ← Function.iterate_succ_apply' irrLowerJoin]
  exact irrLowerJoinStabilize_spec t

lemma irrLowerJoinLimit_le (t : T) : irrLowerJoinLimit t ≤ t := by
  rw [irrLowerJoinLimit_def]
  induction irrLowerJoinStabilize t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (irrLowerJoin_le _).trans ih

lemma irrLowerJoinLimit_eq_iterate_of_le {t : T} {m : ℕ} (hm : irrLowerJoinStabilize t ≤ m) :
    irrLowerJoin^[m] t = irrLowerJoinLimit t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact (irrLowerJoinLimit_def t).symm
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih, irrLowerJoin_irrLowerJoinLimit]

lemma irrLowerJoin_iterate_antitone (t : T) :
    Antitone (fun k : ℕ ↦ irrLowerJoin^[k] t) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact irrLowerJoin_le (irrLowerJoin^[k] t)

/-- The decreasing iterate sequence `n ↦ r^n(t)` is eventually constant equal to `r^\infty(t)`,
which is the greatest lower bound (`IsGLB`) of `{r^n(t) \mid n ∈ ℕ}`. -/
theorem irrLowerJoinLimit_eventually_const_and_isGLB (t : T) :
    (∃ N : ℕ, ∀ n ≥ N, irrLowerJoin^[n] t = irrLowerJoinLimit t) ∧
      IsGLB (Set.range fun n : ℕ ↦ irrLowerJoin^[n] t) (irrLowerJoinLimit t) := by
  refine ⟨⟨irrLowerJoinStabilize t, fun _ hn ↦ irrLowerJoinLimit_eq_iterate_of_le hn⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    set m := max n (irrLowerJoinStabilize t)
    rw [← irrLowerJoinLimit_eq_iterate_of_le (le_max_right n (irrLowerJoinStabilize t))]
    exact irrLowerJoin_iterate_antitone t (le_max_left n (irrLowerJoinStabilize t))
  · exact fun _ hb ↦ hb ⟨irrLowerJoinStabilize t, (irrLowerJoinLimit_def t).symm⟩

@[mono]
lemma irrLowerJoinLimit_mono : Monotone (irrLowerJoinLimit (T := T)) := by
  intro x y hxy
  set m := max (irrLowerJoinStabilize x) (irrLowerJoinStabilize y)
  rw [← irrLowerJoinLimit_eq_iterate_of_le (le_max_left _ _),
    ← irrLowerJoinLimit_eq_iterate_of_le (le_max_right _ _)]
  exact irrLowerJoin_mono.iterate m hxy

lemma irrLowerJoinLimit_notMem_joinIrreducibleSet (t : T) :
    irrLowerJoinLimit t ∉ joinIrreducibleSet T :=
  (irrLowerJoin_eq_self_iff _).mp (irrLowerJoin_irrLowerJoinLimit t)

lemma irrLowerJoinLimit_eq_self_of_notMem {t : T} (ht : t ∉ joinIrreducibleSet T) :
    irrLowerJoinLimit t = t :=
  irrLowerJoinLimit_of_eq ((irrLowerJoin_eq_self_iff t).mpr ht)

@[simp]
lemma irrLowerJoinLimit_idem (t : T) :
    irrLowerJoinLimit (irrLowerJoinLimit t) = irrLowerJoinLimit t :=
  irrLowerJoinLimit_eq_self_of_notMem (irrLowerJoinLimit_notMem_joinIrreducibleSet t)

@[simp]
lemma irrLowerJoinLimit_irrLowerJoin (t : T) :
    irrLowerJoinLimit (irrLowerJoin t) = irrLowerJoinLimit t := by
  set m := max (irrLowerJoinStabilize (irrLowerJoin t)) (irrLowerJoinStabilize t)
  calc irrLowerJoinLimit (irrLowerJoin t)
      = irrLowerJoin^[m] (irrLowerJoin t) :=
        (irrLowerJoinLimit_eq_iterate_of_le (le_max_left _ _)).symm
    _ = irrLowerJoin^[m + 1] t := (Function.iterate_succ_apply irrLowerJoin m t).symm
    _ = irrLowerJoinLimit t :=
        irrLowerJoinLimit_eq_iterate_of_le ((le_max_right _ _).trans (Nat.le_succ m))

lemma irrLowerJoin_iterate_strictAnti {t : T} {i : ℕ} (hi : i < irrLowerJoinStabilize t) :
    irrLowerJoin^[i + 1] t < irrLowerJoin^[i] t := by
  have hLe : irrLowerJoin^[i + 1] t ≤ irrLowerJoin^[i] t := by
    rw [Function.iterate_succ_apply']
    exact irrLowerJoin_le _
  exact lt_of_le_of_ne hLe (irrLowerJoinStabilize_min hi)

lemma irrLowerJoin_iterate_mem_joinIrreducibleSet {t : T} {i : ℕ}
    (hi : i < irrLowerJoinStabilize t) :
    irrLowerJoin^[i] t ∈ joinIrreducibleSet T := by
  by_contra hNot
  have hEq : irrLowerJoin^[i + 1] t = irrLowerJoin^[i] t := by
    rw [Function.iterate_succ_apply']
    exact (irrLowerJoin_eq_self_iff _).mpr hNot
  exact (irrLowerJoin_iterate_strictAnti hi).ne hEq

lemma exists_irrUpperMeet_iterate_eq (t : T) :
    ∃ k : ℕ, irrUpperMeet^[k + 1] t = irrUpperMeet^[k] t := by
  by_contra! hNe
  have hLt : ∀ k : ℕ, irrUpperMeet^[k] t < irrUpperMeet^[k + 1] t := fun k ↦
    lt_of_le_of_ne (by rw [Function.iterate_succ_apply']; exact le_irrUpperMeet _) (hNe k).symm
  have hMono : StrictMono (fun k : ℕ ↦ irrUpperMeet^[k] t) :=
    strictMono_nat_of_lt_succ hLt
  exact not_injective_infinite_finite (fun k : ℕ ↦ irrUpperMeet^[k] t) hMono.injective

/-- The stabilization index of `irrUpperMeet` starting at `t : T`. -/
noncomputable def irrUpperMeetStabilize (t : T) : ℕ := by
  classical
  exact Nat.find (exists_irrUpperMeet_iterate_eq t)

private lemma irrUpperMeetStabilize_spec (t : T) :
    irrUpperMeet^[irrUpperMeetStabilize t + 1] t = irrUpperMeet^[irrUpperMeetStabilize t] t := by
  classical
  exact Nat.find_spec (exists_irrUpperMeet_iterate_eq t)

private lemma irrUpperMeetStabilize_min {t : T} {i : ℕ} (hi : i < irrUpperMeetStabilize t) :
    irrUpperMeet^[i + 1] t ≠ irrUpperMeet^[i] t := by
  classical
  exact Nat.find_min (exists_irrUpperMeet_iterate_eq t) hi

/-- The stabilization limit `\sigma^\infty(t)` of the increasing sequence
`t ≤ \sigma(t) ≤ \sigma^2(t) ≤ \dots` in a finite bounded lattice `T`. -/
noncomputable def irrUpperMeetLimit (t : T) : T :=
  irrUpperMeet^[irrUpperMeetStabilize t] t

/-- Definitional unfolding of `irrUpperMeetLimit`. -/
theorem irrUpperMeetLimit_def (t : T) :
    irrUpperMeetLimit t = irrUpperMeet^[irrUpperMeetStabilize t] t := by rfl

lemma irrUpperMeet_irrUpperMeetLimit (t : T) :
    irrUpperMeet (irrUpperMeetLimit t) = irrUpperMeetLimit t := by
  rw [irrUpperMeetLimit_def, ← Function.iterate_succ_apply' irrUpperMeet]
  exact irrUpperMeetStabilize_spec t

lemma le_irrUpperMeetLimit (t : T) : t ≤ irrUpperMeetLimit t := by
  rw [irrUpperMeetLimit_def]
  induction irrUpperMeetStabilize t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_irrUpperMeet _)

lemma irrUpperMeetLimit_eq_iterate_of_le {t : T} {m : ℕ} (hm : irrUpperMeetStabilize t ≤ m) :
    irrUpperMeet^[m] t = irrUpperMeetLimit t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact (irrUpperMeetLimit_def t).symm
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih, irrUpperMeet_irrUpperMeetLimit]

lemma irrUpperMeet_iterate_monotone (t : T) :
    Monotone (fun k : ℕ ↦ irrUpperMeet^[k] t) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact le_irrUpperMeet (irrUpperMeet^[k] t)

/-- The increasing iterate sequence `n ↦ \sigma^n(t)` is eventually constant equal to
`\sigma^\infty(t)`, which is the least upper bound (`IsLUB`) of `{\sigma^n(t) \mid n ∈ ℕ}`. -/
theorem irrUpperMeetLimit_eventually_const_and_isLUB (t : T) :
    (∃ N : ℕ, ∀ n ≥ N, irrUpperMeet^[n] t = irrUpperMeetLimit t) ∧
      IsLUB (Set.range fun n : ℕ ↦ irrUpperMeet^[n] t) (irrUpperMeetLimit t) := by
  refine ⟨⟨irrUpperMeetStabilize t, fun _ hn ↦ irrUpperMeetLimit_eq_iterate_of_le hn⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    set m := max n (irrUpperMeetStabilize t)
    rw [← irrUpperMeetLimit_eq_iterate_of_le (le_max_right n (irrUpperMeetStabilize t))]
    exact irrUpperMeet_iterate_monotone t (le_max_left n (irrUpperMeetStabilize t))
  · exact fun _ hb ↦ hb ⟨irrUpperMeetStabilize t, (irrUpperMeetLimit_def t).symm⟩

@[mono]
lemma irrUpperMeetLimit_mono : Monotone (irrUpperMeetLimit (T := T)) := by
  intro x y hxy
  set m := max (irrUpperMeetStabilize x) (irrUpperMeetStabilize y)
  rw [← irrUpperMeetLimit_eq_iterate_of_le (le_max_left _ _),
    ← irrUpperMeetLimit_eq_iterate_of_le (le_max_right _ _)]
  exact irrUpperMeet_mono.iterate m hxy

lemma irrUpperMeetLimit_of_eq {t : T} (ht : irrUpperMeet t = t) :
    irrUpperMeetLimit t = t := by
  rw [irrUpperMeetLimit_def, Function.iterate_fixed ht]

@[simp]
lemma irrUpperMeetLimit_idem (t : T) :
    irrUpperMeetLimit (irrUpperMeetLimit t) = irrUpperMeetLimit t :=
  irrUpperMeetLimit_of_eq (irrUpperMeet_irrUpperMeetLimit t)

@[simp]
lemma irrUpperMeetLimit_irrUpperMeet (t : T) :
    irrUpperMeetLimit (irrUpperMeet t) = irrUpperMeetLimit t := by
  set m := max (irrUpperMeetStabilize (irrUpperMeet t)) (irrUpperMeetStabilize t)
  calc irrUpperMeetLimit (irrUpperMeet t)
      = irrUpperMeet^[m] (irrUpperMeet t) :=
        (irrUpperMeetLimit_eq_iterate_of_le (le_max_left _ _)).symm
    _ = irrUpperMeet^[m + 1] t := (Function.iterate_succ_apply irrUpperMeet m t).symm
    _ = irrUpperMeetLimit t :=
        irrUpperMeetLimit_eq_iterate_of_le ((le_max_right _ _).trans (Nat.le_succ m))

lemma irrUpperMeetLimit_eq_self_of_mem_sdiff {t : T}
    (htL : t ∈ irrMeetClosure T) (htE : t ∉ joinIrreducibleSet T) :
    irrUpperMeetLimit t = t :=
  irrUpperMeetLimit_of_eq (irrUpperMeet_eq_self_of_mem_sdiff htL htE)

lemma irrUpperMeet_iterate_strictMono {t : T} {i : ℕ} (hi : i < irrUpperMeetStabilize t) :
    irrUpperMeet^[i] t < irrUpperMeet^[i + 1] t := by
  have hLe : irrUpperMeet^[i] t ≤ irrUpperMeet^[i + 1] t := by
    rw [Function.iterate_succ_apply']
    exact le_irrUpperMeet _
  exact lt_of_le_of_ne hLe (irrUpperMeetStabilize_min hi).symm

lemma one_le_irrUpperMeetStabilize_of_notMem {t : T} (ht : t ∉ irrMeetClosure T) :
    1 ≤ irrUpperMeetStabilize t := by
  by_contra! hLt
  have hk : irrUpperMeetStabilize t = 0 := Nat.lt_one_iff.mp hLt
  have hSpec := irrUpperMeetStabilize_spec t
  rw [hk] at hSpec
  exact (lt_irrUpperMeet_of_notMem ht).ne hSpec.symm

end StepOperators

section LatticeGermSets

variable (T : Type*) [Lattice T] [BoundedOrder T] [Finite T]

/-- The set `G_T^\sharp = \{t \in T \mid t = r^\infty(\sigma^\infty(t))\}` in a finite bounded
lattice `T`. -/
noncomputable def germSharpLatticeSet : Set T :=
  {t : T | t = irrLowerJoinLimit (irrUpperMeetLimit t)}

/-- Definitional unfolding of `germSharpLatticeSet`. -/
theorem germSharpLatticeSet_def :
    germSharpLatticeSet T =
      {t : T | t = irrLowerJoinLimit (irrUpperMeetLimit t)} := by rfl

/-- The set `\widehat{G}_T = G_T^\sharp \setminus \Lambda E` in a finite bounded lattice `T`. -/
noncomputable def germHatLatticeSet : Set T :=
  germSharpLatticeSet T \ irrMeetClosure T

/-- Definitional unfolding of `germHatLatticeSet`. -/
theorem germHatLatticeSet_def :
    germHatLatticeSet T = germSharpLatticeSet T \ irrMeetClosure T := by rfl

/-- The canonical lattice germ set `G_T = \mathrm{Irr}(T) \cup G_T^\sharp` in a finite bounded
lattice `T`. -/
noncomputable def germLatticeSet : Set T :=
  joinIrreducibleSet T ∪ germSharpLatticeSet T

/-- Definitional unfolding of `germLatticeSet`. -/
theorem germLatticeSet_def :
    germLatticeSet T = joinIrreducibleSet T ∪ germSharpLatticeSet T := by rfl

end LatticeGermSets

section LatticeGermProperties

variable {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]

@[simp, grind =]
lemma mem_germSharpLatticeSet_iff {t : T} :
    t ∈ germSharpLatticeSet T ↔ t = irrLowerJoinLimit (irrUpperMeetLimit t) := by rfl

@[simp, grind =]
lemma mem_germHatLatticeSet_iff {t : T} :
    t ∈ germHatLatticeSet T ↔ t ∈ germSharpLatticeSet T ∧ t ∉ irrMeetClosure T := by rfl

@[simp, grind =]
lemma mem_germLatticeSet_iff {t : T} :
    t ∈ germLatticeSet T ↔ t ∈ joinIrreducibleSet T ∨ t ∈ germSharpLatticeSet T := by rfl

/-- In a finite bounded lattice `T`, `\mathrm{Irr}(T)` and `G_T^\sharp` are disjoint. -/
theorem disjoint_joinIrreducibleSet_germSharpLatticeSet :
    Disjoint (joinIrreducibleSet T) (germSharpLatticeSet T) := by
  rw [Set.disjoint_left]
  intro t htE htSharp
  rw [mem_germSharpLatticeSet_iff] at htSharp
  have hNot := irrLowerJoinLimit_notMem_joinIrreducibleSet (irrUpperMeetLimit t)
  exact hNot (htSharp ▸ htE)

/-- In a finite bounded lattice `T`, `\Lambda E` and `\widehat{G}_T` are disjoint. -/
theorem disjoint_irrMeetClosure_germHatLatticeSet :
    Disjoint (irrMeetClosure T) (germHatLatticeSet T) :=
  Set.disjoint_left.mpr fun _ hx h ↦ (mem_germHatLatticeSet_iff.mp h).2 hx

lemma irrMeetClosure_sdiff_joinIrreducibleSet_subset_germSharpLatticeSet :
    irrMeetClosure T \ joinIrreducibleSet T ⊆ germSharpLatticeSet T := by
  intro t ⟨htL, htE⟩
  rw [mem_germSharpLatticeSet_iff, irrUpperMeetLimit_eq_self_of_mem_sdiff htL htE,
    irrLowerJoinLimit_eq_self_of_notMem htE]

lemma irrMeetClosure_subset_germLatticeSet :
    irrMeetClosure T ⊆ germLatticeSet T := by
  intro t htL
  rw [mem_germLatticeSet_iff]
  by_cases htE : t ∈ joinIrreducibleSet T
  · exact Or.inl htE
  · exact Or.inr (irrMeetClosure_sdiff_joinIrreducibleSet_subset_germSharpLatticeSet ⟨htL, htE⟩)

/-- Disjoint decomposition `G_T = \Lambda E \cup \widehat{G}_T` in a finite bounded lattice `T`. -/
theorem germLatticeSet_eq_union :
    germLatticeSet T = irrMeetClosure T ∪ germHatLatticeSet T := by
  refine Set.Subset.antisymm ?_ (Set.union_subset irrMeetClosure_subset_germLatticeSet ?_)
  · intro t ht
    rw [mem_germLatticeSet_iff] at ht
    rcases ht with htE | htSharp
    · exact Or.inl (joinIrreducibleSet_subset_irrMeetClosure htE)
    · by_cases htL : t ∈ irrMeetClosure T
      · exact Or.inl htL
      · exact Or.inr (mem_germHatLatticeSet_iff.mpr ⟨htSharp, htL⟩)
  · rw [germHatLatticeSet_def, germLatticeSet_def]
    exact Set.sdiff_subset.trans Set.subset_union_right

lemma irrUpperMeet_iterate_mem_joinIrreducibleSet_of_mem_germHatLatticeSet
    {t : T} (ht : t ∈ germHatLatticeSet T) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ irrUpperMeetStabilize t) :
    irrUpperMeet^[i] t ∈ joinIrreducibleSet T := by
  obtain ⟨htSharp, htNotL⟩ := mem_germHatLatticeSet_iff.mp ht
  by_contra hNot
  have hFix := irrLowerJoinLimit_eq_self_of_notMem hNot
  have hLeLim : irrUpperMeet^[i] t ≤ irrUpperMeetLimit t :=
    irrUpperMeetLimit_def t ▸ irrUpperMeet_iterate_monotone t hi2
  have hLeT : irrUpperMeet^[i] t ≤ t := by
    calc irrUpperMeet^[i] t = irrLowerJoinLimit (irrUpperMeet^[i] t) := hFix.symm
      _ ≤ irrLowerJoinLimit (irrUpperMeetLimit t) := irrLowerJoinLimit_mono hLeLim
      _ = t := (mem_germSharpLatticeSet_iff.mp htSharp).symm
  have hN1 := one_le_irrUpperMeetStabilize_of_notMem htNotL
  exact not_lt_of_ge hLeT ((irrUpperMeet_iterate_strictMono hN1).trans_le
    (irrUpperMeet_iterate_monotone t hi1))

lemma irrLowerJoin_irrUpperMeet_iterate_of_mem_germHatLatticeSet
    {t : T} (ht : t ∈ germHatLatticeSet T) {i : ℕ} (hi : i < irrUpperMeetStabilize t) :
    irrLowerJoin (irrUpperMeet^[i + 1] t) = irrUpperMeet^[i] t := by
  obtain ⟨htSharp, _⟩ := mem_germHatLatticeSet_iff.mp ht
  have hIrr := irrUpperMeet_iterate_mem_joinIrreducibleSet_of_mem_germHatLatticeSet ht
    (Nat.succ_pos i) hi
  have hStrict := irrUpperMeet_iterate_strictMono hi
  have hGreatest := isGreatest_Iio_irrLowerJoin hIrr
  refine le_antisymm ?_ (hGreatest.2 hStrict)
  by_contra hNotLe
  have hLt := lt_of_le_of_ne (hGreatest.2 hStrict) (fun hEq ↦ hNotLe hEq.ge)
  set y := irrLowerJoin (irrUpperMeet^[i + 1] t)
  by_cases hyE : y ∈ joinIrreducibleSet T
  · have hLeY : irrUpperMeet^[i + 1] t ≤ y := by
      rw [Function.iterate_succ_apply', irrUpperMeet_def]
      exact Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨hyE, hLt⟩)
    exact not_lt_of_ge hLeY hGreatest.1
  · have hLeLim : y ≤ irrUpperMeetLimit t :=
      irrUpperMeetLimit_def t ▸ hGreatest.1.le.trans (irrUpperMeet_iterate_monotone t hi)
    have hLeT : y ≤ t := by
      calc y = irrLowerJoinLimit y := (irrLowerJoinLimit_eq_self_of_notMem hyE).symm
        _ ≤ irrLowerJoinLimit (irrUpperMeetLimit t) := irrLowerJoinLimit_mono hLeLim
        _ = t := (mem_germSharpLatticeSet_iff.mp htSharp).symm
    exact not_lt_of_ge (hLeT.trans (irrUpperMeet_iterate_monotone t (Nat.zero_le i))) hLt

/-- In a finite bounded lattice `T`, the subset `E = \mathrm{Irr}(T)` of join-irreducible
elements is germ extensible in `T`. -/
theorem isGermExtensible_joinIrreducible :
    IsGermExtensible (joinIrreducibleSet T) := by
  refine isGermExtensible_iff.mpr fun r _ ↦ lt_of_le_of_lt ?_ (irrLowerJoin_lt_of_mem r.2)
  rw [irrLowerJoin_def]
  refine Finset.sup_le fun u hu ↦ Finset.le_sup (f := id) ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
  exact ⟨u.2, hu⟩

end LatticeGermProperties

/-- Disjoint decompositions of `G_T` in a finite bounded lattice `T`:
`G_T = E \sqcup G_T^\sharp`, `G_T = \Lambda E \sqcup \widehat{G}_T`, and
`G_T = E \sqcup (\Lambda E \setminus E) \sqcup \widehat{G}_T` with pairwise disjoint summands. -/
theorem germLatticeSet_disjoint_unions (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    (germLatticeSet T = joinIrreducibleSet T ∪ germSharpLatticeSet T ∧
      Disjoint (joinIrreducibleSet T) (germSharpLatticeSet T)) ∧
    (germLatticeSet T = irrMeetClosure T ∪ germHatLatticeSet T ∧
      Disjoint (irrMeetClosure T) (germHatLatticeSet T)) ∧
    (germLatticeSet T =
        joinIrreducibleSet T ∪ (irrMeetClosure T \ joinIrreducibleSet T) ∪ germHatLatticeSet T ∧
      Disjoint (joinIrreducibleSet T) (irrMeetClosure T \ joinIrreducibleSet T) ∧
      Disjoint (joinIrreducibleSet T) (germHatLatticeSet T) ∧
      Disjoint (irrMeetClosure T \ joinIrreducibleSet T) (germHatLatticeSet T)) := by
  refine ⟨⟨germLatticeSet_def T, disjoint_joinIrreducibleSet_germSharpLatticeSet⟩,
    ⟨germLatticeSet_eq_union, disjoint_irrMeetClosure_germHatLatticeSet⟩,
    ?_, disjoint_sdiff_self_right, ?_, ?_⟩
  · rw [Set.union_sdiff_cancel joinIrreducibleSet_subset_irrMeetClosure]
    exact germLatticeSet_eq_union
  · rw [germHatLatticeSet_def]
    exact disjoint_joinIrreducibleSet_germSharpLatticeSet.mono_right Set.sdiff_subset
  · exact disjoint_irrMeetClosure_germHatLatticeSet.mono_left Set.sdiff_subset

end Papers.arxiv_2012_05171
