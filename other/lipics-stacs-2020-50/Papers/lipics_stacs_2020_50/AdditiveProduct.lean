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

public import Papers.lipics_stacs_2020_50.IharaBass
public import Papers.lipics_stacs_2020_50.OperatorTheory
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Additive Products of Two-Eigenvalue Atoms (Section E.1–E.2)

This module formalizes Section E.1 and Section E.2 of Mohanty–O'Donnell–Paredes (STACS 2020):

* `TreeVertex`: vertices of the infinite additive product `X = A_1 ⊕ ... ⊕ A_c` rooted at variable
  type `i₀`, represented as reduced nomadic step lists, with involutive atom moves `moveInAtom`.
* `treeSphere`, `treePathWeight`, `sum_treePathWeight_sq_sphere` (**Lemma 49**), and
  `card_treeNeighbors_eq` (**Corollary 50**).
* `treeAtomOp`, `treeAdjOp` (`A_X`), `TreeDart`, and `treeNomadicOp` (`B_X`) on `ℓ²` spaces.
* `spectralRadius_treeNomadicOp_le` (**Lemma 51**): `ρ(B_X) ≤ √α_gr`, proved cleanly via the
  exact 1-step decomposition `B_X = B_up + B_side + B_down` with vanishing products
  `(B_side + B_down) * B_up = 0` and `(B_side + B_down) * B_side = 0`.
* `isApproxEigenvalue_treeNomadicOp_of_deformed` (**Lemma 52**): approximate eigenvalue transfer
  from `Q_t` to `B_X - t I` for `t ≠ -λ₁, -λ₂`.
* `spectrum_treeAdjOp_subset` (**Theorem 47(1)**, under the sharp multiplicity threshold
  `-λ₂ ≤ (c - 1) λ₁` and `λ₁ ≤ (c - 1) (-λ₂)`).
* `truncatedWitnessVec` and `re_inner_truncatedWitnessVec_eq` (**Eq. (11)**): exact closed-form
  Rayleigh quotient for the radius-`L` unit vector `g_L`, yielding **Lemma 53** and
  **Theorem 47(2)** (`λ₁ + λ₂ ± r_X ∈ Spec(A_X)`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators ComplexInnerProductSpace

/-! ### Vertices, atom moves, and spheres of the infinite additive product `X` -/

/-- A vertex of the infinite additive product `X = A_1 ⊕ ... ⊕ A_c` rooted at variable type `i₀`,
represented by the unique reduced sequence of nomadic steps `(j_k, i_{k+1})` from the root. -/
@[ext]
structure TreeVertex (r c : ℕ) (i₀ : Fin r) where
  /-- Sequence of nomadic steps `(constraint group, next variable type)` from the root. -/
  steps : List (Fin c × Fin r)
  /-- Successive steps use distinct constraint groups. -/
  nomadic : ∀ (k : ℕ) (hk : k + 1 < steps.length),
    (steps[k]'(by omega)).1 ≠ (steps[k + 1]'hk).1
  /-- Each step moves to a variable type distinct from the previous vertex's type. -/
  ne_prev : ∀ (k : ℕ) (hk : k < steps.length),
    (steps[k]'hk).2 ≠ (if k = 0 then i₀ else (steps[k - 1]'(by omega)).2)

instance instDecidableEqTreeVertex (r c : ℕ) (i₀ : Fin r) : DecidableEq (TreeVertex r c i₀) :=
  fun u v ↦ decidable_of_iff (u.steps = v.steps) ⟨TreeVertex.ext, congr_arg TreeVertex.steps⟩

/-- The root vertex of `TreeVertex r c i₀`. -/
def TreeVertex.root (r c : ℕ) (i₀ : Fin r) : TreeVertex r c i₀ where
  steps := []
  nomadic := fun _ hk ↦ by simp at hk
  ne_prev := fun _ hk ↦ by simp at hk

instance instNonemptyTreeVertex (r c : ℕ) (i₀ : Fin r) : Nonempty (TreeVertex r c i₀) :=
  ⟨TreeVertex.root r c i₀⟩

/-- Distance `d(root, v)` of a vertex from the root (measured in nomadic steps). -/
def TreeVertex.depth {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) : ℕ :=
  v.steps.length

/-- Variable type `∈ Fin r` of a vertex in `TreeVertex r c i₀`. -/
def TreeVertex.varType {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) : Fin r :=
  match v.steps.getLast? with
  | none => i₀
  | some (_, i) => i

/-- The constraint group of the last step reaching `v`, or `none` at the root. -/
def TreeVertex.lastGroup? {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) : Option (Fin c) :=
  v.steps.getLast?.map Prod.fst

/-- Parent of `v` towards the root (dropping the last step; fixes the root). -/
def TreeVertex.parent {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) : TreeVertex r c i₀ where
  steps := v.steps.dropLast
  nomadic := fun k hk ↦ by
    rw [List.length_dropLast] at hk
    have h1 : v.steps.dropLast[k]'(by rw [List.length_dropLast]; omega) =
        v.steps[k]'(by omega) := List.getElem_dropLast _
    have h2 : v.steps.dropLast[k + 1]'(by rw [List.length_dropLast]; omega) =
        v.steps[k + 1]'(by omega) := List.getElem_dropLast _
    rw [h1, h2]
    exact v.nomadic k (by omega)
  ne_prev := fun k hk ↦ by
    rw [List.length_dropLast] at hk
    have h1 : v.steps.dropLast[k]'(by rw [List.length_dropLast]; omega) =
        v.steps[k]'(by omega) := List.getElem_dropLast _
    rw [h1]
    split_ifs with hk0
    · simpa [hk0] using v.ne_prev k (by omega)
    · have h2 : v.steps.dropLast[k - 1]'(by rw [List.length_dropLast]; omega) =
          v.steps[k - 1]'(by omega) := List.getElem_dropLast _
      rw [h2]
      simpa [hk0] using v.ne_prev k (by omega)

@[simp]
theorem TreeVertex.root_steps {r c : ℕ} {i₀ : Fin r} :
    (TreeVertex.root r c i₀).steps = [] := by
  unfold TreeVertex.root; rfl

@[simp]
theorem TreeVertex.root_depth {r c : ℕ} {i₀ : Fin r} :
    (TreeVertex.root r c i₀).depth = 0 := by
  unfold TreeVertex.depth TreeVertex.root; rfl

@[simp]
theorem TreeVertex.root_varType {r c : ℕ} {i₀ : Fin r} :
    (TreeVertex.root r c i₀).varType = i₀ := by
  unfold TreeVertex.varType TreeVertex.root; rfl

@[simp]
theorem TreeVertex.root_lastGroup? {r c : ℕ} {i₀ : Fin r} :
    (TreeVertex.root r c i₀).lastGroup? = none := by
  unfold TreeVertex.lastGroup? TreeVertex.root; rfl

theorem TreeVertex.eq_root_iff_depth_zero {r c : ℕ} {i₀ : Fin r} {v : TreeVertex r c i₀} :
    v = TreeVertex.root r c i₀ ↔ v.depth = 0 := by
  constructor
  · rintro rfl; exact TreeVertex.root_depth
  · intro h
    exact TreeVertex.ext (List.eq_nil_of_length_eq_zero h)

/-- Characterization of `List.getLast? = some x` via indexing the last element. -/
theorem getLast?_eq_some_iff_getElem {α : Type*} (l : List α) (x : α) :
    l.getLast? = some x ↔ ∃ h : 0 < l.length, l[l.length - 1]'(by omega) = x := by
  cases l with
  | nil => simp
  | cons a tl =>
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tl), List.getLast_eq_getElem]
      simp

/-- Append one nomadic step `(j, i')` to `v` when `v.lastGroup? ≠ some j` and `i' ≠ v.varType`. -/
def TreeVertex.snoc {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    TreeVertex r c i₀ where
  steps := v.steps ++ [(j, i')]
  nomadic := fun k hk ↦ by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hk' : k + 1 < v.steps.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk']
      exact v.nomadic k hk'
    · have hk_eq : k + 1 = v.steps.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx : k + 1 - v.steps.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      intro heq
      apply hj
      unfold TreeVertex.lastGroup?
      have hpos : 0 < v.steps.length := by omega
      have hlast : v.steps.getLast? = some (v.steps[v.steps.length - 1]'(by omega)) :=
        (getLast?_eq_some_iff_getElem v.steps _).mpr ⟨hpos, rfl⟩
      rw [hlast, Option.map_some]
      congr 1
      have hkeq : v.steps.length - 1 = k := by omega
      simpa [hkeq] using heq
  ne_prev := fun k hk ↦ by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hk' : k < v.steps.length
    · rw [List.getElem_append_left hk']
      split_ifs with hk0
      · simpa [hk0] using v.ne_prev k hk'
      · rw [List.getElem_append_left (by omega)]
        simpa [hk0] using v.ne_prev k hk'
    · have hk_eq : k = v.steps.length := by omega
      rw [List.getElem_append_right (by omega)]
      have hidx : k - v.steps.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      split_ifs with hk0
      · have hnil : v.steps = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [TreeVertex.varType, hnil] using hi
      · rw [List.getElem_append_left (by omega)]
        have hpos : 0 < v.steps.length := by omega
        have hlast : v.steps.getLast? = some (v.steps[v.steps.length - 1]'(by omega)) :=
          (getLast?_eq_some_iff_getElem v.steps _).mpr ⟨hpos, rfl⟩
        have hvt : v.varType = (v.steps[k - 1]'(by omega)).2 := by
          unfold TreeVertex.varType
          rw [hlast]
          have hkeq : v.steps.length - 1 = k - 1 := by omega
          simp [hkeq]
        rwa [← hvt]

@[simp]
theorem TreeVertex.snoc_steps {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    (v.snoc j i' hj hi).steps = v.steps ++ [(j, i')] := by
  unfold TreeVertex.snoc; rfl

@[simp]
theorem TreeVertex.snoc_depth {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    (v.snoc j i' hj hi).depth = v.depth + 1 := by
  simp [TreeVertex.depth, TreeVertex.snoc]

@[simp]
theorem TreeVertex.snoc_varType {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    (v.snoc j i' hj hi).varType = i' := by
  simp [TreeVertex.varType, TreeVertex.snoc]

@[simp]
theorem TreeVertex.snoc_lastGroup? {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    (v.snoc j i' hj hi).lastGroup? = some j := by
  simp [TreeVertex.lastGroup?, TreeVertex.snoc]

@[simp]
theorem TreeVertex.parent_snoc {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    (v.snoc j i' hj hi).parent = v := by
  ext
  simp [TreeVertex.parent, TreeVertex.snoc]

theorem TreeVertex.parent_lastGroup?_ne {r c : ℕ} {i₀ : Fin r} {v : TreeVertex r c i₀}
    {j : Fin c} (hj : v.lastGroup? = some j) :
    v.parent.lastGroup? ≠ some j := by
  intro hpar
  unfold TreeVertex.lastGroup? at hj hpar
  obtain ⟨p, hp⟩ : ∃ p, v.steps.getLast? = some p := by
    cases h : v.steps.getLast? with
    | none => simp [h] at hj
    | some p => exact ⟨p, rfl⟩
  have hp1 : p.1 = j := by simpa [hp] using hj
  obtain ⟨hpos, hp_eq⟩ := (getLast?_eq_some_iff_getElem v.steps p).mp hp
  obtain ⟨q, hq⟩ : ∃ q, v.steps.dropLast.getLast? = some q := by
    cases h : v.steps.dropLast.getLast? with
    | none => simp [TreeVertex.parent, h] at hpar
    | some q => exact ⟨q, rfl⟩
  have hq1 : q.1 = j := by simpa [TreeVertex.parent, hq] using hpar
  obtain ⟨hpos_d, hq_eq⟩ := (getLast?_eq_some_iff_getElem v.steps.dropLast q).mp hq
  rw [List.length_dropLast] at hpos_d
  have hq_step : v.steps[v.steps.length - 2]'(by omega) = q := by
    have hdl : v.steps.dropLast[v.steps.dropLast.length - 1]'(by omega) =
        v.steps[v.steps.dropLast.length - 1]'(by rw [List.length_dropLast]; omega) :=
      List.getElem_dropLast _
    have hidx : v.steps.dropLast.length - 1 = v.steps.length - 2 := by
      rw [List.length_dropLast]; omega
    have hq' := hdl.symm.trans hq_eq
    convert hq' using 2
    exact hidx.symm
  have hnom := v.nomadic (v.steps.length - 2) (by omega)
  have hidx2 : v.steps.length - 2 + 1 = v.steps.length - 1 := by omega
  simp only [hidx2] at hnom
  rw [hq_step, hp_eq, hq1, hp1] at hnom
  exact hnom rfl

theorem TreeVertex.eq_snoc_parent {r c : ℕ} {i₀ : Fin r} {v : TreeVertex r c i₀}
    {j : Fin c} (hj : v.lastGroup? = some j) :
    ∃ (hj' : v.parent.lastGroup? ≠ some j) (hi' : v.varType ≠ v.parent.varType),
      v = v.parent.snoc j v.varType hj' hi' := by
  have hj' : v.parent.lastGroup? ≠ some j := v.parent_lastGroup?_ne hj
  obtain ⟨p, hp⟩ : ∃ p, v.steps.getLast? = some p := by
    cases h : v.steps.getLast? with
    | none => simp [TreeVertex.lastGroup?, h] at hj
    | some p => exact ⟨p, rfl⟩
  have hp1 : p.1 = j := by simpa [TreeVertex.lastGroup?, hp] using hj
  have hp2 : p.2 = v.varType := by simp [TreeVertex.varType, hp]
  obtain ⟨hpos, hp_eq⟩ := (getLast?_eq_some_iff_getElem v.steps p).mp hp
  have hsteps : v.steps = v.steps.dropLast ++ [(j, v.varType)] := by
    have hne : v.steps ≠ [] := List.ne_nil_of_length_pos hpos
    have hlast : v.steps.getLast hne = p := by
      rw [List.getLast?_eq_some_getLast hne] at hp
      exact Option.some.inj hp
    have hdl := List.dropLast_append_getLast hne
    rw [hlast] at hdl
    have hpair : p = (j, v.varType) := Prod.ext hp1 hp2
    rw [hpair] at hdl
    exact hdl.symm
  have hi' : v.varType ≠ v.parent.varType := by
    have hnp := v.ne_prev (v.steps.length - 1) (by omega)
    rw [hp_eq, hp2] at hnp
    by_cases h1 : v.steps.length - 1 = 0
    · have hdl : v.steps.dropLast = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_dropLast]; omega
      have hvt : v.parent.varType = i₀ := by simp [TreeVertex.varType, TreeVertex.parent, hdl]
      rw [hvt]
      simpa [h1] using hnp
    · have hpos_d : 0 < v.steps.dropLast.length := by rw [List.length_dropLast]; omega
      have hdl_last : v.steps.dropLast.getLast? =
          some (v.steps.dropLast[v.steps.dropLast.length - 1]'(by omega)) :=
        (getLast?_eq_some_iff_getElem _ _).mpr ⟨hpos_d, rfl⟩
      have hvt : v.parent.varType = (v.steps[v.steps.length - 1 - 1]'(by omega)).2 := by
        unfold TreeVertex.varType
        dsimp only [TreeVertex.parent]
        rw [hdl_last]
        have hdl : v.steps.dropLast[v.steps.dropLast.length - 1]'(by omega) =
            v.steps[v.steps.dropLast.length - 1]'(by rw [List.length_dropLast]; omega) :=
          List.getElem_dropLast _
        rw [hdl]
        dsimp only
        have hstep_eq : v.steps[v.steps.dropLast.length - 1]'(by rw [List.length_dropLast]; omega) =
            v.steps[v.steps.length - 1 - 1]'(by omega) := by
          congr 1; rw [List.length_dropLast]
        rw [hstep_eq]
      rw [hvt]
      simpa [h1] using hnp
  exact ⟨hj', hi', TreeVertex.ext hsteps⟩

/-- Move inside the `j`-atom incident to `v` to the unique vertex of variable type `i'`. -/
def TreeVertex.moveInAtom {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) : TreeVertex r c i₀ :=
  if hi : i' = v.varType then
    v
  else if hj : v.lastGroup? = some j then
    if hpar : i' = v.parent.varType then
      v.parent
    else
      v.parent.snoc j i' (v.parent_lastGroup?_ne hj) hpar
  else
    v.snoc j i' hj hi

@[simp]
theorem TreeVertex.moveInAtom_self {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) (j : Fin c) :
    v.moveInAtom j v.varType = v := by
  simp [TreeVertex.moveInAtom]

@[simp]
theorem TreeVertex.varType_moveInAtom {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) : (v.moveInAtom j i').varType = i' := by
  unfold TreeVertex.moveInAtom
  split_ifs with hi hj hpar
  · exact hi.symm
  · exact hpar.symm
  · exact TreeVertex.snoc_varType _ _ _ _ _
  · exact TreeVertex.snoc_varType _ _ _ _ _

theorem TreeVertex.moveInAtom_moveInAtom {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i₁ i₂ : Fin r) :
    (v.moveInAtom j i₁).moveInAtom j i₂ = v.moveInAtom j i₂ := by
  by_cases h1 : i₁ = v.varType
  · subst h1; simp
  · by_cases hj : v.lastGroup? = some j
    · obtain ⟨hj_par, hi_par, hv_eq⟩ := v.eq_snoc_parent hj
      by_cases hp1 : i₁ = v.parent.varType
      · have hm1 : v.moveInAtom j i₁ = v.parent := by
          simp [TreeVertex.moveInAtom, hj, hp1, hi_par.symm]
        rw [hm1]
        unfold TreeVertex.moveInAtom
        by_cases h2 : i₂ = v.varType
        · subst h2
          simp only [hi_par, ↓reduceDIte, hj_par]
          exact hv_eq.symm
        · by_cases hp2 : i₂ = v.parent.varType
          · simp [hj, hp2, hi_par.symm]
          · simp [h2, hj, hp2, hj_par]
      · have hm1 : v.moveInAtom j i₁ = v.parent.snoc j i₁ hj_par hp1 := by
          simp [TreeVertex.moveInAtom, h1, hj, hp1]
        rw [hm1]
        unfold TreeVertex.moveInAtom
        by_cases h2 : i₂ = v.varType
        · subst h2
          have hne2 : v.varType ≠ i₁ := Ne.symm h1
          simp only [TreeVertex.snoc_varType, hne2, ↓reduceDIte, TreeVertex.snoc_lastGroup?,
            TreeVertex.parent_snoc, hi_par]
          exact hv_eq.symm
        · by_cases h12 : i₂ = i₁
          · subst h12
            simp [h1, hj, hp1]
          · by_cases hp2 : i₂ = v.parent.varType
            · simp [hj, hp2, hi_par.symm, Ne.symm hp1]
            · simp [h2, hj, h12, hp2]
    · have hm1 : v.moveInAtom j i₁ = v.snoc j i₁ hj h1 := by
        simp [TreeVertex.moveInAtom, h1, hj]
      rw [hm1]
      unfold TreeVertex.moveInAtom
      by_cases h2 : i₂ = v.varType
      · subst h2
        have hne2 : v.varType ≠ i₁ := Ne.symm h1
        simp [hne2]
      · by_cases h12 : i₂ = i₁
        · subst h12
          simp [h1, hj]
        · simp [h2, h12, hj]

theorem TreeVertex.moveInAtom_eq_iff {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i₁ i₂ : Fin r) :
    v.moveInAtom j i₁ = v.moveInAtom j i₂ ↔ i₁ = i₂ := by
  constructor
  · intro h
    have := congr_arg TreeVertex.varType h
    simpa using this
  · rintro rfl; rfl

theorem TreeVertex.moveInAtom_symm {r c : ℕ} {i₀ : Fin r} {u v : TreeVertex r c i₀} {j : Fin c}
    (h : u.moveInAtom j v.varType = v) : v.moveInAtom j u.varType = u := by
  rw [← h, TreeVertex.moveInAtom_moveInAtom, TreeVertex.moveInAtom_self]

theorem TreeVertex.moveInAtom_of_ne_lastGroup {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    v.moveInAtom j i' = v.snoc j i' hj hi := by
  simp [TreeVertex.moveInAtom, hi, hj]

theorem TreeVertex.moveInAtom_parent {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (hj : v.lastGroup? = some j) :
    v.moveInAtom j v.parent.varType = v.parent := by
  obtain ⟨_, hi_par, _⟩ := v.eq_snoc_parent hj
  simp [TreeVertex.moveInAtom, hj, hi_par.symm]

theorem TreeVertex.moveInAtom_sibling {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? = some j) (hi : i' ≠ v.varType)
    (hpar : i' ≠ v.parent.varType) :
    v.moveInAtom j i' = v.parent.snoc j i' (v.parent_lastGroup?_ne hj) hpar := by
  simp [TreeVertex.moveInAtom, hi, hj, hpar]

/-- The involutive bijection `(u, i') ↦ (u.moveInAtom j i', u.varType)` on `TreeVertex × Fin r`. -/
def swapAtomEquiv (r c : ℕ) (i₀ : Fin r) (j : Fin c) :
    (TreeVertex r c i₀ × Fin r) ≃ (TreeVertex r c i₀ × Fin r) where
  toFun p := (p.1.moveInAtom j p.2, p.1.varType)
  invFun p := (p.1.moveInAtom j p.2, p.1.varType)
  left_inv p := by
    ext
    · simp [TreeVertex.moveInAtom_moveInAtom]
    · simp
  right_inv p := by
    ext
    · simp [TreeVertex.moveInAtom_moveInAtom]
    · simp

/-- Sphere of vertices at exact distance `t` from the root of `TreeVertex r c i₀`. -/
def treeSphere (r c : ℕ) (i₀ : Fin r) : ℕ → Finset (TreeVertex r c i₀)
  | 0 => {TreeVertex.root r c i₀}
  | t + 1 =>
      (treeSphere r c i₀ t).biUnion fun u ↦
        (Finset.univ.filter fun j : Fin c ↦ u.lastGroup? ≠ some j).biUnion fun j ↦
          (Finset.univ.filter fun i' : Fin r ↦ i' ≠ u.varType).image fun i' ↦
            u.moveInAtom j i'

theorem TreeVertex.depth_eq_length {r c : ℕ} {i₀ : Fin r} (v : TreeVertex r c i₀) :
    v.depth = v.steps.length := by
  unfold TreeVertex.depth; rfl

theorem TreeVertex.exists_lastGroup?_of_depth_pos {r c : ℕ} {i₀ : Fin r} {v : TreeVertex r c i₀}
    (h : 0 < v.depth) : ∃ j : Fin c, v.lastGroup? = some j := by
  have hpos : 0 < v.steps.length := h
  obtain ⟨p, hp⟩ : ∃ p, v.steps.getLast? = some p :=
    ⟨v.steps[v.steps.length - 1]'(by omega),
      (getLast?_eq_some_iff_getElem v.steps _).mpr ⟨hpos, rfl⟩⟩
  exact ⟨p.1, by simp [TreeVertex.lastGroup?, hp]⟩

@[simp]
theorem treeSphere_zero (r c : ℕ) (i₀ : Fin r) :
    treeSphere r c i₀ 0 = {TreeVertex.root r c i₀} := by
  unfold treeSphere; rfl

theorem mem_treeSphere_iff {r c : ℕ} {i₀ : Fin r} :
    ∀ (t : ℕ) (v : TreeVertex r c i₀), v ∈ treeSphere r c i₀ t ↔ v.depth = t
  | 0, v => by
      simp [treeSphere, TreeVertex.eq_root_iff_depth_zero]
  | t + 1, v => by
      simp only [treeSphere, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, mem_treeSphere_iff t]
      constructor
      · rintro ⟨u, hu, j, hj, i', hi', rfl⟩
        have hm : u.moveInAtom j i' = u.snoc j i' hj hi' := by
          simp [TreeVertex.moveInAtom, hi', hj]
        rw [hm, TreeVertex.snoc_depth, hu]
      · intro hv
        have hpos : 0 < v.steps.length := by unfold TreeVertex.depth at hv; omega
        obtain ⟨p, hp⟩ : ∃ p, v.steps.getLast? = some p :=
          ⟨v.steps[v.steps.length - 1]'(by omega),
            (getLast?_eq_some_iff_getElem v.steps _).mpr ⟨hpos, rfl⟩⟩
        have hj : v.lastGroup? = some p.1 := by simp [TreeVertex.lastGroup?, hp]
        obtain ⟨hj_par, hi_par, hv_eq⟩ := v.eq_snoc_parent hj
        refine ⟨v.parent, ?_, p.1, hj_par, v.varType, hi_par, ?_⟩
        · unfold TreeVertex.depth at hv ⊢
          dsimp only [TreeVertex.parent]
          rw [List.length_dropLast, hv]; omega
        · simp only [TreeVertex.moveInAtom, hi_par, ↓reduceDIte, hj_par]
          exact hv_eq.symm

/-- Weight `∏_{e ∈ P_{root, v}} (A_X)_e` of the unique nomadic path from the root to `v`. -/
def treePathWeight {r c : ℕ} {i₀ : Fin r}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (v : TreeVertex r c i₀) : ℝ :=
  go i₀ v.steps
where
  go (prev : Fin r) : List (Fin c × Fin r) → ℝ
    | [] => 1
    | (j, next) :: tl => A j prev next * go next tl

@[simp]
theorem treePathWeight_root {r c : ℕ} {i₀ : Fin r}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) :
    treePathWeight A (TreeVertex.root r c i₀) = 1 := by
  unfold treePathWeight TreeVertex.root treePathWeight.go; rfl

private theorem treePathWeight_go_append {r c : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (prev : Fin r)
    (l : List (Fin c × Fin r)) (j : Fin c) (i' : Fin r) :
    treePathWeight.go A prev (l ++ [(j, i')]) =
      treePathWeight.go A prev l *
        A j (match l.getLast? with | none => prev | some (_, i) => i) i' := by
  induction l generalizing prev with
  | nil => simp [treePathWeight.go]
  | cons hd tl ih =>
      rcases hd with ⟨j₀, i₁⟩
      simp only [List.cons_append, treePathWeight.go, ih i₁, mul_assoc]
      cases tl with
      | nil => simp
      | cons hd₂ tl₂ =>
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil hd₂ tl₂)]

theorem treePathWeight_snoc {r c : ℕ} {i₀ : Fin r}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (v : TreeVertex r c i₀)
    (j : Fin c) (i' : Fin r) (hj : v.lastGroup? ≠ some j) (hi : i' ≠ v.varType) :
    treePathWeight A (v.snoc j i' hj hi) = treePathWeight A v * A j v.varType i' := by
  simpa [treePathWeight, TreeVertex.varType] using
    treePathWeight_go_append A i₀ v.steps j i'

theorem sum_treeSphere_succ {r c : ℕ} {i₀ : Fin r} (t : ℕ) (F : TreeVertex r c i₀ → ℝ) :
    ∑ v ∈ treeSphere r c i₀ (t + 1), F v =
      ∑ u ∈ treeSphere r c i₀ t,
        ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
          ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
            F (u.moveInAtom j i') := by
  classical
  have h1 : ∀ u ∈ treeSphere r c i₀ t, ∀ u' ∈ treeSphere r c i₀ t, u ≠ u' →
      Disjoint
        ((Finset.univ.filter fun j : Fin c ↦ u.lastGroup? ≠ some j).biUnion fun j ↦
          (Finset.univ.filter fun i' : Fin r ↦ i' ≠ u.varType).image fun i' ↦ u.moveInAtom j i')
        ((Finset.univ.filter fun j : Fin c ↦ u'.lastGroup? ≠ some j).biUnion fun j ↦
          (Finset.univ.filter fun i' : Fin r ↦ i' ≠ u'.varType).image fun i' ↦
            u'.moveInAtom j i') := by
    intro u _ u' _ hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at hv hv'
    obtain ⟨j, hj, i', hi', rfl⟩ := hv
    obtain ⟨j', hj', i'', hi'', heq⟩ := hv'
    have hm1 : u.moveInAtom j i' = u.snoc j i' hj hi' := by
      simp [TreeVertex.moveInAtom, hj, hi']
    have hm2 : u'.moveInAtom j' i'' = u'.snoc j' i'' hj' hi'' := by
      simp [TreeVertex.moveInAtom, hj', hi'']
    rw [hm1, hm2] at heq
    have hpar := congr_arg TreeVertex.parent heq
    simp only [TreeVertex.parent_snoc] at hpar
    exact hne hpar.symm
  rw [treeSphere, Finset.sum_biUnion h1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
      ∀ j' ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j), j ≠ j' →
      Disjoint
        ((Finset.univ.filter fun i' : Fin r ↦ i' ≠ u.varType).image fun i' ↦ u.moveInAtom j i')
        ((Finset.univ.filter fun i' : Fin r ↦ i' ≠ u.varType).image fun i' ↦
          u.moveInAtom j' i') := by
    intro j hj j' hj' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨i', hi', rfl⟩ := hv
    obtain ⟨i'', hi'', heq⟩ := hv'
    have hm1 : u.moveInAtom j i' = u.snoc j i' hj hi' := by
      simp [TreeVertex.moveInAtom, hj, hi']
    have hm2 : u.moveInAtom j' i'' = u.snoc j' i'' hj' hi'' := by
      simp [TreeVertex.moveInAtom, hj', hi'']
    rw [hm1, hm2] at heq
    have hlg := congr_arg TreeVertex.lastGroup? heq
    simp only [TreeVertex.snoc_lastGroup?, Option.some.injEq] at hlg
    exact hne hlg.symm
  rw [Finset.sum_biUnion h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_image fun i₁ _ i₂ _ heq ↦ (u.moveInAtom_eq_iff j i₁ i₂).mp heq

/-- **Lemma 49**: Growth rate of the infinite additive product `X`: for all `t ≥ 1`,
`∑_{d(root, u) = t} (∏_{e ∈ P_{root, u}} (A_X)_e)² = c (c - 1)^{t - 1} (-λ₁ λ₂)^t`. -/
theorem sum_treePathWeight_sq_sphere {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ u ∈ treeSphere r c i₀ t, (treePathWeight A u) ^ 2 =
      (c : ℝ) * ((c : ℝ) - 1) ^ (t - 1) * (-(lam₁ * lam₂)) ^ t := by
  have hinner_sum : ∀ (u : TreeVertex r c i₀) (j : Fin c) (hj : u.lastGroup? ≠ some j),
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
        (treePathWeight A (u.moveInAtom j i')) ^ 2 =
      (treePathWeight A u) ^ 2 * (-(lam₁ * lam₂)) := by
    intro u j hj
    have hterm : ∀ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
        (treePathWeight A (u.moveInAtom j i')) ^ 2 =
        (treePathWeight A u) ^ 2 * (A j u.varType i') ^ 2 := by
      intro i' hi'
      have hne : i' ≠ u.varType := (Finset.mem_filter.mp hi').2
      have hm : u.moveInAtom j i' = u.snoc j i' hj hne := by
        simp [TreeVertex.moveInAtom, hj, hne]
      rw [hm, treePathWeight_snoc, mul_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hdiag0 : (A j u.varType u.varType) ^ 2 = 0 := by
      rw [(hA j).diag_zero u.varType, zero_pow two_ne_zero]
    have hsplit : ∑ i' : Fin r, (A j u.varType i') ^ 2 =
        ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
          (A j u.varType i') ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' : Fin r ↦ i' ≠ u.varType)]
      have hsing : Finset.univ.filter (fun i' : Fin r ↦ ¬ i' ≠ u.varType) = {u.varType} := by
        ext x; simp
      rw [hsing, Finset.sum_singleton, hdiag0, add_zero]
    rw [← hsplit]
    simp_rw [(hA j).apply_symm u.varType]
    exact (hA j).sum_sq_eq u.varType
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
      rw [Nat.zero_add, sum_treeSphere_succ, treeSphere, Finset.sum_singleton]
      have hfilt : Finset.univ.filter
          (fun j : Fin c ↦ (TreeVertex.root r c i₀).lastGroup? ≠ some j) = Finset.univ := by
        ext j; simp
      rw [hfilt]
      have hstep : ∀ j : Fin c,
          ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ (TreeVertex.root r c i₀).varType),
            (treePathWeight A ((TreeVertex.root r c i₀).moveInAtom j i')) ^ 2 =
          -(lam₁ * lam₂) := by
        intro j
        have := hinner_sum (TreeVertex.root r c i₀) j (by simp)
        simpa [treePathWeight_root] using this
      simp_rw [hstep]
      simp
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      rw [sum_treeSphere_succ]
      have hu_step : ∀ u ∈ treeSphere r c i₀ (m + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
              (treePathWeight A (u.moveInAtom j i')) ^ 2 =
          ((c : ℝ) - 1) * (-(lam₁ * lam₂)) * (treePathWeight A u) ^ 2 := by
        intro u hu
        have hdepth : u.depth = m + 1 := (mem_treeSphere_iff (m + 1) u).mp hu
        have hpos : 0 < u.steps.length := by unfold TreeVertex.depth at hdepth; omega
        obtain ⟨p, hp⟩ : ∃ p, u.steps.getLast? = some p :=
          ⟨u.steps[u.steps.length - 1]'(by omega),
            (getLast?_eq_some_iff_getElem u.steps _).mpr ⟨hpos, rfl⟩⟩
        have hlg : u.lastGroup? = some p.1 := by simp [TreeVertex.lastGroup?, hp]
        have hsum_j : ∀ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType),
              (treePathWeight A (u.moveInAtom j i')) ^ 2 =
            (treePathWeight A u) ^ 2 * (-(lam₁ * lam₂)) := fun j hj ↦
          hinner_sum u j (Finset.mem_filter.mp hj).2
        rw [Finset.sum_congr rfl hsum_j, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j)).card =
            c - 1 := by
          have hfeq : Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j) =
              Finset.univ.erase p.1 := by
            ext j
            simp [hlg, eq_comm]
          rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hc1 : 1 ≤ c := by
          have := p.1.isLt; omega
        rw [hcard, Nat.cast_sub hc1, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hu_step, ← Finset.mul_sum, hih]
      have hsub1 : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hsub1, pow_succ, pow_succ]
      ring

/-- Helper: in any `{0, ±1}`-valued two-eigenvalue atom, the number of nonzero entries in row `i`
equals `-λ₁ λ₂`. -/
theorem card_atom_neighbors_eq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hM : IsTwoEigenvalueAtom M lam₁ lam₂) (hpm : IsPmOneMatrix M) (i : Fin r) :
    ((Finset.univ.filter fun i' : Fin r ↦ M i i' ≠ 0).card : ℝ) = -(lam₁ * lam₂) := by
  have hfeq : (Finset.univ.filter fun i' : Fin r ↦ M i i' ≠ 0) =
      Finset.univ.filter fun u : Fin r ↦ M u i ≠ 0 := by
    ext u; simp [hM.apply_symm i u]
  rw [hfeq]
  exact hM.card_neighbors_eq hpm i

/-- **Corollary 50**: Every vertex of `X` has degree `c (-λ₁ λ₂)`. -/
theorem card_treeNeighbors_eq {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (v : TreeVertex r c i₀) :
    ((Finset.univ.filter fun p : Fin c × Fin r ↦ A p.1 v.varType p.2 ≠ 0).card : ℝ) =
      (c : ℝ) * (-(lam₁ * lam₂)) := by
  have hsum : ((Finset.univ.filter fun p : Fin c × Fin r ↦ A p.1 v.varType p.2 ≠ 0).card : ℝ) =
      ∑ j : Fin c, ((Finset.univ.filter fun i' : Fin r ↦ A j v.varType i' ≠ 0).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum]
  simp [card_atom_neighbors_eq (hA _) (hpm _)]

/-! ### Bounded `ℓ²` operators `A_{X, j}` and `A_X` on `TreeVertex r c i₀` -/

/-- The `ℓ²(V(X), ℂ)` Hilbert space for the infinite additive product `X`. -/
abbrev TreeL2 (r c : ℕ) (i₀ : Fin r) : Type :=
  lp (fun _ : TreeVertex r c i₀ ↦ ℂ) 2

/-- Any finite partial sum of `‖f x‖²` is bounded by `‖f‖²`. -/
theorem lp2_sum_le_norm_sq {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) (s : Finset ι) :
    ∑ x ∈ s, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)

/-- If every finite partial sum of `‖f x‖²` is `≤ C²` (`0 ≤ C`), then `‖f‖ ≤ C`. -/
theorem lp2_norm_le_of_finset_sum_le {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s : Finset ι, ∑ x ∈ s, ‖f x‖ ^ 2 ≤ C ^ 2) :
    ‖f‖ ≤ C := by
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hsq : ‖f‖ ^ 2 ≤ C ^ 2 := le_of_tendsto hsum (Filter.Eventually.of_forall h)
  nlinarith [norm_nonneg f]

/-- Per-group atom adjacency operator `A_{X, j}` on `ℓ²(V(X), ℂ)`. -/
noncomputable def treeAtomOp {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (j : Fin c) :
    TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀ := by
  let M : ℝ := ∑ i₁ : Fin r, ∑ i₂ : Fin r, |A j i₁ i₂| + 1
  have hM_pos : 0 < M := by positivity
  have hEntry_le : ∀ i₁ i₂ : Fin r, ‖(A j i₁ i₂ : ℂ)‖ ≤ M := by
    intro i₁ i₂
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |A j i₁ i₂| ≤ ∑ b : Fin r, |A j i₁ b| :=
      Finset.single_le_sum (f := fun b : Fin r ↦ |A j i₁ b|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₂)
    have h2 : ∑ b : Fin r, |A j i₁ b| ≤ ∑ a : Fin r, ∑ b : Fin r, |A j a b| :=
      Finset.single_le_sum (f := fun a : Fin r ↦ ∑ b : Fin r, |A j a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₁)
    linarith
  have hbound : ∀ (f : TreeL2 r c i₀) (s : Finset (TreeVertex r c i₀)),
      ∑ u ∈ s, ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ ^ 2 ≤
        ((r : ℝ) * M * ‖f‖) ^ 2 := by
    intro f s
    have hpt : ∀ u : TreeVertex r c i₀,
        ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ ^ 2 ≤
          (r : ℝ) * M ^ 2 * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 := by
      intro u
      have h1 : ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ ≤
          ∑ i' : Fin r, M * ‖f (u.moveInAtom j i')‖ := by
        calc ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖
            ≤ ∑ i' : Fin r, ‖(A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i' : Fin r, M * ‖f (u.moveInAtom j i')‖ := by
              refine Finset.sum_le_sum fun i' _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hEntry_le _ _) (norm_nonneg _)
      have h2 : (∑ i' : Fin r, ‖f (u.moveInAtom j i')‖) ^ 2 ≤
          (r : ℝ) * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i' : Fin r ↦ ‖f (u.moveInAtom j i')‖)
      rw [← Finset.mul_sum] at h1
      calc ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ ^ 2
          ≤ (M * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖) ^ 2 := by
            nlinarith [norm_nonneg (∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i'))]
        _ = M ^ 2 * (∑ i' : Fin r, ‖f (u.moveInAtom j i')‖) ^ 2 := mul_pow _ _ _
        _ ≤ M ^ 2 * ((r : ℝ) * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (r : ℝ) * M ^ 2 * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 := by ring
    have hsum_tight : ∑ u ∈ s, ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 ≤
        (r : ℝ) * ‖f‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := TreeVertex.varType) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have htype2 : ∀ a : Fin r,
          ∑ u ∈ s.filter (fun u ↦ u.varType = a),
            ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        intro a
        rw [← Finset.sum_product']
        have hinj : Set.InjOn
            (fun p : TreeVertex r c i₀ × Fin r ↦ p.1.moveInAtom j p.2)
            ((((s.filter fun u ↦ u.varType = a) ×ˢ (Finset.univ : Finset (Fin r))) :
              Finset (TreeVertex r c i₀ × Fin r)) : Set (TreeVertex r c i₀ × Fin r)) := by
          intro p hp q hq heq
          have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
          have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
          have hpa : p.1.varType = a := (Finset.mem_filter.mp hp'.1).2
          have hqa : q.1.varType = a := (Finset.mem_filter.mp hq'.1).2
          have h2 : p.2 = q.2 := by
            have := congr_arg TreeVertex.varType heq; simpa using this
          have h1 : p.1 = q.1 := by
            have := congr_arg (fun w : TreeVertex r c i₀ ↦ w.moveInAtom j a) heq
            simp only [TreeVertex.moveInAtom_moveInAtom] at this
            rw [← hpa, TreeVertex.moveInAtom_self, hpa, ← hqa, TreeVertex.moveInAtom_self] at this
            exact this
          exact Prod.ext h1 h2
        have himg : ∑ p ∈ (s.filter fun u ↦ u.varType = a) ×ˢ (Finset.univ : Finset (Fin r)),
              ‖f (p.1.moveInAtom j p.2)‖ ^ 2 =
            ∑ v ∈ ((s.filter fun u ↦ u.varType = a) ×ˢ (Finset.univ : Finset (Fin r))).image
              (fun p : TreeVertex r c i₀ × Fin r ↦ p.1.moveInAtom j p.2), ‖f v‖ ^ 2 :=
          (Finset.sum_image (f := fun v : TreeVertex r c i₀ ↦ ‖f v‖ ^ 2) hinj).symm
        rw [himg]
        exact lp2_sum_le_norm_sq f _
      calc ∑ a : Fin r, ∑ u ∈ s.filter (fun u ↦ u.varType = a),
              ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2
          ≤ ∑ _a : Fin r, ‖f‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ htype2 a
        _ = (r : ℝ) * ‖f‖ ^ 2 := by simp
    calc ∑ u ∈ s, ‖∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')‖ ^ 2
        ≤ ∑ u ∈ s, ((r : ℝ) * M ^ 2 * ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2) :=
          Finset.sum_le_sum fun u _ ↦ hpt u
      _ = (r : ℝ) * M ^ 2 * ∑ u ∈ s, ∑ i' : Fin r, ‖f (u.moveInAtom j i')‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (r : ℝ) * M ^ 2 * ((r : ℝ) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_tight (by positivity)
      _ = ((r : ℝ) * M * ‖f‖) ^ 2 := by ring
  let lin : TreeL2 r c i₀ →ₗ[ℂ] TreeL2 r c i₀ :=
    { toFun := fun f ↦
        ⟨fun u ↦ ∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i'),
          memℓp_gen' (C := ((r : ℝ) * M * ‖f‖) ^ 2) fun s ↦ by
            simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hbound f s⟩
      map_add' := fun f g ↦ by
        ext u
        change ∑ i' : Fin r, (A j u.varType i' : ℂ) *
            (f (u.moveInAtom j i') + g (u.moveInAtom j i')) =
          (∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')) +
            (∑ i' : Fin r, (A j u.varType i' : ℂ) * g (u.moveInAtom j i'))
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z f ↦ by
        ext u
        change ∑ i' : Fin r, (A j u.varType i' : ℂ) * (z * f (u.moveInAtom j i')) =
          z * ∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i')
        simp [Finset.mul_sum, mul_left_comm] }
  refine lin.mkContinuous ((r : ℝ) * M) fun f ↦ ?_
  exact lp2_norm_le_of_finset_sum_le (lin f) (by positivity) (hbound f)

@[simp]
theorem treeAtomOp_apply {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (j : Fin c) (f : TreeL2 r c i₀) (u : TreeVertex r c i₀) :
    treeAtomOp A i₀ j f u = ∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i') := by
  unfold treeAtomOp; rfl

private theorem summable_prod_of_fintype_snd {α β : Type*} [Finite β] {h : α → β → ℂ}
    (hh : ∀ b : β, Summable fun a : α ↦ h a b) :
    Summable fun p : α × β ↦ h p.1 p.2 := by
  classical
  let : Fintype β := Fintype.ofFinite β
  refine Summable.of_norm ?_
  have hsum_b : ∀ b : β, Summable fun a : α ↦ ‖h a b‖ := fun b ↦ (hh b).norm
  refine summable_of_sum_le (c := ∑ b : β, ∑' a : α, ‖h a b‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  calc ∑ p ∈ s, ‖h p.1 p.2‖
      ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (Finset.univ : Finset β), ‖h p.1 p.2‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    _ = ∑ b : β, ∑ a ∈ s.image Prod.fst, ‖h a b‖ := by
        rw [Finset.sum_product_right]
    _ ≤ ∑ b : β, ∑' a : α, ‖h a b‖ :=
        Finset.sum_le_sum fun b _ ↦ (hsum_b b).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)

theorem isSelfAdjoint_treeAtomOp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hsym : ∀ j, (A j).IsSymm) (i₀ : Fin r) (j : Fin c) :
    IsSelfAdjoint (treeAtomOp A i₀ j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪treeAtomOp A i₀ j f, g⟫ = ⟪f, treeAtomOp A i₀ j g⟫
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let M : ℝ := ∑ a : Fin r, ∑ b : Fin r, |A j a b| + 1
  have hM : ∀ a b : Fin r, |A j a b| ≤ M := fun a b ↦ by
    have h1 : |A j a b| ≤ ∑ x : Fin r, |A j a x| :=
      Finset.single_le_sum (f := fun x : Fin r ↦ |A j a x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ x : Fin r, |A j a x| ≤ ∑ y : Fin r, ∑ x : Fin r, |A j y x| :=
      Finset.single_le_sum (f := fun y : Fin r ↦ ∑ x : Fin r, |A j y x|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hmove_sum : ∀ (h : TreeL2 r c i₀) (i' : Fin r) (s : Finset (TreeVertex r c i₀)),
      ∑ u ∈ s, ‖h (u.moveInAtom j i')‖ ^ 2 ≤ (r : ℝ) * ‖h‖ ^ 2 := by
    intro h i' s
    rw [← Finset.sum_fiberwise_of_maps_to (g := TreeVertex.varType) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ a : Fin r, ∑ u ∈ s.filter (fun u ↦ u.varType = a), ‖h (u.moveInAtom j i')‖ ^ 2
        ≤ ∑ _a : Fin r, ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hinj : Set.InjOn (fun u : TreeVertex r c i₀ ↦ u.moveInAtom j i')
              (s.filter fun u ↦ u.varType = a) := by
            intro u hu v hv heq
            have hua : u.varType = a := (Finset.mem_filter.mp hu).2
            have hva : v.varType = a := (Finset.mem_filter.mp hv).2
            have h1 := congr_arg (fun w : TreeVertex r c i₀ ↦ w.moveInAtom j a) heq
            simp only [TreeVertex.moveInAtom_moveInAtom] at h1
            rw [← hua, TreeVertex.moveInAtom_self, hua, ← hva, TreeVertex.moveInAtom_self] at h1
            exact h1
          have himg : ∑ u ∈ s.filter (fun u ↦ u.varType = a), ‖h (u.moveInAtom j i')‖ ^ 2 =
              ∑ v ∈ (s.filter fun u ↦ u.varType = a).image
                (fun u : TreeVertex r c i₀ ↦ u.moveInAtom j i'), ‖h v‖ ^ 2 :=
            (Finset.sum_image (f := fun v : TreeVertex r c i₀ ↦ ‖h v‖ ^ 2) hinj).symm
          rw [himg]
          exact lp2_sum_le_norm_sq h _
      _ = (r : ℝ) * ‖h‖ ^ 2 := by simp
  have hterm_summable : ∀ i' : Fin r,
      Summable fun u : TreeVertex r c i₀ ↦
        (A j u.varType i' : ℂ) * star (f (u.moveInAtom j i')) * g u := by
    intro i'
    refine Summable.of_norm <|
      summable_of_sum_le (c := M / 2 * ((r : ℝ) * ‖f‖ ^ 2 + ‖g‖ ^ 2))
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ∑ u ∈ s, ‖(A j u.varType i' : ℂ) * star (f (u.moveInAtom j i')) * g u‖
        ≤ ∑ u ∈ s, (M / 2 * (‖f (u.moveInAtom j i')‖ ^ 2 + ‖g u‖ ^ 2)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          have hle := hM u.varType i'
          have hab : ‖f (u.moveInAtom j i')‖ * ‖g u‖ ≤
              (‖f (u.moveInAtom j i')‖ ^ 2 + ‖g u‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖f (u.moveInAtom j i')‖ - ‖g u‖)]
          calc |A j u.varType i'| * ‖f (u.moveInAtom j i')‖ * ‖g u‖
              ≤ M * (‖f (u.moveInAtom j i')‖ * ‖g u‖) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ ≤ M * ((‖f (u.moveInAtom j i')‖ ^ 2 + ‖g u‖ ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hab (by positivity)
            _ = M / 2 * (‖f (u.moveInAtom j i')‖ ^ 2 + ‖g u‖ ^ 2) := by ring
      _ = M / 2 * (∑ u ∈ s, ‖f (u.moveInAtom j i')‖ ^ 2 + ∑ u ∈ s, ‖g u‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ M / 2 * ((r : ℝ) * ‖f‖ ^ 2 + ‖g‖ ^ 2) := by
          gcongr
          · exact hmove_sum f i' s
          · exact lp2_sum_le_norm_sq g s
  have hterm_summable_r : ∀ i' : Fin r,
      Summable fun u : TreeVertex r c i₀ ↦
        (A j u.varType i' : ℂ) * star (f u) * g (u.moveInAtom j i') := by
    intro i'
    refine Summable.of_norm <|
      summable_of_sum_le (c := M / 2 * (‖f‖ ^ 2 + (r : ℝ) * ‖g‖ ^ 2))
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ∑ u ∈ s, ‖(A j u.varType i' : ℂ) * star (f u) * g (u.moveInAtom j i')‖
        ≤ ∑ u ∈ s, (M / 2 * (‖f u‖ ^ 2 + ‖g (u.moveInAtom j i')‖ ^ 2)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          have hle := hM u.varType i'
          have hab : ‖f u‖ * ‖g (u.moveInAtom j i')‖ ≤
              (‖f u‖ ^ 2 + ‖g (u.moveInAtom j i')‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖f u‖ - ‖g (u.moveInAtom j i')‖)]
          calc |A j u.varType i'| * ‖f u‖ * ‖g (u.moveInAtom j i')‖
              ≤ M * (‖f u‖ * ‖g (u.moveInAtom j i')‖) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ ≤ M * ((‖f u‖ ^ 2 + ‖g (u.moveInAtom j i')‖ ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hab (by positivity)
            _ = M / 2 * (‖f u‖ ^ 2 + ‖g (u.moveInAtom j i')‖ ^ 2) := by ring
      _ = M / 2 * (∑ u ∈ s, ‖f u‖ ^ 2 + ∑ u ∈ s, ‖g (u.moveInAtom j i')‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ M / 2 * (‖f‖ ^ 2 + (r : ℝ) * ‖g‖ ^ 2) := by
          gcongr
          · exact lp2_sum_le_norm_sq f s
          · exact hmove_sum g i' s
  have hlhs : (∑' u : TreeVertex r c i₀, ⟪treeAtomOp A i₀ j f u, g u⟫) =
      ∑' p : TreeVertex r c i₀ × Fin r,
        (A j p.1.varType p.2 : ℂ) * star (f (p.1.moveInAtom j p.2)) * g p.1 := by
    have hexp : ∀ u : TreeVertex r c i₀,
        ⟪treeAtomOp A i₀ j f u, g u⟫ =
          ∑ i' : Fin r, (A j u.varType i' : ℂ) * star (f (u.moveInAtom j i')) * g u := by
      intro u
      simp only [treeAtomOp_apply, RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal,
        Finset.mul_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun i' _ ↦ by ring
    simp_rw [hexp]
    rw [Summable.tsum_prod' (summable_prod_of_fintype_snd hterm_summable)
      (fun _ ↦ (hasSum_fintype _).summable)]
    simp_rw [tsum_fintype]
  have hrhs : (∑' u : TreeVertex r c i₀, ⟪f u, treeAtomOp A i₀ j g u⟫) =
      ∑' p : TreeVertex r c i₀ × Fin r,
        (A j p.1.varType p.2 : ℂ) * star (f p.1) * g (p.1.moveInAtom j p.2) := by
    have hexp : ∀ u : TreeVertex r c i₀,
        ⟪f u, treeAtomOp A i₀ j g u⟫ =
          ∑ i' : Fin r, (A j u.varType i' : ℂ) * star (f u) * g (u.moveInAtom j i') := by
      intro u
      simp only [treeAtomOp_apply, RCLike.inner_apply, Finset.sum_mul, Complex.star_def]
      refine Finset.sum_congr rfl fun i' _ ↦ by ring
    simp_rw [hexp]
    rw [Summable.tsum_prod' (summable_prod_of_fintype_snd hterm_summable_r)
      (fun _ ↦ (hasSum_fintype _).summable)]
    simp_rw [tsum_fintype]
  rw [hlhs, hrhs]
  rw [← Equiv.tsum_eq (swapAtomEquiv r c i₀ j)]
  congr 1
  ext ⟨u, i'⟩
  simp only [swapAtomEquiv, Equiv.coe_fn_mk, TreeVertex.varType_moveInAtom,
    TreeVertex.moveInAtom_moveInAtom, TreeVertex.moveInAtom_self]
  have hsym_ij : A j i' u.varType = A j u.varType i' := by
    have := congr_fun (congr_fun (hsym j) u.varType) i'
    simpa [Matrix.transpose_apply] using this
  rw [hsym_ij]

/-- Quadratic identity `A_{X, j}² = (λ₁ + λ₂) A_{X, j} - (λ₁ λ₂) I` for each atom operator. -/
theorem treeAtomOp_sq {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (i₀ : Fin r) (j : Fin c) :
    treeAtomOp A i₀ j * treeAtomOp A i₀ j =
      ((lam₁ + lam₂ : ℝ) : ℂ) • treeAtomOp A i₀ j - ((lam₁ * lam₂ : ℝ) : ℂ) • 1 := by
  ext f u
  change ∑ i₁ : Fin r, (A j u.varType i₁ : ℂ) *
      (∑ i₂ : Fin r, (A j (u.moveInAtom j i₁).varType i₂ : ℂ) *
        f ((u.moveInAtom j i₁).moveInAtom j i₂)) =
    ((lam₁ + lam₂ : ℝ) : ℂ) * (∑ i₂ : Fin r, (A j u.varType i₂ : ℂ) * f (u.moveInAtom j i₂)) -
      ((lam₁ * lam₂ : ℝ) : ℂ) * f u
  simp only [TreeVertex.varType_moveInAtom, TreeVertex.moveInAtom_moveInAtom, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hentry : ∀ i₂ : Fin r,
      ∑ i₁ : Fin r, (A j u.varType i₁ : ℂ) * ((A j i₁ i₂ : ℂ) * f (u.moveInAtom j i₂)) =
      (((lam₁ + lam₂ : ℝ) : ℂ) * (A j u.varType i₂ : ℂ) -
        (if u.varType = i₂ then ((lam₁ * lam₂ : ℝ) : ℂ) else 0)) * f (u.moveInAtom j i₂) := by
    intro i₂
    have hmul : ∑ i₁ : Fin r, (A j u.varType i₁ : ℂ) * ((A j i₁ i₂ : ℂ) * f (u.moveInAtom j i₂)) =
        (∑ i₁ : Fin r, (A j u.varType i₁ : ℂ) * (A j i₁ i₂ : ℂ)) * f (u.moveInAtom j i₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ by ring
    rw [hmul]
    congr 1
    have hsq := congr_fun (congr_fun (hA j).sq_eq u.varType) i₂
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hsq
    have hsqC := congr_arg (fun x : ℝ ↦ (x : ℂ)) hsq
    push_cast at hsqC
    rw [hsqC]
    split_ifs <;> push_cast <;> ring
  simp_rw [hentry, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  · rw [Finset.sum_eq_single u.varType]
    · simp
    · intro i₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Adjacency operator `A_X = ∑_j A_{X, j}` of the infinite additive product `X` on
`ℓ²(V(X), ℂ)`. -/
noncomputable def treeAdjOp {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (i₀ : Fin r) :
    TreeL2 r c i₀ →L[ℂ] TreeL2 r c i₀ :=
  ∑ j : Fin c, treeAtomOp A i₀ j

theorem treeAdjOp_apply_eq_sum_atomOp {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (i₀ : Fin r) (f : TreeL2 r c i₀) (u : TreeVertex r c i₀) :
    treeAdjOp A i₀ f u = ∑ j : Fin c, treeAtomOp A i₀ j f u := by
  unfold treeAdjOp
  rw [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]

theorem treeAdjOp_apply {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (i₀ : Fin r)
    (f : TreeL2 r c i₀) (u : TreeVertex r c i₀) :
    treeAdjOp A i₀ f u =
      ∑ j : Fin c, ∑ i' : Fin r, (A j u.varType i' : ℂ) * f (u.moveInAtom j i') := by
  rw [treeAdjOp_apply_eq_sum_atomOp]
  simp [treeAtomOp_apply]

theorem isSelfAdjoint_treeAdjOp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hsym : ∀ j, (A j).IsSymm) (i₀ : Fin r) :
    IsSelfAdjoint (treeAdjOp A i₀) := by
  unfold treeAdjOp
  rw [IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ isSelfAdjoint_treeAtomOp hsym i₀ j

end Papers.lipics_stacs_2020_50
